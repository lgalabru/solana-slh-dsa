#!/usr/bin/env python3
"""Write the `vectors` runbook: NIST's SLH-DSA-SHA2-128s ACVP vectors as Surfpool transactions.

Runbooks have no loops or file reads, so this script expands the vectors into one block of
actions each. Every transaction is a v1 transaction (SIMD-0385, at most 4,096 bytes), so a vector
takes three or four transactions instead of a dozen:

1. create: a System `CreateAccountWithSeed` for the buffer (owned by the program, based on the
   payer), and the program's first `Write`, in one transaction, so nobody can claim the buffer in
   between. Seeding from the payer keeps every transaction to one signer: txtx builds messages
   without an explicit fee payer, so Solana takes the writable signer with the lowest public key,
   which a second signer could be;
2. write_<n>: the remaining `Write`s of the payload (signature, then message);
3. verify: `Verify` alone, its compute unit limit in the v1 config (a v1 transaction ignores
   compute budget instructions), sent without preflight, so an invalid vector lands as a failed
   transaction instead of stopping the runbook. Its signature is an output.

After the vectors, two writes that the buffer must refuse, also sent without preflight: one past
the end of a buffer (`writeOutOfBounds`) and one by a key that is not the buffer's authority
(`wrongAuthority`), outputs `rule_out_of_bounds` and `rule_wrong_authority`.

Last, each buffer is closed (`Close`, outputs `close_<tcId>`), returning its rent to the payer:
without it, a devnet run leaves about 1.2 SOL locked in buffers.

`check.py` then compares each landed transaction with the expected outcome.

Usage: runbook.py <slh-dsa-sigver.json> <program-keypair.json> <payer-keypair.json> <intruder-keypair.json> <out-dir>
Writes <out-dir>/main.tx, and for each environment in `ENVIRONMENTS` a `fund.<env>.tx` (the action
`fund`, which every buffer waits for) and a `signers.<env>.tx`; txtx loads only the files of the
environment it runs. Buffer seeds carry a fresh nonce, so a regenerated runbook can run again on
the same cluster.
"""

import hashlib
import json
import os
import struct
import sys
from typing import List, Optional

PARAMETER_SET = "SLH-DSA-SHA2-128s"
INTERFACE = "pure"
TAG_WRITE = 0
TAG_VERIFY = 1
TAG_CLOSE = 2
PAYLOAD_OFFSET = 40
# Payload bytes per v1 transaction, within its 4,096-byte limit. A `Write` transaction spends about
# 215 bytes on its signature, header, three keys and instruction framing, leaving 3,881; the first
# also carries `CreateAccountWithSeed` (one more key and about 130 bytes of instruction), leaving
# about 3,720. Both keep a margin; txtx refuses any transaction over the limit before sending it.
FIRST_CHUNK = 3500
CHUNK = 3800
TRANSACTION_VERSION = "v1"
# Every action's signer takes its blockhash at this commitment; txtx's default, `processed`, can
# name a blockhash that the node simulating the transaction does not know yet on a load-balanced
# RPC such as devnet's ("Blockhash not found").
COMMITMENT_LEVEL = "confirmed"
COMPUTE_UNIT_LIMIT = 1_400_000
ENVIRONMENTS = ("localnet", "devnet")
# On a surfnet, enough for every buffer's rent and every fee, with room to spare.
PAYER_LAMPORTS = 1_000_000_000_000
# The intruder pays one fee and must stay rent-exempt (890,880 lamports for an empty account).
INTRUDER_LAMPORTS = 10_000_000
# The System program is named with `svm::system_program_id()`: txtx reads the literal
# "111…1" as hex (every character is a hex digit) and panics on the 16 bytes it decodes to.
# Rent exemption on a surfnet, as on mainnet: (128 + data length) × 3,480 lamports × 2 years.
RENT_LAMPORTS_PER_BYTE_YEAR = 3480
RENT_EXEMPTION_YEARS = 2
ACCOUNT_STORAGE_OVERHEAD = 128
INPUT_BYTES_MAX = 32 * 1024 * 1024


def read_bounded(path: str) -> bytes:
    with open(path, "rb") as handle:
        raw = handle.read(INPUT_BYTES_MAX + 1)
    if len(raw) > INPUT_BYTES_MAX:
        raise SystemExit(f"refusing: {path} is larger than {INPUT_BYTES_MAX} bytes")
    return raw


def public_key(keypair_path: str) -> bytes:
    """The public key of a Solana keypair file: its last 32 bytes."""
    keypair = json.loads(read_bounded(keypair_path))
    assert len(keypair) == 64, f"{keypair_path}: expected a 64-byte keypair"
    return bytes(keypair[32:])


BASE58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def base58(data: bytes) -> str:
    number = int.from_bytes(data, "big")
    digits = ""
    while number:
        number, remainder = divmod(number, 58)
        digits = BASE58_ALPHABET[remainder] + digits
    return "1" * (len(data) - len(data.lstrip(b"\0"))) + digits


def address_with_seed(base: bytes, seed: bytes, owner: bytes) -> bytes:
    """`Pubkey::create_with_seed`: SHA-256(base ‖ seed ‖ owner)."""
    return hashlib.sha256(base + seed + owner).digest()


def literal_pubkey(key: bytes) -> str:
    text = base58(key)
    # txtx reads a string made only of hex digits as hex; no address here may look like one.
    assert not all(c in "0123456789abcdefABCDEF" for c in text), text
    return '"' + text + '"'


def hexed(data: bytes) -> str:
    return '"0x' + data.hex() + '"'


def write_data(offset: int, chunk: bytes) -> bytes:
    return bytes([TAG_WRITE]) + struct.pack("<I", offset) + chunk


def verify_data(vector: dict) -> bytes:
    pk, ctx = bytes.fromhex(vector["pk"]), bytes.fromhex(vector["context"])
    sig, msg = bytes.fromhex(vector["signature"]), bytes.fromhex(vector["message"])
    return (bytes([TAG_VERIFY]) + pk + bytes([len(ctx)]) + ctx
            + struct.pack("<H", len(sig)) + struct.pack("<I", len(msg)))


def program_instruction(data: bytes, buffer_writable: bool, payer: "Optional[str]") -> str:
    accounts = [f"""        account {{
            public_key = {{buffer}}
            is_writable = {str(buffer_writable).lower()}
        }}"""]
    if payer is not None:
        # Writable as well: txtx takes the fee payer from the writable signers of the instructions.
        accounts.append(f"""        account {{
            public_key = signer.{payer}.public_key
            is_signer = true
            is_writable = true
        }}""")
    return ("    instruction {\n        program_id = variable.slh_dsa.program_id\n"
            f"        data = {hexed(data)}\n" + "\n".join(accounts) + "\n    }\n")


def fund_block(environment: str, payer_key: bytes, intruder_key: bytes) -> str:
    """The action `fund`: on a surfnet, a cheatcode funds both throwaway keys; on devnet, the payer
    (funded beforehand by `just fund-devnet`) sends the intruder enough for its one fee."""
    if environment == "devnet":
        return f"""// Generated by scripts/acvp/runbook.py: do not edit.
// The payer was funded by `just fund-devnet`; it pays the intruder's one transaction.
action "fund" "svm::send_sol" {{
    description = "Fund the intruder key, whose write the program must refuse"
    amount = {INTRUDER_LAMPORTS}
    recipient = {literal_pubkey(intruder_key)}
    signer = signer.payer_fund
    commitment_level = "{COMMITMENT_LEVEL}"
}}
"""
    assert environment == "localnet", environment
    return f"""// Generated by scripts/acvp/runbook.py: do not edit.
// Both keys are throwaway keys from `build/`: fund them with a surfnet cheatcode.
action "fund" "svm::setup_surfnet" {{
    set_account {{
        public_key = {literal_pubkey(payer_key)}
        lamports = {PAYER_LAMPORTS}
    }}
    set_account {{
        public_key = {literal_pubkey(intruder_key)}
        lamports = {INTRUDER_LAMPORTS}
    }}
}}
"""


def buffer_address(vector: dict, owner: bytes, payer_key: bytes, nonce: str) -> str:
    seed = f"slh-dsa-{nonce}-{vector['tcId']}".encode()
    assert len(seed) <= 32, "Solana seeds are at most 32 bytes"
    return literal_pubkey(address_with_seed(payer_key, seed, owner))


def close_block(vector: dict, owner: bytes, payer_key: bytes, nonce: str, payers: "List[str]",
                after: "List[str]") -> str:
    """Close the vector's buffer, the payer being both its authority and the recipient."""
    tc = vector["tcId"]
    buffer = buffer_address(vector, owner, payer_key, nonce)
    name = f"payer_close_{tc}"
    payers.append(name)
    # The payer appears twice, as authority and as recipient: the runtime passes the second as a
    # duplicate of the first, which `Close` accepts.
    instruction = program_instruction(bytes([TAG_CLOSE]), True, name).replace("{buffer}", buffer)
    instruction = instruction.replace("\n    }\n", f"""
        account {{
            public_key = signer.{name}.public_key
            is_writable = true
        }}
    }}
""", 1)
    return f"""
action "close_{tc}" "svm::process_instructions" {{
    description = "tcId {tc}: close the buffer, returning its rent"
{instruction}    signers = [signer.{name}]
    transaction_version = "{TRANSACTION_VERSION}"
    commitment_level = "{COMMITMENT_LEVEL}"
    depends_on = [{", ".join(f"action.{a}" for a in after)}]
}}

output "close_{tc}" {{
    value = action.close_{tc}.signature
}}
"""


def rules_block(vector: dict, owner: bytes, payer_key: bytes, nonce: str, payers: "List[str]") -> str:
    """Two writes to the last vector's buffer that the program must refuse."""
    buffer = buffer_address(vector, owner, payer_key, nonce)
    payload_len = (len(vector["signature"]) + len(vector["message"])) // 2
    payers.append("payer_rule_out_of_bounds")
    past_end = program_instruction(write_data(payload_len - 1, b"\0\0"), True, "payer_rule_out_of_bounds")
    intruding = program_instruction(write_data(0, b"\0"), True, "intruder")
    return f"""
################################################################
# Buffer rules: writes the program must refuse
################################################################

action "rule_out_of_bounds" "svm::process_instructions" {{
    description = "Write 2 bytes starting at the last payload byte (expected writeOutOfBounds)"
{past_end.replace("{buffer}", buffer)}    signers = [signer.payer_rule_out_of_bounds]
    transaction_version = "{TRANSACTION_VERSION}"
    commitment_level = "{COMMITMENT_LEVEL}"
    skip_preflight = true
    depends_on = [action.verify_{vector['tcId']}]
}}

output "rule_out_of_bounds" {{
    value = action.rule_out_of_bounds.signature
}}

action "rule_wrong_authority" "svm::process_instructions" {{
    description = "Write as a key that is not the buffer's authority (expected wrongAuthority)"
{intruding.replace("{buffer}", buffer)}    signers = [signer.intruder]
    transaction_version = "{TRANSACTION_VERSION}"
    commitment_level = "{COMMITMENT_LEVEL}"
    skip_preflight = true
    depends_on = [action.verify_{vector['tcId']}]
}}

output "rule_wrong_authority" {{
    value = action.rule_wrong_authority.signature
}}
"""


def vector_block(vector: dict, owner: bytes, payer_key: bytes, nonce: str, payers: "List[str]") -> str:
    tc = vector["tcId"]
    seed = f"slh-dsa-{nonce}-{tc}".encode()
    buffer = buffer_address(vector, owner, payer_key, nonce)
    payload = bytes.fromhex(vector["signature"]) + bytes.fromhex(vector["message"])
    space = PAYLOAD_OFFSET + len(payload)
    lamports = (ACCOUNT_STORAGE_OVERHEAD + space) * RENT_LAMPORTS_PER_BYTE_YEAR * RENT_EXEMPTION_YEARS
    # SystemInstruction::CreateAccountWithSeed: base, seed (u64 length, bytes), lamports, space, owner
    create = (struct.pack("<I", 3) + payer_key + struct.pack("<Q", len(seed)) + seed
              + struct.pack("<QQ", lamports, space) + owner)
    title = f"tcId {tc}, {'valid' if vector['valid'] else 'invalid'}: {vector['reason']}"

    def payer(action: str) -> str:
        # One payer construct per action: txtx panics when two `process_instructions` actions
        # share a signer construct, so each gets its own, all on the same keypair.
        name = f"payer_{action}"
        payers.append(name)
        return name

    create_payer = payer(f"create_{tc}")
    out = [f"""
################################################################
# {title}
################################################################

action "create_{tc}" "svm::process_instructions" {{
    description = "tcId {tc}: create the buffer and write payload bytes 0 to {FIRST_CHUNK}"
    instruction {{
        program_id = svm::system_program_id()
        data = {hexed(create)}
        account {{
            public_key = signer.{create_payer}.public_key
            is_signer = true
            is_writable = true
        }}
        account {{
            public_key = {buffer}
            is_writable = true
        }}
    }}
""".replace("{buffer}", buffer).replace("{create_payer}", create_payer)
        + program_instruction(write_data(0, payload[:FIRST_CHUNK]), True, create_payer)
        .replace("{buffer}", buffer) + f"""    signers = [signer.{create_payer}]
    transaction_version = "{TRANSACTION_VERSION}"
    commitment_level = "{COMMITMENT_LEVEL}"
    depends_on = [action.fund]
}}
"""]
    previous = f"create_{tc}"
    offsets = range(FIRST_CHUNK, len(payload), CHUNK)
    for n, offset in enumerate(offsets, start=1):
        chunk = payload[offset:offset + CHUNK]
        write_payer = payer(f"write_{tc}_{n}")
        out.append(f"""
action "write_{tc}_{n}" "svm::process_instructions" {{
    description = "tcId {tc}: write payload bytes {offset} to {offset + len(chunk)}"
""" + program_instruction(write_data(offset, chunk), True, write_payer).replace("{buffer}", buffer)
            + f"""    signers = [signer.{write_payer}]
    transaction_version = "{TRANSACTION_VERSION}"
    commitment_level = "{COMMITMENT_LEVEL}"
    depends_on = [action.{previous}]
}}
""")
        previous = f"write_{tc}_{n}"
    verify_payer = payer(f"verify_{tc}")
    # The payer rides along as a second account, which `Verify` skips: txtx takes the fee payer
    # from the instructions' writable signers.
    out.append(f"""
action "verify_{tc}" "svm::process_instructions" {{
    description = "tcId {tc}: verify (expected {'success' if vector['valid'] else 'invalidSignature'})"
""" + program_instruction(verify_data(vector), False, verify_payer).replace("{buffer}", buffer)
        + f"""    signers = [signer.{verify_payer}]
    transaction_version = "{TRANSACTION_VERSION}"
    commitment_level = "{COMMITMENT_LEVEL}"
    compute_unit_limit = {COMPUTE_UNIT_LIMIT}
    skip_preflight = true
    depends_on = [action.{previous}]
}}

output "tc{tc}" {{
    value = action.verify_{tc}.signature
}}
""")
    return "".join(out)


HEADER = """################################################################
# NIST's SLH-DSA-SHA2-128s ACVP vectors, sent to the deployed verifier.
# Generated by scripts/acvp/runbook.py from scripts/acvp/vectors/slh-dsa-sigver.json: do not edit.
# Each output is the signature of a `Verify` transaction; `just test` checks their outcomes.
################################################################

addon "svm" {
    rpc_api_url = input.rpc_api_url
    network_id = input.network_id
}

variable "slh_dsa" {
    value = svm::get_program_from_native_project(
        "slh_dsa",
        "build/slh_dsa-keypair.json",
        null,
        "build/slh_dsa.cert.so"
    )
}

"""


def main() -> int:
    if len(sys.argv) != 6:
        print(__doc__, file=sys.stderr)
        return 2
    vectors_path, program_keypair, payer_keypair, intruder_keypair, out_dir = sys.argv[1:]
    vectors = [v for v in json.loads(read_bounded(vectors_path))
               if v["parameterSet"] == PARAMETER_SET and v["interface"] == INTERFACE]
    assert vectors, f"no {PARAMETER_SET} {INTERFACE} vectors in {vectors_path}"
    owner = public_key(program_keypair)
    payer_key = public_key(os.path.expanduser(payer_keypair))
    intruder_key = public_key(os.path.expanduser(intruder_keypair))
    nonce = os.urandom(4).hex()
    os.makedirs(out_dir, exist_ok=True)
    payers: "List[str]" = ["payer_fund"]
    with open(os.path.join(out_dir, "main.tx"), "w") as handle:
        handle.write(HEADER)
        for vector in vectors:
            handle.write(vector_block(vector, owner, payer_key, nonce, payers))
        handle.write(rules_block(vectors[-1], owner, payer_key, nonce, payers))
        handle.write("\n################################################################\n"
                     "# Close every buffer, returning its rent\n"
                     "################################################################\n")
        for vector in vectors[:-1]:
            handle.write(close_block(vector, owner, payer_key, nonce, payers,
                                     [f"verify_{vector['tcId']}"]))
        # The rules write to the last buffer, so it closes after them.
        handle.write(close_block(vectors[-1], owner, payer_key, nonce, payers,
                                 ["rule_out_of_bounds", "rule_wrong_authority"]))
    for environment in ENVIRONMENTS:
        with open(os.path.join(out_dir, f"fund.{environment}.tx"), "w") as handle:
            handle.write(fund_block(environment, payer_key, intruder_key))
        with open(os.path.join(out_dir, f"signers.{environment}.tx"), "w") as handle:
            handle.write("// Generated by scripts/acvp/runbook.py: one construct per action, one keypair.\n")
            for name in payers:
                handle.write(f'\nsigner "{name}" "svm::secret_key" {{\n    keypair_json = "{payer_keypair}"\n}}\n')
            handle.write(f'\n// Not the buffers\' authority: its write must be refused.\n'
                         f'signer "intruder" "svm::secret_key" {{\n    keypair_json = "{intruder_keypair}"\n}}\n')
    print(f"{len(vectors)} vectors, {len(payers)} transactions -> {out_dir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
