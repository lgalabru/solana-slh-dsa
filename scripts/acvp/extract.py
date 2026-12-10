#!/usr/bin/env python3
"""Select SLH-DSA signature-verification vectors from NIST's ACVP files.

NIST publishes the official SLH-DSA (FIPS 205) test vectors in the ACVP-Server repository,
`gen-val/json-files/SLH-DSA-sigVer-FIPS205/internalProjection.json`. That file holds every
parameter set and interface with the expected verdicts. This script keeps the parameter sets
and interfaces this project implements and writes them as one flat JSON array.

Usage: extract.py <internalProjection.json> <out.json>
"""

import json
import sys

PARAMETER_SETS = ("SLH-DSA-SHA2-128s", "SLH-DSA-SHA2-128f")
# `external`/`pure` is slh_verify (FIPS 205 Algorithm 24); `internal` is slh_verify_internal
# (Algorithm 20). Pre-hash groups need SHA-512 and SHA-3, which this project does not implement.
INTERFACES = (("external", "pure"), ("internal", "none"))
# The NIST file is about 31 MB; refuse anything far larger rather than read it whole.
SOURCE_BYTES_MAX = 128 * 1024 * 1024


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    source_path, out_path = sys.argv[1], sys.argv[2]
    with open(source_path, "rb") as handle:
        raw = handle.read(SOURCE_BYTES_MAX + 1)
    if len(raw) > SOURCE_BYTES_MAX:
        print(f"refusing: {source_path} is larger than {SOURCE_BYTES_MAX} bytes", file=sys.stderr)
        return 1
    source = json.loads(raw)
    if (source.get("algorithm"), source.get("mode"), source.get("revision")) != ("SLH-DSA", "sigVer", "FIPS205"):
        print("refusing: not an SLH-DSA FIPS 205 sigVer file", file=sys.stderr)
        return 1

    vectors = []
    for group in source["testGroups"]:
        interface = (group["signatureInterface"], group["preHash"])
        if group["parameterSet"] not in PARAMETER_SETS or interface not in INTERFACES:
            continue
        for test in group["tests"]:
            vectors.append({
                "tcId": test["tcId"],
                "parameterSet": group["parameterSet"],
                "interface": "pure" if interface[0] == "external" else "internal",
                "valid": test["testPassed"],
                "reason": test["reason"],
                "pk": test["pk"].lower(),
                "context": test.get("context", "").lower(),
                "message": test["message"].lower(),
                "signature": test["signature"].lower(),
            })

    for parameter_set in PARAMETER_SETS:
        for interface in ("pure", "internal"):
            selected = [v for v in vectors if v["parameterSet"] == parameter_set and v["interface"] == interface]
            assert selected, f"no {interface} vectors for {parameter_set}: the file format changed"
            assert any(v["valid"] for v in selected), f"no valid {interface} vector for {parameter_set}"

    vectors.sort(key=lambda v: v["tcId"])
    with open(out_path, "w") as handle:
        json.dump(vectors, handle, indent=1)
        handle.write("\n")
    valid = sum(v["valid"] for v in vectors)
    print(f"{len(vectors)} vectors ({valid} valid) -> {out_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
