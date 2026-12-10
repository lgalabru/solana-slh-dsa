import Lean.Data.Json
import SlhDsa.Spec

/-!
# ACVP conformance of the specification

Runs `SlhDsa.verify` (pure) and `SlhDsa.verifyInternal` on every vector of
`scripts/acvp/vectors/slh-dsa-sigver.json` (NIST ACVP, see `scripts/acvp/vectors/SOURCE`) and fails if any verdict differs
from NIST's. Vectors for parameter sets this project does not implement are refused, not skipped.
-/

open Lean SlhDsa

/-- The vector file is about 2 MB; anything far larger is refused rather than read whole. -/
def VECTOR_FILE_BYTES_MAX : Nat := 16 * 1024 * 1024

inductive Interface where
  | pure | internal

structure AcvpVector where
  tcId : Nat
  params : Params
  interface : Interface
  valid : Bool
  reason : String
  pk : Bytes
  context : Bytes
  message : Bytes
  signature : Bytes

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Pairs of hex digits to bytes, most significant digit first. -/
def parseHexDigits : List Char → Except String Bytes
  | [] => pure []
  | [c] => throw s!"odd-length hex string (trailing '{c}')"
  | hi :: lo :: rest => do
    match hexDigit? hi, hexDigit? lo with
    | some h, some l => pure (UInt8.ofNat (16 * h + l) :: (← parseHexDigits rest))
    | _, _ => throw s!"not a lowercase hex digit pair: {hi}{lo}"

def parseVector (j : Json) : Except String AcvpVector := do
  let hex (name : String) : Except String Bytes := do
    parseHexDigits (← j.getObjValAs? String name).toList
  let tcId ← j.getObjValAs? Nat "tcId"
  let name ← j.getObjValAs? String "parameterSet"
  let some params := Params.ofName? name | throw s!"tcId {tcId}: unsupported parameter set {name}"
  let interface ← match ← j.getObjValAs? String "interface" with
    | "pure" => pure Interface.pure
    | "internal" => pure Interface.internal
    | other => throw s!"tcId {tcId}: unknown interface {other}"
  pure { tcId, params, interface
         valid := ← j.getObjValAs? Bool "valid"
         reason := ← j.getObjValAs? String "reason"
         pk := ← hex "pk", context := ← hex "context", message := ← hex "message"
         signature := ← hex "signature" }

def verdict (v : AcvpVector) : Bool :=
  match v.interface with
  | .pure => SlhDsa.verify v.params v.message v.signature v.context v.pk
  | .internal => SlhDsa.verifyInternal v.params v.message v.signature v.pk

def main (args : List String) : IO UInt32 := do
  let path := args.headD "scripts/acvp/vectors/slh-dsa-sigver.json"
  let size := (← System.FilePath.metadata path).byteSize
  if size.toNat > VECTOR_FILE_BYTES_MAX then
    IO.eprintln s!"refusing {path}: {size} bytes exceeds {VECTOR_FILE_BYTES_MAX}"
    return 2
  let vectors ← match Json.parse (← IO.FS.readFile path) >>= (·.getArr?) >>=
      fun arr => arr.toList.mapM parseVector with
    | .ok vectors => pure vectors
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  let mut failures := 0
  for v in vectors do
    let got := verdict v
    if got != v.valid then
      failures := failures + 1
      IO.eprintln s!"FAIL tcId {v.tcId} ({v.params.name}, {v.reason}): expected {v.valid}, got {got}"
  let valid := (vectors.filter (·.valid)).length
  IO.println s!"{vectors.length - failures}/{vectors.length} ACVP vectors agree with NIST ({valid} valid)"
  return if failures == 0 ∧ vectors.length > 0 then 0 else 1
