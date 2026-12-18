/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.PER
import FiveGLean.Gen.ASN1

/-!
# `lake exe asn1check`: the Lean side of the ASN.1 differential tests

Reads test cases (one per line) from the files given on the command line,
encodes each value with the generic PER codec against the generated schema,
decodes the result, and prints one line per case:

    <case-id> <hex encoding | ENCODE-FAIL> <decoded value tokens | DECODE-FAIL>

Input line: `<case-id> <tsnodot> <type index> <value tokens>`. The variant
(APER or UPER) is the one of the TS. `tools/asn1_diff.py` writes the cases
from pycrate and compares the encodings byte for byte, and the decoded value
with the input value.

Value tokens (prefix notation, whitespace separated):

    T F                 BOOLEAN            N        NULL
    i<int>              INTEGER            e<n>     ENUMERATED index
    b<0101>             BIT STRING         o<hex>   OCTET STRING, UTF8String
    c<n> k1 .. kn       character string (code points)
    s<r>,<e> x1 ..      SEQUENCE: r root entries then e extension entries,
                        each `-` (absent) or a value
    l<n> x1 .. xn       SEQUENCE OF        h<i> x   CHOICE alternative i
    p<hex>              open type content

This executable imports only Mathlib-free modules (see COMMON rules).
-/

open FiveGLean.ASN1

namespace Asn1Check

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseHex (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do
      let x ← hexDigit a
      let y ← hexDigit b
      let r ← go rest
      pure ((16 * x + y).toUInt8 :: r)
    | [_] => none
  go s.toList

def hex (os : List UInt8) : String :=
  String.join (os.map fun o =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (o.toNat / 16), d (o.toNat % 16)])

def parseInt (s : String) : Option Int :=
  match s.toList with
  | '-' :: ds => (String.ofList ds).toNat?.map fun n => -(n : Int)
  | _ => s.toNat?.map Int.ofNat

/-- Parse one value from the token stream. -/
partial def parseVal : List String → Option (Val × List String)
  | [] => none
  | tok :: rest =>
    let body := String.ofList (tok.toList.drop 1)
    match tok.front with
    | 'T' => some (.bool true, rest)
    | 'F' => some (.bool false, rest)
    | 'N' => some (.null, rest)
    | 'i' => (parseInt body).map fun i => (.int i, rest)
    | 'e' => body.toNat?.map fun n => (.enum n, rest)
    | 'b' => some (.bits (body.toList.map (· == '1')), rest)
    | 'o' => (parseHex body).map fun os => (.octets os, rest)
    | 'p' => (parseHex body).map fun os => (.open os, rest)
    | 'c' => do
      let n ← body.toNat?
      let cs ← (rest.take n).mapM String.toNat?
      if cs.length = n then pure (.chars cs, rest.drop n) else none
    | 'l' => do
      let n ← body.toNat?
      let (vs, rest) ← parseMany n rest
      pure (.seqOf vs, rest)
    | 'h' => do
      let i ← body.toNat?
      let (v, rest) ← parseVal rest
      pure (.choice i v, rest)
    | 's' => do
      match body.splitOn "," with
      | [r, e] =>
        let r ← r.toNat?
        let e ← e.toNat?
        let (rv, rest) ← parseOpts r rest
        let (ev, rest) ← parseOpts e rest
        pure (.seq rv ev, rest)
      | _ => none
    | _ => none
where
  parseMany : Nat → List String → Option (List Val × List String)
    | 0, ts => some ([], ts)
    | n + 1, ts => do
      let (v, ts) ← parseVal ts
      let (vs, ts) ← parseMany n ts
      pure (v :: vs, ts)
  parseOpts : Nat → List String → Option (List (Option Val) × List String)
    | 0, ts => some ([], ts)
    | n + 1, "-" :: ts => do
      let (vs, ts) ← parseOpts n ts
      pure (none :: vs, ts)
    | n + 1, ts => do
      let (v, ts) ← parseVal ts
      let (vs, ts) ← parseOpts n ts
      pure (some v :: vs, ts)

/-- Print a value in the token notation. -/
partial def showVal : Val → List String
  | .bool b => [if b then "T" else "F"]
  | .null => ["N"]
  | .int i => ["i" ++ toString i]
  | .enum n => ["e" ++ toString n]
  | .bits bs => ["b" ++ String.ofList (bs.map fun b => if b then '1' else '0')]
  | .octets os => ["o" ++ hex os]
  | .open os => ["p" ++ hex os]
  | .chars cs => ("c" ++ toString cs.length) :: cs.map toString
  | .seqOf vs => ("l" ++ toString vs.length) :: vs.flatMap showVal
  | .choice i v => ("h" ++ toString i) :: showVal v
  | .seq r e =>
    let opt : Option Val → List String := fun o => match o with
      | none => ["-"]
      | some v => showVal v
    ("s" ++ toString r.length ++ "," ++ toString e.length) :: (r.flatMap opt ++ e.flatMap opt)

/-- The environment and variant of a TS. -/
def schema (ts : String) : Option (Env × Bool) :=
  (FiveGLean.Gen.ASN1.schemas.find? (·.1 == ts)).map (·.2)

def runCase (line : String) : String :=
  match line.splitOn " " |>.filter (· ≠ "") with
  | cid :: ts :: idx :: toks =>
    match schema ts, idx.toNat? with
    | some (env, al), some i =>
      match parseVal toks with
      | some (v, []) =>
        let t := Ty.ref i
        match PER.encodeBytes env al PER.defaultFuel t v with
        | none => s!"{cid} ENCODE-FAIL -"
        | some os =>
          let dec := match PER.decodeBytes env al PER.defaultFuel t os with
            | some v' => " ".intercalate (showVal v')
            | none => "DECODE-FAIL"
          s!"{cid} {hex os} {dec}"
      | _ => s!"{cid} PARSE-FAIL -"
    | _, _ => s!"{cid} SCHEMA-FAIL -"
  | _ => "BAD-LINE"

end Asn1Check

def main (args : List String) : IO UInt32 := do
  for path in args do
    let text ← IO.FS.readFile path
    let out := text.splitOn "\n" |>.map (fun l => String.ofList (l.toList.filter (· ≠ '\r'))) |>.filter (· ≠ "") |>.map Asn1Check.runCase
    IO.println ("\n".intercalate out)
  return 0
