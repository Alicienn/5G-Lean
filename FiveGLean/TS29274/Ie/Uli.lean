/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Part1

/-!
# User Location Information (clause 8.21)

Octet 5 announces the identities that follow, in the fixed order CGI, SAI, RAI,
TAI, ECGI, LAI, Macro eNodeB ID, Extended Macro eNodeB ID, at most one of each.
Each identity starts with a PLMN identity whose "MNC digit 3" is 1111 for a
two-digit MNC (TS 23.003 coding).
-/

namespace FiveGLean.TS29274.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29274

/-- Identities of the ULI, in wire order, with the bit of octet 5 and the size
in octets. -/
inductive Location where
  | cgi | sai | rai | tai | ecgi | lai | macroEnb | extendedMacroEnb
  deriving DecidableEq, Repr

/-- Bit of octet 5 that announces an identity (1 is the least significant). -/
@[req "REQ-29274-8.21-002" "REQ-29274-8.21-004"]
def Location.bit : Location → Nat
  | .cgi => 1 | .sai => 2 | .rai => 3 | .tai => 4 | .ecgi => 5 | .lai => 6
  | .macroEnb => 7 | .extendedMacroEnb => 8

/-- Octets of an identity. -/
@[req "REQ-29274-8.21.1-002" "REQ-29274-8.21.1-003" "REQ-29274-8.21.2-002" "REQ-29274-8.21.3-002"]
def Location.octetCount : Location → Nat
  | .cgi | .sai | .rai | .ecgi => 7
  | .tai | .lai => 5
  | .macroEnb | .extendedMacroEnb => 6

/-- The wire order. -/
def locations : List Location :=
  [.cgi, .sai, .rai, .tai, .ecgi, .lai, .macroEnb, .extendedMacroEnb]

/-- One optional identity of the layout. -/
def Location.slot (l : Location) : Slot := (octets l.octetCount).ifBit 0 l.bit

/-- User Location Information: the flags of octet 5 and the announced
identities; a flag at 0 means no field, and Macro and Extended Macro eNodeB ID
exclude each other. -/
@[req "REQ-29274-8.21-001" "REQ-29274-8.21-003" "REQ-29274-8.21-005" "REQ-29274-8.21.7-001"]
def userLocationInformation : IeDef :=
  { type := 86, layout := flags :: locations.map Location.slot,
    valid := fun (v : Env) => !(bitAt v 0 7 && bitAt v 0 8) }

/-- Each identity of a well-formed ULI is carried exactly when its flag is set,
so no type occurs twice. -/
@[req "REQ-29274-8.21.2-001" "REQ-29274-8.21.3-001" "REQ-29274-8.21.4-001" "REQ-29274-8.21.5-001"]
def uliValue? (vs : Env) (l : Location) : Option (List UInt8) :=
  if bitAt vs 0 l.bit then some (bytesAt vs (locations.idxOf l + 1)) else none

/-- A CGI appears at most once, and similarly for the other identities: the
wire order lists each once. -/
@[req "REQ-29274-8.21.1-001" "REQ-29274-8.21.8-001"]
theorem locations_nodup : locations.Nodup := by decide

/-- Location area code and cell identity fields are binary, and the ECI of an
ECGI is the low 28 bits of its last four octets. -/
@[req "REQ-29274-8.21.5-002" "REQ-29274-8.21.5-003" "REQ-29274-8.21.4-002" "REQ-29274-8.21.6-001"]
def eciOf (ecgi : List UInt8) : Nat := Bytes.beDecode (ecgi.drop 3) % 2 ^ 28

theorem eciOf_lt (ecgi : List UInt8) : eciOf ecgi < 2 ^ 28 := Nat.mod_lt _ (by decide)

/-- "MNC digit 3" (bits 8 to 5 of the second PLMN octet) is 1111 for a two-digit
MNC. -/
@[req "REQ-29274-8.21-006" "REQ-29274-8.21.7-002" "REQ-29274-8.21.8-002"]
def twoDigitMnc (plmn : List UInt8) : Bool :=
  match plmn with
  | _ :: b :: _ => b.toNat / 16 == 15
  | _ => false

/-- The Extended Macro eNodeB ID: SMeNB flag (bit 8 of its first ID octet) and
the identifier; bits 3 to 5 are spare and ignored. -/
@[req "REQ-29274-8.21.8-003"]
def extendedMacroShort (octet : Nat) : Bool := octet.testBit 7

#guard userLocationInformation.wf
  [some (.num 0x18), none, none, none, some (.bytes [1, 2, 3, 4, 5]),
    some (.bytes [1, 2, 3, 4, 5, 6, 7]), none, none, none]
#guard !userLocationInformation.wf
  [some (.num 0xC0), none, none, none, none, none, none, some (.bytes [1, 2, 3, 4, 5, 6]),
    some (.bytes [1, 2, 3, 4, 5, 6])]

end FiveGLean.TS29274.Ie
