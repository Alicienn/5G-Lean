/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 33.501 annex C: scheme input and output of the SUCI protection schemes

Kept apart from the other annexes so that the SUCI computation does not depend
on the service and security procedures.
-/

namespace FiveGLean.TS33501

/-! ## Protection schemes (annex C) -/

/-- Largest scheme output of a proprietary scheme: 3000 octets plus the input. -/
@[req "REQ-33501-C.1-002"]
def proprietaryOutputOk (inputSize outputSize : Nat) : Bool := outputSize ≤ 3000 + inputSize

/-- The UE does not send a SUCI whose scheme output is larger, and the network
may reject one; a scheme output is passed on only within the bound. -/
@[req "REQ-33501-C.1-003"]
def boundedSchemeOutput (input output : List UInt8) : Option (List UInt8) :=
  if proprietaryOutputOk input.length output.length then some output else none

/-- The null scheme returns its input, both ways. -/
@[req "REQ-33501-C.2-001"]
def nullScheme (input : List UInt8) : List UInt8 := input

theorem nullScheme_round_trip (x : List UInt8) : nullScheme (nullScheme x) = x := rfl

/-- BCD coding of the MSIN: first digit in the low half octet; an odd last digit
is padded with 1111 in bits 5 to 8. -/
@[req "REQ-33501-C.3.1-002" "REQ-33501-C.3.1-003"]
def msinOctets : List (Fin 10) → List UInt8
  | [] => []
  | [d] => [UInt8.ofNat (0xF0 + d.val)]
  | a :: b :: rest => UInt8.ofNat (b.val * 16 + a.val) :: msinOctets rest

theorem msinOctets_length (l : List (Fin 10)) : (msinOctets l).length = (l.length + 1) / 2 := by
  induction l using msinOctets.induct with
  | case1 => rfl
  | case2 => simp [msinOctets]
  | case3 a b rest ih => simp [msinOctets, ih]; omega

#guard msinOctets [0, 0, 1, 2, 3] == [0x00, 0x21, 0xF3]

end FiveGLean.TS33501
