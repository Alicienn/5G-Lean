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

/-- What the size of a scheme output decides on each side. -/
structure SuciSizeHandling where
  ueSends : Bool
  networkRejects : Bool
  deriving DecidableEq, Repr

/-- The UE does not send a SUCI whose scheme output is larger than the maximum size. The
network may reject such a SUCI: `networkPolicyRejects` is its choice. -/
def suciSizeHandling (inputSize outputSize : Nat) (networkPolicyRejects : Bool) :
    SuciSizeHandling :=
  ⟨proprietaryOutputOk inputSize outputSize,
    !proprietaryOutputOk inputSize outputSize && networkPolicyRejects⟩

#guard suciSizeHandling 10 3011 false = ⟨false, false⟩
#guard suciSizeHandling 10 3011 true = ⟨false, true⟩
#guard suciSizeHandling 10 3010 true = ⟨true, false⟩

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

/-- With a scheme output larger than 3000 octets plus the input, the UE does not send the SUCI,
and whether the network rejects it is its choice. -/
@[req "REQ-33501-C.1-003"]
theorem oversized_suci_not_sent_may_be_rejected (inputSize outputSize : Nat)
    (networkPolicyRejects : Bool) (h : 3000 + inputSize < outputSize) :
    (suciSizeHandling inputSize outputSize networkPolicyRejects).ueSends = false ∧
      (suciSizeHandling inputSize outputSize networkPolicyRejects).networkRejects =
        networkPolicyRejects := by
  simp [suciSizeHandling, proprietaryOutputOk, Nat.not_le.mpr h]

end FiveGLean.TS33501
