/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.UlMimo

/-!
# TS 38.101-1 Annex L: `modifiedMPR-Behaviour`

Table L.1-1 says which UEs shall, and which may, set each bit of the field for a
band. `mustSet` and `maySet` evaluate those rules for a UE. For the bands whose
bit selects the power class 1.5 UL MIMO table, `pc15TwoTxRef` makes that
choice; `mimo_modified_bit_le` shows that setting the bit never increases the
allowed MPR.
-/

namespace FiveGLean.TS38101

/-- Whether a rule obliges the UE or only allows it. -/
inductive Obligation
  | shallSet
  | maySet
  deriving DecidableEq, Repr

/-- The UEs a rule of Table L.1-1 speaks about. -/
inductive BitCondition
  | thisVersion
  | powerClass (c : PowerClass)
  | endc41AA
  | endc41A41A
  | endc41
  | endc71AA
  | rel16
  | rel16or17
  deriving DecidableEq, Repr

/-- One sentence of Table L.1-1: the band, the bit (0 is the leftmost), the
obligation and the UEs it applies to. -/
structure BitRule where
  band : Nat
  bit : Fin 8
  obligation : Obligation
  applies : BitCondition
  deriving DecidableEq, Repr

/-- What Table L.1-1 needs to know about a UE. -/
structure UeProfile where
  release : Nat
  thisVersion : Bool := false
  cls : PowerClass
  dc41AA : Bool := false
  dc41A41A : Bool := false
  dc71AA : Bool := false
  deriving DecidableEq, Repr

def BitCondition.holds (u : UeProfile) : BitCondition → Bool
  | .thisVersion => u.thisVersion
  | .powerClass c => u.cls == c
  | .endc41AA => u.dc41AA
  | .endc41A41A => u.dc41A41A
  | .endc41 => u.dc41AA || u.dc41A41A
  | .endc71AA => u.dc71AA
  | .rel16 => u.release == 16
  | .rel16or17 => u.release == 16 || u.release == 17

/-- Network signalling requirements of n1, n5 and n30. -/
@[req "REQ-38101-1-L.1-001" "REQ-38101-1-L.1-002" "REQ-38101-1-L.1-003"
  "REQ-38101-1-L.1-004"]
def signallingBitRules : List BitRule :=
  [⟨1, 0, .shallSet, .thisVersion⟩, ⟨5, 0, .shallSet, .powerClass .pc2⟩,
   ⟨5, 0, .maySet, .powerClass .pc3⟩, ⟨30, 0, .shallSet, .thisVersion⟩]

/-- Power class 1.5 MPR of the TDD bands n34, n39, n40 and n41. -/
@[req "REQ-38101-1-L.1-005" "REQ-38101-1-L.1-006" "REQ-38101-1-L.1-007"
  "REQ-38101-1-L.1-011"]
def pc15TddBitRules : List BitRule :=
  [⟨34, 0, .maySet, .powerClass .pc1_5⟩, ⟨39, 0, .maySet, .powerClass .pc1_5⟩,
   ⟨40, 0, .maySet, .powerClass .pc1_5⟩, ⟨41, 3, .maySet, .powerClass .pc1_5⟩]

/-- Power class 1.5 MPR of n77, n78, n79 and n104. -/
@[req "REQ-38101-1-L.1-013" "REQ-38101-1-L.1-014" "REQ-38101-1-L.1-015"
  "REQ-38101-1-L.1-020"]
def pc15MidBandBitRules : List BitRule :=
  [⟨77, 0, .maySet, .powerClass .pc1_5⟩, ⟨78, 0, .maySet, .powerClass .pc1_5⟩,
   ⟨79, 0, .maySet, .powerClass .pc1_5⟩, ⟨104, 0, .maySet, .powerClass .pc1_5⟩]

/-- EN-DC MPR and A-MPR of n41 and n71. -/
@[req "REQ-38101-1-L.1-008" "REQ-38101-1-L.1-009" "REQ-38101-1-L.1-010"
  "REQ-38101-1-L.1-012"]
def endcBitRules : List BitRule :=
  [⟨41, 0, .shallSet, .endc41AA⟩, ⟨41, 1, .shallSet, .endc41A41A⟩,
   ⟨41, 2, .maySet, .endc41⟩, ⟨71, 0, .shallSet, .endc71AA⟩]

/-- Network signalling labels of the shared spectrum bands n96 and n102. -/
@[req "REQ-38101-1-L.1-016" "REQ-38101-1-L.1-017" "REQ-38101-1-L.1-018"
  "REQ-38101-1-L.1-019"]
def sharedSpectrumBitRules : List BitRule :=
  [⟨96, 0, .maySet, .rel16⟩, ⟨96, 1, .maySet, .rel16or17⟩,
   ⟨102, 0, .maySet, .rel16⟩, ⟨102, 1, .maySet, .rel16or17⟩]

/-- Table L.1-1. -/
def modifiedMprRules : List BitRule :=
  signallingBitRules ++ pc15TddBitRules ++ pc15MidBandBitRules ++ endcBitRules ++
    sharedSpectrumBitRules

/-- The bit of a band must be set by this UE. -/
def mustSet (u : UeProfile) (band : Nat) (bit : Fin 8) : Bool :=
  modifiedMprRules.any fun r =>
    r.band == band && r.bit == bit && r.obligation == .shallSet && r.applies.holds u

/-- The bit of a band may be set by this UE (a `shall` allows it too). -/
def maySet (u : UeProfile) (band : Nat) (bit : Fin 8) : Bool :=
  modifiedMprRules.any fun r => r.band == band && r.bit == bit && r.applies.holds u

theorem maySet_of_mustSet (u : UeProfile) (band : Nat) (bit : Fin 8)
    (h : mustSet u band bit = true) : maySet u band bit = true := by
  simp only [mustSet, maySet, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨r, hr, ⟨⟨hb, hi⟩, _⟩, ha⟩ := h
  exact ⟨r, hr, ⟨hb, hi⟩, ha⟩

/-- No band and bit has two rules that disagree for one kind of UE: the
obligation is a function of the band, bit and condition. -/
theorem modifiedMprRules_consistent :
    (modifiedMprRules.all fun a => modifiedMprRules.all fun b =>
      !(a.band == b.band && a.bit == b.bit && a.applies == b.applies) ||
      a.obligation == b.obligation) = true := by
  decide +kernel

/-- The bit of the band that selects the power class 1.5 UL MIMO table. -/
def pc15Bit (band : Nat) : Option (Fin 8) :=
  if band = 41 then some 3
  else if band ∈ [34, 39, 40, 77, 78, 79, 104] then some 0
  else none

/-- A band has a power class 1.5 selection bit exactly when Table L.1-1 lets a
power class 1.5 UE set it. -/
theorem pc15Bit_may (band : Nat) (bit : Fin 8) (h : pc15Bit band = some bit) :
    maySet ⟨19, false, .pc1_5, false, false, false⟩ band bit = true := by
  unfold pc15Bit at h
  split at h
  · cases h
    subst band
    decide
  · split at h
    · cases h
      rename_i hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · cases h

/-- The 2Tx power class 1.5 table of a band, from the bits the UE set. -/
def pc15TwoTxRef (bits : Nat → Fin 8 → Bool) (band : Nat) : MimoMprRef :=
  match pc15Bit band with
  | some b => if bits band b then .pc15TwoTxFwa else .pc15TwoTx
  | none => .pc15TwoTx

/-- Without the bit, Table 6.2D.2-2 applies. -/
theorem pc15TwoTxRef_unset (band : Nat) :
    pc15TwoTxRef (fun _ _ => false) band = .pc15TwoTx := by
  unfold pc15TwoTxRef
  cases pc15Bit band <;> rfl

end FiveGLean.TS38101
