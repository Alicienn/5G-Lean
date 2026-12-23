/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.PdschRepetition

/-!
# TS 38.214 clause 5.1.2.1: PDSCH transmission occasions

Completes `PdschRepetition`: the number of consecutive slots of multicast and
broadcast PDSCH, the two occasions of `tdmSchemeA`, the minimum scheduling offset
indication, and restrictions on multi-PDSCH scheduling.
-/

namespace FiveGLean.TS38214.PdschRepetition

/-! ### Multicast and broadcast -/

/-- Number of consecutive slots of a multicast or broadcast PDSCH: the factor of
the configuration that applies to the scheduling (`aggregation`), else 1. For a
semi-persistent allocation the factor of the SPS configuration comes first, then
the `repetitionNumber` of the indicated row. -/
@[req "REQ-38214-5.1.2.1-043" "REQ-38214-5.1.2.1-044" "REQ-38214-5.1.2.1-046"
  "REQ-38214-5.1.2.1-047"]
def multicastSlots (spsFactor repetitionNumber aggregation : Option Nat) : Nat :=
  (spsFactor <|> repetitionNumber <|> aggregation).getD 1

theorem multicastSlots_default : multicastSlots none none none = 1 := rfl

theorem multicastSlots_sps (k : Nat) (r a : Option Nat) : multicastSlots (some k) r a = k := rfl

/-- The `(slot, start symbol, length)` of each occasion: consecutive slots with one
SLIV. -/
@[req "REQ-38214-5.1.2.1-048" "REQ-38214-5.1.2.1-049"]
def sameSlivOccasions (first count s l : Nat) : List (Nat × Nat × Nat) :=
  (List.range' first count).map fun slot => (slot, s, l)

theorem sameSlivOccasions_sliv (first count s l : Nat) :
    ∀ o ∈ sameSlivOccasions first count s l, o.2 = (s, l) := by
  intro o ho
  simp only [sameSlivOccasions, List.mem_map] at ho
  obtain ⟨_, _, rfl⟩ := ho
  rfl

/-! ### The two occasions of `tdmSchemeA` -/

/-- With `tdmSchemeA` and DM-RS ports in one CDM group there is one occasion per
indicated TCI state, hence a single occasion unless two states are indicated. -/
@[req "REQ-38214-5.1.2.1-075" "REQ-38214-5.1.2.1-076" "REQ-38214-5.1.2.1-083"]
def tdmSchemeAOccasions (tciStates : Nat) : Nat := if tciStates = 2 then 2 else 1

/-- The second occasion starts `K̄` symbols after the last symbol of the first one
(`K̄ = 0` when `StartingSymbolOffsetK` is absent) and has the same number of
symbols. Each occasion is a `(start, length)` pair. -/
@[req "REQ-38214-5.1.2.1-077" "REQ-38214-5.1.2.1-078" "REQ-38214-5.1.2.1-079"]
def tdmSchemeASecond (s l : Nat) (offsetK : Option Nat) : Nat × Nat :=
  (s + l + offsetK.getD 0, l)

/-- The two occasions do not overlap. -/
theorem tdmSchemeA_disjoint (s l : Nat) (k : Option Nat) :
    s + l ≤ (tdmSchemeASecond s l k).1 ∧ (tdmSchemeASecond s l k).2 = l := by
  simp [tdmSchemeASecond]

/-- Both occasions of `tdmSchemeA` use mapping type B, which the UE expects the
time domain field to indicate. -/
@[req "REQ-38214-5.1.2.1-082"]
def tdmSchemeAMappingOk (typeB : Bool) : Bool := typeB

/-- With one indicated TCI state and a `repetitionNumber`, the same state is used
in every occasion, and each occasion has at most two layers. -/
@[req "REQ-38214-5.1.2.1-116" "REQ-38214-5.1.2.1-117"]
def singleStateOk (states : List Nat) (layers : Nat) : Bool :=
  (states.eraseDups.length ≤ 1) && decide (layers ≤ 2)

/-! ### Minimum scheduling offset -/

/-- The 'Minimum applicable scheduling offset indicator' that applies: the received
field, or the value `0` when none has been received. -/
@[req "REQ-38214-5.1.2.1-069" "REQ-38214-5.1.2.1-070"]
def minOffsetIndicator (received : Option Nat) : Nat := received.getD 0

/-! ### Restrictions -/

/-- With two PDCCH candidates, a mapping type B PDSCH does not start before the
candidate that starts later. -/
@[req "REQ-38214-5.1.2.1-068"]
def typeBAllowedTwoCandidates (first₁ first₂ pdschFirstSymbol : Nat) : Bool :=
  typeBAllowed (max first₁ first₂) pdschFirstSymbol

theorem typeBAllowedTwoCandidates_iff (a b s : Nat) :
    typeBAllowedTwoCandidates a b s = true ↔ a ≤ s ∧ b ≤ s := by
  simp [typeBAllowedTwoCandidates, typeBAllowed, Nat.max_le]

/-- The span of the PDSCHs scheduled by one DCI: from the first symbol of the first
to the last symbol of the last, as `(first, last)`. Two DCIs that end in the same
symbol must schedule disjoint spans. -/
@[req "REQ-38214-5.1.2.1-055"]
def spansDisjoint (x y : Nat × Nat) : Bool := decide (x.2 < y.1 ∨ y.2 < x.1)

theorem spansDisjoint_comm (x y : Nat × Nat) : spansDisjoint x y = spansDisjoint y x := by
  simp only [spansDisjoint, Or.comm]

/-- Rows with several SLIVs exclude `ScheduledCell-ListDCI-1-3` in the PUCCH
group. -/
@[req "REQ-38214-5.1.2.1-056"]
def multiSlivConfigOk (multiSlivRows cellListDci13 : Bool) : Bool :=
  !(multiSlivRows && cellListDci13)

/-- In a multi-PDSCH list every PDSCH has its own SLIV, mapping type and `K0`. -/
@[req "REQ-38214-5.1.2.1-120"]
structure MultiPdschEntry where
  sliv : Nat
  typeB : Bool
  k0 : Nat
  deriving DecidableEq, Repr

/-- `referenceOfSLIVDCI-1-2` is not configured for a cell cross-carrier scheduled
from a cell with another downlink subcarrier spacing. -/
@[req "REQ-38214-5.1.2.1-074"]
def referenceOfSlivOk (configured crossCarrier : Bool) (mu schedulingMu : Nat) : Bool :=
  !(configured && crossCarrier && mu != schedulingMu)

end FiveGLean.TS38214.PdschRepetition
