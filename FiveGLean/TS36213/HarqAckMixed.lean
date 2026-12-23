/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.HarqAckTdd

/-!
# TS 36.213 clauses 7.3.2.2 to 7.3.4: HARQ-ACK with different UL/DL configurations

TDD serving cells with different UL/DL configurations, and carrier aggregation of FDD and TDD
with either frame structure on the primary cell. The rules mostly reuse those of clause
7.3.2.1; what differs is the association set of each serving cell, the assignments counted by
the codebook and the assumed UL-reference UL/DL configuration.
-/

namespace FiveGLean.TS36213.HarqAck

/-! ### The association set of a serving cell (clause 7.3.2.2) -/

/-- The values `k` of the set of serving cell `c` for uplink subframe `n`: those of the
DL-reference configuration for which subframe `n - k` is downlink or special in the cell. -/
@[req "REQ-36213-7.3.2.2-001"]
def cellAssociationSet (cell : Fin 7) (reference : List Nat) (n : Nat) : List Nat :=
  reference.filter fun k => !isUplink cell (n + 10 - k % 10)

/-- Every element of the cell's set points to a downlink or special subframe of the cell. -/
theorem cellAssociationSet_downlink (cell : Fin 7) (l : List Nat) (n k : Nat)
    (h : k ∈ cellAssociationSet cell l n) : k ∈ l ∧ isUplink cell (n + 10 - k % 10) = false := by
  simpa [cellAssociationSet] using h

/-- Subframe `n + 10 - (k mod 10)` is the subframe `k` before `n`, possibly in an earlier
frame. -/
theorem associationSubframe (cell : Fin 7) (n k : Nat) (h : k ≤ n) :
    isUplink cell (n + 10 - k % 10) = isUplink cell (n - k) := by
  unfold isUplink
  have : (n + 10 - k % 10) % 10 = (n - k) % 10 := by omega
  rw [this]

/-- The DAI in DL assignments counts them from the start of the association set, per serving
cell; for DL-reference configuration 0 it is not used. -/
@[req "REQ-36213-7.3.2.2-002"]
def cellDai (dlReference : Fin 7) (count : Nat) : Option Nat :=
  if dlReference = 0 then none else some (daiOf count)

/-- Counted DAI values agree with the missed assignment check. -/
theorem cellDai_missed (c : Fin 7) (hc : c ≠ 0) (u v : Nat)
    (h : cellDai c u = some v) : missedOnPucch u v = false := by
  simp only [cellDai, hc, ite_false, Option.some.injEq] at h
  subst h
  exact (missed_none u 0).1

/-! ### Bits on PUSCH (clause 7.3.2.2) -/

/-- `B_c` with an uplink grant: `W_UL` when no serving cell has DL-reference configuration 5,
else the rounded count of configuration 5; without a grant the set size. -/
def bDlMixed (dlReferences : List (Fin 7)) (grantedWithUlRef : Option (Fin 7))
    (wUl : Nat) (u : Nat) (setBits : Nat) : Int :=
  match grantedWithUlRef with
  | some r =>
    if r = 0 then setBits
    else if (5 : Fin 7) ∈ dlReferences then bDlConfig5 wUl u else wUl
  | none => setBits

/-- With a grant of UL-reference configuration 1 to 6 and no configuration 5, `B_c = W`. -/
@[req "REQ-36213-7.3.2.2-004"]
theorem bDlMixed_grant (l : List (Fin 7)) (r : Fin 7) (hr : r ≠ 0) (h : (5 : Fin 7) ∉ l)
    (w u s : Nat) : bDlMixed l (some r) w u s = w := by simp [bDlMixed, hr, h]

/-- With a serving cell of DL-reference configuration 5, the rounded count. -/
@[req "REQ-36213-7.3.2.2-006"]
theorem bDlMixed_config5 (l : List (Fin 7)) (r : Fin 7) (hr : r ≠ 0) (h : (5 : Fin 7) ∈ l)
    (w u s : Nat) : bDlMixed l (some r) w u s = bDlConfig5 w u := by simp [bDlMixed, hr, h]

/-- HARQ-ACK is on PUSCH only when something was received, or with a grant other than 4:
for ungranted and configuration 0 transmissions, granted transmissions and channel selection,
as in clause 7.3.2.1. -/
@[req "REQ-36213-7.3.2.2-003" "REQ-36213-7.3.2.2-005" "REQ-36213-7.3.2.2-007"
  "REQ-36213-7.3.2.2-008"]
theorem sendsOnPusch_mixed (r w : Nat) :
    (sendsOnPusch r none = true ↔ 0 < r) ∧ (sendsOnPusch 0 (some w) = true ↔ w ≠ 4) := by
  refine ⟨sendsOnPusch_noGrant r, ?_⟩
  simp [sendsOnPusch]

/-- The same for channel selection with two cells. -/
@[req "REQ-36213-7.3.2.2-009" "REQ-36213-7.3.2.2-010" "REQ-36213-7.3.2.2-011"]
theorem sendsOnPusch_mixedSelection : sendsOnPusch 0 none = false ∧
    sendsOnPusch 0 (some 4) = false := ⟨rfl, rfl⟩

/-! ### The codebook with cell specific sets -/

/-- The assignments the pseudo-code counts: those detected in a subframe of the set of their
cell, in counting order. -/
def countedAssignments (inSet : Nat → Nat → Bool) (detected : Nat → Nat → Option Nat)
    (cells subframes : Nat) : List (Option Nat) :=
  (countingOrder cells subframes).filterMap fun p =>
    if inSet p.2 p.1 then (detected p.2 p.1).map some else none

/-- The counter DAI counts over `{serving cell, subframe}` pairs as in clause 7.3.2.1, and the
pseudo-code only counts subframes in the set of the cell. -/
@[req "REQ-36213-7.3.2.2-012" "REQ-36213-7.3.2.2-014"]
theorem countedAssignments_outside (detected : Nat → Nat → Option Nat) (c m : Nat) :
    countedAssignments (fun _ _ => false) detected c m = [] := by
  simp [countedAssignments]

/-- With every subframe in every set, the count is that of clause 7.3.2.1. -/
theorem countedAssignments_all (detected : Nat → Nat → Option Nat) (c m : Nat) :
    countedAssignments (fun _ _ => true) detected c m
      = (countingOrder c m).filterMap fun p => (detected p.2 p.1).map some := by
  simp [countedAssignments]

/-- The total DAI is the same in all DCIs of a subframe, the PUSCH case replaces the bundling
parameter and `cc` follows TS 36.212. -/
@[req "REQ-36213-7.3.2.2-013" "REQ-36213-7.3.2.2-015" "REQ-36213-7.3.2.2-016"
  "REQ-36213-7.3.2.2-017"]
theorem mixedCodebookRules (p q : Bool) (s : Bool) :
    tddCodebookBundling true p q = q ∧ tddCcCodebookClause false false = "5.2.3.1" ∧
      tddCcCodebookClause true s = "5.2.2.6" ∧ sameTotalDaiTdd [] = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ### SR and CSI (clause 7.3.2.2) -/

/-- Where the HARQ-ACK and SR go with format 3: multiplexed, except in the primary-only cases,
which use channel selection for subframe PDSCH and format 1b for slot PDSCH. -/
@[req "REQ-36213-7.3.2.2-018" "REQ-36213-7.3.2.2-019"]
def mixedSrFallback (p : PrimaryOnly) (slotPdsch : Bool) : Option String :=
  if primaryOnlyCase p then
    some (if slotPdsch then "format 1b" else "format 1b with channel selection")
  else none

/-- Format 4 or 5 follows clause 7.3.2.1. -/
@[req "REQ-36213-7.3.2.2-020"]
def mixedSrFormat45 (p : PrimaryOnly) (totalDaiOne : Bool) : Bool := srFallsBackDai p totalDaiOne

/-- CSI with channel selection: with a single cell reception on the primary cell only, else
dropped. -/
@[req "REQ-36213-7.3.2.2-021" "REQ-36213-7.3.2.2-022"]
def mixedCsiWithAck1b (simultaneous secondaryReception : Bool) : Bool :=
  csiWithAck1b simultaneous secondaryReception

/-- CSI with format 3 as in clause 7.3.2.1: format 2, format 3 within 22 bits, or dropped. -/
@[req "REQ-36213-7.3.2.2-023" "REQ-36213-7.3.2.2-024" "REQ-36213-7.3.2.2-025"]
def mixedCsiWithFormat3 := csiWithFormat3

/-! ### FDD-TDD with an FDD primary cell (clause 7.3.3) -/

/-- The PUCCH configurations of clause 7.3.3 for HARQ-ACK with SR. -/
inductive MixedPucch where
  | channelSelection
  | format1ab
  | format345 (primaryOnly : Bool)
deriving DecidableEq, Repr

/-- HARQ-ACK goes on the channel selection resource (clause 10.1.2A) without SR, and with SR
as for FDD (clause 7.3.1). -/
def fddPrimaryResource (positiveSr : Bool) : MixedPucch → AckResource ⊕ Unit
  | .channelSelection => .inl (if positiveSr then .srResource 0 else .ackResource)
  | .format1ab => .inl (resourceWithSr positiveSr)
  | .format345 primaryOnly =>
    if !positiveSr then .inr () else srWithFormat345 primaryOnly

/-- Without SR the assigned HARQ-ACK resource is used; with SR, the FDD rules. -/
@[req "REQ-36213-7.3.3-001" "REQ-36213-7.3.3-002" "REQ-36213-7.3.3-003"]
theorem fddPrimaryResource_noSr :
    fddPrimaryResource false .channelSelection = .inl .ackResource ∧
      fddPrimaryResource true .format1ab = .inl (.srResource 0) ∧
      fddPrimaryResource true .channelSelection = .inl (.srResource 0) := ⟨rfl, rfl, rfl⟩

/-- With formats 3, 4 and 5, multiplexed unless all is on the primary cell. -/
@[req "REQ-36213-7.3.3-004"]
theorem fddPrimaryResource_345 :
    fddPrimaryResource true (.format345 false) = .inr () ∧
      fddPrimaryResource true (.format345 true) = .inl (.srResource 0) := ⟨rfl, rfl⟩

/-- No HARQ-ACK on PUSCH without a reception in the window. -/
@[req "REQ-36213-7.3.3-005"]
def mixedAckOnPusch (received window : List Nat) : Bool := ackOnPusch received window

/-- A positive SR alone uses format 1, the first configured resource on slot or subslot
PUCCH, with either primary cell. -/
@[req "REQ-36213-7.3.3-006" "REQ-36213-7.3.3-007" "REQ-36213-7.3.4-001"
  "REQ-36213-7.3.4-002"]
def mixedSrOnlyResource (slotPucch : Bool) : String × Nat := srOnlyResource slotPucch

/-! ### FDD-TDD with a TDD primary cell (clause 7.3.4) -/

/-- The UL-reference configurations assumed for an FDD serving cell: with format 3 and a grant,
1 to 6; with channel selection for two cells and no DL-reference configuration 5, 1, 2, 3, 4
or 6. -/
def assumedUlReference (channelSelection : Bool) (c : Fin 7) : Bool :=
  if channelSelection then decide (c ∈ [1, 2, 3, 4, 6]) else decide (c ≠ 0)

/-- Both sets exclude configuration 0, and channel selection also 5. -/
@[req "REQ-36213-7.3.4-003" "REQ-36213-7.3.4-004"]
theorem assumedUlReference_cases (c : Fin 7) :
    (assumedUlReference false c = true ↔ c ≠ 0) ∧
      (assumedUlReference true c = true ↔ c ≠ 0 ∧ c ≠ 5) := by
  revert c; decide

end FiveGLean.TS36213.HarqAck
