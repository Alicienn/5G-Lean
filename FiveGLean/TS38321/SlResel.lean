/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlGrant
import FiveGLean.TS38321.SlHarq
import FiveGLean.TS38321.Pdu

/-!
# TS 38.321 clauses 5.22.1.1 to 5.22.1.4, 5.22.1.11: time and frequency resource selection rules

In plain words: second pass on the sidelink transmit side. A sidelink grant tells the MAC entity
which PSCCH and PSSCH durations (and SL-PRS occasions) to use, depending on the kind of resource
pool. When the physical layer re-evaluates or pre-empts a resource, or reports a resource
conflict, or when a Sidelink LBT failure is indicated, the MAC entity removes the resource from the
selected grant and selects a new one at random among the resources the physical layer indicates,
under the same constraints as for the first selection: the number of sub-channels, the remaining
packet delay budget (and the SL-PRS delay budget), the minimum time gap for PSFCH, the
possibility to signal the resource in the time resource assignment of an SCI, the SL DRX active
time of the destination, and, when LTE sidelink co-exists with NR sidelink at 30 kHz, the NR slot
that overlaps an LTE subframe. The random choice is an input (`r`); every theorem holds for all of
its values.

Also here: the scheduling rules of 5.22.1.4.1.3 that are about segmentation and equal priority,
the placement of CEs and SDUs in a sidelink MAC PDU (5.22.1.4.2), and the TX carrier selection
triggered by a MAC CE (5.22.1.11).

Main theorems: `slReselect_mem_candidates`, `slRemove_not_mem`, `slCandidates_reevaluation_data`,
`slCandidates_preemption_drx`, `slCandidates_conflict_mu1`, `slLbtReselect_not_mode2`,
`slPlace_ordered`, `slFairShare_le`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## What a grant determines (5.22.1.1) -/

/-- The kind of resource pool a sidelink grant is on, as far as 5.22.1.1 distinguishes them. -/
inductive SlGrantPool where
  /-- A resource pool for sidelink communication without SL-PRS. -/
  | normal
  /-- The Shared SL-PRS resource pool. -/
  | sharedPrs
  /-- The Dedicated SL-PRS resource pool. -/
  | dedicatedPrs
  deriving Repr, DecidableEq

/-- The pool kind a pool of the model has for the grant rules. -/
def SlPool.grantPool (p : SlPool) : SlGrantPool :=
  if p.kind == SlPoolKind.dedicatedPrs then .dedicatedPrs
  else if p.prsAllowed then .sharedPrs else .normal

/-- What a sidelink grant determines: PSCCH durations (SCI), PSSCH durations (SL-SCH) and SL-PRS
transmission occasions. -/
structure SlGrantDurations where
  pscch : Bool
  pssch : Bool
  prsOccasions : Bool
  deriving Repr, DecidableEq

/-- The sets a grant on an active SL BWP determines, by pool: on a normal pool the PSCCH and PSSCH
durations; on the Shared SL-PRS pool also the SL-PRS occasions; on the Dedicated SL-PRS pool the
PSCCH durations and the SL-PRS occasions only (no SL-SCH). -/
def slGrantDetermines : SlGrantPool → SlGrantDurations
  | .normal => { pscch := true, pssch := true, prsOccasions := false }
  | .sharedPrs => { pscch := true, pssch := true, prsOccasions := true }
  | .dedicatedPrs => { pscch := true, pssch := false, prsOccasions := true }

/-- The MAC entity "may have" a sidelink grant: without a grant nothing is determined, with a
grant on a pool the sets of `slGrantDetermines`. -/
def slGrantUse (grant : Option SlGrantPool) : Option SlGrantDurations := grant.map slGrantDetermines

/-- The MAC entity may have a sidelink grant on an active SL BWP, on a resource pool without
SL-PRS, on the Shared SL-PRS pool or on the Dedicated SL-PRS pool, to determine the sets of
`slGrantDetermines`. -/
@[req "REQ-38321-5.22.1.1-001" "REQ-38321-5.22.1.1-002" "REQ-38321-5.22.1.1-003"]
def slGrantOnActiveSlBwp (onActiveSlBwp : Bool) (grant : Option SlGrantPool) :
    Option SlGrantDurations :=
  if onActiveSlBwp then slGrantUse grant else none

theorem slGrantUse_none : slGrantUse none = none := rfl

theorem slGrantUse_some (p : SlGrantPool) : slGrantUse (some p) = some (slGrantDetermines p) := rfl

/-- A grant on the Dedicated SL-PRS pool carries no SL-SCH, one on the other pools carries SL-SCH.
-/
theorem slGrantDetermines_pssch (p : SlGrantPool) :
    (slGrantDetermines p).pssch = (p != .dedicatedPrs) := by
  cases p <;> rfl

/-! ## Constraints on a selected resource -/

/-! ## LTE co-existence at SCS 30 kHz -/

/-- NR sidelink with SCS 30 kHz (`μ = 1`): two NR slots overlap an LTE sidelink subframe; the
first of them is an even slot. -/
def slLteFirst (o : SlOpp) : Bool := o.slot % 2 == 0

/-- The second NR slot overlapping the LTE subframe to which a selected resource belongs. -/
def slLteSecondOf (selected : List SlOpp) (o : SlOpp) : Bool :=
  o.slot % 2 == 1 && selected.any fun p => p.slot / 2 == o.slot / 2

/-- Retransmission rule with LTE co-existence: the second NR slot of the subframe of a selected
resource, or the first NR slot of an LTE subframe. -/
def slLteSlotOk (selected : List SlOpp) (o : SlOpp) : Bool := slLteFirst o || slLteSecondOf selected o

/-- IUC Scheme 1 with co-existence (5.22.1.1): the additional restriction applies when
`sl-InterUE-CoordinationScheme1` and `sl-NRPSSCH-EUTRA-ThresRSRP-List` are configured, the pool
is not a Dedicated SL-PRS pool and the SCS of NR SL is `μ = 1`. -/
structure SlIucCoex where
  scheme1 : Bool := false
  coex : Bool := false
  dedicatedPrs : Bool := false
  mu : Nat := 1
  deriving Repr, DecidableEq

def SlIucCoex.applies (x : SlIucCoex) : Bool := x.scheme1 && x.coex && !x.dedicatedPrs && x.mu == 1

/-- The additional restriction on the resource selection of IUC Scheme 1: for an initial
transmission the first NR slot overlapping an LTE subframe, for a retransmission the second NR slot
of the subframe of the selected resources or the first NR slot of an LTE subframe. Nothing is
added when the restriction does not apply. -/
@[req "REQ-38321-5.22.1.1-014"]
def slIucCoexOk (x : SlIucCoex) (initial : Bool) (selectedForThisSidelinkProcess : List SlOpp)
    (o : SlOpp) : Bool :=
  !x.applies || (if initial then slLteFirst o else slLteSlotOk selectedForThisSidelinkProcess o)

/-- Parameters of the (re-)selection of a resource (5.22.1.2, 5.22.1.2a, 5.22.1.2b, 5.22.1.2c).
`phy` is the set of resources indicated by the physical layer according to clause 8.1.4 of TS
38.214, `prsPhy` according to clause 8.2.4; `sciWindowData` and `sciWindowPrs` are the number of
slots within which a resource can be indicated by the time resource assignment of an SCI
relative to another resource (clauses 8.3.1.1 and 8.3.1.2 of TS 38.212, 31 slots). -/
structure SlRselCfg where
  /-- Current slot. -/
  now : Nat
  /-- Remaining packet delay budget of the SL data (slots). -/
  pdb : Nat
  /-- Remaining SL-PRS delay budget (slots), if available. -/
  prsBudget : Option Nat := none
  /-- Range of the amount of frequency resources (sub-channels) selected. -/
  minSub : Nat := 1
  maxSub : Nat := 1
  /-- PSFCH is configured for the pool. -/
  psfch : Bool := true
  /-- The minimum time gap between two selected resources (slots). -/
  gap : Nat := 0
  sciWindowData : Nat := 31
  sciWindowPrs : Nat := 31
  phy : SlOpp → Bool := fun _ => true
  prsPhy : SlOpp → Bool := fun _ => true
  /-- The resource overlaps a conflict resource indicated by the physical layer. -/
  conflict : SlOpp → Bool := fun _ => false
  /-- One or multiple SL DRX are configured. -/
  drx : Bool := false
  /-- The slot is in the SL DRX active time of the destination UE selected for indicating the SL
  DRX active time to the physical layer. -/
  active : Nat → Bool := fun _ => true
  /-- The resource is in an RB set in which Sidelink consistent LBT failure was detected and not
  cancelled. -/
  lbtFailed : SlOpp → Bool := fun _ => false
  /-- The resource belongs to the selected resource pool. -/
  inPool : SlOpp → Bool := fun _ => true
  /-- The selected number of transmissions of the MAC PDU (initial transmission plus selected
  number of HARQ retransmissions), at most 32. -/
  maxTx : Nat := 32
  /-- The selected number of SL-PRS transmissions (initial plus retransmissions). -/
  prsMaxTx : Nat := 32
  /-- `sl-interUECoordinationScheme2` enabling the reception/transmission of a resource conflict
  indication is configured by RRC (5.22.1.2b). -/
  iucScheme2 : Bool := false
  /-- Sidelink resource allocation by full sensing, partial sensing or a combination (5.22.1.2b),
  as opposed to random selection only. -/
  sensing : Bool := true
  /-- IUC Scheme 1 co-existence restriction of 5.22.1.1 (applies only when its conditions hold). -/
  iuc : SlIucCoex := {}

/-- The resource is within the remaining packet delay budget of the SL data. -/
def slPdbOk (c : SlRselCfg) (o : SlOpp) : Bool :=
  decide (c.now ≤ o.slot ∧ o.slot ≤ c.now + c.pdb)

/-- The resource is within the remaining SL-PRS delay budget, if there is one. -/
def slPrsBudgetOk (c : SlRselCfg) (o : SlOpp) : Bool :=
  match c.prsBudget with
  | none => true
  | some b => decide (c.now ≤ o.slot ∧ o.slot ≤ c.now + b)

/-- The amount of selected frequency resources is in the selected range. -/
def slAmountOk (c : SlRselCfg) (o : SlOpp) : Bool :=
  decide (c.minSub ≤ o.nSub ∧ o.nSub ≤ c.maxSub)

/-- The minimum time gap between any two selected resources of the grant, in case PSFCH is
configured for the pool. -/
def slGapRespected (c : SlRselCfg) (kept : List SlOpp) (o : SlOpp) : Bool :=
  !c.psfch || slGapOk c.gap ((o.slot :: kept.map (·.slot)).mergeSort (· ≤ ·))

/-- A resource can be indicated by the time resource assignment of an SCI for a retransmission:
it is within `win` slots of another resource of the grant (always true for the first
resource). -/
def slSciIndicable (win : Nat) (kept : List SlOpp) (o : SlOpp) : Bool :=
  kept.isEmpty || kept.any fun p =>
    decide (p.slot ≤ o.slot ∧ o.slot ≤ p.slot + win) || decide (o.slot ≤ p.slot ∧ p.slot ≤ o.slot + win)

/-- The selected number of transmissions is respected: the resources kept in the grant plus the
selected one do not exceed the selected number of HARQ retransmissions plus the initial
transmission. -/
def slRetxOk (maxTx : Nat) (kept : List SlOpp) : Bool := decide (kept.length + 1 ≤ maxTx)

/-- Resource for SL data: indicated by the physical layer (clause 8.1.4), according to the amount
of frequency resources, the selected number of HARQ retransmissions, the remaining PDB and SL-PRS
delay budget, the minimum time gap and the SCI time resource assignment; and the additional
restriction of IUC Scheme 1 with LTE co-existence (5.22.1.1, `slIucCoexOk`; an initial
transmission is the first resource of the grant). -/
def slCandData (c : SlRselCfg) (kept : List SlOpp) (o : SlOpp) : Bool :=
  c.phy o && slPdbOk c o && slPrsBudgetOk c o && slAmountOk c o && slRetxOk c.maxTx kept
    && slGapRespected c kept o && slSciIndicable c.sciWindowData kept o
    && slIucCoexOk c.iuc kept.isEmpty kept o

/-- Resource for SL-PRS on the Dedicated SL-PRS pool: indicated by the physical layer
(clause 8.2.4), within the selected number of SL-PRS retransmissions and the remaining SL-PRS
delay budget, signalled by the SCI time resource assignment within `win` slots (the clause that
the sentence cites: 8.3.1.2 for re-evaluation, 8.3.1.1 for pre-emption). -/
def slCandPrsW (c : SlRselCfg) (win : Nat) (kept : List SlOpp) (o : SlOpp) : Bool :=
  c.prsPhy o && slPrsBudgetOk c o && slRetxOk c.prsMaxTx kept && slSciIndicable win kept o

/-- Re-evaluation on the Dedicated SL-PRS pool (clause 8.3.1.2 of TS 38.212). -/
def slCandPrs (c : SlRselCfg) (kept : List SlOpp) (o : SlOpp) : Bool :=
  slCandPrsW c c.sciWindowPrs kept o

/-! ## Removal and re-selection of resources (5.22.1.2, 5.22.1.2a, 5.22.1.2b) -/

/-- The cause of the re-selection of a resource. -/
inductive SlRselTrigger where
  /-- Re-evaluation indicated by the physical layer (resource not identified by a prior SCI). -/
  | reevaluation
  /-- Pre-emption indicated by the physical layer (resource indicated by a prior SCI). -/
  | preemption
  /-- Received resource conflict indication (IUC Scheme 2); `mu` is the SCS configuration of NR
  SL and `coex` tells whether `sl-NRPSSCH-EUTRA-ThresRSRP-List` is configured. -/
  | conflict (mu : Nat) (coex : Bool)

/-- "Remove the resource(s) from the selected sidelink grant associated to the Sidelink process". -/
def slRemove (grant : List SlOpp) (removed : SlOpp) : List SlOpp := grant.filter (· != removed)

theorem slRemove_not_mem (grant : List SlOpp) (removed : SlOpp) : removed ∉ slRemove grant removed := by
  simp [slRemove]

theorem slRemove_length_le (grant : List SlOpp) (removed : SlOpp) :
    (slRemove grant removed).length ≤ grant.length := List.length_filter_le _ _

/-- The resources among `univ` the MAC entity may randomly select for the removed (or dropped)
resource `removed`, when `kept` are the other resources of the selected grant. -/
def slCandidates (c : SlRselCfg) (trig : SlRselTrigger) (dedicatedPrs : Bool)
    (kept : List SlOpp) (removed : SlOpp) (univ : List SlOpp) : List SlOpp :=
  univ.filter fun o =>
    match trig with
    | .reevaluation => if dedicatedPrs then slCandPrs c kept o else slCandData c kept o
    | .preemption =>
      if dedicatedPrs then slCandPrsW c c.sciWindowData kept o
      else if c.drx then slCandData c kept o && decide (removed.slot < o.slot) && c.active o.slot
      else slCandData c kept o
    | .conflict mu coex =>
      !c.conflict o && slCandData c kept o && (!(coex && mu == 1) || slLteSlotOk kept o)

/-- Re-evaluation of a resource, resource pool that is not a Dedicated SL-PRS pool: the resource is
selected among the resources indicated by the physical layer (8.1.4), within the amount of
selected frequency resources, the remaining PDB, the remaining SL-PRS delay budget, with the
minimum time gap and such that an SCI can indicate it. -/
theorem slCandidates_reevaluation_data (c : SlRselCfg) (kept : List SlOpp) (removed : SlOpp)
    (univ : List SlOpp) (o : SlOpp) (h : o ∈ slCandidates c .reevaluation false kept removed univ) :
    o ∈ univ ∧ c.phy o = true ∧ slPdbOk c o = true ∧ slPrsBudgetOk c o = true ∧ slAmountOk c o = true
      ∧ slRetxOk c.maxTx kept = true ∧ slGapRespected c kept o = true
      ∧ slSciIndicable c.sciWindowData kept o = true
      ∧ slIucCoexOk c.iuc kept.isEmpty kept o = true := by
  unfold slCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [Bool.false_eq_true, ↓reduceIte, slCandData, Bool.and_eq_true] at hp
  refine ⟨hm, ?_⟩
  simp_all

/-- Re-evaluation on the Dedicated SL-PRS pool: resources indicated by the physical layer
(8.2.4), within the remaining SL-PRS delay budget and indicable by an SCI (8.3.1.2). -/
theorem slCandidates_reevaluation_prs (c : SlRselCfg) (kept : List SlOpp) (removed : SlOpp)
    (univ : List SlOpp) (o : SlOpp) (h : o ∈ slCandidates c .reevaluation true kept removed univ) :
    o ∈ univ ∧ c.prsPhy o = true ∧ slPrsBudgetOk c o = true ∧ slRetxOk c.prsMaxTx kept = true
      ∧ slSciIndicable c.sciWindowPrs kept o = true := by
  unfold slCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [↓reduceIte, slCandPrs, slCandPrsW, Bool.and_eq_true] at hp
  exact ⟨hm, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

/-- Pre-emption with SL DRX configured (pool that is not a Dedicated SL-PRS pool): the resource is
later than the removed resource and in the SL DRX active time of the destination, among the
resources the physical layer indicates, with the same constraints as for re-evaluation. -/
theorem slCandidates_preemption_drx (c : SlRselCfg) (kept : List SlOpp) (removed : SlOpp)
    (univ : List SlOpp) (o : SlOpp) (hd : c.drx = true)
    (h : o ∈ slCandidates c .preemption false kept removed univ) :
    o ∈ univ ∧ removed.slot < o.slot ∧ c.active o.slot = true ∧ c.phy o = true
      ∧ slPdbOk c o = true ∧ slPrsBudgetOk c o = true ∧ slAmountOk c o = true
      ∧ slRetxOk c.maxTx kept = true ∧ slGapRespected c kept o = true
      ∧ slSciIndicable c.sciWindowData kept o = true := by
  unfold slCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [Bool.false_eq_true, ↓reduceIte, hd, slCandData, Bool.and_eq_true,
    decide_eq_true_eq] at hp
  refine ⟨hm, ?_⟩
  simp_all

/-- Pre-emption without SL DRX (pool that is not a Dedicated SL-PRS pool): the same constraints as
for re-evaluation, no DRX constraint. -/
theorem slCandidates_preemption_no_drx (c : SlRselCfg) (kept : List SlOpp) (removed : SlOpp)
    (univ : List SlOpp) (o : SlOpp) (hd : c.drx = false)
    (h : o ∈ slCandidates c .preemption false kept removed univ) :
    o ∈ univ ∧ c.phy o = true ∧ slPdbOk c o = true ∧ slPrsBudgetOk c o = true
      ∧ slAmountOk c o = true ∧ slRetxOk c.maxTx kept = true ∧ slGapRespected c kept o = true
      ∧ slSciIndicable c.sciWindowData kept o = true := by
  unfold slCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [Bool.false_eq_true, ↓reduceIte, hd, slCandData, Bool.and_eq_true] at hp
  refine ⟨hm, ?_⟩
  simp_all

/-- Pre-emption on the Dedicated SL-PRS pool: resources indicated by the physical layer (8.2.4),
within the selected number of SL-PRS retransmissions and the remaining SL-PRS delay budget, that
an SCI can indicate according to clause 8.3.1.1 of TS 38.212 (the clause the sentence cites,
`sciWindowData`; re-evaluation cites 8.3.1.2), whether or not SL DRX is configured. -/
theorem slCandidates_preemption_prs (c : SlRselCfg) (kept : List SlOpp) (removed : SlOpp)
    (univ : List SlOpp) (o : SlOpp) (h : o ∈ slCandidates c .preemption true kept removed univ) :
    o ∈ univ ∧ c.prsPhy o = true ∧ slPrsBudgetOk c o = true ∧ slRetxOk c.prsMaxTx kept = true
      ∧ slSciIndicable c.sciWindowData kept o = true := by
  unfold slCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [↓reduceIte, slCandPrsW, Bool.and_eq_true] at hp
  exact ⟨hm, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

/-- Resource conflict indication with `sl-NRPSSCH-EUTRA-ThresRSRP-List` configured and `μ = 0`: the
resource indicated by the physical layer, excluding the conflict resources. -/
theorem slCandidates_conflict_mu0 (c : SlRselCfg) (kept : List SlOpp) (removed : SlOpp)
    (univ : List SlOpp) (o : SlOpp) (h : o ∈ slCandidates c (.conflict 0 true) false kept removed univ) :
    o ∈ univ ∧ c.conflict o = false ∧ slCandData c kept o = true := by
  unfold slCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact ⟨hm, hp.1.1, hp.1.2⟩

/-- Resource conflict indication with `sl-NRPSSCH-EUTRA-ThresRSRP-List` configured and `μ = 1`: in
addition, the second NR slot of the LTE subframe of the selected resources or the first NR slot of
an LTE subframe. -/
theorem slCandidates_conflict_mu1 (c : SlRselCfg) (kept : List SlOpp) (removed : SlOpp)
    (univ : List SlOpp) (o : SlOpp) (h : o ∈ slCandidates c (.conflict 1 true) false kept removed univ) :
    o ∈ univ ∧ c.conflict o = false ∧ slCandData c kept o = true ∧ slLteSlotOk kept o = true := by
  unfold slCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_self, beq_self_eq_true,
    Bool.not_true, Bool.false_or] at hp
  exact ⟨hm, hp.1.1, hp.1.2, hp.2⟩

/-- Resource conflict indication without `sl-NRPSSCH-EUTRA-ThresRSRP-List`: as for `μ = 0`, whatever
the SCS. -/
theorem slCandidates_conflict_no_coex (c : SlRselCfg) (mu : Nat) (kept : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (o : SlOpp)
    (h : o ∈ slCandidates c (.conflict mu false) false kept removed univ) :
    o ∈ univ ∧ c.conflict o = false ∧ c.phy o = true ∧ slPdbOk c o = true
      ∧ slPrsBudgetOk c o = true ∧ slAmountOk c o = true ∧ slRetxOk c.maxTx kept = true
      ∧ slGapRespected c kept o = true ∧ slSciIndicable c.sciWindowData kept o = true := by
  unfold slCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_true, slCandData,
    Bool.and_eq_true, Bool.not_eq_true'] at hp
  refine ⟨hm, ?_⟩
  simp_all

/-- Random selection among the candidates, driven by the oracle `r`; `none` when there is no
candidate (then it is left to the UE implementation). -/
def slPickOpp (l : List SlOpp) (r : Nat) : Option SlOpp :=
  if h : l.length = 0 then none else some (l[r % l.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h)))

theorem slPickOpp_mem (l : List SlOpp) (r : Nat) (o : SlOpp) (h : slPickOpp l r = some o) : o ∈ l := by
  unfold slPickOpp at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    exact List.getElem_mem _

/-- The preconditions of a re-selection. Re-evaluation and pre-emption need Sidelink resource
allocation mode 2. A resource conflict indication (5.22.1.2b) needs `sl-interUECoordinationScheme2`
configured, full or partial sensing, and the resource to be removed (the next resource of the
grant) overlapped with a conflict resource. -/
def slReselApplies (mode2 : Bool) (c : SlRselCfg) (trig : SlRselTrigger) (removed : SlOpp) : Bool :=
  mode2 &&
    (match trig with
     | .conflict _ _ => c.iucScheme2 && c.sensing && c.conflict removed
     | _ => true)

/-- Re-selection of a removed resource: remove it from the grant, select randomly among the
candidates, replace it. When no candidate exists the grant keeps the remaining resources. -/
@[req "REQ-38321-5.22.1.2-003" "REQ-38321-5.22.1.2-007" "REQ-38321-5.22.1.2-012"]
def slReselect (mode2 : Bool) (c : SlRselCfg) (trig : SlRselTrigger) (dedicatedPrs : Bool)
    (grant : List SlOpp) (removed : SlOpp) (univ : List SlOpp) (r : Nat) : List SlOpp :=
  if !slReselApplies mode2 c trig removed then grant else
    let kept := slRemove grant removed
    match slPickOpp (slCandidates c trig dedicatedPrs kept removed univ) r with
    | some n => kept ++ [n]
    | none => kept

/-- Outside of Sidelink resource allocation mode 2 the grant is untouched. -/
theorem slReselect_not_mode2 (c : SlRselCfg) (trig : SlRselTrigger) (d : Bool) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (r : Nat) :
    slReselect false c trig d grant removed univ r = grant := by
  simp [slReselect, slReselApplies]

/-- Re-selection by a resource conflict indication needs `sl-interUECoordinationScheme2`
configured, sensing, and a conflict on the removed resource; otherwise the grant is untouched. -/
theorem slReselect_conflict_guard (c : SlRselCfg) (mu : Nat) (coex d : Bool) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (r : Nat)
    (h : (c.iucScheme2 && c.sensing && c.conflict removed) = false) :
    slReselect true c (.conflict mu coex) d grant removed univ r = grant := by
  simp [slReselect, slReselApplies, h]

/-- Whatever the random value, the resource that replaces the removed one is a candidate. -/
theorem slReselect_mem_candidates (c : SlRselCfg) (trig : SlRselTrigger) (d : Bool)
    (grant : List SlOpp) (removed : SlOpp) (univ : List SlOpp) (r : Nat) (n : SlOpp)
    (hap : slReselApplies true c trig removed = true)
    (hn : n ∈ slReselect true c trig d grant removed univ r)
    (hnk : n ∉ slRemove grant removed) :
    n ∈ slCandidates c trig d (slRemove grant removed) removed univ := by
  unfold slReselect at hn
  simp only [hap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hn
  split at hn
  · rename_i m hm
    rcases List.mem_append.mp hn with h | h
    · exact absurd h hnk
    · rw [List.mem_singleton.mp h]; exact slPickOpp_mem _ _ _ hm
  · exact absurd hn hnk

/-! ## Re-selection after a Sidelink LBT failure indication (5.22.1.2c) -/

/-- The procedure only applies to non multi-consecutive slots transmission and to multi-consecutive
slots transmission using single slot candidate resources. -/
@[req "REQ-38321-5.22.1.2-019"]
def slLbtReselApplies (multiConsecutive singleSlotCandidates : Bool) : Bool :=
  !multiConsecutive || singleSlotCandidates

/-- Resources for one transmission opportunity after a Sidelink LBT failure: with random selection
from the resource pool excluding all RB sets with Sidelink consistent LBT failure that was not
cancelled, otherwise from the resources indicated by the physical layer (8.1.4), in both cases
according to the amount of frequency resources and the remaining PDB, and with the minimum time
gap. -/
def slLbtCandidates (c : SlRselCfg) (randomSelection : Bool) (kept : List SlOpp) (univ : List SlOpp) :
    List SlOpp :=
  univ.filter fun o =>
    (if randomSelection then c.inPool o && !c.lbtFailed o else c.phy o)
      && slAmountOk c o && slPdbOk c o && slGapRespected c kept o

/-- Re-selection of the resource where a Sidelink LBT failure was detected (mode 2 only, and only
where `slLbtReselApplies`); `none` when the procedure does not apply. -/
def slLbtReselect (mode2 : Bool) (multiConsecutive singleSlotCandidates : Bool) (randomSelection : Bool)
    (c : SlRselCfg) (grant : List SlOpp) (failed : SlOpp) (univ : List SlOpp) (r : Nat) :
    Option (List SlOpp) :=
  if mode2 && slLbtReselApplies multiConsecutive singleSlotCandidates then
    let kept := slRemove grant failed
    some (match slPickOpp (slLbtCandidates c randomSelection kept univ) r with
      | some n => kept ++ [n]
      | none => kept)
  else none

/-- The procedure applies in resource allocation mode 2 only. -/
theorem slLbtReselect_not_mode2 (a b d : Bool) (c : SlRselCfg) (g : List SlOpp) (f : SlOpp)
    (u : List SlOpp) (r : Nat) : slLbtReselect false a b d c g f u r = none := by
  simp [slLbtReselect]

/-- In mode 2, for a transmission the procedure applies to, an SL LBT failure indication yields a
new grant (the failed resource is removed and, if a candidate exists, replaced). -/
theorem slLbtReselect_mode2 (m s : Bool) (h : slLbtReselApplies m s = true) (rs : Bool)
    (c : SlRselCfg) (g : List SlOpp) (f : SlOpp) (u : List SlOpp) (r : Nat) :
    (slLbtReselect true m s rs c g f u r).isSome = true ∧
    ∀ g', slLbtReselect true m s rs c g f u r = some g' → ∀ x ∈ g', x ∈ slRemove g f ∨ x ∈ u := by
  refine ⟨by simp [slLbtReselect, h], ?_⟩
  intro g' hg x hx
  simp only [slLbtReselect, h, Bool.and_self, ↓reduceIte, Option.some.injEq] at hg
  subst hg
  split at hx
  · rename_i n hn
    rcases List.mem_append.mp hx with h1 | h1
    · exact Or.inl h1
    · rw [List.mem_singleton.mp h1]
      exact Or.inr (List.mem_filter.mp (slPickOpp_mem _ _ _ hn)).1
  · exact Or.inl hx

/-- Random selection: no opportunity in an RB set with a Sidelink consistent LBT failure that was
not cancelled, in the resource pool, within the amount of frequency resources and the PDB. -/
theorem slLbtCandidates_random (c : SlRselCfg) (kept univ : List SlOpp) (o : SlOpp)
    (h : o ∈ slLbtCandidates c true kept univ) :
    o ∈ univ ∧ c.inPool o = true ∧ c.lbtFailed o = false ∧ slAmountOk c o = true
      ∧ slPdbOk c o = true ∧ slGapRespected c kept o = true := by
  unfold slLbtCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hp
  refine ⟨hm, ?_⟩
  simp_all

/-- Sensing based selection: from the resources indicated by the physical layer, according to the
amount of frequency resources and the remaining PDB, with the minimum time gap. -/
theorem slLbtCandidates_sensing (c : SlRselCfg) (kept univ : List SlOpp) (o : SlOpp)
    (h : o ∈ slLbtCandidates c false kept univ) :
    o ∈ univ ∧ c.phy o = true ∧ slAmountOk c o = true ∧ slPdbOk c o = true
      ∧ slGapRespected c kept o = true := by
  unfold slLbtCandidates at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hp
  refine ⟨hm, ?_⟩
  simp_all

/-- A multi-consecutive slots transmission with multi-slot candidate resources is not served by this
procedure. -/
theorem slLbtReselect_multi_slot (c : SlRselCfg) (d : Bool) (g : List SlOpp) (f : SlOpp)
    (u : List SlOpp) (r : Nat) : slLbtReselect true true false d c g f u r = none := by
  simp [slLbtReselect, slLbtReselApplies]

/-- A resource that enters the grant at a re-selection was picked among the candidates, and the
procedure applied. -/
theorem slReselect_new (mode2 : Bool) (c : SlRselCfg) (trig : SlRselTrigger) (d : Bool)
    (grant : List SlOpp) (removed : SlOpp) (univ : List SlOpp) (r : Nat) (o : SlOpp)
    (h : o ∈ slReselect mode2 c trig d grant removed univ r) (hn : o ∉ grant) :
    slReselApplies mode2 c trig removed = true ∧
      o ∈ slCandidates c trig d (slRemove grant removed) removed univ := by
  unfold slReselect at h
  split at h
  · exact absurd h hn
  · rename_i ha
    refine ⟨by simpa using ha, ?_⟩
    have hk : o ∉ slRemove grant removed := fun hm => hn (List.mem_of_mem_filter hm)
    simp only at h
    split at h
    · rename_i n hpick
      rcases List.mem_append.mp h with hm | hm
      · exact absurd hm hk
      · rw [List.mem_singleton.mp hm]
        exact slPickOpp_mem _ _ _ hpick
    · exact absurd h hk

/-- Re-evaluation on a pool that is not a Dedicated SL-PRS pool, in mode 2: what a resource that
enters the grant satisfies. -/
@[req "REQ-38321-5.22.1.2-004"]
theorem slReselect_reevaluation_data (mode2 : Bool) (c : SlRselCfg) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (n : Nat) (o : SlOpp)
    (h : o ∈ slReselect mode2 c .reevaluation false grant removed univ n) (hn : o ∉ grant) :
    mode2 = true ∧
      (o ∈ univ ∧ c.phy o = true ∧ slPdbOk c o = true ∧ slPrsBudgetOk c o = true ∧ slAmountOk c o = true
      ∧ slRetxOk c.maxTx (slRemove grant removed) = true ∧ slGapRespected c (slRemove grant removed) o = true
      ∧ slSciIndicable c.sciWindowData (slRemove grant removed) o = true
      ∧ slIucCoexOk c.iuc (slRemove grant removed).isEmpty (slRemove grant removed) o = true) := by
  obtain ⟨ha, hc⟩ := slReselect_new _ _ _ _ _ _ _ _ _ h hn
  simp only [slReselApplies, Bool.and_true] at ha
  exact ⟨ha, slCandidates_reevaluation_data c (slRemove grant removed) removed univ o hc⟩

/-- Re-evaluation on the Dedicated SL-PRS pool, in mode 2: what a resource that enters the grant
satisfies. -/
@[req "REQ-38321-5.22.1.2-005"]
theorem slReselect_reevaluation_prs (mode2 : Bool) (c : SlRselCfg) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (n : Nat) (o : SlOpp)
    (h : o ∈ slReselect mode2 c .reevaluation true grant removed univ n) (hn : o ∉ grant) :
    mode2 = true ∧
      (o ∈ univ ∧ c.prsPhy o = true ∧ slPrsBudgetOk c o = true ∧ slRetxOk c.prsMaxTx (slRemove grant removed) = true
      ∧ slSciIndicable c.sciWindowPrs (slRemove grant removed) o = true) := by
  obtain ⟨ha, hc⟩ := slReselect_new _ _ _ _ _ _ _ _ _ h hn
  simp only [slReselApplies, Bool.and_true] at ha
  exact ⟨ha, slCandidates_reevaluation_prs c (slRemove grant removed) removed univ o hc⟩

/-- Pre-emption with SL DRX configured, in mode 2: what a resource that enters the grant satisfies.
-/
@[req "REQ-38321-5.22.1.2-008"]
theorem slReselect_preemption_drx (mode2 : Bool) (c : SlRselCfg) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (n : Nat) (o : SlOpp) (hd : c.drx = true)
    (h : o ∈ slReselect mode2 c .preemption false grant removed univ n) (hn : o ∉ grant) :
    mode2 = true ∧
      (o ∈ univ ∧ removed.slot < o.slot ∧ c.active o.slot = true ∧ c.phy o = true
      ∧ slPdbOk c o = true ∧ slPrsBudgetOk c o = true ∧ slAmountOk c o = true
      ∧ slRetxOk c.maxTx (slRemove grant removed) = true ∧ slGapRespected c (slRemove grant removed) o = true
      ∧ slSciIndicable c.sciWindowData (slRemove grant removed) o = true) := by
  obtain ⟨ha, hc⟩ := slReselect_new _ _ _ _ _ _ _ _ _ h hn
  simp only [slReselApplies, Bool.and_true] at ha
  exact ⟨ha, slCandidates_preemption_drx c (slRemove grant removed) removed univ o hd hc⟩

/-- Pre-emption without SL DRX, in mode 2: what a resource that enters the grant satisfies. -/
@[req "REQ-38321-5.22.1.2-009"]
theorem slReselect_preemption_no_drx (mode2 : Bool) (c : SlRselCfg) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (n : Nat) (o : SlOpp) (hd : c.drx = false)
    (h : o ∈ slReselect mode2 c .preemption false grant removed univ n) (hn : o ∉ grant) :
    mode2 = true ∧
      (o ∈ univ ∧ c.phy o = true ∧ slPdbOk c o = true ∧ slPrsBudgetOk c o = true
      ∧ slAmountOk c o = true ∧ slRetxOk c.maxTx (slRemove grant removed) = true ∧ slGapRespected c (slRemove grant removed) o = true
      ∧ slSciIndicable c.sciWindowData (slRemove grant removed) o = true) := by
  obtain ⟨ha, hc⟩ := slReselect_new _ _ _ _ _ _ _ _ _ h hn
  simp only [slReselApplies, Bool.and_true] at ha
  exact ⟨ha, slCandidates_preemption_no_drx c (slRemove grant removed) removed univ o hd hc⟩

/-- Pre-emption on the Dedicated SL-PRS pool, in mode 2: what a resource that enters the grant
satisfies. -/
@[req "REQ-38321-5.22.1.2-010"]
theorem slReselect_preemption_prs (mode2 : Bool) (c : SlRselCfg) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (n : Nat) (o : SlOpp)
    (h : o ∈ slReselect mode2 c .preemption true grant removed univ n) (hn : o ∉ grant) :
    mode2 = true ∧
      (o ∈ univ ∧ c.prsPhy o = true ∧ slPrsBudgetOk c o = true ∧ slRetxOk c.prsMaxTx (slRemove grant removed) = true
      ∧ slSciIndicable c.sciWindowData (slRemove grant removed) o = true) := by
  obtain ⟨ha, hc⟩ := slReselect_new _ _ _ _ _ _ _ _ _ h hn
  simp only [slReselApplies, Bool.and_true] at ha
  exact ⟨ha, slCandidates_preemption_prs c (slRemove grant removed) removed univ o hc⟩

/-- Resource conflict with the RSRP list configured and `μ = 0`, in mode 2: what a resource that
enters the grant satisfies. -/
@[req "REQ-38321-5.22.1.2-013"]
theorem slReselect_conflict_mu0 (mode2 : Bool) (c : SlRselCfg) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (n : Nat) (o : SlOpp)
    (h : o ∈ slReselect mode2 c (.conflict 0 true) false grant removed univ n) (hn : o ∉ grant) :
    mode2 = true ∧ c.iucScheme2 = true
      ∧ c.sensing = true ∧ c.conflict removed = true ∧
      (o ∈ univ ∧ c.conflict o = false ∧ slCandData c (slRemove grant removed) o = true) := by
  obtain ⟨ha, hc⟩ := slReselect_new _ _ _ _ _ _ _ _ _ h hn
  simp only [slReselApplies, Bool.and_eq_true] at ha
  exact ⟨ha.1, ha.2.1.1, ha.2.1.2, ha.2.2,
    slCandidates_conflict_mu0 c (slRemove grant removed) removed univ o hc⟩

/-- Resource conflict with the RSRP list configured and `μ = 1`, in mode 2: what a resource that
enters the grant satisfies. -/
@[req "REQ-38321-5.22.1.2-014"]
theorem slReselect_conflict_mu1 (mode2 : Bool) (c : SlRselCfg) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (n : Nat) (o : SlOpp)
    (h : o ∈ slReselect mode2 c (.conflict 1 true) false grant removed univ n) (hn : o ∉ grant) :
    mode2 = true ∧ c.iucScheme2 = true
      ∧ c.sensing = true ∧ c.conflict removed = true ∧
      (o ∈ univ ∧ c.conflict o = false ∧ slCandData c (slRemove grant removed) o = true ∧ slLteSlotOk (slRemove grant removed) o = true) := by
  obtain ⟨ha, hc⟩ := slReselect_new _ _ _ _ _ _ _ _ _ h hn
  simp only [slReselApplies, Bool.and_eq_true] at ha
  exact ⟨ha.1, ha.2.1.1, ha.2.1.2, ha.2.2,
    slCandidates_conflict_mu1 c (slRemove grant removed) removed univ o hc⟩

/-- Resource conflict without the RSRP list, in mode 2: what a resource that enters the grant
satisfies. -/
@[req "REQ-38321-5.22.1.2-015"]
theorem slReselect_conflict_no_coex (mode2 : Bool) (c : SlRselCfg) (mu : Nat) (grant : List SlOpp)
    (removed : SlOpp) (univ : List SlOpp) (n : Nat) (o : SlOpp)
    (h : o ∈ slReselect mode2 c (.conflict mu false) false grant removed univ n) (hn : o ∉ grant) :
    mode2 = true ∧ c.iucScheme2 = true
      ∧ c.sensing = true ∧ c.conflict removed = true ∧
      (o ∈ univ ∧ c.conflict o = false ∧ c.phy o = true ∧ slPdbOk c o = true
      ∧ slPrsBudgetOk c o = true ∧ slAmountOk c o = true ∧ slRetxOk c.maxTx (slRemove grant removed) = true
      ∧ slGapRespected c (slRemove grant removed) o = true ∧ slSciIndicable c.sciWindowData (slRemove grant removed) o = true) := by
  obtain ⟨ha, hc⟩ := slReselect_new _ _ _ _ _ _ _ _ _ h hn
  simp only [slReselApplies, Bool.and_eq_true] at ha
  exact ⟨ha.1, ha.2.1.1, ha.2.1.2, ha.2.2,
    slCandidates_conflict_no_coex c mu (slRemove grant removed) removed univ o hc⟩

/-- A resource that enters the grant after an SL LBT failure indication was picked among the
candidates, in mode 2, for a transmission the procedure applies to. -/
theorem slLbtReselect_new (mode2 m sl rs : Bool) (c : SlRselCfg) (g g' : List SlOpp) (f : SlOpp)
    (u : List SlOpp) (n : Nat) (o : SlOpp)
    (h : slLbtReselect mode2 m sl rs c g f u n = some g') (ho : o ∈ g') (hn : o ∉ g) :
    (mode2 = true ∧ slLbtReselApplies m sl = true) ∧
      o ∈ slLbtCandidates c rs (slRemove g f) u := by
  unfold slLbtReselect at h
  split at h
  · rename_i ha
    refine ⟨by simpa using ha, ?_⟩
    have hk : o ∉ slRemove g f := fun hm => hn (List.mem_of_mem_filter hm)
    simp only [Option.some.injEq] at h
    subst h
    split at ho
    · rename_i x hpick
      rcases List.mem_append.mp ho with hm | hm
      · exact absurd hm hk
      · rw [List.mem_singleton.mp hm]
        exact slPickOpp_mem _ _ _ hpick
    · exact absurd ho hk
  · exact absurd h (by simp)

/-- Random selection after an SL LBT failure indication, in mode 2. -/
@[req "REQ-38321-5.22.1.2-017"]
theorem slLbtReselect_random (mode2 m sl : Bool) (c : SlRselCfg) (g g' : List SlOpp) (f : SlOpp)
    (u : List SlOpp) (n : Nat) (o : SlOpp)
    (h : slLbtReselect mode2 m sl true c g f u n = some g') (ho : o ∈ g') (hn : o ∉ g) :
    mode2 = true ∧
      (o ∈ u ∧ c.inPool o = true ∧ c.lbtFailed o = false ∧ slAmountOk c o = true
      ∧ slPdbOk c o = true ∧ slGapRespected c (slRemove g f) o = true) := by
  obtain ⟨ha, hc⟩ := slLbtReselect_new _ _ _ _ _ _ _ _ _ _ _ h ho hn
  exact ⟨ha.1, slLbtCandidates_random c (slRemove g f) u o hc⟩

/-- Sensing based selection after an SL LBT failure indication, in mode 2. -/
@[req "REQ-38321-5.22.1.2-018"]
theorem slLbtReselect_sensing (mode2 m sl : Bool) (c : SlRselCfg) (g g' : List SlOpp) (f : SlOpp)
    (u : List SlOpp) (n : Nat) (o : SlOpp)
    (h : slLbtReselect mode2 m sl false c g f u n = some g') (ho : o ∈ g') (hn : o ∉ g) :
    mode2 = true ∧
      (o ∈ u ∧ c.phy o = true ∧ slAmountOk c o = true ∧ slPdbOk c o = true
      ∧ slGapRespected c (slRemove g f) o = true) := by
  obtain ⟨ha, hc⟩ := slLbtReselect_new _ _ _ _ _ _ _ _ _ _ _ h ho hn
  exact ⟨ha.1, slLbtCandidates_sensing c (slRemove g f) u o hc⟩

/-! ## 5.22.1.3.1: a sidelink process for multiple MAC PDUs -/

/-- Configuration of a Sidelink process: it may be configured for the transmissions of multiple MAC
PDUs (the number of its PDUs is then not limited to one). -/
structure SlProcessCfg where
  /-- The process is configured for transmissions of multiple MAC PDUs. -/
  multiplePdus : Bool := false
  /-- Sidelink resource allocation mode 2. -/
  mode2 : Bool := false
  deriving Repr, DecidableEq

/-- Maximum number of transmitting Sidelink processes of the Sidelink HARQ entity: 16, or 4 for
transmissions of multiple MAC PDUs with Sidelink resource allocation mode 2. -/
def SlProcessCfg.maxProcesses (p : SlProcessCfg) : Nat := if p.multiplePdus && p.mode2 then 4 else 16

theorem SlProcessCfg.maxProcesses_le (p : SlProcessCfg) : p.maxProcesses ≤ 16 := by
  unfold maxProcesses; split <;> omega

/-! ## 5.22.1.4.1.3: scheduling rules -/

theorem slSegmentSize_whole_when_fits (sdu room : Nat) (h : sdu ≤ room) :
    slSegmentSize none sdu room = sdu := by simp [slSegmentSize, h]

theorem slSegmentSize_fills (a : Option Nat) (sdu room : Nat) (h : room < sdu) :
    slSegmentSize a sdu room = room := by
  simp [slSegmentSize, Nat.not_le.mpr h]

/-- The segmentation never exceeds what fits nor the SDU. -/
theorem slSegmentSize_le (a : Option Nat) (sdu room : Nat) :
    slSegmentSize a sdu room ≤ room ∧ slSegmentSize a sdu room ≤ sdu ∨ room < sdu ∧ slSegmentSize a sdu room = room := by
  unfold slSegmentSize
  by_cases h : sdu ≤ room
  · rw [ite_eq_left h]
    left
    cases a with
    | none => exact ⟨h, Nat.le_refl _⟩
    | some k => exact ⟨Nat.le_trans (Nat.min_le_right _ _) h, Nat.min_le_right _ _⟩
  · rw [ite_eq_right h]
    right
    exact ⟨Nat.lt_of_not_le h, rfl⟩

/-- The rules the UE follows during the SL scheduling procedures (5.22.1.4.1.3): the allocation
(`slAllocate`, whatever its equal-priority and segmentation policy) never exceeds the grant,
subheaders included; logical channels with HARQ feedback enabled and disabled are never selected
for the same MAC PDU; a grant of 12 bytes or more is not left to padding alone exactly when data is
available and allowed; the SDU is not segmented when it fits, and a segment fills the room. -/
theorem slScheduling_rules :
    (∀ (hdr rem : Nat) (g : SlGrantCtx) (chs : List SlLchState) (pol : SlSchedPolicy),
      totalCost hdr (slAllocate hdr rem g chs pol).2 ≤ rem)
    ∧ (∀ (g : SlGrantCtx) (d : SlDest) (x y : SlLchState),
      x ∈ slSelectChannels g d → y ∈ slSelectChannels g d → x.cfg.harqFeedback = y.cfg.harqFeedback)
    ∧ (∀ (n : Nat) (avail : Bool), slMustCarryData n avail = true ↔ (avail = true ∧ 12 ≤ n))
    ∧ (∀ (sdu room : Nat), sdu ≤ room → slSegmentSize none sdu room = sdu)
    ∧ (∀ (a : Option Nat) (sdu room : Nat), room < sdu → slSegmentSize a sdu room = room) := by
  refine ⟨fun hdr rem g chs pol => slAllocate_cost_le hdr rem g chs pol,
    fun g d x y hx hy => slSelectChannels_harq_uniform g d x y hx hy, ?_,
    slSegmentSize_whole_when_fits, slSegmentSize_fills⟩
  intro n avail
  simp [slMustCarryData]

/-! ## 5.22.1.4.2: multiplexing of MAC CEs and MAC SDUs -/

/-- Items of the sidelink MAC PDU are placed as in clause 6.1.6: the MAC subPDUs with SDUs after
the SL-SCH subheader, then those with MAC CEs (in the priority order of 5.22.1.4.1.3), then the
padding subPDU. -/
@[req "REQ-38321-5.22.1.4.2-001"]
def slPlace (sdus : List SubPdu) (ces : List (SlItem × SubPdu)) (pad : List SubPdu) : List SubPdu :=
  sdus ++ (ces.mergeSort (fun a b => decide (a.1.rank ≤ b.1.rank))).map (·.2) ++ pad

/-- The placement obeys the order rules of 6.1.2 for the sidelink direction (SDUs, then CEs, then
at most one padding subPDU). -/
theorem slPlace_ordered (sdus : List SubPdu) (ces : List (SlItem × SubPdu)) (pad : List SubPdu)
    (h1 : ∀ s ∈ sdus, kindOf .sl s.lcid = .sdu)
    (h2 : ∀ c ∈ ces, kindOf .sl c.2.lcid = .ce)
    (h3 : ∀ p ∈ pad, kindOf .sl p.lcid = .padding)
    (h4 : pad.length ≤ 1) :
    Ordered .sl (slPlace sdus ces pad) := by
  have h2' : ∀ c ∈ (ces.mergeSort (fun a b => decide (a.1.rank ≤ b.1.rank))).map (·.2),
      kindOf .sl c.lcid = .ce := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact h2 x ((List.mem_mergeSort.mp hx))
  have pw : ∀ (l : List SubPdu) (k : SubKind), (∀ a ∈ l, kindOf .sl a.lcid = k) →
      (l.map (fun s => kindOf .sl s.lcid)).Pairwise (fun a b => rankUl a ≤ rankUl b) := by
    intro l k hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.pairwise_cons, List.mem_map]
      refine ⟨?_, ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))⟩
      rintro _ ⟨b, hb, rfl⟩
      rw [hl a (List.mem_cons_self ..), hl b (List.mem_cons_of_mem _ hb)]
  unfold Ordered slPlace
  simp only [List.map_append, List.pairwise_append, List.count_append, List.mem_map]
  refine ⟨⟨⟨pw _ _ h1, pw _ _ h2', ?_⟩, pw _ _ h3, ?_⟩, ?_⟩
  · rintro a ⟨x, hx, rfl⟩ b ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rw [h1 x hx, h2' z.2 (List.mem_map_of_mem hz)]
    decide
  · rintro a ha b ⟨y, hy, rfl⟩
    rw [h3 y hy]
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [h1 x hx]; decide
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [h2' x hx]; decide
  · have e1 : List.count SubKind.padding (sdus.map fun s => kindOf .sl s.lcid) = 0 := by
      apply List.count_eq_zero.mpr
      intro hm
      obtain ⟨x, hx, hk⟩ := List.mem_map.mp hm
      rw [h1 x hx] at hk
      cases hk
    have e2 : List.count SubKind.padding
        (((ces.mergeSort fun a b => decide (a.1.rank ≤ b.1.rank)).map (·.2)).map fun s => kindOf .sl s.lcid) = 0 := by
      apply List.count_eq_zero.mpr
      intro hm
      obtain ⟨x, hx, hk⟩ := List.mem_map.mp hm
      rw [h2' x hx] at hk
      cases hk
    have e3 := List.count_le_length (a := SubKind.padding) (l := pad.map fun s => kindOf .sl s.lcid)
    rw [List.length_map] at e3
    omega

/-! ## 5.22.1.11: TX carrier selection for MAC CEs -/

/-- What triggered the TX carrier (re-)selection. -/
inductive SlCarrierTrigger where
  | logicalChannel
  | iucRequestCe
  | drxCommandCe
  deriving Repr, DecidableEq

/-- The TX carrier (re-)selection procedure: the carriers are those of the same selection whatever
the trigger (a Sidelink Inter-UE Coordination Request MAC CE or a Sidelink DRX Command MAC CE
triggers the same selection as a logical channel); the pools are the pools of the logical channel
for a logical channel and any normal pool for the MAC CEs. -/
@[req "REQ-38321-5.22.1.11-009"]
def slTxCarrierSelection (t : SlCarrierTrigger) (n threshReselection : Nat) (cs : List SlCarrier)
    (need : SlPoolNeed) (pools : List SlPool) : List SlCarrier × List SlPool :=
  (slSelectCarriers n threshReselection cs,
   match t with
   | .logicalChannel => slPoolCandidates need pools
   | .iucRequestCe | .drxCommandCe => slCePoolCandidates pools)

theorem slTxCarrierSelection_carriers (t : SlCarrierTrigger) (n th : Nat) (cs : List SlCarrier)
    (need : SlPoolNeed) (pools : List SlPool) :
    (slTxCarrierSelection t n th cs need pools).1 = slSelectCarriers n th cs := rfl

theorem slTxCarrierSelection_ce_pools (n th : Nat) (cs : List SlCarrier) (need : SlPoolNeed)
    (pools : List SlPool) (p : SlPool)
    (h : p ∈ (slTxCarrierSelection .drxCommandCe n th cs need pools).2) : p.kind = SlPoolKind.normal := by
  simp only [slTxCarrierSelection, slCePoolCandidates, List.mem_filter, beq_iff_eq] at h
  exact h.2

end FiveGLean.TS38321
