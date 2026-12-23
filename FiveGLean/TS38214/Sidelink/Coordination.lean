/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Sidelink.Sensing

/-!
# TS 38.214 clauses 8.1.4A, 8.1.4C and 8.2.4.2: inter-UE coordination and SL PRS

* The preferred and non-preferred resource sets a UE determines for another UE
  (clause 8.1.4A) and the use of a received non-preferred set (clause 8.1.4C).
* The mode 2 selection of a dedicated SL PRS resource pool (clause 8.2.4.2),
  which reuses the procedure of clause 8.1.4 with its modifications.
-/

namespace FiveGLean.TS38214.Sidelink

/-! ### Determining resource sets for another UE (clause 8.1.4A) -/

/-- Type of the set to determine. -/
inductive CoordinationType where
  | preferred
  | nonPreferred
  deriving DecidableEq, Repr

/-- The parameters of the trigger of clause 8.1.4A: pool, selection window
`[n + T_1, n + T_2]`, set type, and for a preferred set the priority, `L_subCH`,
`L_RBset` and the reservation period. -/
@[req "REQ-38214-8.1.4A-005"]
structure CoordinationRequest where
  poolId : Nat
  window : Nat × Nat
  setType : CoordinationType
  preferred : Option SelectionRequest := none
  deriving Repr

/-- A preferred set request carries `prio_TX`, `L_subCH`, `L_RBset` and the period;
a non-preferred set request does not. `C_resel` comes from clause 8.1.5. -/
@[req "REQ-38214-8.1.4A-001" "REQ-38214-8.1.4A-002" "REQ-38214-8.1.4A-003" "REQ-38214-8.1.4A-004"]
def coordinationRequestValid (r : CoordinationRequest) : Bool :=
  decide (r.window.1 ≤ r.window.2) &&
    match r.setType with
    | .preferred => r.preferred.isSome
    | .nonPreferred => true

/-- The additional parameters of a preferred set. -/
@[req "REQ-38214-8.1.4A-006" "REQ-38214-8.1.4A-007" "REQ-38214-8.1.4A-008" "REQ-38214-8.1.4A-009"]
def preferredRequest (prio lSubch delay : Nat) (lRbSet : Nat := 1) (period : Nat := 0) :
    SelectionRequest :=
  { prioTx := prio, delayBudget := delay, lSubch, lRbSet, periodMs := period }

/-- `C_resel` of the preferred set follows clause 8.1.5. -/
@[req "REQ-38214-8.1.4A-010"]
def coordinationCresel (counter : Option Nat) : Nat := cResel counter

/-- The fields of an explicit request: the selection window location is the
concatenation of the start and end locations, each encoded like the reference
slot of clause 8.1.5A (`timeBits` bits each). -/
@[req "REQ-38214-8.1.4A-011" "REQ-38214-8.1.4A-012" "REQ-38214-8.1.4A-013"]
def windowLocation (timeBits slotBits value : Nat) : (Nat × Nat) × (Nat × Nat) :=
  (referenceSlotOf slotBits (value / 2 ^ timeBits), referenceSlotOf slotBits (value % 2 ^ timeBits))

/-- The `Resource reservation period` of the request is encoded as in SCI format
1-A: an index into the configured periods. -/
@[req "REQ-38214-8.1.4A-014"]
def requestedPeriod (periodList : List Nat) (field : Nat) : Option Nat := periodList[field]?

/-- Step 6a: a preferred set excludes the candidates of the slots in which the UE
does not expect to receive (half duplex), if the UE is a destination of the TB
and `sl-Condition1-A-2` is not `Disabled`. -/
@[req "REQ-38214-8.1.4A-016" "REQ-38214-8.1.4A-017" "REQ-38214-8.1.4A-018" "REQ-38214-8.1.4-120"]
def step6a (destination conditionDisabled : Bool) (noRxSlot : Nat → Bool) (sa : List Candidate) :
    List Candidate :=
  if destination && !conditionDisabled then sa.filter fun c => !noRxSlot c.y else sa

/-- The preferred set is the outcome of the procedure of clause 8.1.4 with the
parameters of the request, followed by step 6a; LTE information may be used or
not. -/
@[req "REQ-38214-8.1.4A-015"]
def preferredSet (c : SelectionContext) (xPercent : Nat) (unmonitored : List Nat)
    (scis : List ReceivedSci) (all : List Candidate) (destination disabled : Bool)
    (noRxSlot : Nat → Bool) : List Candidate :=
  step6a destination disabled noRxSlot (selectResources c xPercent unmonitored scis all).1

/-- The preferred set contains only candidates. -/
theorem preferredSet_subset (c : SelectionContext) (x : Nat) (um : List Nat)
    (scis : List ReceivedSci) (all : List Candidate) (d dis : Bool) (nr : Nat → Bool) :
    ∀ y ∈ preferredSet c x um scis all d dis nr, y ∈ all := by
  intro y hy
  unfold preferredSet step6a at hy
  split at hy
  · exact selectResources_subset c x um scis all y (List.mem_filter.mp hy).1
  · exact selectResources_subset c x um scis all y hy

/-- `Th(p_i)` and `Th'(p_i)`: the `k`-th field, `k = p_i`, of the Option 1 and
Option 2 RSRP threshold lists of condition 1-B-1. -/
@[req "REQ-38214-8.1.4A-022" "REQ-38214-8.1.4A-024"]
def coordinationThreshold (list : List Int) (p : Nat) : Int := list.getD (p - 1) 0

/-- Whether a received SCI marks its resources as non-preferred: RSRP above
`Th(prio_RX)`, or, for a destination of its TB, below `Th'(prio_RX)`. -/
@[req "REQ-38214-8.1.4A-020" "REQ-38214-8.1.4A-021" "REQ-38214-8.1.4A-023"]
def sciNonPreferred (th th' : List Int) (destinationOf : ReceivedSci → Bool)
    (s : ReceivedSci) : Bool :=
  decide (coordinationThreshold th s.prio < s.rsrp) ||
    destinationOf s && decide (s.rsrp < coordinationThreshold th' s.prio)

/-- The non-preferred set: the resources of the window (restricted to the slots of
an explicit request) that are reserved by a qualifying SCI, or, for a
destination, are in a half duplex slot. -/
@[req "REQ-38214-8.1.4A-019" "REQ-38214-8.1.4A-025"]
def nonPreferredSet (c : SelectionContext) (scis : List ReceivedSci) (window : List Candidate)
    (qualifies : ReceivedSci → Bool) (destination : Bool) (noRxSlot : Nat → Bool) :
    List Candidate :=
  window.filter fun cand =>
    (scis.any fun s => qualifies s && conflicts c cand s) || (destination && noRxSlot cand.y)

theorem nonPreferredSet_subset (c : SelectionContext) (scis : List ReceivedSci)
    (w : List Candidate) (q : ReceivedSci → Bool) (d : Bool) (nr : Nat → Bool) :
    ∀ y ∈ nonPreferredSet c scis w q d nr, y ∈ w := fun _ hy => (List.mem_filter.mp hy).1

/-! ### Using a received non-preferred set (clause 8.1.4C) -/

/-- Step 6b: exclude the candidates overlapping the received non-preferred set. -/
@[req "REQ-38214-8.1.4C-001" "REQ-38214-8.1.4C-002" "REQ-38214-8.1.4-121"]
def step6b (scheme1 : Bool) (overlapsNonPreferred : Candidate → Bool) (sa : List Candidate) :
    List Candidate :=
  if scheme1 then sa.filter fun c => !overlapsNonPreferred c else sa

/-- When fewer than `X · M_total` candidates would remain, the UE may or may not
take the non-preferred set into account. -/
@[req "REQ-38214-8.1.4C-003"]
def step6bOutcomes (xPercent mtot : Nat) (ov : Candidate → Bool) (sa : List Candidate) :
    List (List Candidate) :=
  let kept := step6b true ov sa
  if enoughResources xPercent mtot kept then [kept] else [kept, sa]

/-- `T_proc,2`: `T_proc,0 + T_proc,1` with a MAC CE only, `T_proc,0` when SCI format
2-C is also used and received. -/
@[req "REQ-38214-8.1.4C-005"]
def tProc2 (mu : Fin 4) (sci2cReceived : Bool) : Nat :=
  if sci2cReceived then tProc0 mu else tProc0 mu + tProc1 mu

/-- The UE need not use a non-preferred resource earlier than `T_proc,0 + T_proc,1 +
T_proc,2` after the resource carrying the coordination information. -/
@[req "REQ-38214-8.1.4C-004"]
def nonPreferredBinding (mu : Fin 4) (sci2c : Bool) (infoSlot resourceSlot : Nat) : Bool :=
  decide (infoSlot + tProc0 mu + tProc1 mu + tProc2 mu sci2c ≤ resourceSlot)

/-! ### Mode 2 selection in a dedicated SL PRS pool (clause 8.2.4.2) -/

/-- The parameters of the trigger for SL PRS: the pool, `prio_TX`, the SL PRS delay
budget, the set of SL PRS resource IDs, and optionally the period. -/
@[req "REQ-38214-8.2.4.2-008"]
structure PrsSelectionRequest where
  poolId : Nat
  prioTx : Nat
  delayBudget : Nat
  resourceIds : List Nat
  periodMs : Nat := 0
  reevaluationSet : List Candidate := []
  preemptionSet : List Candidate := []
  deriving Repr

/-- A trigger of clause 8.2.4.2. -/
@[req "REQ-38214-8.2.4.2-001" "REQ-38214-8.2.4.2-002" "REQ-38214-8.2.4.2-003"
  "REQ-38214-8.2.4.2-004"]
def prsTrigger (poolId prio budget : Nat) (ids : List Nat) (period : Nat := 0) :
    PrsSelectionRequest :=
  { poolId, prioTx := prio, delayBudget := budget, resourceIds := ids, periodMs := period }

/-- The invocation of clause 8.1.4 used for SL PRS: the delay budget is the SL PRS
delay budget and a candidate occupies one resource. -/
@[req "REQ-38214-8.2.4.2-005" "REQ-38214-8.2.4.2-007" "REQ-38214-8.2.4.2-018"]
def PrsSelectionRequest.toRequest (r : PrsSelectionRequest) : SelectionRequest :=
  { prioTx := r.prioTx, delayBudget := r.delayBudget, lSubch := 1, periodMs := r.periodMs }

/-- The parameters of the dedicated pool replace those of the data pool:
`T_2min`, the thresholds, the period list, the sensing window, `X` and the
pre-emption configuration come from the `…DedicatedSL-PRS-RP` parameters. -/
@[req "REQ-38214-8.2.4.2-011" "REQ-38214-8.2.4.2-012" "REQ-38214-8.2.4.2-014"
  "REQ-38214-8.2.4.2-015"]
def prsPool (nIds tMax : Nat) (mu : Fin 4) (t2minList : List Nat) (thresholds : List Int)
    (periods txPercent : List Nat) (sensingMs : Nat) (preemption : Preemption) : SelectionPool :=
  { nSubch := nIds, periodList := periods, tMax, mu, t2minList, thresholds,
    txPercentList := txPercent, sensingWindowMs := sensingMs, preemption }

/-- The period of a SL PRS transmission is a value of
`sl-PRS-ResourceReservePeriodList`. -/
@[req "REQ-38214-8.2.4.2-013"]
def prsPeriod (list : List Nat) (idx : Nat) : Option Nat := list[idx]?

/-- A candidate SL PRS resource `R_x,y`: the resource with index `x` within the set
of resource IDs, in slot `y`. Partial sensing is not used. -/
@[req "REQ-38214-8.2.4.2-006" "REQ-38214-8.2.4.2-019" "REQ-38214-8.2.4.2-021" "REQ-38214-8.2.4.2-022"]
def prsCandidates (r : PrsSelectionRequest) (slots : List Nat) : List Candidate :=
  slots.flatMap fun y => r.resourceIds.map fun x => ⟨x, y, 0⟩

theorem prsCandidates_ids (r : PrsSelectionRequest) (slots : List Nat) (c : Candidate)
    (h : c ∈ prsCandidates r slots) : c.x ∈ r.resourceIds ∧ c.y ∈ slots := by
  simp only [prsCandidates, List.mem_flatMap, List.mem_map] at h
  obtain ⟨y, hy, x, hx, rfl⟩ := h
  exact ⟨hx, hy⟩

/-- The sensing of SL PRS uses SCI format 1-B and the PSCCH-RSRP over the DM-RS of
the PSCCH; a reservation indicates SL PRS resource IDs. -/
@[req "REQ-38214-8.2.4.2-023" "REQ-38214-8.2.4.2-025" "REQ-38214-8.2.4.2-026"]
def prsSci (slot prio : Nat) (pscchRsrp : Int) (period : Option Nat)
    (resources : List (Nat × Nat)) : ReceivedSci :=
  { slot, prio, rsrp := pscchRsrp, periodMs := period, lSubch := 1,
    resources := resources.map fun p => ⟨p.1, p.2, 0⟩ }

/-- Step 5 for SL PRS: the hypothetical SCI 1-B ranges over every period and every
resource ID of the request. -/
@[req "REQ-38214-8.2.4.2-024"]
def prsExcluded5 (c : SelectionContext) (ids unmonitored : List Nat) (cand : Candidate) : Bool :=
  unmonitored.any fun m =>
    c.pool.periodList.any fun p =>
      ids.any fun i => conflicts c cand (prsSci m 1 0 (some p) [(0, i)])

/-- The SL PRS selection: the procedure of clause 8.1.4 with the modifications of
clause 8.2.4.2 (SL PRS candidates and step 5 condition). -/
@[req "REQ-38214-8.2.4.2-017"]
def prsSelect (c : SelectionContext) (xPercent : Nat) (unmonitored : List Nat)
    (scis : List ReceivedSci) (r : PrsSelectionRequest) (slots : List Nat) :
    List Candidate × Int :=
  selectWith c xPercent (prsExcluded5 c r.resourceIds unmonitored) scis (prsCandidates r slots)

/-- The SL PRS selection also ends with at least `X · M_total` resources. -/
theorem prsSelect_enough (c : SelectionContext) (x : Nat) (um : List Nat)
    (scis : List ReceivedSci) (r : PrsSelectionRequest) (slots : List Nat) (hx : x ≤ 100) :
    enoughResources x (prsCandidates r slots).length (prsSelect c x um scis r slots).1 = true :=
  selectWith_enough c x _ scis _ hx

/-! ### Checks -/

#guard windowLocation 8 4 0x1234 = ((1, 2), (3, 4))
#guard step6b true (fun c => c.x = 0) [⟨0, 1, 0⟩, ⟨1, 1, 0⟩] = [⟨1, 1, 0⟩]
#guard tProc2 0 false = 4

end FiveGLean.TS38214.Sidelink
