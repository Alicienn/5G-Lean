/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlLcp

/-!
# TS 38.321 clauses 5.22.1.1, 5.22.1.2 and 5.22.1.11: sidelink grants and resource (re)selection

In plain words: a UE can transmit on the sidelink with a grant that the gNB sends
on the PDCCH (mode 1: dynamic, or configured and activated), that RRC configures,
or that the UE selects by itself in a resource pool (mode 2). This module models
what the specification fixes: how a grant received on the PDCCH is used (the NDI
decides between new transmission and retransmission), which resource pools and
carriers may be selected, the reselection counter `SL_RESOURCE_RESELECTION_COUNTER`
(drawn in `[5, 15]`, or in a scaled interval for reservation periods below 100 ms),
what makes the UE reselect (the TX resource (re-)selection check), and how a
resource that the physical layer re-evaluates or pre-empts is replaced.

The random choices (the counter value, the keep-probability draw, the amount of
frequency resources, the number of HARQ retransmissions, the time and frequency
resources, the carrier and pool among equals) and the implementation-dependent
ones (the MCS, whether to segment, multi-consecutive slots) are inputs: the
functions accept any value of the oracle and the theorems hold for all of them.
The resources "indicated by the physical layer" (TS 38.214 sensing) are an input
list as well, and `slSelectionValid` states what a choice has to satisfy.

Theorems: `slCounter_range` (the drawn counter is in the interval of the clause and
never exceeds 75), `slDrawCounter_ge_five`, `slMkGrant_initial_first` (the first
transmission opportunity of a selected grant is the earliest one), `slReplace_length`,
`slPoolCandidates_psfch`, `slCandidates_below_threshold`, `slOrderByCbr_sorted`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Grants received on the PDCCH (mode 1, 5.22.1.1) -/

/-- RNTI of a sidelink grant received on the PDCCH. -/
inductive SlRnti where
  | slRnti
  | slCsRnti
  | slPrsRnti
  | slPrsCsRnti
  deriving Repr, DecidableEq

/-- What the PDCCH content of a grant for the SL-CS-RNTI or SL-PRS-CS-RNTI says. -/
inductive SlPdcchContent where
  /-- NDI toggled, or Activation/Release = 1 for the SL-PRS-RNTI (as for a SL-RNTI). -/
  | newTx
  | notToggled
  /-- Retransmission(s) for an activated configured sidelink grant. -/
  | cgRetransmission
  | cgActivation
  | cgDeactivation
  deriving Repr, DecidableEq

/-- Actions of the MAC entity on a received sidelink grant. -/
inductive SlGrantAction where
  /-- Use the received grant to determine PSCCH / PSSCH duration(s) and SL-PRS occasion(s), if
  available, for one or more retransmissions of a single MAC PDU of the corresponding Sidelink
  process. -/
  | determinePscchPsschSlPrsForRetransmissionsOfSingleMacPdu (sidelinkProcess : Nat)
  /-- Determine them for the initial transmission and, if available, the retransmission(s). -/
  | determinePscchPsschSlPrsForInitialAndRetxOfSingleMacPdu (sidelinkProcess : Nat)
  /-- Use the received grant on a Dedicated SL-PRS resource pool to determine the PSCCH
  duration(s) and the SL-PRS occasion(s) for the initial transmission and the retransmission(s)
  of SL-PRS. -/
  | determinePscchAndSlPrsOccasionsForInitialAndRetx
  /-- Initialise or re-initialise the configured grant of a Dedicated SL-PRS resource pool to
  determine the PSCCH duration(s) and the SL-PRS occasion. -/
  | initialiseConfiguredToDeterminePscchAndSlPrsOccasions
  | storeConfigured
  | triggerConfirmation
  /-- Initialise or re-initialise the configured grant (sets of PSCCH / PSSCH
  durations and SL-PRS occasions for multiple MAC PDUs). -/
  | initialiseConfigured
  deriving Repr, DecidableEq

/-- Processing of a grant received on the PDCCH for the resource allocation of mode 1
(or scheme 1 on the Shared SL-PRS resource pool). A grant for the SL-CS-RNTI with
NDI = 1 is considered a dynamic grant, so it is handled as a grant for the SL-RNTI
(`slEffectiveRnti`). -/
@[req "REQ-38321-5.22.1.1-005" "REQ-38321-5.22.1.1-006"]
def slGrantOnPdcchShared (mode1OrScheme1WithPdcchForSharedSlPrsPool : Bool)
    (correspondingSidelinkProcess : Nat) (rnti : SlRnti) (content : SlPdcchContent) :
    List SlGrantAction :=
  if !mode1OrScheme1WithPdcchForSharedSlPrsPool then [] else
  match rnti, content with
  | .slRnti, .notToggled =>
    [.determinePscchPsschSlPrsForRetransmissionsOfSingleMacPdu correspondingSidelinkProcess]
  | .slRnti, _ =>
    [.determinePscchPsschSlPrsForInitialAndRetxOfSingleMacPdu correspondingSidelinkProcess]
  | .slCsRnti, .cgRetransmission =>
    [.determinePscchPsschSlPrsForRetransmissionsOfSingleMacPdu correspondingSidelinkProcess]
  | .slCsRnti, .cgDeactivation => [.triggerConfirmation]
  | .slCsRnti, .cgActivation => [.triggerConfirmation, .storeConfigured, .initialiseConfigured]
  | .slCsRnti, _ => []
  | _, _ => []

/-- A grant for the SL-CS-RNTI with NDI = 1 is considered a dynamic grant. -/
def slEffectiveRnti (r : SlRnti) (ndiOne : Bool) : SlRnti :=
  match r with
  | .slCsRnti => if ndiOne then .slRnti else .slCsRnti
  | r => r

/-- Processing of a grant received on the PDCCH for resource allocation scheme 1 on a
Dedicated SL-PRS resource pool (SL-PRS-RNTI: dynamic grant; SL-PRS-CS-RNTI: configured
grant Type 2). -/
@[req "REQ-38321-5.22.1.1-008" "REQ-38321-5.22.1.1-009" "REQ-38321-5.22.1.1-010"
  "REQ-38321-5.22.1.1-011" "REQ-38321-5.22.1.1-012"]
def slGrantOnPdcchDedicated (scheme1WithPdcchForDedicatedSlPrsPool : Bool) (rnti : SlRnti)
    (content : SlPdcchContent) : List SlGrantAction :=
  if !scheme1WithPdcchForDedicatedSlPrsPool then [] else
  match rnti, content with
  | .slPrsRnti, _ => [.determinePscchAndSlPrsOccasionsForInitialAndRetx]
  | .slPrsCsRnti, .cgActivation =>
    [.storeConfigured, .triggerConfirmation, .initialiseConfiguredToDeterminePscchAndSlPrsOccasions]
  | .slPrsCsRnti, .cgDeactivation => [.triggerConfirmation]
  | _, _ => []

/-- The activation of a configured sidelink grant stores it, triggers the
confirmation and initialises it. -/
theorem slActivation_actions :
    slGrantOnPdcchDedicated true .slPrsCsRnti .cgActivation =
      [.storeConfigured, .triggerConfirmation,
       .initialiseConfiguredToDeterminePscchAndSlPrsOccasions] := rfl

/-- A dynamic grant for retransmissions of a MAC PDU which has been positively
acknowledged loses the PSCCH / PSSCH durations of those retransmissions. -/
def slClearAcked {α : Type} (retx : List α) (acked : Bool) : List α := if acked then [] else retx

/-! ## Reservation interval, counter and keep probability (5.22.1.1) -/

/-- Interval in which `SL_RESOURCE_RESELECTION_COUNTER` is drawn for the
resource reservation interval `rsvp` (ms): `[5, 15]` for `rsvp >= 100`, otherwise
`[5 x ceil(100 / max(20, rsvp)), 15 x ceil(100 / max(20, rsvp))]`. -/
def slCounterRange (rsvp : Nat) : Nat × Nat :=
  if 100 ≤ rsvp then (5, 15)
  else
    let m := max 20 rsvp
    let k := (100 + m - 1) / m
    (5 * k, 15 * k)

/-- Draw the counter from the interval from an oracle value `r` (equal probability:
`r` stands for a uniformly distributed natural number). -/
def slDrawCounter (rsvp r : Nat) : Nat :=
  (slCounterRange rsvp).1 + r % ((slCounterRange rsvp).2 - (slCounterRange rsvp).1 + 1)

theorem slCounterRange_le (rsvp : Nat) : (slCounterRange rsvp).1 ≤ (slCounterRange rsvp).2 := by
  unfold slCounterRange
  split
  · simp
  · simp only []; omega

/-- The counter drawn lies in the interval of the clause. -/
theorem slCounter_range (rsvp r : Nat) :
    (slCounterRange rsvp).1 ≤ slDrawCounter rsvp r ∧ slDrawCounter rsvp r ≤ (slCounterRange rsvp).2 := by
  unfold slDrawCounter
  have := slCounterRange_le rsvp
  have h2 := Nat.mod_lt r (show 0 < (slCounterRange rsvp).2 - (slCounterRange rsvp).1 + 1 by omega)
  constructor <;> omega

theorem slDrawCounter_ge_five (rsvp r : Nat) : 5 ≤ slDrawCounter rsvp r := by
  have h := (slCounter_range rsvp r).1
  have : 5 ≤ (slCounterRange rsvp).1 := by
    unfold slCounterRange
    split
    · simp
    · rename_i hlt
      simp only []
      have : 1 ≤ (100 + max 20 rsvp - 1) / max 20 rsvp :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
  omega

/-- The counter never exceeds 75 (reservation interval of 20 ms or less). -/
theorem slDrawCounter_le_75 (rsvp r : Nat) : slDrawCounter rsvp r ≤ 75 := by
  have h := (slCounter_range rsvp r).2
  have : (slCounterRange rsvp).2 ≤ 75 := by
    unfold slCounterRange
    split
    · simp
    · rename_i hlt
      simp only []
      have hm : 20 ≤ max 20 rsvp := Nat.le_max_left _ _
      have : (100 + max 20 rsvp - 1) / max 20 rsvp < 6 :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
  omega

/-- Decision when `SL_RESOURCE_RESELECTION_COUNTER` is 0: when it was 1 the MAC entity
drew a value in `[0, 1]` (here a percentage `draw` in `[0, 100]`); the selected
grant is kept (with a new counter) if the draw is less than or equal to
`sl-ProbResourceKeep` (a percentage `probKeep`), otherwise resources are reselected. -/
def slKeepGrant (draw probKeep : Nat) : Bool := decide (draw ≤ probKeep)

/-- The two outcomes at counter zero are exclusive: reselection (the check of
5.22.1.2) happens exactly when the draw is above the probability. -/
theorem slKeepGrant_not (draw probKeep : Nat) :
    (!slKeepGrant draw probKeep) = decide (probKeep < draw) := by
  unfold slKeepGrant
  by_cases h : draw ≤ probKeep
  · have : ¬ probKeep < draw := by omega
    simp [h, this]
  · have : probKeep < draw := by omega
    simp [h, this]

/-- State of the counter of a Sidelink process configured for transmissions of
multiple MAC PDUs with mode 2 (`none`: the counter is not available). -/
abbrev SlCounter := Option Nat

/-- Decrement `SL_RESOURCE_RESELECTION_COUNTER` by 1, if available (it stops at 0). -/
def slDecrement : SlCounter → SlCounter
  | some (n + 1) => some n
  | c => c

theorem slDecrement_le (c n : Nat) (h : slDecrement (some c) = some n) : n ≤ c := by
  cases c <;> simp [slDecrement] at h <;> omega

/-! ## Selected grants -/

/-- A time and frequency resource: logical slot, first sub-channel, number of
sub-channels. -/
structure SlOpp where
  slot : Nat
  subCh : Nat := 0
  nSub : Nat := 1
  deriving Repr, DecidableEq

/-- A selected sidelink grant: transmission opportunities reserved with the
resource reservation interval `interval` (ms); the first set is the initial
transmission, the other sets are retransmission opportunities. -/
structure SlSelectedGrant where
  interval : Nat
  initial : List SlOpp
  retx : List SlOpp
  deriving Repr

/-- The selected grant from the selected opportunities: the opportunity that comes
first in time is the initial transmission, the others are retransmissions. -/
def slMkGrant (interval : Nat) (opps : List SlOpp) : SlSelectedGrant :=
  let s := opps.mergeSort (fun a b => decide (a.slot ≤ b.slot))
  { interval, initial := s.take 1, retx := s.drop 1 }

/-- The initial transmission is not later than any retransmission opportunity. -/
theorem slMkGrant_initial_first (interval : Nat) (opps : List SlOpp) (i r : SlOpp)
    (hi : i ∈ (slMkGrant interval opps).initial) (hr : r ∈ (slMkGrant interval opps).retx) :
    i.slot ≤ r.slot := by
  unfold slMkGrant at hi hr
  simp only [] at hi hr
  have hp := List.pairwise_mergeSort (le := fun a b : SlOpp => decide (a.slot ≤ b.slot))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) opps
  generalize opps.mergeSort (fun a b => decide (a.slot ≤ b.slot)) = s at hp hi hr
  cases s with
  | nil => simp at hi
  | cons x t =>
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hi
    subst hi
    simp only [List.drop_succ_cons, List.drop_zero] at hr
    have := List.rel_of_pairwise_cons hp hr
    simpa using this

/-- Minimum time gap between consecutive selected resources (in slots): after the
PSSCH of a resource, the PSFCH reception, its processing and the preparation of the
retransmission have to fit. -/
def slGapOk (gap : Nat) (slots : List Nat) : Bool :=
  match slots with
  | a :: b :: t => decide (a + gap ≤ b) && slGapOk gap (b :: t)
  | _ => true

/-- What a time / frequency selection has to satisfy (mode 2): the number of
opportunities is `1 + nRetx`, or fewer (but at least one) when no resource is left in the
pool for more transmission opportunities (`exhausted`); every opportunity is within the
remaining packet delay budget `[now, now + pdb]` and, if SL DRX is configured, in the Active
time of the destination (`active`); consecutive opportunities respect the minimum gap when
PSFCH is configured for the pool (`gap`); the amount of frequency resources is in the selected
range; no opportunity is in a resource excluded (`excluded`: an RB set with Sidelink
consistent LBT failure detected and not cancelled, or a resource whose lowest sub-channel
includes intra cell guard band PRBs with `contiguousRB`); and every opportunity is in the
resources the clause allows (`allowed`: the resources of the pool, the resources indicated by
the physical layer, the received preferred resource set, or their intersection, as the
case may be). The oracle that proposes the resources may be any function; this predicate is
what the clause requires of its result. The co-existence with LTE sidelink (selection in the
NR slot overlapping an LTE subframe) is not covered. -/
def slSelectionValid (now pdb nRetx gap minSub maxSub : Nat) (active : Nat → Bool)
    (opps : List SlOpp) (exhausted : Bool := false) (excluded : SlOpp → Bool := fun _ => false)
    (allowed : SlOpp → Bool := fun _ => true) : Bool :=
  (decide (opps.length = nRetx + 1)
    || (exhausted && decide (1 ≤ opps.length ∧ opps.length ≤ nRetx + 1)))
    && opps.all (fun o => decide (now ≤ o.slot ∧ o.slot ≤ now + pdb) && active o.slot
        && decide (minSub ≤ o.nSub ∧ o.nSub ≤ maxSub) && !excluded o && allowed o)
    && slGapOk gap ((opps.map (·.slot)).mergeSort (· ≤ ·))

/-- A selection that is valid has at most the announced number of transmissions (the initial
transmission and the selected number of HARQ retransmissions), and exactly that many unless
the resources are exhausted. -/
theorem slSelectionValid_length (now pdb nRetx gap minSub maxSub : Nat) (active : Nat → Bool)
    (opps : List SlOpp) (ex : Bool) (excl : SlOpp → Bool) (al : SlOpp → Bool)
    (h : slSelectionValid now pdb nRetx gap minSub maxSub active opps ex excl al = true) :
    opps.length ≤ nRetx + 1 := by
  unfold slSelectionValid at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1.1 with h1 | h1
  · omega
  · exact h1.2.2

/-- Without exhaustion of the resources the number of opportunities is exactly `1 + nRetx`. -/
theorem slSelectionValid_length_eq (now pdb nRetx gap minSub maxSub : Nat) (active : Nat → Bool)
    (opps : List SlOpp) (excl : SlOpp → Bool) (al : SlOpp → Bool)
    (h : slSelectionValid now pdb nRetx gap minSub maxSub active opps false excl al = true) :
    opps.length = nRetx + 1 := by
  unfold slSelectionValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_and, Bool.or_false] at h
  exact h.1.1

/-- No selected opportunity is in an excluded resource. -/
theorem slSelectionValid_not_excluded (now pdb nRetx gap minSub maxSub : Nat) (active : Nat → Bool)
    (opps : List SlOpp) (ex : Bool) (excl : SlOpp → Bool) (al : SlOpp → Bool)
    (h : slSelectionValid now pdb nRetx gap minSub maxSub active opps ex excl al = true)
    (o : SlOpp) (ho : o ∈ opps) : excl o = false := by
  unfold slSelectionValid at h
  simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1.2 o ho
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1.2

/-- Choose a value of an RRC list (number of HARQ retransmissions) or range (amount of
frequency resources) from an oracle value. -/
def slPickList (l : List Nat) (r : Nat) : Option Nat :=
  if h : l.length = 0 then none else some (l[r % l.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h)))

def slPickRange (lo hi r : Nat) : Nat := lo + r % (hi - lo + 1)

theorem slPickList_mem (l : List Nat) (r n : Nat) (h : slPickList l r = some n) : n ∈ l := by
  unfold slPickList at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    exact List.getElem_mem _

theorem slPickRange_mem (lo hi r : Nat) (h : lo ≤ hi) :
    lo ≤ slPickRange lo hi r ∧ slPickRange lo hi r ≤ hi := by
  unfold slPickRange
  have := Nat.mod_lt r (show 0 < hi - lo + 1 by omega)
  omega

/-- The setting of the resource reservation interval or period (ms). -/
inductive SlReservationSetting where
  | setResourceReservationInterval (ms : Nat)
  | setResourceReservationPeriod (value : Nat)
  deriving Repr, DecidableEq

/-- Resource reservation interval of a MCS selection for the PSSCH duration (mode 2): 0 ms
when the MAC entity decides not to use the selected grant for the next PSSCH
duration of an initial transmission, the selected value otherwise; mode 1: 0 ms. -/
@[req "REQ-38321-5.22.1.1-144" "REQ-38321-5.22.1.1-146" "REQ-38321-5.22.1.1-147"]
def slReservationInterval (mode : SlMode) (useNext : Bool) (selected : Nat) :
    SlReservationSetting :=
  match mode with
  | .mode1 => .setResourceReservationInterval 0
  | .mode2 => .setResourceReservationInterval (if useNext then selected else 0)

/-- A MCS table allowed in the pool of the grant, and a MCS inside the configured range
(an oracle value is clamped into it). -/
@[req "REQ-38321-5.22.1.1-016"]
def slSelectMcs (mcsTablesAllowedInPoolOfSidelinkGrant : List Nat) (rt : Nat) (lo hi rm : Nat) :
    Option (Nat × Nat) :=
  (slPickList mcsTablesAllowedInPoolOfSidelinkGrant rt).map fun t => (t, slPickRange lo hi rm)

/-- Resource reservation period of a PSCCH duration on a Dedicated SL-PRS resource pool:
0 without multiple SL-PRS transmissions in scheme 2 and for scheme 1, the selected
value for multiple SL-PRS transmissions in scheme 2. -/
@[req "REQ-38321-5.22.1.1-018" "REQ-38321-5.22.1.1-019"]
def slPrsReservationPeriod (scheme1 multiPrsScheme2 : Bool) (selected : Nat) :
    SlReservationSetting :=
  .setResourceReservationPeriod (if scheme1 || !multiPrsScheme2 then 0 else selected)

/-- HARQ Process ID of a configured sidelink grant not on a Dedicated SL-PRS resource
pool: `[floor(CURRENT_slot / PeriodicitySL)] modulo sl-NrOfHARQ-Processes +
sl-HARQ-ProcID-offset`. -/
def slCgHarqId (currentSlot periodicity nProcs offset : Nat) : Nat :=
  (currentSlot / periodicity) % nProcs + offset

/-- SL-PRS Process ID of a configured sidelink grant on a Dedicated SL-PRS resource
pool: `[floor(CURRENT_slot / PeriodicitySL)] modulo nrOfSL-PRSProc`. -/
def slCgPrsProcId (currentSlot periodicity nProcs : Nat) : Nat :=
  (currentSlot / periodicity) % nProcs

theorem slCgHarqId_lt (c p n o : Nat) (h : 0 < n) : slCgHarqId c p n o < n + o := by
  unfold slCgHarqId
  have := Nat.mod_lt (c / p) h
  omega

/-- First PSSCH / PSCCH opportunity of an activated configured grant within its
period: the process id is set, the duration is an initial transmission, and the HARQ
buffer of the Sidelink process is flushed. -/
def slCgFirstOpportunity (activated firstInPeriod : Bool) : Bool := activated && firstInPeriod

/-- Actions at a PSCCH duration of a configured sidelink grant on a Dedicated SL-PRS resource
pool. -/
inductive SlCgPrsAction where
  /-- Set the SL-PRS Process ID of this and the subsequent occasions of the period. -/
  | setPrsProcessIdOfThisAndSubsequentOccasionsInPeriod (pid : Nat)
  /-- This SL-PRS transmission occasion is used for initial transmission. -/
  | initialTransmission
  /-- Process the sidelink grant according to clause 5.22.1.3.4 with the SL-PRS transmission
  information. -/
  | processGrantWithSlPrsTransmissionInformation
  deriving Repr, DecidableEq

/-- At the first PSCCH opportunity of the `sl-PRS-PeriodCG` of an activated grant the process id
is set and the occasion is an initial transmission; the grant is then processed. -/
@[req "REQ-38321-5.22.1.1-020" "REQ-38321-5.22.1.1-021" "REQ-38321-5.22.1.1-022"]
def slCgPrsOccasionActions (activated firstInPeriod : Bool)
    (pidAssociatedWithThisPscchDuration : Nat) : List SlCgPrsAction :=
  (if slCgFirstOpportunity activated firstInPeriod then
    [.setPrsProcessIdOfThisAndSubsequentOccasionsInPeriod pidAssociatedWithThisPscchDuration,
     .initialTransmission] else []) ++ [.processGrantWithSlPrsTransmissionInformation]

/-! ## TX resource (re-)selection check (5.22.1.2) -/

/-- The conditions that trigger the TX resource (re-)selection (each one is an
observation of the MAC entity). -/
structure SlReselCtx where
  /-- PSCCH duration(s) and 2nd stage SCI of all transmissions of a MAC PDU of any
  selected grant are not in SL DRX Active time of the destination. -/
  notInActiveTime : Bool := false
  /-- `SL_RESOURCE_RESELECTION_COUNTER = 0` and the draw made when it was 1 is above
  `sl-ProbResourceKeep`. -/
  counterZeroNoKeep : Bool := false
  poolReconfigured : Bool := false
  noSelectedGrant : Bool := false
  /-- Neither transmission nor retransmission on any resource of the selected grant
  during the last second. -/
  nothingSentLastSecond : Bool := false
  /-- `sl-ReselectAfter` is configured and reached (see `slReselectAfterReached`). -/
  reselectAfterReached : Bool := false
  /-- The grant cannot accommodate an RLC SDU with the maximum MCS and the UE selects
  not to segment (NOTE 1: segmentation versus reselection is left to the UE). -/
  cannotFitSdu : Bool := false
  /-- The grant cannot fulfil the remaining PDB / SL-PRS delay budget and the MAC entity
  selects not to perform the transmission (NOTE 2). -/
  pdbNotMet : Bool := false
  /-- Single carrier: Sidelink consistent LBT failure in some RB set of the selected pool
  that spans multiple RB sets. -/
  lbtSomeRbSets : Bool := false
  /-- A MAC PDU is not transmitted in any of the resources for it (multi-consecutive
  slots) due to Sidelink LBT failure. -/
  multiSlotLbtMiss : Bool := false
  deriving Repr

/-- Number of consecutive unused transmission opportunities, incremented by 1 when none
of the resources of the selected grant within a resource reservation interval is used. -/
def slUnusedCount (count : Nat) (anyUsed : Bool) : Nat := if anyUsed then 0 else count + 1

/-- `sl-ReselectAfter` is configured and the number of consecutive unused transmission
opportunities is equal to it. -/
def slReselectAfterReached (cfg : Option Nat) (count : Nat) : Bool :=
  match cfg with
  | some n => decide (count = n)
  | none => false

/-- The TX resource (re-)selection is triggered. -/
def slReselectionTriggered (c : SlReselCtx) : Bool :=
  c.notInActiveTime || c.counterZeroNoKeep || c.poolReconfigured || c.noSelectedGrant
    || c.nothingSentLastSecond || c.reselectAfterReached || c.cannotFitSdu || c.pdbNotMet
    || c.lbtSomeRbSets || c.multiSlotLbtMiss

/-- Actions after the check. -/
inductive SlReselAction where
  | triggerCarrierReselection
  | clearSelectedGrant
  | triggerResourceReselection
  deriving Repr, DecidableEq

/-- Result of the check: with multiple carriers the TX carrier (re-)selection is
triggered first; the selected grant of the Sidelink process is cleared and the TX
resource (re-)selection is triggered. -/
def slReselectionActions (multiCarrier : Bool) (c : SlReselCtx) : List SlReselAction :=
  if slReselectionTriggered c then
    (if multiCarrier then [.triggerCarrierReselection] else [])
      ++ [.clearSelectedGrant, .triggerResourceReselection]
  else []

theorem slReselectionActions_clears (multi : Bool) (c : SlReselCtx)
    (h : slReselectionTriggered c = true) :
    SlReselAction.clearSelectedGrant ∈ slReselectionActions multi c := by
  unfold slReselectionActions; simp [h]

theorem slReselectionActions_none (multi : Bool) (c : SlReselCtx)
    (h : slReselectionTriggered c = false) : slReselectionActions multi c = [] := by
  unfold slReselectionActions; simp [h]

/-- No condition: no reselection. -/
theorem slReselection_default : slReselectionTriggered {} = false := rfl

/-! ## Re-evaluation and pre-emption (5.22.1.2a) -/

/-- A resource that the physical layer indicates for re-evaluation or pre-emption is removed
from the selected grant. -/
def slRemoveResource (opps : List SlOpp) (removed : SlOpp) : List SlOpp := opps.erase removed

/-- The removed resource is replaced by the resource selected for it. The replacement has to be
chosen among the resources `available` that the physical layer indicates; if it is not, the
removed resource is not replaced (the choice violates the precondition). -/
def slReplace (opps : List SlOpp) (removed repl : SlOpp) (available : List SlOpp) : List SlOpp :=
  if removed ∈ opps then
    slRemoveResource opps removed ++ (if repl ∈ available then [repl] else [])
  else opps

/-- A resource of the selected grant that the physical layer indicates for re-evaluation
(`indicated`) and that no prior SCI has identified (`priorSci`) is removed and replaced by the
selected resource; otherwise the grant is unchanged (clause 5.22.1.2). -/
@[req "REQ-38321-5.22.1.2-006"]
def slReevaluate (indicated priorSci : Bool) (opps : List SlOpp) (removed repl : SlOpp)
    (available : List SlOpp) : List SlOpp :=
  if indicated && !priorSci then slReplace opps removed repl available else opps

/-- Replacing one resource by an available one keeps the number of resources of the grant. -/
theorem slReplace_length (opps : List SlOpp) (removed repl : SlOpp) (available : List SlOpp)
    (h : repl ∈ available) : (slReplace opps removed repl available).length = opps.length := by
  by_cases hm : removed ∈ opps
  · have : 0 < opps.length := List.length_pos_of_mem hm
    simp [slReplace, slRemoveResource, hm, h, List.length_erase_of_mem hm]
    omega
  · simp [slReplace, hm]

/-- The replaced resource is no longer in the grant when the replacement differs. -/
theorem slReplace_removed (opps : List SlOpp) (removed repl : SlOpp) (available : List SlOpp)
    (hn : opps.Nodup) (hm : removed ∈ opps) (hne : repl ≠ removed) :
    removed ∉ slReplace opps removed repl available := by
  unfold slReplace slRemoveResource
  rw [ite_eq_left hm]
  intro h
  rcases List.mem_append.mp h with h | h
  · exact (List.Nodup.not_mem_erase hn) h
  · split at h
    · exact hne (List.mem_singleton.mp h).symm
    · exact absurd h (List.not_mem_nil)

/-! ## Resource pool selection (5.22.1.1) and carrier selection (5.22.1.11) -/

/-- Kind of a resource pool. -/
inductive SlPoolKind where
  | disc
  | a2x (services : List SlService)
  | normal
  | dedicatedPrs
  deriving Repr, DecidableEq

structure SlPool where
  id : Nat
  kind : SlPoolKind := .normal
  /-- PSFCH resources are configured in the pool. -/
  psfch : Bool := false
  /-- The pool allows SL-PRS transmission. -/
  prsAllowed : Bool := false
  /-- Sidelink consistent LBT failure is detected and not cancelled in all RB sets. -/
  allRbSetsLbtFailed : Bool := false
  deriving Repr

/-- What the data to transmit requires of the pool. -/
structure SlPoolNeed where
  service : SlService := .comm
  harqFeedback : Bool := false
  prsPending : Bool := false
  /-- `sl-BWP-DiscPoolConfig` or `sl-BWP-DiscPoolConfigCommon` is configured. -/
  discConfigured : Bool := false
  /-- `sl-BWP-PoolConfigA2X` or `sl-BWP-PoolConfigCommonA2X` is configured. -/
  a2xConfigured : Bool := false
  deriving Repr

/-- The pools among which the MAC entity may select (single carrier, NR sidelink
communication and discovery), without the pools in which all RB sets had a Sidelink
consistent LBT failure. For NR sidelink communication the discovery, A2X and Dedicated SL-PRS
pools are excluded, and only pools with PSFCH resources remain with HARQ feedback. -/
@[req "REQ-38321-5.22.1.11-011" "REQ-38321-5.22.1.11-012"]
def slPoolCandidates (need : SlPoolNeed) (pools : List SlPool) : List SlPool :=
  let notDedicated := pools.filter fun (p : SlPool) => p.kind != SlPoolKind.dedicatedPrs
  let plain := pools.filter fun (p : SlPool) => p.kind == SlPoolKind.normal
  let base :=
    match need.service with
    | .discovery =>
      if need.discConfigured then pools.filter (fun (p : SlPool) => p.kind == SlPoolKind.disc) else notDedicated
    | .a2xBrid | .a2xDaa =>
      if need.a2xConfigured then
        let sel := pools.filter fun (p : SlPool) =>
          match p.kind with | .a2x l => decide (need.service ∈ l ∨ SlService.a2xBrid ∈ l ∧ SlService.a2xDaa ∈ l) | _ => false
        if sel.isEmpty then plain else sel
      else pools.filter fun (p : SlPool) => p.kind != SlPoolKind.disc && p.kind != SlPoolKind.dedicatedPrs
    | .comm =>
      if need.harqFeedback then plain.filter (fun (p : SlPool) => p.psfch)
      else if need.prsPending then plain.filter (fun (p : SlPool) => p.prsAllowed)
      else plain
  base.filter fun (p : SlPool) => !p.allRbSetsLbtFailed

/-- A pool selected for data with HARQ feedback enabled has PSFCH resources. -/
theorem slPoolCandidates_psfch (need : SlPoolNeed) (pools : List SlPool) (p : SlPool)
    (hs : need.service = .comm) (hh : need.harqFeedback = true)
    (hp : p ∈ slPoolCandidates need pools) : p.psfch = true := by
  unfold slPoolCandidates at hp
  simp only [hs, hh, ite_true] at hp
  have := (List.mem_filter.mp hp).1
  exact (List.mem_filter.mp this).2

/-- Pools in which every RB set had a Sidelink consistent LBT failure are not selected. -/
theorem slPoolCandidates_not_failed (need : SlPoolNeed) (pools : List SlPool) (p : SlPool)
    (hp : p ∈ slPoolCandidates need pools) : p.allRbSetsLbtFailed = false := by
  unfold slPoolCandidates at hp
  have := (List.mem_filter.mp hp).2
  simpa using this

/-- Pick a pool among the candidates (which one is left to the UE). -/
def slSelectPool (oracle : Nat) (need : SlPoolNeed) (pools : List SlPool) : Option SlPool :=
  let c := slPoolCandidates need pools
  if h : c.length = 0 then none else some (c[oracle % c.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h)))

theorem slSelectPool_mem (oracle : Nat) (need : SlPoolNeed) (pools : List SlPool) (p : SlPool)
    (h : slSelectPool oracle need pools = some p) : p ∈ slPoolCandidates need pools := by
  unfold slSelectPool at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    exact List.getElem_mem _

/-- Pools for the transmission of a Sidelink CSI Reporting MAC CE, an Inter-UE
Coordination Request or Information MAC CE or a Sidelink DRX Command MAC CE: any pool
except the discovery, A2X and Dedicated SL-PRS pools. -/
@[req "REQ-38321-5.22.1.11-004" "REQ-38321-5.22.1.11-008" "REQ-38321-5.22.1.11-013"]
def slCePoolCandidates (pools : List SlPool) : List SlPool :=
  pools.filter fun (p : SlPool) => p.kind == SlPoolKind.normal

/-- A carrier with its effective CBR. -/
structure SlCarrier where
  id : Nat
  cbr : Nat
  deriving Repr, DecidableEq

/-- The CBR of a carrier: the one measured by the lower layers if available, otherwise the
one of `sl-DefaultTxConfigIndex`. -/
@[req "REQ-38321-5.22.1.11-001"]
def slEffectiveCbr (measured : Option Nat) (dflt : Nat) : Nat := measured.getD dflt

/-- Candidate carriers for TX carrier (re-)selection of a logical channel: those whose CBR is
below `sl-threshCBR-FreqReselection` of the priority of the channel. -/
def slCandidateCarriers (threshReselection : Nat) (cs : List SlCarrier) : List SlCarrier :=
  cs.filter fun c => decide (c.cbr < threshReselection)

theorem slCandidates_below_threshold (t : Nat) (cs : List SlCarrier) (c : SlCarrier)
    (h : c ∈ slCandidateCarriers t cs) : c.cbr < t := by
  have := (List.mem_filter.mp h).2
  simpa using this

/-- Carriers kept when a selected grant exists: CBR below `sl-threshCBR-FreqKeeping`. -/
def slKeptCarriers (threshKeeping : Nat) (cs : List SlCarrier) : List SlCarrier :=
  cs.filter fun c => decide (c.cbr < threshKeeping)

/-- Carriers are selected among the candidates in increasing order of CBR, from the
lowest CBR (how many carriers are selected depends on the UE capability: `n`). -/
def slOrderByCbr (cs : List SlCarrier) : List SlCarrier :=
  cs.mergeSort fun a b => decide (a.cbr ≤ b.cbr)

def slSelectCarriers (n threshReselection : Nat) (cs : List SlCarrier) : List SlCarrier :=
  (slOrderByCbr (slCandidateCarriers threshReselection cs)).take n

theorem slOrderByCbr_sorted (cs : List SlCarrier) :
    (slOrderByCbr cs).Pairwise (fun a b => a.cbr ≤ b.cbr) := by
  have := List.pairwise_mergeSort (le := fun a b : SlCarrier => decide (a.cbr ≤ b.cbr))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) cs
  simpa [slOrderByCbr] using this

theorem slSelectCarriers_below (n t : Nat) (cs : List SlCarrier) (c : SlCarrier)
    (h : c ∈ slSelectCarriers n t cs) : c.cbr < t := by
  unfold slSelectCarriers at h
  have h1 := List.mem_of_mem_take h
  unfold slOrderByCbr at h1
  have h2 := (List.mem_mergeSort.mp h1)
  exact slCandidates_below_threshold t cs c h2

/-- Sidelink MAC CEs whose carrier is fixed by the procedure that triggered them. -/
inductive SlCarrierCe where
  /-- Sidelink CSI Reporting MAC CE. -/
  | csiReport
  /-- Inter-UE Coordination Information MAC CE answering a request. -/
  | iucInfoOnRequest
  /-- Inter-UE Coordination Information MAC CE triggered by condition. -/
  | iucInfoByCondition
  /-- Inter-UE Coordination Request MAC CE. -/
  | iucRequest
  deriving Repr, DecidableEq

/-- The carriers known when such a MAC CE is transmitted. -/
structure SlCeCarriers where
  /-- Carrier on which the SL-CSI Request was received. -/
  csiRequestReceived : Nat := 0
  /-- Carrier on which the Inter-UE Coordination Request was received. -/
  iucRequestReceived : Nat := 0
  /-- Carrier on which the IUC resource set(s) are located. -/
  resourceSetLocated : Nat := 0
  /-- Carrier where the IUC resource set(s) are required. -/
  resourceSetRequired : Nat := 0
  deriving Repr

/-- The carrier selected for the transmission of the MAC CE. -/
@[req "REQ-38321-5.22.1.11-003" "REQ-38321-5.22.1.11-005" "REQ-38321-5.22.1.11-006"
  "REQ-38321-5.22.1.11-007"]
def slCeCarrier (c : SlCeCarriers) : SlCarrierCe → Nat
  | .csiReport => c.csiRequestReceived
  | .iucInfoOnRequest => c.iucRequestReceived
  | .iucInfoByCondition => c.resourceSetLocated
  | .iucRequest => c.resourceSetRequired

end FiveGLean.TS38321
