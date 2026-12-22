/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.RandomAccess
import FiveGLean.TS38321.RaProcedure

/-!
# TS 38.133 clauses 6.2.2, 6.2.2A, 6.2.2C, 6.2C.2, 6.2D.2 and 6.2E.2: random access

The requirements of these clauses describe what a UE must do at each event of a 4-step or 2-step
random access. They are modelled as reaction functions from an event to an action. The same
reaction applies to licensed spectrum (6.2.2), to a carrier with CCA (6.2.2A) and to satellite
access (6.2C.2). On a CCA carrier every transmission is conditioned on the success of the uplink
CCA, given by the input `ulOk`, which is always `true` on licensed spectrum and for NTN.

RA type selection, carrier selection, PRACH power and the RA problem counter are those of
TS 38.321 and TS 38.213 and are reused from their models. Random choices are draws passed as
inputs.
-/

namespace FiveGLean.TS38133.RandomAccess

open FiveGLean.TS38321

/-! ## RA type, carrier and power -/

/-- RA type selected at initiation, as in TS 38.321 clause 5.1.1 (licensed and CCA). -/
@[req "REQ-38133-6.2.2.2-001" "REQ-38133-6.2.2.3-001" "REQ-38133-6.2.2A.2-001"
  "REQ-38133-6.2.2A.3-001"]
def raTypeAtInit : RaTrigger → RoType → RaInitFacts → RaType := initialRaType

/-- RA type selected at initiation on satellite access. -/
@[req "REQ-38133-6.2C.2.2-001" "REQ-38133-6.2C.2.3-001"]
def raTypeAtInitNtn : RaTrigger → RoType → RaInitFacts → RaType := initialRaType

/-- RO type for SBFD operation, as in TS 38.321 clause 5.1. -/
@[req "REQ-38133-6.2.2.2.1.1-003" "REQ-38133-6.2.2.2.2.1-003"]
def roTypeAtInit : RaTrigger → RaInitFacts → RoType := initialRoType

/-- PRACH transmit power from the formula of TS 38.213 clause 7.4. -/
@[req "REQ-38133-6.2.2.2-002" "REQ-38133-6.2.2A.2-002" "REQ-38133-6.2C.2.2-002"]
def prachTxPower : Int → Int → Int → Int → Int → Int → Int :=
  TS38213.RandomAccess.prachPower

/-- MsgA PRACH power (the MsgA PUSCH power follows TS 38.213 clause 7.1.1). -/
@[req "REQ-38133-6.2.2.3-002" "REQ-38133-6.2.2A.3-002" "REQ-38133-6.2C.2.3-002"]
def msgAPrachTxPower : Int → Int → Int → Int → Int → Int → Int :=
  TS38213.RandomAccess.prachPower

/-- Frequency range or access type of the cell. -/
inductive PowerClass | fr1 | fr2 | fr1Ntn
  deriving DecidableEq, Repr

/-- A table (or clause) of TS 38.101 that states a power accuracy. -/
structure PowerRef where
  spec : String
  item : String
  deriving DecidableEq, Repr

/-- Accuracy of the absolute power of the first preamble. -/
def absolutePowerRef : PowerClass → PowerRef
  | .fr1 => ⟨"38.101-1", "table 6.3.4.2-1"⟩
  | .fr2 => ⟨"38.101-2", "table 6.3.4.2-1"⟩
  | .fr1Ntn => ⟨"38.101-1", "table 6.3.4.2-1"⟩

/-- Accuracy of the relative power of additional preambles. -/
def relativePowerRef : PowerClass → PowerRef
  | .fr1 => ⟨"38.101-1", "table 6.3.4.3-1"⟩
  | .fr2 => ⟨"38.101-2", "clause 6.3.4.3"⟩
  | .fr1Ntn => ⟨"38.101-1", "table 6.3.4.3-1"⟩

@[req "REQ-38133-6.2.2.2-003" "REQ-38133-6.2.2.3-003" "REQ-38133-6.2.2A.2-003"
  "REQ-38133-6.2.2A.3-003"]
theorem absolutePowerRef_fr1 : absolutePowerRef .fr1 = ⟨"38.101-1", "table 6.3.4.2-1"⟩ := rfl

@[req "REQ-38133-6.2C.2.2-003" "REQ-38133-6.2C.2.3-003"]
theorem absolutePowerRef_ntn : absolutePowerRef .fr1Ntn = ⟨"38.101-1", "table 6.3.4.2-1"⟩ := rfl

@[req "REQ-38133-6.2.2.2-004" "REQ-38133-6.2.2.3-004" "REQ-38133-6.2.2A.2-004"
  "REQ-38133-6.2.2A.3-004"]
theorem relativePowerRef_fr1 : relativePowerRef .fr1 = ⟨"38.101-1", "table 6.3.4.3-1"⟩ := rfl

@[req "REQ-38133-6.2C.2.2-004" "REQ-38133-6.2C.2.3-004"]
theorem relativePowerRef_ntn : relativePowerRef .fr1Ntn = ⟨"38.101-1", "table 6.3.4.3-1"⟩ := rfl

/-- A Random Access problem is indicated when the preamble counter reaches
`preambleTransMax + 1`. -/
def raProblem (counter transMax : Nat) : Bool := counter = transMax + 1

@[req "REQ-38133-6.2.2.2-005" "REQ-38133-6.2.2.3-006" "REQ-38133-6.2.2A.2-005"
  "REQ-38133-6.2.2A.3-006"]
theorem raProblem_at_max (transMax : Nat) : raProblem (transMax + 1) transMax = true := by
  simp [raProblem]

@[req "REQ-38133-6.2C.2.2-005" "REQ-38133-6.2C.2.3-006"]
theorem raProblem_not_before (transMax c : Nat) (h : c < transMax + 1) :
    raProblem c transMax = false := by
  simp [raProblem, Nat.ne_of_lt h]

/-- After the MsgA counter exceeds `msgA-TransMax`, the UE goes on with 4-step RA. -/
def msgAFallback (counter : Nat) (msgATransMax : Option Nat) : Bool :=
  match msgATransMax with
  | some m => counter = m + 1
  | none => false

@[req "REQ-38133-6.2.2.3-005" "REQ-38133-6.2C.2.3-005" "REQ-38133-6.2.2A.3.1.1-008"
  "REQ-38133-6.2.2A.3.2.1-006"]
theorem msgAFallback_at (m : Nat) : msgAFallback (m + 1) (some m) = true := by
  simp [msgAFallback]

@[req "REQ-38133-6.2.2A.3-005"]
theorem msgAFallback_unconfigured (c : Nat) : msgAFallback c none = false := rfl

/-- On a supplementary uplink cell the preamble goes on SUL when the DL RSRP is below
`rsrp-ThresholdSSB-SUL`, using the SUL RACH configuration. -/
def preambleCarrier (f : RaInitFacts) : RaCarrier := (selectCarrier f).1

@[req "REQ-38133-6.2.2.2.3-001" "REQ-38133-6.2.2.2.3-002" "REQ-38133-6.2.2.3.3-001"
  "REQ-38133-6.2.2.3.3-002"]
theorem preambleCarrier_sul (f : RaInitFacts) (hs : f.signalledCarrier = none)
    (hc : f.sulConfigured = true) (hr : f.rsrpBelowSulThreshold = true) :
    preambleCarrier f = .sul := by
  simp [preambleCarrier, selectCarrier, selectSulCarrier, hs, hc, hr]

/-! ## Preamble and PRACH occasion selection -/

/-- Uniform choice among the elements of a list, driven by the draw `u`. -/
def pick {α : Type} (l : List α) (u : Nat) : Option α := l[u % l.length]?

theorem pick_mem {α : Type} {l : List α} {u : Nat} {x : α} (h : pick l u = some x) : x ∈ l :=
  List.mem_of_getElem? h

/-- Each element is obtained by exactly one draw below the length of the list. -/
theorem pick_index {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    pick l i = some l[i] := by
  simp [pick, Nat.mod_eq_of_lt h]

/-- Candidate reference signals: those above the threshold (SS-RSRP or CSI-RSRP). -/
def aboveThreshold (rs : List (Nat × Int)) (threshold : Int) : List Nat :=
  (rs.filter fun p => threshold < p.2).map Prod.fst

theorem aboveThreshold_gt (rs : List (Nat × Int)) (t : Int) (i : Nat)
    (h : i ∈ aboveThreshold rs t) : ∃ p ∈ rs, p.1 = i ∧ t < p.2 := by
  simp only [aboveThreshold, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨p, ⟨hp, ht⟩, hi⟩ := h
  exact ⟨p, hp, hi, ht⟩

/-- Contention-based preamble among those associated with the selected SSB. -/
@[req "REQ-38133-6.2.2.2.1.1-001" "REQ-38133-6.2.2A.2.1.1-001" "REQ-38133-6.2C.2.2.1.1-001"
  "REQ-38133-6.2.2.3.1.1-001"]
def cbPreamble (associated : List Nat) (u : Nat) : Option Nat := pick associated u

@[req "REQ-38133-6.2.2A.3.1.1-001" "REQ-38133-6.2C.2.3.1.1-001"]
theorem cbPreamble_mem (l : List Nat) (u p : Nat) (h : cbPreamble l u = some p) : p ∈ l :=
  pick_mem h

/-- A PRACH occasion: a time index and a frequency index. -/
structure Ro where
  time : Nat
  freq : Nat
  deriving DecidableEq, Repr

/-- Earliest time among the permitted occasions not before `now`. -/
def nextTime (ros : List Ro) (now : Nat) : Option Nat :=
  ((ros.filter fun o => now ≤ o.time).map Ro.time).min?

/-- The permitted occasions that are next in time. -/
def nextOccasions (ros : List Ro) (now : Nat) : List Ro :=
  ros.filter fun o => nextTime ros now = some o.time

/-- Occasion used: a uniform draw among the next permitted ones (different subcarriers). -/
@[req "REQ-38133-6.2.2.2.1.1-002" "REQ-38133-6.2.2A.2.1.1-002" "REQ-38133-6.2C.2.2.1.1-002"]
def cbOccasion (ros : List Ro) (mask : Ro → Bool) (now u : Nat) : Option Ro :=
  pick (nextOccasions (ros.filter mask) now) u

theorem cbOccasion_permitted (ros : List Ro) (mask : Ro → Bool) (now u : Nat) (o : Ro)
    (h : cbOccasion ros mask now u = some o) : o ∈ ros ∧ mask o = true := by
  have h' := pick_mem h
  simp only [nextOccasions, List.mem_filter] at h'
  exact h'.1

/-- Mask of MsgA: `msgA-SSB-SharedRO-MaskIndex` first, else `ra-ssb-OccasionMaskIndex`. -/
def msgAMask (sharedRo raSsb : Option (Ro → Bool)) : Ro → Bool :=
  match sharedRo, raSsb with
  | some m, _ => m
  | none, some m => m
  | none, none => fun _ => true

@[req "REQ-38133-6.2.2.3.1.1-002" "REQ-38133-6.2.2A.3.1.1-002" "REQ-38133-6.2C.2.3.1.1-002"]
theorem msgAMask_shared_first (m : Ro → Bool) (other : Option (Ro → Bool)) :
    msgAMask (some m) other = m := by
  cases other <;> rfl

/-- MsgA preamble and occasion: independent uniform draws. -/
@[req "REQ-38133-6.2.2.3.1.1-003" "REQ-38133-6.2.2A.3.1.1-003" "REQ-38133-6.2C.2.3.1.1-003"]
def msgAChoice (preambles : List Nat) (ros : List Ro) (now u v : Nat) :
    Option Nat × Option Ro :=
  (pick preambles u, pick (nextOccasions ros now) v)

/-- The PUSCH occasion and DMRS resource of MsgA follow from the PRACH occasion and preamble
index (TS 38.213 clause 8.1A). -/
@[req "REQ-38133-6.2.2.3.1.1-004" "REQ-38133-6.2.2A.3.1.1-004" "REQ-38133-6.2C.2.3.1.1-004"
  "REQ-38133-6.2.2.3.2.1-002"]
def msgAPusch {α : Type} (mapping : Ro → Nat → α) (o : Ro) (preamble : Nat) : α :=
  mapping o preamble

@[req "REQ-38133-6.2.2A.3.2.1-002" "REQ-38133-6.2C.2.3.2.1-002"]
theorem msgAPusch_determined {α : Type} (m : Ro → Nat → α) (o : Ro) (p : Nat) :
    msgAPusch m o p = m o p := rfl

/-- Contention-free preamble of the selected reference signal. -/
@[req "REQ-38133-6.2.2.2.2.1-001" "REQ-38133-6.2.2A.2.2.1-001" "REQ-38133-6.2C.2.2.2.1-001"
  "REQ-38133-6.2.2.3.2.1-001"]
def cfPreamble (assoc : List (Nat × Nat)) (rs : Nat) : Option Nat :=
  (assoc.find? fun p => p.1 = rs).map Prod.snd

@[req "REQ-38133-6.2.2A.3.2.1-001" "REQ-38133-6.2C.2.3.2.1-001"]
theorem cfPreamble_of_assoc (assoc : List (Nat × Nat)) (rs p : Nat)
    (h : cfPreamble assoc rs = some p) : (rs, p) ∈ assoc := by
  simp only [cfPreamble, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hq
  have he := List.find?_some hq
  simp only [decide_eq_true_eq] at he
  subst he
  exact hm

/-- Contention-free CSI-RS occasions are those of `ra-OccasionList`. -/
@[req "REQ-38133-6.2.2.2.2.1-002" "REQ-38133-6.2C.2.2.2.1-002"]
def cfCsiRsOccasion (raOccasionList : List Ro) (now u : Nat) : Option Ro :=
  pick (nextOccasions raOccasionList now) u

/-- Beam failure recovery: the selected SSB or CSI-RS gives the preamble and the occasion set. -/
@[req "REQ-38133-6.2.2.2.2.1-004" "REQ-38133-6.2.2A.2.2.1-002" "REQ-38133-6.2C.2.2.2.1-003"]
def bfrChoice (assoc : List (Nat × Nat)) (rs : Nat) (ros : List Ro) (now u : Nat) :
    Option Nat × Option Ro :=
  (cfPreamble assoc rs, pick (nextOccasions ros now) u)

/-! ## Reactions of the UE -/

/-- What the UE does. -/
inductive Action
  | stopRarAndSendMsg3
  | stopRarAndAwaitOtherSi
  | mayStopRar
  | reselectAfterBackoff
  | reselectNextOccasion
  | reselectNewPreambleAfterBackoff
  | retransmitMsg3
  | sendAck
  | stopMsgB
  | fallbackSendMsg3AndMonitor
  | fallbackSendMsg3
  | awaitUlOpportunity
  deriving DecidableEq, Repr

/-- A transmission needs a successful uplink CCA. -/
def onUl (ulOk : Bool) (a : Action) : Action := if ulOk then a else .awaitUlOpportunity

/-- Events of 4-step contention-based random access. -/
inductive Cbra
  | rarMatch
  | rarAllMismatch
  | noRarInWindow
  | msg3RetxGrant
  | crSuccess
  | crMismatch (identityMatchesCcchSdu : Bool)
  | crTimerExpiry
  deriving DecidableEq, Repr

/-- Reaction of 4-step contention-based random access. -/
def cbra (ulOk : Bool) : Cbra → Option Action
  | .rarMatch => some .stopRarAndSendMsg3
  | .rarAllMismatch => some (onUl ulOk .reselectAfterBackoff)
  | .noRarInWindow => some (onUl ulOk .reselectAfterBackoff)
  | .msg3RetxGrant => some (onUl ulOk .retransmitMsg3)
  | .crSuccess => some (onUl ulOk .sendAck)
  | .crMismatch false => some (onUl ulOk .reselectAfterBackoff)
  | .crMismatch true => none
  | .crTimerExpiry => some .reselectNewPreambleAfterBackoff

@[req "REQ-38133-6.2.2.2.1.2-001" "REQ-38133-6.2.2A.2.1.2-001" "REQ-38133-6.2C.2.2.1.2-001"]
theorem cbra_rar_match (ulOk : Bool) : cbra ulOk .rarMatch = some .stopRarAndSendMsg3 := rfl

@[req "REQ-38133-6.2.2.2.1.2-002" "REQ-38133-6.2.2A.2.1.2-002" "REQ-38133-6.2C.2.2.1.2-002"]
theorem cbra_rar_mismatch : cbra true .rarAllMismatch = some .reselectAfterBackoff := rfl

@[req "REQ-38133-6.2.2.2.1.3-001" "REQ-38133-6.2.2A.2.1.3-001" "REQ-38133-6.2C.2.2.1.3-001"]
theorem cbra_no_rar (ulOk : Bool) :
    cbra ulOk .noRarInWindow = some (onUl ulOk .reselectAfterBackoff) := rfl

@[req "REQ-38133-6.2.2.2.1.4-001" "REQ-38133-6.2.2A.2.1.4-001" "REQ-38133-6.2C.2.2.1.4-001"]
theorem cbra_msg3_retx (ulOk : Bool) :
    cbra ulOk .msg3RetxGrant = some (onUl ulOk .retransmitMsg3) := rfl

@[req "REQ-38133-6.2.2.2.1.5-001" "REQ-38133-6.2.2A.2.1.5-001" "REQ-38133-6.2C.2.2.1.5-001"]
theorem cbra_cr_success (ulOk : Bool) : cbra ulOk .crSuccess = some (onUl ulOk .sendAck) := rfl

@[req "REQ-38133-6.2.2.2.1.5-002" "REQ-38133-6.2.2A.2.1.5-002" "REQ-38133-6.2C.2.2.1.5-002"]
theorem cbra_cr_failure :
    cbra true (.crMismatch false) = some .reselectAfterBackoff ∧
      cbra true (.crMismatch true) = none := ⟨rfl, rfl⟩

@[req "REQ-38133-6.2.2.2.1.6-001" "REQ-38133-6.2.2A.2.1.6-001" "REQ-38133-6.2C.2.2.1.6-001"]
theorem cbra_cr_timer (ulOk : Bool) :
    cbra ulOk .crTimerExpiry = some .reselectNewPreambleAfterBackoff := rfl

/-- Events of 4-step contention-free random access. -/
inductive Cfra
  | rarMatch (siRequest : Bool) (onlyRapid : Bool)
  | bfrPdcchCRnti
  | rarAllMismatch
  | noResponse
  deriving DecidableEq, Repr

/-- Reaction of 4-step contention-free random access. -/
def cfra (ulOk : Bool) : Cfra → Option Action
  | .rarMatch false _ => some .mayStopRar
  | .rarMatch true true => some .stopRarAndAwaitOtherSi
  | .rarMatch true false => none
  | .bfrPdcchCRnti => some .mayStopRar
  | .rarAllMismatch => some (onUl ulOk .reselectNextOccasion)
  | .noResponse => some (onUl ulOk .reselectNextOccasion)

@[req "REQ-38133-6.2.2.2.2.2-001" "REQ-38133-6.2.2A.2.2.2-001" "REQ-38133-6.2C.2.2.2.2-001"]
theorem cfra_rar_match (ulOk o : Bool) : cfra ulOk (.rarMatch false o) = some .mayStopRar := rfl

@[req "REQ-38133-6.2.2.2.2.2-002" "REQ-38133-6.2.2A.2.2.2-002" "REQ-38133-6.2C.2.2.2.2-002"]
theorem cfra_si_request (ulOk : Bool) :
    cfra ulOk (.rarMatch true true) = some .stopRarAndAwaitOtherSi := rfl

@[req "REQ-38133-6.2.2.2.2.2-003" "REQ-38133-6.2.2A.2.2.2-003" "REQ-38133-6.2C.2.2.2.2-003"]
theorem cfra_bfr_pdcch (ulOk : Bool) : cfra ulOk .bfrPdcchCRnti = some .mayStopRar := rfl

@[req "REQ-38133-6.2.2.2.2.2-004" "REQ-38133-6.2.2A.2.2.2-004" "REQ-38133-6.2C.2.2.2.2-004"]
theorem cfra_rar_mismatch : cfra true .rarAllMismatch = some .reselectNextOccasion := rfl

@[req "REQ-38133-6.2.2.2.2.3-001" "REQ-38133-6.2.2A.2.2.3-001" "REQ-38133-6.2C.2.2.2.3-001"]
theorem cfra_no_response (ulOk : Bool) :
    cfra ulOk .noResponse = some (onUl ulOk .reselectNextOccasion) := rfl

/-- Events of 2-step random access. -/
inductive MsgB
  | successRar
  | fallbackRar
  | unsuccessful
  | allRapidMismatch
  | noResponse (consideredSuccessful : Bool)
  | contentionResolved
  deriving DecidableEq, Repr

/-- Reaction of 2-step contention-based random access. -/
def msgACbra (ulOk : Bool) : MsgB → Option Action
  | .successRar => some .stopMsgB
  | .contentionResolved => some (onUl ulOk .sendAck)
  | .fallbackRar => some (onUl ulOk .fallbackSendMsg3AndMonitor)
  | .unsuccessful => some (onUl ulOk .reselectAfterBackoff)
  | .allRapidMismatch => some (onUl ulOk .reselectAfterBackoff)
  | .noResponse false => some (onUl ulOk .reselectAfterBackoff)
  | .noResponse true => none

@[req "REQ-38133-6.2.2.3.1.2-001" "REQ-38133-6.2.2A.3.1.2-001" "REQ-38133-6.2C.2.3.1.2-001"]
theorem msgACbra_success (ulOk : Bool) : msgACbra ulOk .successRar = some .stopMsgB := rfl

@[req "REQ-38133-6.2.2.3.1.2-002" "REQ-38133-6.2.2A.3.1.2-002" "REQ-38133-6.2C.2.3.1.2-002"]
theorem msgACbra_ack (ulOk : Bool) :
    msgACbra ulOk .contentionResolved = some (onUl ulOk .sendAck) := rfl

@[req "REQ-38133-6.2.2.3.1.2-003" "REQ-38133-6.2.2A.3.1.2-003" "REQ-38133-6.2C.2.3.1.2-003"]
theorem msgACbra_fallback (ulOk : Bool) :
    msgACbra ulOk .fallbackRar = some (onUl ulOk .fallbackSendMsg3AndMonitor) := rfl

@[req "REQ-38133-6.2.2.3.1.2-004" "REQ-38133-6.2.2A.3.1.2-004" "REQ-38133-6.2C.2.3.1.2-004"]
theorem msgACbra_unsuccessful :
    msgACbra true .unsuccessful = some .reselectAfterBackoff := rfl

@[req "REQ-38133-6.2.2.3.1.3-001" "REQ-38133-6.2.2A.3.1.3-001" "REQ-38133-6.2C.2.3.1.3-001"]
theorem msgACbra_no_response :
    msgACbra true (.noResponse false) = some .reselectAfterBackoff ∧
      msgACbra true (.noResponse true) = none := ⟨rfl, rfl⟩

/-- Reaction of 2-step contention-free random access. -/
def msgACfra (ulOk : Bool) : MsgB → Option Action
  | .successRar => some .mayStopRar
  | .fallbackRar => some (onUl ulOk .fallbackSendMsg3)
  | .allRapidMismatch => some (onUl ulOk .reselectNextOccasion)
  | .noResponse false => some (onUl ulOk .reselectNextOccasion)
  | .noResponse true => none
  | .unsuccessful => none
  | .contentionResolved => none

@[req "REQ-38133-6.2.2.3.2.2-001" "REQ-38133-6.2.2A.3.2.2-001" "REQ-38133-6.2C.2.3.2.2-001"]
theorem msgACfra_success (ulOk : Bool) : msgACfra ulOk .successRar = some .mayStopRar := rfl

@[req "REQ-38133-6.2.2.3.2.2-002" "REQ-38133-6.2.2A.3.2.2-002" "REQ-38133-6.2C.2.3.2.2-002"]
theorem msgACfra_fallback (ulOk : Bool) :
    msgACfra ulOk .fallbackRar = some (onUl ulOk .fallbackSendMsg3) := rfl

@[req "REQ-38133-6.2.2.3.2.2-003" "REQ-38133-6.2.2A.3.2.2-003" "REQ-38133-6.2C.2.3.2.2-003"]
theorem msgACfra_mismatch :
    msgACfra true .allRapidMismatch = some .reselectNextOccasion := rfl

@[req "REQ-38133-6.2.2.3.2.3-001" "REQ-38133-6.2.2A.3.2.3-001" "REQ-38133-6.2C.2.3.2.3-001"]
theorem msgACfra_no_response :
    msgACfra true (.noResponse false) = some .reselectNextOccasion := rfl

/-! ## Uplink CCA failure (clause 6.2.2A) -/

/-- Outcome of an uplink CCA failure of a preamble or MsgA transmission. -/
structure LbtOutcome where
  counter : Nat
  reselect : Bool
  cancelMsgAPusch : Bool
  deriving DecidableEq, Repr

/-- `recovery` is true when `lbt-FailureRecoveryConfig` is configured and the UE is capable of
`ul-LBT-FailureDetectionRecovery`: then the counter is not touched and the resource selection
is repeated. Otherwise the counter is incremented and the selection repeated while it stays
below `preambleTransMax + 1`. -/
def lbtFailure (recovery msgA : Bool) (counter transMax : Nat) : LbtOutcome :=
  if recovery then ⟨counter, true, msgA⟩
  else ⟨counter + 1, counter + 1 < transMax + 1, msgA⟩

@[req "REQ-38133-6.2.2A.2.1.1-003" "REQ-38133-6.2.2A.2.2.1-003"]
theorem lbtFailure_recovery (c m : Nat) :
    lbtFailure true false c m = ⟨c, true, false⟩ := rfl

@[req "REQ-38133-6.2.2A.2.1.1-004" "REQ-38133-6.2.2A.2.2.1-004"]
theorem lbtFailure_count (c m : Nat) :
    (lbtFailure false false c m).counter = c + 1 := rfl

@[req "REQ-38133-6.2.2A.2.1.1-005" "REQ-38133-6.2.2A.2.2.1-005"]
theorem lbtFailure_reselect (c m : Nat) :
    (lbtFailure false false c m).reselect = true ↔ c + 1 < m + 1 := by
  simp [lbtFailure]

@[req "REQ-38133-6.2.2A.3.1.1-005" "REQ-38133-6.2.2A.3.2.1-003"]
theorem lbtFailure_msgA_recovery (c m : Nat) :
    lbtFailure true true c m = ⟨c, true, true⟩ := rfl

@[req "REQ-38133-6.2.2A.3.1.1-006" "REQ-38133-6.2.2A.3.2.1-004"]
theorem lbtFailure_msgA_cancel (c m : Nat) :
    (lbtFailure false true c m).cancelMsgAPusch = true ∧
      (lbtFailure false true c m).counter = c + 1 := ⟨rfl, rfl⟩

@[req "REQ-38133-6.2.2A.3.1.1-007" "REQ-38133-6.2.2A.3.2.1-005"]
theorem lbtFailure_msgA_reselect (c m : Nat) :
    (lbtFailure false true c m).reselect = true ↔ c + 1 < m + 1 := by
  simp [lbtFailure]

/-! ## RedCap (clause 6.2E.2) -/

/-- Offsets in dB applied by a 1 Rx RedCap UE to the signalled thresholds. -/
structure RedCapThresholds where
  rsrpSsb : Int
  msgASsb : Int
  msgA : Int
  msg3 : Int
  deriving DecidableEq, Repr

def redCap1Rx (t : RedCapThresholds) : RedCapThresholds :=
  ⟨t.rsrpSsb + 1, t.msgASsb + 1, t.msgA + 1, t.msg3 - 1⟩

/-- An HD-FDD RedCap UE transmits on a PRACH resource only if it received an associated SSB
during the last `Tp = 160` ms. -/
def hdFddMayPrach (msSinceSsb : Option Nat) : Bool :=
  match msSinceSsb with
  | some t => t ≤ 160
  | none => false

@[req "REQ-38133-6.2E.2.2-001"]
theorem hdFddMayPrach_iff (s : Option Nat) :
    hdFddMayPrach s = true ↔ ∃ t, s = some t ∧ t ≤ 160 := by
  cases s <;> simp [hdFddMayPrach]

/-! ## FR1 only (clause 6.2D.2) -/

/-- The 6.2.2 requirements carried over by clause 6.2D.2 apply to FR1 UEs in NR SA only. -/
def d2Applies (fr1 nrSa : Bool) : Bool := fr1 && nrSa

@[req "REQ-38133-6.2D.2.2-001" "REQ-38133-6.2D.2.3-001"]
theorem d2Applies_iff (f s : Bool) : d2Applies f s = true ↔ f = true ∧ s = true := by
  simp [d2Applies]

/-! ## PDCCH-ordered RACH to an LTM candidate cell (clause 6.2.2C) -/

/-- `T_min-duration` in units of 0.1 ms. -/
def tMinDuration (insideActiveUlBwp : Bool) : Nat := if insideActiveUlBwp then 35 else 55

/-- Latest completion, in 0.1 ms after the PDCCH order: the later of
`T_min-duration + T_RO` and the first available occasion of TS 38.213. -/
@[req "REQ-38133-6.2.2C.2-001"]
def ltmRachDeadline (insideActiveUlBwp : Bool) (tRo firstAvailableRo : Nat) : Nat :=
  max (tMinDuration insideActiveUlBwp + tRo) firstAvailableRo

theorem ltmRachDeadline_ge_min (b : Bool) (t f : Nat) :
    tMinDuration b ≤ ltmRachDeadline b t f := by
  unfold ltmRachDeadline
  omega

/-- The first RACH occasion that does not collide with a measurement gap (or the RF retuning
around it). Colliding occasions are left to the implementation. -/
@[req "REQ-38133-6.2.2C.1-001"]
def ltmFirstOccasion (occasions : List Nat) (collides : Nat → Bool) : Option Nat :=
  occasions.find? fun t => !collides t

theorem ltmFirstOccasion_free (l : List Nat) (c : Nat → Bool) (t : Nat)
    (h : ltmFirstOccasion l c = some t) : c t = false := by
  have := List.find?_some h
  simpa using this

/-! ## Examples -/

example : cbOccasion [⟨3, 0⟩, ⟨3, 1⟩, ⟨8, 0⟩] (fun _ => true) 0 1 = some ⟨3, 1⟩ := by decide
example : lbtFailure false false 2 3 = ⟨3, true, false⟩ := by decide
example : ltmRachDeadline false 10 40 = 65 := by decide

end FiveGLean.TS38133.RandomAccess
