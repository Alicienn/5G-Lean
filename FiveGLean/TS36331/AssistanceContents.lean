/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.6.10.3: content of `UEAssistanceInformation`

The message as a function of what is configured and of what the UE prefers.
The initiation conditions and prohibit timers are in `UeAssistance.lean`.
-/

namespace FiveGLean.TS36331.Assistance

/-- `powerPrefIndication`. -/
inductive PowerPref
  | lowPowerConsumption
  | normal
  deriving Repr, DecidableEq

/-- Set only when configured. -/
@[req "REQ-36331-5.6.10.3-002" "REQ-36331-5.6.10.3-003"]
def powerPref (configured prefersSaving : Bool) : Option PowerPref :=
  if configured then some (if prefersSaving then .lowPowerConsumption else .normal) else none

/-- Which traffic pattern lists the message includes for SPS assistance. -/
structure SpsLists where
  trafficPatternInfoListSL : Bool
  trafficPatternInfoListUL : Bool
  deriving Repr, DecidableEq

/-- One list per direction that has traffic to report. -/
@[req "REQ-36331-5.6.10.3-005" "REQ-36331-5.6.10.3-006"]
def spsLists (configured slTraffic ulTraffic : Bool) : SpsLists :=
  { trafficPatternInfoListSL := configured && slTraffic
    trafficPatternInfoListUL := configured && ulTraffic }

/-- `delayBudgetReport`. -/
inductive DelayBudget
  /-- A DRX cycle adjustment. -/
  | type1 (value : Int)
  /-- A coverage enhancement change. -/
  | type2 (value : Int)
  deriving Repr, DecidableEq

/-- The DRX preference has priority over the coverage enhancement one. -/
@[req "REQ-36331-5.6.10.3-010" "REQ-36331-5.6.10.3-011"]
def delayBudget (configured : Bool) (drx ce : Option Int) : Option DelayBudget :=
  if configured then (drx.map .type1).or (ce.map .type2) else none

/-- `rlm-event` with the repetition level. -/
structure Rlm where
  earlyInSync : Bool
  excessRep : Option Nat
  deriving Repr, DecidableEq

/-- T314 expiry reports early out of sync, T315 early in sync, with the number
of excess repetitions when that report is configured. -/
@[req "REQ-36331-5.6.10.3-013" "REQ-36331-5.6.10.3-014" "REQ-36331-5.6.10.3-015"]
def rlm (configured t314 t315 repConfigured : Bool) (lowerRep : Nat) : Option Rlm :=
  if configured && (t314 || t315) then
    some ⟨!t314, if t315 && repConfigured then some lowerRep else none⟩
  else none

/-- The fields of `OverheatingAssistance` that restrict the UE's own
categories and secondary carriers. -/
structure Reduced where
  categoryDL : Option Nat := none
  categoryUL : Option Nat := none
  ccsDL : Option Nat := none
  ccsUL : Option Nat := none
  deriving Repr, DecidableEq

/-- `reducedUE-Category`, from the DL and UL categories the UE prefers, if it
prefers to reduce them. -/
@[req "REQ-36331-5.6.10.3-017" "REQ-36331-5.6.10.3-018" "REQ-36331-5.6.10.3-019"]
def withCategory (preferred : Option (Nat × Nat)) (r : Reduced) : Reduced :=
  { r with categoryDL := preferred.map Prod.fst, categoryUL := preferred.map Prod.snd }

/-- `reducedMaxCCs`, from the numbers of SCells the UE prefers in downlink and
uplink, if it prefers to reduce them. -/
@[req "REQ-36331-5.6.10.3-020" "REQ-36331-5.6.10.3-021" "REQ-36331-5.6.10.3-022"]
def withMaxCcs (preferred : Option (Nat × Nat)) (r : Reduced) : Reduced :=
  { r with ccsDL := preferred.map Prod.fst, ccsUL := preferred.map Prod.snd }

/-- What the UE prefers when overheating; the NR SCG part is an opaque
value of TS 38.331. -/
structure Overheating where
  reduced : Reduced := {}
  scg : Option Nat := none
  scgFr22 : Option Nat := none
  deriving Repr, DecidableEq

/-- The NR SCG part, with FR2-2 only when such cells are configured. -/
@[req "REQ-36331-5.6.10.3-023" "REQ-36331-5.6.10.3-024" "REQ-36331-5.6.10.3-025"]
def scgPart (configured fr22Configured : Bool) (value fr22 : Nat) : Option Nat × Option Nat :=
  if configured then (some value, if fr22Configured then some fr22 else none) else (none, none)

/-- While overheating the preference is sent, afterwards an empty indication
withdraws what had been sent. -/
@[req "REQ-36331-5.6.10.3-026" "REQ-36331-5.6.10.3-027"]
def overheating (configured hot : Bool) (pref previous : Overheating) : Option Overheating :=
  if !configured then none
  else if hot then some pref
  else if previous ≠ {} then some {} else none

/-- After cooling down no restriction is repeated. -/
theorem withdrawal_empty (pref previous o : Overheating)
    (h : overheating true false pref previous = some o) : o = {} := by
  unfold overheating at h
  split at h
  · contradiction
  · simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction

/-- Uplink data for a DRB without MCG RLC bearer while the SCG is
deactivated, when there was none before. -/
@[req "REQ-36331-5.6.10.3-033"]
def uplinkData (scgDeactivated dataNow noMcgRlc dataBefore : Bool) : Bool :=
  scgDeactivated && dataNow && noMcgRlc && !dataBefore

/-- How the message is submitted. -/
inductive Submission
  /-- Inside the NR `ULInformationTransferIRAT` over SRB1. -/
  | viaNr
  | lowerLayers
  deriving Repr, DecidableEq

/-- SPS assistance configured through NR goes back through NR. -/
@[req "REQ-36331-5.6.10.3-034" "REQ-36331-5.6.10.3-035"]
def submission (spsTriggered configuredViaNr : Bool) : Submission :=
  if spsTriggered && configuredViaNr then .viaNr else .lowerLayers

end FiveGLean.TS36331.Assistance
