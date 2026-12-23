/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.3.6, 5.3.3.7 and 5.3.18: T300 expiry, barring
alleviation beyond T302 and T303, and UL synchronisation on NTN

The T302 alleviation of the basic causes is in `EpcBarring.lean`.
-/

namespace FiveGLean.TS36331.T300Expiry

/-- The penalty applied to the failed cell in reselection, with the time it
lasts in seconds; `Option.none` is left to UE implementation (NB-IoT). -/
inductive Offset
  | none
  | infinite (seconds : Option Nat)
  | configured (value : Nat) (seconds : Option Nat)

/-- What is known when T300 expires. -/
structure Context where
  nbIot : Bool
  /-- `connEstFailOffset` of the system information. -/
  offset : Option Nat
  /-- `connEstFailOffsetValidity`, in seconds. -/
  validity : Nat
  /-- The offset applies after `connEstFailCount` consecutive failures. -/
  supportsOffset : Bool
  txFailParams : Bool
  consecutive : Nat
  required : Nat

/-- The value of Qoffset<sub>temp</sub>: an absent `connEstFailOffset` means
infinity. -/
def penalty (offset : Option Nat) (seconds : Option Nat) : Offset :=
  match offset with
  | some v => .configured v seconds
  | Option.none => .infinite seconds

/-- NB-IoT always penalises the cell; other UEs after enough consecutive
failures, for `connEstFailOffsetValidity`. -/
@[req "REQ-36331-5.3.3.6-007" "REQ-36331-5.3.3.6-008" "REQ-36331-5.3.3.6-010"]
def qoffset (c : Context) : Offset :=
  if c.nbIot then penalty c.offset Option.none
  else if c.supportsOffset && c.txFailParams && decide (c.required ≤ c.consecutive) then
    penalty c.offset (some c.validity)
  else .none

/-- Fewer failures leave the cell unpenalised. -/
theorem early_failures (c : Context) (h : c.nbIot = false) (hc : c.consecutive < c.required) :
    qoffset c = .none := by
  have : ¬ c.required ≤ c.consecutive := by omega
  simp [qoffset, h, this]

/-- One transmitted random access preamble. -/
structure Preamble where
  contentionFailed : Bool
  atMaxPower : Bool

/-- What the UE knows when it detects the failure. -/
structure Failure where
  /-- `plmn-IdentityList` of SIB1 and the entry upper layers selected. -/
  sib1Plmns : List Nat
  selected : Nat
  cellId : Nat
  /-- Latest measurement of the cell, when available. -/
  rsrp : Option Int
  rsrq : Option Int
  preambles : List Preamble
  /-- Coordinates and, when available, horizontal velocity, when detailed
  location information is available. -/
  location : Option (Nat × Option Nat)

/-- The connection establishment failure report. -/
structure Report where
  plmn : Option Nat
  failedCell : Nat
  rsrp : Option Int
  rsrq : Option Int
  preambles : Nat
  contention : Bool
  maxPower : Bool
  location : Option (Nat × Option Nat)

/-- The selected PLMN, the failed cell and its latest measurement. -/
@[req "REQ-36331-5.3.3.6-012" "REQ-36331-5.3.3.6-013" "REQ-36331-5.3.3.6-014"]
def cellFields (f : Failure) : Option Nat × Nat × Option Int × Option Int :=
  (f.sib1Plmns[f.selected]?, f.cellId, f.rsrp, f.rsrq)

/-- `contentionDetected`: resolution failed for at least one preamble. -/
@[req "REQ-36331-5.3.3.6-018"]
def contentionDetected (preambles : List Preamble) : Bool :=
  preambles.any (·.contentionFailed)

/-- `maxTxPowerReached`: the last preamble used the maximum power. -/
@[req "REQ-36331-5.3.3.6-019"]
def maxTxPowerReached (preambles : List Preamble) : Bool :=
  preambles.getLast?.any (·.atMaxPower)

/-- Number of preambles, then `contentionDetected` and `maxTxPowerReached`. -/
@[req "REQ-36331-5.3.3.6-017"]
def accessFields (preambles : List Preamble) : Nat × Bool × Bool :=
  (preambles.length, contentionDetected preambles, maxTxPowerReached preambles)

/-- The report; the location and velocity are included when available. -/
@[req "REQ-36331-5.3.3.6-015" "REQ-36331-5.3.3.6-016"]
def buildReport (f : Failure) : Report :=
  let (plmn, cell, rsrp, rsrq) := cellFields f
  let (count, contention, maxPower) := accessFields f.preambles
  { plmn, failedCell := cell, rsrp, rsrq, preambles := count, contention, maxPower,
    location := f.location }

/-- The report replaces the stored one; NB-IoT stores none. -/
@[req "REQ-36331-5.3.3.6-011"]
def store (nbIot : Bool) (previous : Option Report) (f : Failure) : Option Report :=
  if nbIot then previous else some (buildReport f)

/-- NB-IoT keeps whatever was stored. -/
theorem nb_keeps (p : Option Report) (f : Failure) : store true p f = p := rfl

/-- What happens to the request and the upper layers. -/
inductive Outcome
  | resumeFailureLeaveInactive
  | informUpperLayers
  deriving Repr, DecidableEq

/-- From RRC_INACTIVE the UE leaves it; otherwise upper layers are informed. -/
@[req "REQ-36331-5.3.3.6-020"]
def outcome (inactive : Bool) : Outcome :=
  if inactive then .resumeFailureLeaveInactive else .informUpperLayers

/-- Barring timers that have their own alleviation when they end. -/
inductive Barring
  | t303
  | t305
  | t306
  | t308
  | t395
  deriving Repr, DecidableEq

/-- The access categories upper layers are told about. -/
inductive Alleviation
  | mobileOriginatingCalls
  | mobileOriginatingSignalling
  | mobileOriginatingCsfb
  | acdc
  | disasterRoaming

/-- When T302 ends: ACDC and disaster roaming alleviation unless their own timer
still runs. -/
@[req "REQ-36331-5.3.3.7-006" "REQ-36331-5.3.3.7-007"]
def onT302 (running : List Barring) : List Alleviation :=
  (if running.contains .t308 then [] else [.acdc]) ++
  (if running.contains .t395 then [] else [.disasterRoaming])

/-- What the alleviation of a barring timer is about. -/
def alleviation : Barring → Alleviation
  | .t303 => .mobileOriginatingCalls
  | .t305 => .mobileOriginatingSignalling
  | .t306 => .mobileOriginatingCsfb
  | .t308 => .acdc
  | .t395 => .disasterRoaming

/-- When a cause timer ends, its alleviation is reported unless T302 runs. -/
@[req "REQ-36331-5.3.3.7-008" "REQ-36331-5.3.3.7-009" "REQ-36331-5.3.3.7-010"
  "REQ-36331-5.3.3.7-011"]
def onCauseEnd (t302Running : Bool) (t : Barring) : Option Alleviation :=
  if t302Running then none else some (alleviation t)

/-- The disaster roaming timer alleviates in the same way. -/
@[req "REQ-36331-5.3.3.7-012"]
def onDisasterTimerEnd (t302Running : Bool) : Option Alleviation :=
  onCauseEnd t302Running .t395

/-- UL synchronisation is lost on NTN: T318 runs while SIB31 is acquired. -/
structure Sync where
  lost : Bool
  t318 : Bool
  restored : Bool
  deriving Repr, DecidableEq

/-- The events that find the UL synchronisation lost. -/
inductive Trigger
  /-- T317 expired while the UE performs no GNSS measurement. -/
  | t317Expiry (measuringGnss : Bool)
  /-- A new GNSS position became valid. -/
  | gnssValid (expiredDuring expiredBefore t318Stopped : Bool)

/-- Loss of synchronisation of a connected UE: tell lower layers and start
T318. -/
@[req "REQ-36331-5.3.18-002" "REQ-36331-5.3.18-003"]
def lose (connected : Bool) (t : Trigger) : Option Sync :=
  let due := match t with
    | .t317Expiry measuringGnss => !measuringGnss
    | .gnssValid expiredDuring expiredBefore t318Stopped =>
      expiredDuring || (expiredBefore && t318Stopped)
  if connected && due then some ⟨true, true, false⟩ else none

/-- The block that a UE which lost synchronisation acquires: SIB31. -/
@[req "REQ-36331-5.3.18-004"]
def acquiredAfterLoss (connected : Bool) (t : Trigger) : Option Nat :=
  if (lose connected t).isSome then some 31 else none

/-- Acquisition of SIB31, and SIB33 when the UE acquires it too. -/
@[req "REQ-36331-5.3.18-005" "REQ-36331-5.3.18-006" "REQ-36331-5.3.18-007"
  "REQ-36331-5.3.18-008"]
def acquired (needsSib33 sib31 sib33 : Bool) (s : Sync) : Sync :=
  if sib31 && (!needsSib33 || sib33) then ⟨false, false, true⟩
  else if sib31 then { s with restored := true }
  else s

/-- T318 runs until everything needed is acquired. -/
theorem waits_for_sib33 : (acquired true true false ⟨true, true, false⟩).t318 = true := rfl

end FiveGLean.TS36331.T300Expiry
