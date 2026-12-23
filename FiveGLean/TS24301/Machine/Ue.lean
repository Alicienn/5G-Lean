/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.TimerInvariant
import FiveGLean.TS24301.Machine.Common

/-!
# The EMM and ESM machine of the UE

An executable model of the UE side of attach, tracking area updating, service request, detach,
authentication and EPS bearer handling, with their guard timers, attempt counters and the
collisions between procedures. `FiveGLean.TS24301.Machine.UeProofs` proves that exactly the timers
the state calls for are running, and that no bearer exists without a PDN connection.

The guard timers of the four procedures (T3410, T3430, T3417, T3421) are stopped while the UE
waits for a new authentication challenge (T3418 or T3420) and restarted afterwards.
-/

namespace FiveGLean.TS24301.Machine

open FiveGLean.Core FiveGLean.Spec

/-- EMM state of the UE. -/
inductive UeEmm where
  | deregistered
  | attaching
  | registered
  | updating
  | serviceRequest
  | detaching
  deriving DecidableEq, Repr

/-- Retry timer running in the deregistered or registered state. -/
inductive Retry where
  | t3411
  | t3402
  deriving DecidableEq, Repr

/-- Timer waiting for a new authentication challenge. -/
inductive AuthWait where
  | t3418
  | t3420
  deriving DecidableEq, Repr

/-- Timers of the UE. -/
inductive UeT where
  | t3410
  | t3430
  | t3417
  | t3421
  | t3411
  | t3402
  | t3418
  | t3420
  deriving DecidableEq, Repr

instance : Enum UeT where
  all := [.t3410, .t3430, .t3417, .t3421, .t3411, .t3402, .t3418, .t3420]
  complete t := by cases t <;> simp
  nodup := by decide

structure UeState where
  emm : UeEmm := .deregistered
  retry : Option Retry := none
  auth : Option AuthWait := none
  usimValid : Bool := true
  attachCount : Nat := 0
  tauCount : Nat := 0
  detachCount : Nat := 0
  authFails : Nat := 0
  /-- A detach is pending until the tracking area update is completed. -/
  detachAfterTau : Bool := false
  /-- The last attach was accepted and the UE has not detached since. -/
  registeredBefore : Bool := false
  bearers : List Bearer := []
  deriving DecidableEq, Repr

/-- Events from the upper and lower layers of the UE. -/
inductive UeCmd where
  | attach
  | detach (switchOff : Bool)
  | dataPending
  | newTrackingArea
  | lowerLayerFailure
  | transmissionFailure
  deriving DecidableEq, Repr

/-- The guard timer of the procedure in progress. -/
def UeEmm.guardTimer : UeEmm → Option UeT
  | .attaching => some .t3410
  | .updating => some .t3430
  | .serviceRequest => some .t3417
  | .detaching => some .t3421
  | _ => none

/-- The timers that the state says are running. -/
def ueTimers (s : UeState) : UeT → Bool
  | .t3410 => s.emm == .attaching && s.auth == none
  | .t3430 => s.emm == .updating && s.auth == none
  | .t3417 => s.emm == .serviceRequest && s.auth == none
  | .t3421 => s.emm == .detaching && s.auth == none
  | .t3411 => s.retry == some .t3411
  | .t3402 => s.retry == some .t3402
  | .t3418 => s.auth == some .t3418
  | .t3420 => s.auth == some .t3420

/-- Timer values, in ticks: a parameter of the model (default values in seconds). -/
def ueDefaults : TimerConfig UeT
  | .t3410 => 15
  | .t3430 => 15
  | .t3417 => 5
  | .t3421 => 15
  | .t3411 => 10
  | .t3402 => 720
  | .t3418 => 20
  | .t3420 => 15

abbrev UeOut := Ul ⊕ Empty

/-- Result of a transition: new state, timer commands, messages sent. -/
abbrev UeRes := UeState × List (TimerCmd UeT) × List UeOut

def send (m : Ul) : UeOut := .inl m

namespace Ue

variable (cfg : TimerConfig UeT)

/-- Stop the guard timers of the procedures and the authentication timers. -/
def stopProc : List (TimerCmd UeT) :=
  [.stop .t3410, .stop .t3430, .stop .t3417, .stop .t3421, .stop .t3418, .stop .t3420]

def stopRetry : List (TimerCmd UeT) := [.stop .t3411, .stop .t3402]

def stopAll : List (TimerCmd UeT) := stopProc ++ stopRetry

def noChange (s : UeState) : UeRes := (s, [], [])

/-! ## Procedure starts and ends -/

/-- Start of the attach: T3402 and T3411 are stopped, the ATTACH REQUEST is sent with T3410
running. -/
@[req "REQ-24301-5.5.1.2.2-001" "REQ-24301-5.5.1.2.2-002"]
def startAttach (s : UeState) (out : List UeOut := []) : UeRes :=
  ({ s with
      emm := .attaching, retry := none, auth := none, authFails := 0, detachAfterTau := false,
      registeredBefore := false, bearers := [] },
    stopAll ++ [.start .t3410 (cfg .t3410)], out ++ [send (.attachRequest 0)])

/-- Start of the tracking area updating procedure. -/
@[req "REQ-24301-5.5.3.2.2-001"]
def startTau (s : UeState) : UeRes :=
  ({ s with emm := .updating, retry := none, auth := none, authFails := 0 },
    stopAll ++ [.start .t3430 (cfg .t3430)], [send (.tauRequest 0)])

/-- UE initiated detach that is not due to switch off: T3421 starts. -/
@[req "REQ-24301-5.5.2.2.1-006"]
def startDetach (s : UeState) (out : List UeOut := []) : UeRes :=
  ({ s with
      emm := .detaching, retry := none, auth := none, authFails := 0, detachCount := 0,
      detachAfterTau := false },
    stopAll ++ [.start .t3421 (cfg .t3421)], out ++ [send (.detachRequest false)])

/-- Local end of the registration: every timer stops and the bearer contexts are deleted. -/
@[req "REQ-24301-5.5.2.2.2-002"]
def deregister (s : UeState) (out : List UeOut := []) : UeRes :=
  ({ s with
      emm := .deregistered, retry := none, auth := none, authFails := 0, detachAfterTau := false,
      registeredBefore := false, bearers := [] },
    stopAll, out)

/-- Back in EMM-REGISTERED with no procedure running. -/
def backToRegistered (s : UeState) (out : List UeOut := []) : UeRes :=
  ({ s with emm := .registered, retry := none, auth := none, authFails := 0 }, stopAll, out)

/-- Attach abnormal case: T3410 stops, the attempt counter is incremented (up to 5), then T3411
runs, or T3402 when the counter reaches 5. -/
@[req "REQ-24301-5.5.1.2.6-055" "REQ-24301-5.5.1.2.6-056"]
def attachFailed (s : UeState) : UeRes :=
  let n := min 5 (s.attachCount + 1)
  let t : Retry := if n < 5 then .t3411 else .t3402
  ({ s with
      emm := .deregistered, retry := some t, auth := none, authFails := 0, attachCount := n,
      registeredBefore := false, bearers := [] },
    stopAll ++ [match t with
      | .t3411 => .start .t3411 (cfg .t3411)
      | .t3402 => .start .t3402 (cfg .t3402)], [])

/-- Tracking area updating abnormal case: T3430 stops, then T3411 runs, or T3402 when the
attempt counter reaches 5. -/
@[req "REQ-24301-5.5.3.2.6-074" "REQ-24301-5.5.3.2.6-077"]
def tauFailed (s : UeState) : UeRes :=
  let n := min 5 (s.tauCount + 1)
  let t : Retry := if n < 5 then .t3411 else .t3402
  ({ s with emm := .registered, retry := some t, auth := none, authFails := 0, tauCount := n },
    stopAll ++ [match t with
      | .t3411 => .start .t3411 (cfg .t3411)
      | .t3402 => .start .t3402 (cfg .t3402)], [])

/-! ## Authentication (clause 5.4.2) -/

/-- Restart the guard timer of the procedure in progress. -/
def restartGuard (s : UeState) : List (TimerCmd UeT) :=
  match s.emm.guardTimer with
  | some t => [.start t (cfg t)]
  | none => []

/-- A valid challenge: T3418 and T3420 stop, the stopped retransmission timer starts again and the
RESPONSE is sent. -/
@[req "REQ-24301-5.4.2.7-012" "REQ-24301-5.4.2.7-027" "REQ-24301-5.4.2.7-028"]
def onValidChallenge (s : UeState) : UeRes :=
  match s.auth with
  | none => ({ s with authFails := 0 }, [], [send .authResponse])
  | some _ =>
    ({ s with auth := none, authFails := 0 },
      [.stop .t3418, .stop .t3420] ++ restartGuard cfg s, [send .authResponse])

/-- The network failed the authentication check: the UE releases the connection locally and
restarts the retransmission timers it had stopped. -/
@[req "REQ-24301-5.4.2.7-032"]
def networkFailed (s : UeState) : UeRes :=
  ({ s with auth := none, authFails := 0 },
    [.stop .t3418, .stop .t3420] ++ restartGuard cfg s, [])

/-- A failed challenge stops the retransmission timers and starts T3418 (MAC failure) or T3420
(synch failure); the third consecutive failure means the network failed the check. -/
@[req "REQ-24301-5.4.2.7-005" "REQ-24301-5.4.2.7-024" "REQ-24301-5.4.2.7-046"]
def onFailedChallenge (s : UeState) (wait : AuthWait) (cause : Nat) : UeRes :=
  if 2 ≤ s.authFails then networkFailed cfg s
  else
    ({ s with auth := some wait, authFails := s.authFails + 1 },
      stopProc ++ [match wait with
        | .t3418 => .start .t3418 (cfg .t3418)
        | .t3420 => .start .t3420 (cfg .t3420)],
      [send (.authFailure cause)])

/-! ## Events from above and below -/

def onAttachCmd (s : UeState) : UeRes :=
  if s.emm = .deregistered && s.usimValid then startAttach cfg s else noChange s

/-- Detach requested by the upper layers. At switch off the UE detaches locally after the request;
otherwise a procedure in progress is aborted and the detach starts. -/
@[req "REQ-24301-5.5.1.2.6-023"]
def onDetachCmd (s : UeState) (switchOff : Bool) : UeRes :=
  match s.emm with
  | .deregistered => if switchOff then deregister s else noChange s
  | .detaching => if switchOff then deregister s [send (.detachRequest true)] else noChange s
  | .updating =>
    if switchOff then deregister s [send (.detachRequest true)]
    else ({ s with detachAfterTau := true }, [], [])
  | _ => if switchOff then deregister s [send (.detachRequest true)] else startDetach cfg s

def onDataPending (s : UeState) : UeRes :=
  if s.emm = .registered && s.retry = none && s.auth = none then
    ({ s with emm := .serviceRequest },
      stopAll ++ [.start .t3417 (cfg .t3417)], [send .serviceRequest])
  else noChange s

/-- A new tracking area that is not in the list: a running attach or update is re-initiated; a
running detach (not for switch off) is re-initiated after a tracking area update. -/
@[req "REQ-24301-5.5.1.2.6-020" "REQ-24301-5.5.2.2.4-026"]
def onNewTrackingArea (s : UeState) : UeRes :=
  match s.emm with
  | .attaching => startAttach cfg s
  | .registered | .updating | .serviceRequest => startTau cfg s
  | .detaching =>
    if s.registeredBefore then startTau cfg { s with detachAfterTau := true }
    else deregister s
  | .deregistered => noChange s

/-- Lower layer failure or release of the NAS signalling connection before the answer. -/
@[req "REQ-24301-5.5.1.2.6-010" "REQ-24301-5.5.2.2.4-006"]
def onLowerLayerFailure (s : UeState) : UeRes :=
  match s.emm with
  | .attaching => attachFailed cfg s
  | .updating => tauFailed cfg s
  | .serviceRequest => backToRegistered s
  | .detaching => deregister s
  | .registered => ({ s with auth := none, authFails := 0 }, [.stop .t3418, .stop .t3420], [])
  | .deregistered => noChange s

/-- Transmission failure of the request: the procedure is restarted. -/
@[req "REQ-24301-5.5.1.2.6-028" "REQ-24301-5.5.2.2.4-031"]
def onTransmissionFailure (s : UeState) : UeRes :=
  match s.emm with
  | .attaching => startAttach cfg s
  | .updating => startTau cfg s
  | .detaching => startDetach cfg s
  | _ => noChange s

def onCmd (s : UeState) : UeCmd → UeRes
  | .attach => onAttachCmd cfg s
  | .detach off => onDetachCmd cfg s off
  | .dataPending => onDataPending cfg s
  | .newTrackingArea => onNewTrackingArea cfg s
  | .lowerLayerFailure => onLowerLayerFailure cfg s
  | .transmissionFailure => onTransmissionFailure cfg s

/-! ## Messages from the network -/

/-- ATTACH ACCEPT with the default bearer: T3410 stops, the counter resets, ATTACH COMPLETE is
sent. -/
def onAttachAccept (s : UeState) (ebi : Nat) : UeRes :=
  if s.emm = .attaching then
    ({ s with
        emm := .registered, retry := none, auth := none, authFails := 0, attachCount := 0,
        tauCount := 0, registeredBefore := true, bearers := Bearer.addDefault [] ebi },
      stopAll, [send (.attachComplete ebi)])
  else noChange s

/-- ATTACH REJECT: a permanent cause ends the attach; other causes are handled as abnormal case
d, with the counter at 5 for the protocol error causes. -/
@[req "REQ-24301-5.5.1.2.6-018"]
def onAttachReject (s : UeState) (cause : Nat) : UeRes :=
  if s.emm = .attaching then
    if permanentCause cause then
      deregister { s with usimValid := s.usimValid && !usimInvalidCause cause, attachCount := 0 }
    else attachFailed cfg (if protocolCause cause then { s with attachCount := 4 } else s)
  else noChange s

/-- TRACKING AREA UPDATE ACCEPT: COMPLETE is sent, then a pending detach is started. -/
def onTauAccept (s : UeState) : UeRes :=
  if s.emm = .updating then
    let s' := { s with tauCount := 0 }
    if s.detachAfterTau then startDetach cfg s' [send .tauComplete]
    else backToRegistered s' [send .tauComplete]
  else noChange s

/-- A detach that is neither for switch off nor for USIM removal, asked while the tracking area
update runs, is initiated once the update has been accepted. -/
@[req "REQ-24301-5.5.3.2.6-065"]
theorem detach_afterTau (s : UeState) (h : s.emm = .updating) :
    (onDetachCmd cfg s false).2.2 = [] ∧
      (onTauAccept cfg (onDetachCmd cfg s false).1).2.2 =
        [send .tauComplete, send (.detachRequest false)] := by
  simp [onDetachCmd, onTauAccept, startDetach, h]

/-- TRACKING AREA UPDATE REJECT: causes #9 and #10 lead to a new attach. -/
@[req "REQ-24301-5.5.3.2.5-051" "REQ-24301-5.5.3.2.5-056"]
def onTauReject (s : UeState) (cause : Nat) : UeRes :=
  if s.emm = .updating then
    if permanentCause cause then
      deregister { s with usimValid := s.usimValid && !usimInvalidCause cause, tauCount := 0 }
    else if cause = 9 || cause = 10 then startAttach cfg s
    else tauFailed cfg (if protocolCause cause then { s with tauCount := 4 } else s)
  else noChange s

def onServiceAccept (s : UeState) : UeRes :=
  if s.emm = .serviceRequest then backToRegistered s else noChange s

def onServiceReject (s : UeState) (cause : Nat) : UeRes :=
  if s.emm = .serviceRequest then
    if permanentCause cause then
      deregister { s with usimValid := s.usimValid && !usimInvalidCause cause }
    else if cause = 9 || cause = 10 then startAttach cfg s
    else backToRegistered s
  else noChange s

@[req "REQ-24301-5.5.2.2.2-004" "REQ-24301-5.5.2.2.2-006"]
def onDetachAccept (s : UeState) : UeRes :=
  if s.emm = .detaching then deregister s else noChange s

/-- Network detach during an attach: "IMSI detach" style requests are ignored; otherwise the
attach is aborted, and re-initiated when re-attach is required. -/
@[req "REQ-24301-5.5.1.2.6-025" "REQ-24301-5.5.1.2.6-027"]
def detachWhileAttaching (s : UeState) (kind : NetDetach) : UeRes :=
  if kind.keepsEps then noChange s
  else if kind = .reattachRequired then startAttach cfg s [send .detachAccept]
  else deregister s [send .detachAccept]

/-- Network detach during a tracking area update: "IMSI detach" style requests are ignored;
otherwise the update is aborted and the detach progressed. -/
@[req "REQ-24301-5.5.3.2.6-023" "REQ-24301-5.5.3.2.6-024"]
def detachWhileUpdating (s : UeState) (kind : NetDetach) : UeRes :=
  if kind.keepsEps then noChange s
  else if kind = .reattachRequired then startAttach cfg s [send .detachAccept]
  else deregister s [send .detachAccept]

/-- Network detach when registered: "IMSI detach" keeps the EPS bearers; re-attach required
leads to a new attach. -/
@[req "REQ-24301-5.5.2.3.2-005" "REQ-24301-5.5.2.3.2-006" "REQ-24301-5.5.2.3.2-009"
  "REQ-24301-5.5.2.3.2-016"]
def detachWhileRegistered (s : UeState) (kind : NetDetach) : UeRes :=
  if kind.keepsEps then (s, [], [send .detachAccept])
  else if kind = .reattachRequired then startAttach cfg s [send .detachAccept]
  else deregister s [send .detachAccept]

/-- Network detach while the UE's own detach (not for switch off) is running. -/
@[req "REQ-24301-5.5.2.2.4-018" "REQ-24301-5.5.2.2.4-019"]
def detachWhileDetaching (s : UeState) (kind : NetDetach) : UeRes :=
  if kind.keepsEps then (s, [], [send .detachAccept])
  else deregister s [send .detachAccept]

def onDetachRequest (s : UeState) (kind : NetDetach) : UeRes :=
  match s.emm with
  | .deregistered => noChange s
  | .attaching => detachWhileAttaching cfg s kind
  | .updating => detachWhileUpdating cfg s kind
  | .registered | .serviceRequest => detachWhileRegistered cfg s kind
  | .detaching => detachWhileDetaching s kind

/-- Are ESM messages handled in this state? -/
def esmState (s : UeState) : Bool :=
  s.emm = .registered || s.emm = .updating || s.emm = .serviceRequest

def onActivateDefault (s : UeState) (ebi : Nat) : UeRes :=
  if esmState s then
    ({ s with bearers := Bearer.addDefault s.bearers ebi }, [], [send (.activateAccept ebi)])
  else noChange s

/-- A dedicated bearer whose linked default bearer is not active is rejected with ESM cause
#43. -/
@[req "REQ-24301-6.4.2.5-003"]
def onActivateDedicated (s : UeState) (ebi linked : Nat) : UeRes :=
  if esmState s then
    match Bearer.addDedicated s.bearers ebi linked with
    | some bs => ({ s with bearers := bs }, [], [send (.activateAccept ebi)])
    | none => (s, [], [send (.activateReject ebi 43)])
  else noChange s

/-- Deactivation: the context is deleted and DEACTIVATE EPS BEARER CONTEXT ACCEPT sent. -/
@[req "REQ-24301-6.4.4.3-002" "REQ-24301-6.4.4.3-004"]
def onDeactivate (s : UeState) (ebi : Nat) : UeRes :=
  if esmState s then
    ({ s with bearers := Bearer.remove s.bearers ebi }, [], [send (.deactivateAccept ebi)])
  else noChange s

/-- Messages received while no NAS connection is in use are ignored. -/
def onDl (s : UeState) : Dl → UeRes
  | .authRequest .valid => if s.emm = .deregistered then noChange s else onValidChallenge cfg s
  | .authRequest .macFailure =>
    if s.emm = .deregistered then noChange s else onFailedChallenge cfg s .t3418 20
  | .authRequest .synchFailure =>
    if s.emm = .deregistered then noChange s else onFailedChallenge cfg s .t3420 21
  | .authReject =>
    if s.emm = .deregistered then noChange s else deregister { s with usimValid := false }
  | .securityModeCommand =>
    if s.emm = .deregistered then noChange s else (s, [], [send .securityModeComplete])
  | .attachAccept ebi => onAttachAccept s ebi
  | .attachReject c => onAttachReject cfg s c
  | .tauAccept => onTauAccept cfg s
  | .tauReject c => onTauReject cfg s c
  | .serviceAccept => onServiceAccept s
  | .serviceReject c => onServiceReject cfg s c
  | .detachRequest k => onDetachRequest cfg s k
  | .detachAccept => onDetachAccept s
  | .activateDefault e => onActivateDefault s e
  | .activateDedicated e l => onActivateDedicated s e l
  | .deactivate e => onDeactivate s e

/-! ## Timer expiries -/

/-- T3410 expiry: the attach is aborted (abnormal case c). -/
@[req "REQ-24301-5.5.1.2.6-012" "REQ-24301-5.5.1.2.6-013"]
def onT3410 (s : UeState) : UeRes :=
  if s.emm = .attaching then attachFailed cfg s else noChange s

/-- T3421 expiry: the DETACH REQUEST is retransmitted four times, then the detach is aborted. -/
@[req "REQ-24301-5.5.2.2.4-010" "REQ-24301-5.5.2.2.4-011" "REQ-24301-5.5.2.2.4-013"]
def onT3421 (s : UeState) : UeRes :=
  if s.emm = .detaching then
    if s.detachCount < 4 then
      ({ s with detachCount := s.detachCount + 1 },
        [.start .t3421 (cfg .t3421)], [send (.detachRequest false)])
    else deregister s
  else noChange s

/-- T3411 and T3402: the attach, or the tracking area update, is restarted. -/
@[req "REQ-24301-5.5.1.2.6-057"]
def onRetry (s : UeState) (long : Bool) : UeRes :=
  match s.emm with
  | .deregistered =>
    if s.usimValid then startAttach cfg (if long then { s with attachCount := 0 } else s)
    else ({ s with retry := none }, stopRetry, [])
  | .registered => startTau cfg (if long then { s with tauCount := 0 } else s)
  | _ => ({ s with retry := none }, stopRetry, [])

/-- T3418 or T3420 expiry: the network failed the authentication check. -/
@[req "REQ-24301-5.4.2.7-045"]
def onAuthExpiry (s : UeState) : UeRes := networkFailed cfg s

def onExpiry (s : UeState) : UeT → UeRes
  | .t3410 => onT3410 cfg s
  | .t3430 => if s.emm = .updating then tauFailed cfg s else noChange s
  | .t3417 => if s.emm = .serviceRequest then backToRegistered s else noChange s
  | .t3421 => onT3421 cfg s
  | .t3411 => onRetry cfg s false
  | .t3402 => onRetry cfg s true
  | .t3418 => onAuthExpiry cfg s
  | .t3420 => onAuthExpiry cfg s

def handle (_tc : TCtx UeT) (s : UeState) : TEvent (Dl ⊕ UeCmd) UeT → UeRes
  | .input (.inl m) => onDl cfg s m
  | .input (.inr c) => onCmd cfg s c
  | .expiry t => onExpiry cfg s t

end Ue

/-- The UE machine. -/
def ueTimed (cfg : TimerConfig UeT := ueDefaults) : TimedMachine UeState (Dl ⊕ UeCmd) UeOut UeT where
  init := {}
  handle := Ue.handle cfg

end FiveGLean.TS24301.Machine
