/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.TimerInvariant
import FiveGLean.TS24301.Machine.Common

/-!
# The EMM and ESM machine of the MME (one UE context)

An executable model of the MME side of attach, tracking area updating, service request, detach,
authentication, security mode control and EPS bearer procedures, with the retransmission timers
T3460, T3450, T3422, T3485 and T3495 (four retransmissions, abort on the fifth expiry) and the
abnormal cases of the network side. `FiveGLean.TS24301.Machine.MmeProofs` proves that exactly
the timers the state calls for are running and that the bearer contexts stay consistent.

The acceptance and rejection decisions of the MME are inputs (`MmeCmd`). The MME runs one ESM
procedure at a time (a modelling restriction).
-/

namespace FiveGLean.TS24301.Machine

open FiveGLean.Core FiveGLean.Spec

/-- EMM state of the MME for the UE. -/
inductive MmeEmm where
  | deregistered
  | authenticating
  | securing
  /-- Attach: authentication and security mode control done, the decision is pending. -/
  | deciding
  | attachWait
  | registered
  | tauDeciding
  | tauWait
  | detaching
  deriving DecidableEq, Repr

/-- ESM procedure in progress. -/
inductive Esm where
  | activating (b : Bearer)
  | deactivating (ebi : Nat)
  deriving DecidableEq, Repr

/-- Timers of the MME. -/
inductive MmeT where
  | t3460
  | t3450
  | t3422
  | t3485
  | t3495
  deriving DecidableEq, Repr

instance : Enum MmeT where
  all := [.t3460, .t3450, .t3422, .t3485, .t3495]
  complete t := by cases t <;> simp
  nodup := by decide

structure MmeState where
  emm : MmeEmm := .deregistered
  retx : Nat := 0
  esmRetx : Nat := 0
  /-- Information elements of the last request (compared for retransmissions). -/
  info : Nat := 0
  /-- The UE was registered when a new attach started. -/
  known : Bool := false
  /-- A UE detach received during a tracking area update, to progress afterwards. -/
  pendingDetach : Bool := false
  detachKind : NetDetach := .reattachRequired
  /-- Default bearer of the attach being accepted. -/
  attachEbi : Nat := 0
  bearers : List Bearer := []
  esm : Option Esm := none
  deriving DecidableEq, Repr

/-- Decisions of the MME and events from the lower layers. -/
inductive MmeCmd where
  | acceptAttach (ebi : Nat)
  | rejectAttach (cause : Nat)
  | rejectAuth
  | acceptTau
  | rejectTau (cause : Nat)
  | detach (kind : NetDetach)
  | activateDefault (ebi : Nat)
  | activateDedicated (ebi linked : Nat)
  | deactivate (ebi : Nat)
  | lowerLayerFailure
  deriving DecidableEq, Repr

/-- The timers that the state says are running. -/
def mmeTimers (s : MmeState) : MmeT → Bool
  | .t3460 => s.emm == .authenticating || s.emm == .securing
  | .t3450 => s.emm == .attachWait || s.emm == .tauWait
  | .t3422 => s.emm == .detaching
  | .t3485 => match s.esm with
    | some (.activating _) => true
    | _ => false
  | .t3495 => match s.esm with
    | some (.deactivating _) => true
    | _ => false

/-- Timer values, in ticks (default values in seconds). -/
def mmeDefaults : TimerConfig MmeT
  | .t3460 => 6
  | .t3450 => 6
  | .t3422 => 6
  | .t3485 => 8
  | .t3495 => 8

abbrev MmeOut := Dl ⊕ Empty

abbrev MmeRes := MmeState × List (TimerCmd MmeT) × List MmeOut

def reply (m : Dl) : MmeOut := .inl m

namespace Mme

variable (cfg : TimerConfig MmeT)

def stopEmm : List (TimerCmd MmeT) := [.stop .t3460, .stop .t3450, .stop .t3422]

def stopEsm : List (TimerCmd MmeT) := [.stop .t3485, .stop .t3495]

def noChange (s : MmeState) : MmeRes := (s, [], [])

/-! ## Common steps -/

/-- EMM-DEREGISTERED: all timers stop and the bearer contexts are deleted. -/
@[req "REQ-24301-5.5.2.2.2-003"]
def deregister (s : MmeState) (out : List MmeOut := []) : MmeRes :=
  ({ s with
      emm := .deregistered, known := false, pendingDetach := false, bearers := [], esm := none },
    stopEmm ++ stopEsm, out)

/-- Back in EMM-REGISTERED with no EMM procedure running. -/
def backToRegistered (s : MmeState) (out : List MmeOut := []) : MmeRes :=
  ({ s with emm := .registered, known := false, pendingDetach := false }, stopEmm, out)

/-- Start of the authentication of a new attach: AUTHENTICATION REQUEST and T3460. -/
def startAuth (s : MmeState) (info : Nat) (known : Bool) : MmeRes :=
  ({ s with
      emm := .authenticating, retx := 0, info := info, known := known, pendingDetach := false },
    stopEmm ++ [.start .t3460 (cfg .t3460)], [reply (.authRequest .valid)])

/-- A new attach replaces the context: the bearers are deleted first. -/
def restartAttach (s : MmeState) (info : Nat) : MmeRes :=
  let r := startAuth cfg { s with bearers := [], esm := none } info false
  (r.1, stopEsm ++ r.2.1, r.2.2)

/-- The attach being authenticated is aborted: the previous registration is kept if any. -/
def abortAttach (s : MmeState) : MmeRes :=
  if s.known then backToRegistered s else deregister s

/-- ATTACH ACCEPT with the default bearer, T3450 running. -/
@[req "REQ-24301-5.5.1.2.4-004"]
def sendAttachAccept (s : MmeState) (ebi : Nat) : MmeRes :=
  ({ s with
      emm := .attachWait, retx := 0, attachEbi := ebi, bearers := Bearer.addDefault [] ebi,
      esm := none },
    stopEsm ++ stopEmm ++ [.start .t3450 (cfg .t3450)], [reply (.attachAccept ebi)])

/-- TRACKING AREA UPDATE ACCEPT with a new GUTI: T3450 runs until COMPLETE. -/
@[req "REQ-24301-5.5.3.2.4-001"]
def sendTauAccept (s : MmeState) : MmeRes :=
  ({ s with emm := .tauWait, retx := 0 },
    stopEmm ++ [.start .t3450 (cfg .t3450)], [reply .tauAccept])

/-! ## Messages from the UE -/

/-- ATTACH REQUEST after ATTACH ACCEPT and before ATTACH COMPLETE: identical information elements
get the ACCEPT again with T3450 restarted and the counter unchanged; different ones start a new
attach. -/
@[req "REQ-24301-5.5.1.2.7-008" "REQ-24301-5.5.1.2.7-009"]
def attachRequestWhileWaiting (s : MmeState) (info : Nat) : MmeRes :=
  if info = s.info then
    (s, [.start .t3450 (cfg .t3450)], [reply (.attachAccept s.attachEbi)])
  else restartAttach cfg s info

/-- ATTACH REQUEST before an answer was sent: identical ones are ignored, different ones restart
the procedure. -/
@[req "REQ-24301-5.5.1.2.7-010" "REQ-24301-5.5.1.2.7-011"]
def attachRequestWhileDeciding (s : MmeState) (info : Nat) : MmeRes :=
  if info = s.info then noChange s else startAuth cfg s info s.known

/-- ATTACH REQUEST while a network initiated detach runs. -/
@[req "REQ-24301-5.5.2.3.5-007" "REQ-24301-5.5.2.3.5-008" "REQ-24301-5.5.2.3.5-009"]
def attachRequestWhileDetaching (s : MmeState) (info : Nat) : MmeRes :=
  if s.detachKind.keepsEps || s.detachKind = .reattachRequired then restartAttach cfg s info
  else noChange s

def onAttachRequest (s : MmeState) (info : Nat) : MmeRes :=
  match s.emm with
  | .deregistered => startAuth cfg s info false
  | .authenticating | .securing | .deciding => attachRequestWhileDeciding cfg s info
  | .attachWait => attachRequestWhileWaiting cfg s info
  | .registered | .tauDeciding | .tauWait => startAuth cfg s info true
  | .detaching => attachRequestWhileDetaching cfg s info

/-- TRACKING AREA UPDATE REQUEST received before ATTACH COMPLETE: T3450 stops and the update is
rejected with cause #10 "implicitly detached". -/
@[req "REQ-24301-5.5.1.2.7-013"]
def tauWhileAttachWaiting (s : MmeState) : MmeRes := deregister s [reply (.tauReject 10)]

/-- Security mode control collides with the update: it is aborted and the UE's procedure goes
on. -/
@[req "REQ-24301-5.4.3.7-004"]
def tauWhileSecuring (s : MmeState) (info : Nat) : MmeRes :=
  if s.known then ({ s with emm := .tauDeciding, info := info, known := false }, stopEmm, [])
  else deregister s [reply (.tauReject 10)]

/-- A second update request before the answer. -/
@[req "REQ-24301-5.5.3.2.7-012" "REQ-24301-5.5.3.2.7-013"]
def tauWhileTauDeciding (s : MmeState) (info : Nat) : MmeRes :=
  if info = s.info then noChange s else ({ s with info := info }, [], [])

/-- An update request after the ACCEPT and before the COMPLETE. -/
@[req "REQ-24301-5.5.3.2.7-009" "REQ-24301-5.5.3.2.7-010"]
def tauWhileTauWaiting (s : MmeState) (info : Nat) : MmeRes :=
  if info = s.info then (s, [.start .t3450 (cfg .t3450)], [reply .tauAccept])
  else ({ s with emm := .tauDeciding, info := info }, stopEmm, [])

/-- An update request during a network initiated detach. -/
@[req "REQ-24301-5.5.2.3.5-010" "REQ-24301-5.5.2.3.5-011"]
def tauWhileDetaching (s : MmeState) (info : Nat) : MmeRes :=
  if s.detachKind.keepsEps then ({ s with emm := .tauDeciding, info := info }, stopEmm, [])
  else noChange s

def onTauRequest (s : MmeState) (info : Nat) : MmeRes :=
  match s.emm with
  | .deregistered => (s, [], [reply (.tauReject 10)])
  | .registered => ({ s with emm := .tauDeciding, info := info }, stopEmm, [])
  | .attachWait => tauWhileAttachWaiting s
  | .authenticating | .securing | .deciding => tauWhileSecuring s info
  | .tauDeciding => tauWhileTauDeciding s info
  | .tauWait => tauWhileTauWaiting cfg s info
  | .detaching => tauWhileDetaching s info

/-- DETACH REQUEST at switch off: everything is aborted and no answer is sent. -/
@[req "REQ-24301-5.5.2.3.5-005" "REQ-24301-5.5.3.2.7-017"]
def onSwitchOff (s : MmeState) : MmeRes := deregister s

/-- DETACH REQUEST without switch off: DETACH ACCEPT and EMM-DEREGISTERED. During a tracking area
update the detach waits for its completion; during the network's own detach the ACCEPT is sent
and the network detach goes on. -/
@[req "REQ-24301-5.5.2.2.2-001" "REQ-24301-5.5.2.3.5-006"]
def onDetachNoSwitchOff (s : MmeState) : MmeRes :=
  match s.emm with
  | .tauDeciding | .tauWait => ({ s with pendingDetach := true }, [], [])
  | .detaching => (s, [], [reply .detachAccept])
  | .deregistered => (s, [], [reply .detachAccept])
  | _ => deregister s [reply .detachAccept]

/-- SERVICE REQUEST during a network initiated detach is served when the detach keeps the EPS
attach, and ignored otherwise. -/
@[req "REQ-24301-5.5.2.3.5-012" "REQ-24301-5.5.2.3.5-013"]
def onServiceRequest (s : MmeState) : MmeRes :=
  match s.emm with
  | .registered => (s, [], [reply .serviceAccept])
  | .detaching => if s.detachKind.keepsEps then (s, [], [reply .serviceAccept]) else noChange s
  | .deregistered => (s, [], [reply (.serviceReject 10)])
  | _ => noChange s

def onAuthResponse (s : MmeState) : MmeRes :=
  if s.emm = .authenticating then
    ({ s with emm := .securing, retx := 0 },
      stopEmm ++ [.start .t3460 (cfg .t3460)], [reply .securityModeCommand])
  else noChange s

/-- AUTHENTICATION FAILURE: the MME obtains a new challenge and sends it. -/
def onAuthFailure (s : MmeState) : MmeRes :=
  if s.emm = .authenticating then
    (s, [.start .t3460 (cfg .t3460)], [reply (.authRequest .valid)])
  else noChange s

/-- SECURITY MODE COMPLETE: an attach of an already registered UE that proved genuine deletes its
old contexts, then the decision is pending. -/
def onSecurityModeComplete (s : MmeState) : MmeRes :=
  if s.emm = .securing then
    if s.known then
      ({ s with emm := .deciding, known := false, bearers := [], esm := none },
        stopEmm ++ stopEsm, [])
    else ({ s with emm := .deciding }, stopEmm, [])
  else noChange s

def onAttachComplete (s : MmeState) : MmeRes :=
  if s.emm = .attachWait then backToRegistered s else noChange s

/-- TRACKING AREA UPDATE COMPLETE ends the update and progresses a pending detach. -/
def onTauComplete (s : MmeState) : MmeRes :=
  if s.emm = .tauWait then
    if s.pendingDetach then deregister s [reply .detachAccept] else backToRegistered s
  else noChange s

/-- A DETACH REQUEST before ATTACH COMPLETE aborts the attach and the detach goes on, with and
without switch off. -/
@[req "REQ-24301-5.5.1.2.7-015"]
theorem detach_abortsAttach (s : MmeState) (h : s.emm = .attachWait) :
    (onSwitchOff s).1.emm = .deregistered ∧ (onDetachNoSwitchOff s).1.emm = .deregistered ∧
      (onDetachNoSwitchOff s).2.2 = [reply .detachAccept] := by
  simp [onSwitchOff, onDetachNoSwitchOff, deregister, h]

/-- A detach without switch off during a tracking area update is progressed once the update has
completed. -/
@[req "REQ-24301-5.5.3.2.7-018"]
theorem detach_afterUpdate (s : MmeState) :
    (s.emm = .tauWait →
      (onDetachNoSwitchOff s).2.2 = [] ∧
        (onTauComplete (onDetachNoSwitchOff s).1).1.emm = .deregistered ∧
        (onTauComplete (onDetachNoSwitchOff s).1).2.2 = [reply .detachAccept]) ∧
      (s.emm = .tauDeciding →
        (onDetachNoSwitchOff s).2.2 = [] ∧
          (onTauComplete (sendTauAccept cfg (onDetachNoSwitchOff s).1).1).1.emm =
            .deregistered) := by
  constructor <;> intro h <;> simp [onDetachNoSwitchOff, onTauComplete, sendTauAccept, deregister, h]

@[req "REQ-24301-5.5.2.3.3-001" "REQ-24301-5.5.2.3.3-002"]
def onDetachAccept (s : MmeState) : MmeRes :=
  if s.emm = .detaching then
    if s.detachKind.keepsEps then backToRegistered s else deregister s
  else noChange s

def onActivateAccept (s : MmeState) (ebi : Nat) : MmeRes :=
  match s.esm with
  | some (.activating b) =>
    if b.ebi = ebi then
      match b.linked with
      | none =>
        ({ s with bearers := Bearer.addDefault s.bearers ebi, esm := none }, [.stop .t3485], [])
      | some l =>
        ({ s with bearers := (Bearer.addDedicated s.bearers ebi l).getD s.bearers, esm := none },
          [.stop .t3485], [])
    else noChange s
  | _ => noChange s

def onActivateReject (s : MmeState) (ebi : Nat) : MmeRes :=
  match s.esm with
  | some (.activating b) =>
    if b.ebi = ebi then ({ s with esm := none }, [.stop .t3485], []) else noChange s
  | _ => noChange s

def onDeactivateAccept (s : MmeState) (ebi : Nat) : MmeRes :=
  match s.esm with
  | some (.deactivating e) =>
    if e = ebi then
      ({ s with bearers := Bearer.remove s.bearers ebi, esm := none }, [.stop .t3495], [])
    else noChange s
  | _ => noChange s

def onUl (s : MmeState) : Ul → MmeRes
  | .attachRequest i => onAttachRequest cfg s i
  | .attachComplete _ => onAttachComplete s
  | .tauRequest i => onTauRequest cfg s i
  | .tauComplete => onTauComplete s
  | .serviceRequest => onServiceRequest s
  | .detachRequest true => onSwitchOff s
  | .detachRequest false => onDetachNoSwitchOff s
  | .detachAccept => onDetachAccept s
  | .authResponse => onAuthResponse cfg s
  | .authFailure _ => onAuthFailure cfg s
  | .securityModeComplete => onSecurityModeComplete s
  | .activateAccept e => onActivateAccept s e
  | .activateReject e _ => onActivateReject s e
  | .deactivateAccept e => onDeactivateAccept s e

/-! ## Decisions and lower layer events -/

/-- A lower layer failure before the answer of the UE. -/
@[req "REQ-24301-5.5.1.2.7-001" "REQ-24301-5.4.2.7-001"
  "REQ-24301-5.4.3.7-001"]
def onLowerLayerFailure (s : MmeState) : MmeRes :=
  match s.emm with
  | .attachWait => deregister s
  | .tauWait => backToRegistered s
  | .authenticating | .securing => abortAttach s
  | .detaching => if s.detachKind.keepsEps then backToRegistered s else deregister s
  | _ => noChange s

def onCmd (s : MmeState) : MmeCmd → MmeRes
  | .acceptAttach e => if s.emm = .deciding then sendAttachAccept cfg s e else noChange s
  | .rejectAttach c =>
    if s.emm = .deciding then deregister s [reply (.attachReject c)] else noChange s
  | .rejectAuth =>
    if s.emm = .authenticating then
      let r := abortAttach s
      (r.1, r.2.1, reply .authReject :: r.2.2)
    else noChange s
  | .acceptTau => if s.emm = .tauDeciding then sendTauAccept cfg s else noChange s
  | .rejectTau c =>
    if s.emm = .tauDeciding then
      if permanentCause c || c = 9 || c = 10 then deregister s [reply (.tauReject c)]
      else backToRegistered s [reply (.tauReject c)]
    else noChange s
  | .detach k =>
    if s.emm = .registered then
      ({ s with emm := .detaching, retx := 0, detachKind := k },
        stopEmm ++ [.start .t3422 (cfg .t3422)], [reply (.detachRequest k)])
    else noChange s
  | .activateDefault e =>
    if s.emm = .registered && s.esm = none then
      ({ s with esm := some (.activating ⟨e, none⟩), esmRetx := 0 },
        [.start .t3485 (cfg .t3485)], [reply (.activateDefault e)])
    else noChange s
  | .activateDedicated e l =>
    if s.emm = .registered && s.esm = none && l != e && Bearer.hasDefault s.bearers l then
      ({ s with esm := some (.activating ⟨e, some l⟩), esmRetx := 0 },
        [.start .t3485 (cfg .t3485)], [reply (.activateDedicated e l)])
    else noChange s
  -- Modelling restriction: the only remaining PDN connection is never deactivated here.
  | .deactivate e =>
    if s.emm = .registered && s.esm = none && s.bearers.any (·.ebi == e) &&
        !(Bearer.remove s.bearers e).isEmpty then
      ({ s with esm := some (.deactivating e), esmRetx := 0 },
        [.start .t3495 (cfg .t3495)], [reply (.deactivate e)])
    else noChange s
  | .lowerLayerFailure => onLowerLayerFailure s

/-- ATTACH REQUEST of a registered UE: the old contexts are deleted once the UE has proved genuine,
and are left unchanged when its authentication fails. -/
@[req "REQ-24301-5.5.1.2.7-012"]
theorem attachWhileRegistered_context (s : MmeState) (h : s.known = true) :
    (s.emm = .securing →
      (onSecurityModeComplete s).1.bearers = [] ∧ (onSecurityModeComplete s).1.esm = none) ∧
      (s.emm = .authenticating →
        (onCmd cfg s .rejectAuth).1.bearers = s.bearers ∧
          (onCmd cfg s .rejectAuth).1.esm = s.esm) := by
  constructor <;> intro h' <;>
    simp [onSecurityModeComplete, onCmd, abortAttach, backToRegistered, h, h']

/-! ## Timer expiries: four retransmissions, abort on the fifth expiry -/

/-- T3460: the AUTHENTICATION REQUEST or SECURITY MODE COMMAND is retransmitted; on the fifth
expiry the procedure is aborted. -/
@[req "REQ-24301-5.4.2.7-002" "REQ-24301-5.4.3.7-002"
  "REQ-24301-5.4.3.7-003"]
def onT3460 (s : MmeState) : MmeRes :=
  if s.emm = .authenticating || s.emm = .securing then
    if s.retx < 4 then
      ({ s with retx := s.retx + 1 }, [.start .t3460 (cfg .t3460)],
        [reply (if s.emm = .authenticating then .authRequest .valid else .securityModeCommand)])
    else abortAttach s
  else noChange s

/-- T3450 during an attach: retransmission of ATTACH ACCEPT, then abort and
EMM-DEREGISTERED. -/
@[req "REQ-24301-5.5.1.2.7-005" "REQ-24301-5.5.1.2.7-006"]
def onT3450Attach (s : MmeState) : MmeRes :=
  if s.retx < 4 then
    ({ s with retx := s.retx + 1 }, [.start .t3450 (cfg .t3450)],
      [reply (.attachAccept s.attachEbi)])
  else deregister s

/-- T3450 during a tracking area update: retransmission of the ACCEPT, then abort; the UE stays
registered. -/
@[req "REQ-24301-5.5.3.2.7-007"]
def onT3450Tau (s : MmeState) : MmeRes :=
  if s.retx < 4 then
    ({ s with retx := s.retx + 1 }, [.start .t3450 (cfg .t3450)], [reply .tauAccept])
  else backToRegistered s

/-- T3422: retransmission of DETACH REQUEST, then abort: the EMM state is unchanged for "IMSI
detach" kinds, else EMM-DEREGISTERED. -/
@[req "REQ-24301-5.5.2.3.5-001" "REQ-24301-5.5.2.3.5-002" "REQ-24301-5.5.2.3.5-003"]
def onT3422 (s : MmeState) : MmeRes :=
  if s.emm = .detaching then
    if s.retx < 4 then
      ({ s with retx := s.retx + 1 }, [.start .t3422 (cfg .t3422)],
        [reply (.detachRequest s.detachKind)])
    else if s.detachKind.keepsEps then backToRegistered s else deregister s
  else noChange s

/-- T3485: the activation request is retransmitted four times, then the activation is aborted. -/
@[req "REQ-24301-6.4.1.6-001" "REQ-24301-6.4.1.6-002" "REQ-24301-6.4.2.6-001"
  "REQ-24301-6.4.2.6-002"]
def onT3485 (s : MmeState) : MmeRes :=
  match s.esm with
  | some (.activating b) =>
    if s.esmRetx < 4 then
      ({ s with esmRetx := s.esmRetx + 1 }, [.start .t3485 (cfg .t3485)],
        [reply (match b.linked with
          | none => .activateDefault b.ebi
          | some l => .activateDedicated b.ebi l)])
    else ({ s with esm := none }, [.stop .t3485], [])
  | _ => noChange s

/-- T3495: the DEACTIVATE request is retransmitted four times, then the context is deactivated
locally. -/
@[req "REQ-24301-6.4.4.5-001" "REQ-24301-6.4.4.5-002"]
def onT3495 (s : MmeState) : MmeRes :=
  match s.esm with
  | some (.deactivating e) =>
    if s.esmRetx < 4 then
      ({ s with esmRetx := s.esmRetx + 1 }, [.start .t3495 (cfg .t3495)],
        [reply (.deactivate e)])
    else ({ s with bearers := Bearer.remove s.bearers e, esm := none }, [.stop .t3495], [])
  | _ => noChange s

def onExpiry (s : MmeState) : MmeT → MmeRes
  | .t3460 => onT3460 cfg s
  | .t3450 =>
    if s.emm = .attachWait then onT3450Attach cfg s
    else if s.emm = .tauWait then onT3450Tau cfg s
    else noChange s
  | .t3422 => onT3422 cfg s
  | .t3485 => onT3485 cfg s
  | .t3495 => onT3495 cfg s

def handle (_tc : TCtx MmeT) (s : MmeState) : TEvent (Ul ⊕ MmeCmd) MmeT → MmeRes
  | .input (.inl m) => onUl cfg s m
  | .input (.inr c) => onCmd cfg s c
  | .expiry t => onExpiry cfg s t

end Mme

/-- The MME machine for one UE. -/
def mmeTimed (cfg : TimerConfig MmeT := mmeDefaults) :
    TimedMachine MmeState (Ul ⊕ MmeCmd) MmeOut MmeT where
  init := {}
  handle := Mme.handle cfg

end FiveGLean.TS24301.Machine
