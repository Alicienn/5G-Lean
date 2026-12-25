/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Paging

/-!
# TS 24.501 clauses 5.6.3.1 to 5.6.3.5: notification procedure

The network uses the NOTIFICATION message in two cases (clause 5.6.3.1):

* case a (`Kind.overThreeGpp`): sent over 3GPP access with access type non-3GPP, to
  have the UE re-establish the user plane of non-3GPP PDU sessions;
* case b (`Kind.overNonThreeGpp`): sent over non-3GPP access with access type 3GPP,
  for PDU sessions or signalling of 3GPP access.

The AMF sends it and starts T3565; a SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST,
REGISTRATION REQUEST or the NGAP resume or path switch indication, or a NOTIFICATION
RESPONSE, stops T3565. On the fifth expiry the procedure is aborted.

* Network side: `decide` (send or not), `syncPdus` (the PDU session status of a
  NOTIFICATION RESPONSE) and the machine `amf` with T3565.
* UE side: `ueOuts` and the machine `ue`, with the abnormal cases of clause 5.6.3.5.

The service request and registration procedures are outputs (`UeAction`) to be
wired to those procedures. Everything in this module lives in namespace
`FiveGLean.TS24501.MM.Notif.Notification`.
-/

namespace FiveGLean.TS24501.MM.Notif.Notification

open FiveGLean.Core FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Notif

/-- The two cases of clause 5.6.3.1. -/
inductive Kind where
  | overThreeGpp
  | overNonThreeGpp
  deriving DecidableEq, Repr

/-- The access the NOTIFICATION is sent over. -/
def Kind.via : Kind → Access
  | .overThreeGpp => .threeGpp
  | .overNonThreeGpp => .nonThreeGpp

/-- The access type the NOTIFICATION indicates. -/
def Kind.accessType : Kind → Access
  | .overThreeGpp => .nonThreeGpp
  | .overNonThreeGpp => .threeGpp

/-! ## Network side -/

/-- A PDU session as the AMF knows it. -/
structure Pdu where
  psi : Nat
  ma : Bool := false
  /-- Not in 5GSM state PDU SESSION INACTIVE on the AMF side. -/
  active : Bool := true
  /-- Single access: associated with 3GPP access. MA: user-plane resources
  established on 3GPP access. -/
  on3gpp : Bool := true
  /-- MA: user-plane resources established on non-3GPP access. -/
  onNon3gpp : Bool := false
  /-- Associated with multicast MBS sessions. -/
  multicast : Bool := false
  deriving DecidableEq, Repr

/-- What the AMF does with the PDU sessions after a NOTIFICATION RESPONSE with
a PDU session status IE. -/
structure Sync where
  /-- Local release of these PDU sessions (and request to the SMF). -/
  released : List Nat := []
  /-- Local release of the 3GPP access user-plane resources of these MA PDU sessions
  (and request to the SMF). -/
  upReleased : List Nat := []
  /-- The SMF considers the UE removed from the multicast MBS sessions associated
  with these PDU sessions. -/
  multicastRemoved : List Nat := []
  deriving DecidableEq, Repr

/-- The PDU session status of a NOTIFICATION RESPONSE lists the PDU sessions the UE
has not in 5GSM state PDU SESSION INACTIVE. Single access PDU sessions of 3GPP access
that are active at the AMF but not in the list are released; MA PDU sessions with
user-plane resources only on 3GPP access (at the AMF) but not in the list are
released; MA PDU sessions with resources on both accesses have their 3GPP access
resources released. -/
@[req "REQ-24501-5.6.3.3-006" "REQ-24501-5.6.3.3-008" "REQ-24501-5.6.3.3-010"
  "REQ-24501-5.6.3.3-012" "REQ-24501-5.6.3.3-013" "REQ-24501-5.6.3.3-015"]
def syncPdus (pdus : List Pdu) (ue : List Nat) : Sync :=
  let gone := pdus.filter fun p => p.active && p.on3gpp && !ue.contains p.psi
  let single := gone.filter fun p => !p.ma
  let maWhole := gone.filter fun p => p.ma && !p.onNon3gpp
  let maUp := gone.filter fun p => p.ma && p.onNon3gpp
  { released := (single ++ maWhole).map (·.psi),
    upReleased := maUp.map (·.psi),
    multicastRemoved := ((single ++ maWhole ++ maUp).filter (·.multicast)).map (·.psi) }

/-- What the AMF does when the procedure is aborted in case b ("may either"). -/
inductive AbortB where
  | page
  | notifySmf
  deriving DecidableEq, Repr

/-- Implementation choices of the AMF. -/
structure AmfConfig where
  /-- T3565 in ticks. -/
  t3565 : Nat
  /-- The AMF follows the "should" of the paging restriction. -/
  applyRestriction : Bool := true
  /-- The PDU sessions of the UE, as the AMF knows them. -/
  pdus : List Pdu := []
  /-- "Should" notify the SMF that the UE is unreachable (NOTIFICATION RESPONSE; case
  a abort). -/
  notifySmfUnreachable : Bool := true
  /-- "Should" notify the SMF that the UE was reachable but did not accept the
  re-establishment. -/
  notifySmfReachable : Bool := true
  /-- Case a abort: "may" enter 5GMM-IDLE mode over 3GPP access. -/
  enterIdleOnAbort : Bool := false
  /-- Case b abort: page or notify the SMF (operator policy). -/
  abortB : AbortB := .notifySmf
  /-- A trigger while a NOTIFICATION procedure is in progress is dropped (implementation
  choice; the specification is silent). When `false`, the new NOTIFICATION replaces the
  procedure in progress and T3565 is restarted. -/
  dropTriggerWhileBusy : Bool := true

/-- The facts that decide whether the AMF sends a NOTIFICATION. -/
structure Facts where
  kind : Kind
  pending : Pending
  restriction : Option Restriction := none
  /-- The MUSIM UE supports the paging indication for voice services. -/
  musimVoiceInd : Bool := false
  /-- The network has indicated "paging indication for voice services supported". -/
  netVoiceInd : Bool := false
  /-- The NOTIFICATION would re-establish user-plane resources of PDU sessions
  associated with non-3GPP access over 3GPP access. -/
  reestablishNon3gppUp : Bool := false
  /-- All PDU sessions established over 3GPP access are control plane only. -/
  all3gppCpOnly : Bool := false
  /-- The UE is in the modes that clause 5.6.3.1 requires for the case. -/
  modesOk : Bool := true
  /-- The UE is in MICO mode and the network determines the unavailability period
  is activated for it (case b). -/
  unavailable : Bool := false
  deriving DecidableEq, Repr

/-- Why no NOTIFICATION is sent. -/
inductive NotSent where
  | modes
  | cpOnly
  | unavailable
  /-- Voice service downlink data over non-3GPP access, with the paging indication
  for voice services supported on both sides. -/
  | voiceOverNon3gpp
  | restricted
  | busy
  deriving DecidableEq, Repr

/-- Voice downlink data with the paging indication for voice services in use. -/
@[req "REQ-24501-5.6.3.1-003" "REQ-24501-5.6.3.1-004" "REQ-24501-5.6.3.1-005"]
def voiceBlocked (f : Facts) : Bool := f.pending.isVoiceData && f.musimVoiceInd && f.netVoiceInd

/-- Does the stored paging restriction forbid the NOTIFICATION (case b)? Voice
user data counts as an exception only if the MUSIM UE does not support the paging
indication for voice services or the network has not indicated it. -/
@[req "REQ-24501-5.6.3.2-003"]
def restricted (cfg : AmfConfig) (f : Facts) : Bool :=
  cfg.applyRestriction && (match f.restriction with
    | some r => !r.permitsWith (!(f.musimVoiceInd && f.netVoiceInd)) f.pending
    | none => false)

/-- Does the network send a NOTIFICATION? It shall not use it to re-establish
non-3GPP user-plane resources over 3GPP access if all 3GPP PDU sessions are control
plane only, and shall not use it over non-3GPP access for voice service data when
the paging indication for voice services is in use. -/
@[req "REQ-24501-5.6.3.1-001" "REQ-24501-5.6.3.1-002"]
def decide (cfg : AmfConfig) (f : Facts) : Option NotSent :=
  if !f.modesOk then some .modes
  else if f.kind == .overThreeGpp && f.reestablishNon3gppUp && f.all3gppCpOnly then some .cpOnly
  else if f.kind == .overNonThreeGpp && f.unavailable then some .unavailable
  else if f.kind == .overNonThreeGpp && voiceBlocked f then some .voiceOverNon3gpp
  else if f.kind == .overNonThreeGpp && restricted cfg f then some .restricted
  else none

/-- The kind of request that stops T3565. -/
inductive ReqKind where
  | serviceRequest
  | controlPlaneServiceRequest
  | registrationRequest
  deriving DecidableEq, Repr

/-- Inputs of the AMF. -/
inductive AmfIn where
  | trigger (f : Facts)
  /-- A SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST or REGISTRATION REQUEST
  was received, and whether user-plane resources of PDU sessions need to be
  re-established. -/
  | request (k : ReqKind) (upToReestablish : Bool)
  /-- The lower layer indicates an NGAP UE context resume request or path switch
  request. -/
  | contextResume
  /-- A NOTIFICATION RESPONSE over non-3GPP access, with the PDU session status IE
  (the PDU sessions the UE has not in state PDU SESSION INACTIVE). -/
  | response (status : Option (List Nat))
  /-- A DEREGISTRATION REQUEST. -/
  | deregistrationRequest
  deriving DecidableEq, Repr

/-- Outputs of the AMF. -/
inductive AmfOut where
  /-- A NOTIFICATION over `via` with the access type IE. -/
  | notification (via : Access) (accessType : Access)
  | notSent (why : NotSent)
  | proceedServiceRequest
  | proceedRegistration
  | proceedDeregistration
  | notifySmfReachableNotAccepted
  | notifySmfUnreachable
  | localRelease (psis : List Nat)
  | upLocalRelease (psis : List Nat)
  /-- The AMF requests the SMF to perform the same local release (all PDU sessions or the
  3GPP access user-plane resources of MA PDU sessions); for multicast MBS sessions the SMF
  considers the UE removed (`multicastRemoved`). -/
  | smfLocalRelease (psis : List Nat)
  | smfUpLocalRelease (psis : List Nat)
  | multicastRemoved (psis : List Nat)
  | enterIdle3gpp
  | page3gpp
  | aborted
  deriving DecidableEq, Repr

/-- State of the AMF: the case in progress and its number of retransmissions. -/
structure AmfNotif where
  pending : Option (Kind × Nat) := none
  deriving DecidableEq, Repr

/-- The actions of the AMF after the fifth expiry of T3565. -/
@[req "REQ-24501-5.6.3.4-003" "REQ-24501-5.6.3.4-004" "REQ-24501-5.6.3.4-005"
  "REQ-24501-5.6.3.4-006" "REQ-24501-5.6.3.4-007"]
def abortActions (cfg : AmfConfig) : Kind → List AmfOut
  | .overThreeGpp =>
    (if cfg.notifySmfUnreachable then [.notifySmfUnreachable] else []) ++
      (if cfg.enterIdleOnAbort then [.enterIdle3gpp] else [])
  | .overNonThreeGpp =>
    match cfg.abortB with
    | .page => [.page3gpp]
    | .notifySmf => [.notifySmfUnreachable]

/-- The outputs for a PDU session status in a NOTIFICATION RESPONSE. -/
@[req "REQ-24501-5.6.3.3-007" "REQ-24501-5.6.3.3-011" "REQ-24501-5.6.3.3-014"]
def syncOuts (cfg : AmfConfig) : Option (List Nat) → List AmfOut
  | none => []
  | some ue =>
    let r := syncPdus cfg.pdus ue
    (if r.released.isEmpty then [] else [.localRelease r.released, .smfLocalRelease r.released]) ++
      (if r.upReleased.isEmpty then [] else [.upLocalRelease r.upReleased, .smfUpLocalRelease r.upReleased]) ++
      (if r.multicastRemoved.isEmpty then [] else [.multicastRemoved r.multicastRemoved])

/-- The AMF handler. -/
@[req "REQ-24501-5.6.3.2-001" "REQ-24501-5.6.3.3-001" "REQ-24501-5.6.3.3-002"
  "REQ-24501-5.6.3.3-003" "REQ-24501-5.6.3.3-004" "REQ-24501-5.6.3.4-001"
  "REQ-24501-5.6.3.4-002" "REQ-24501-5.6.3.4-008"]
def amfHandle (cfg : AmfConfig) (_ : TCtx AmfTimer) (s : AmfNotif) :
    TEvent AmfIn AmfTimer → AmfNotif × List (TimerCmd AmfTimer) × List AmfOut
  | .input (.trigger f) =>
    match s.pending with
    | some _ =>
      if cfg.dropTriggerWhileBusy then (s, [], [.notSent .busy])
      else
        match decide cfg f with
        | some why => (s, [], [.notSent why])
        | none =>
          (⟨some (f.kind, 0)⟩, [.stop .t3565, .start .t3565 cfg.t3565],
            [.notification f.kind.via f.kind.accessType])
    | none =>
      match decide cfg f with
      | some why => (s, [], [.notSent why])
      | none =>
        (⟨some (f.kind, 0)⟩, [.start .t3565 cfg.t3565], [.notification f.kind.via f.kind.accessType])
  | .input (.request k up) =>
    match s.pending with
    | some _ =>
      (⟨none⟩, [.stop .t3565],
        (match k with
          | .registrationRequest => [.proceedRegistration]
          | _ => [.proceedServiceRequest]) ++
        (if !up && cfg.notifySmfReachable
          then [.notifySmfReachableNotAccepted] else []))
    | none => (s, [], [])
  | .input .contextResume =>
    match s.pending with
    | some _ => (⟨none⟩, [.stop .t3565], [])
    | none => (s, [], [])
  | .input (.response st) =>
    -- the effects do not depend on T3565 still running (e.g. after the fifth expiry)
    (⟨none⟩, (match s.pending with | some _ => [.stop .t3565] | none => []),
      (if cfg.notifySmfUnreachable then [.notifySmfUnreachable] else []) ++ syncOuts cfg st)
  | .input .deregistrationRequest =>
    match s.pending with
    | some _ => (⟨none⟩, [.stop .t3565], [.proceedDeregistration])
    | none => (s, [], [])
  | .expiry .t3565 =>
    match s.pending with
    | some (k, n) =>
      if n < 4 then
        (⟨some (k, n + 1)⟩, [.start .t3565 cfg.t3565], [.notification k.via k.accessType])
      else (⟨none⟩, [], .aborted :: abortActions cfg k)
    | none => (s, [], [])
  | .expiry _ => (s, [], [])

/-- The AMF. -/
def amf (cfg : AmfConfig) : TimedMachine AmfNotif AmfIn AmfOut AmfTimer :=
  { init := {}, handle := amfHandle cfg }

/-- While T3565 runs (a notification is pending), the AMF stops it when a
REGISTRATION REQUEST is received. -/
@[req "REQ-24501-5.5.1.3.4-003"]
theorem registrationRequest_stops_t3565 (cfg : AmfConfig) (ctx : TCtx AmfTimer) (s : AmfNotif)
    (up : Bool) (h : s.pending.isSome = true) :
    (amfHandle cfg ctx s (.input (.request .registrationRequest up))).2.1 = [.stop .t3565] := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  simp [amfHandle, hp]

/-! ## UE side -/

/-- A PDU session as the UE knows it. -/
structure UePdu where
  psi : Nat
  ma : Bool := false
  /-- Not in 5GSM state PDU SESSION INACTIVE. -/
  active : Bool := true
  /-- Single access: associated with 3GPP access. MA: user-plane resources
  established on 3GPP access. -/
  on3gpp : Bool := true
  deriving DecidableEq, Repr

/-- The PDU session status IE of a NOTIFICATION RESPONSE: the single access PDU
sessions associated with 3GPP access and the MA PDU sessions with 3GPP user-plane
resources that are not in state PDU SESSION INACTIVE. After a local release these
sessions are no longer listed. -/
@[req "REQ-24501-5.6.3.2-026" "REQ-24501-5.6.3.2-027"]
def statusIe (pdus : List UePdu) : List Nat :=
  (pdus.filter fun p => p.active && p.on3gpp).map (·.psi)

/-- UE implementation choices. -/
structure UeConfig where
  /-- The UE "may" include the PDU session status IE in the NOTIFICATION RESPONSE
  that indicates inability. -/
  includeStatus : Bool := false

/-- The facts of the UE for a NOTIFICATION. -/
structure UeNotifFacts where
  base : UeFacts
  /-- The unavailability period is activated in the UE or about to be. -/
  unavailability : Bool := false
  /-- The MUSIM UE is not able to respond, e.g. due to implementation constraints. -/
  musimUnable : Bool := false
  pdus : List UePdu := []
  /-- A local release was performed for the single access PDU sessions of 3GPP
  access or the 3GPP user-plane resources of MA PDU sessions. -/
  localReleaseDone : Bool := false
  deriving DecidableEq, Repr

/-- Outputs of the UE. -/
inductive UeOut where
  /-- A NOTIFICATION RESPONSE over non-3GPP access indicating inability to initiate
  a service request or registration procedure over 3GPP access, with the PDU session
  status IE if any. -/
  | response (status : Option (List Nat))
  | action (a : UeAction)
  deriving DecidableEq, Repr

/-- The reaction in case b once the UE can respond (clause 5.6.3.2 a and b). -/
@[req "REQ-24501-5.6.3.2-016" "REQ-24501-5.6.3.2-017" "REQ-24501-5.6.3.2-018"
  "REQ-24501-5.6.3.2-020" "REQ-24501-5.6.3.2-021" "REQ-24501-5.6.3.2-022"]
def respondB (f : UeFacts) : List UeOut :=
  if isReg f.state .attemptingRegistrationUpdate then [.action .mobilityRegistration]
  else if f.idle && f.suspend then [.action .resume]
  else if f.idle && !f.suspend && (isReg f.state .normalService || isReg f.state .nonAllowedService) then
    [.action (.serviceRequest .threeGpp f.cpCiot)]
  else [.action (.ignore .noAction)]

/-- The UE cannot respond by a procedure over 3GPP access: it is in
5GMM-REGISTERED.NO-CELL-AVAILABLE, PLMN-SEARCH, LIMITED-SERVICE or UPDATE-NEEDED. -/
@[req "REQ-24501-5.6.3.2-023"]
def cannotRespondState (s : UeState) : Bool :=
  isReg s .noCellAvailable || isReg s .plmnSearch || isReg s .limitedService || isReg s .updateNeeded

/-- The reaction in case b after the check for an ongoing procedure. -/
@[req "REQ-24501-5.6.3.2-024" "REQ-24501-5.6.3.2-025" "REQ-24501-5.6.3.2-028"
  "REQ-24501-5.6.3.2-029" "REQ-24501-5.6.3.2-030"]
def reactB (cfg : UeConfig) (f : UeNotifFacts) : List UeOut :=
  if f.localReleaseDone && (isReg f.base.state .noCellAvailable || isReg f.base.state .plmnSearch) then
    [.response (some (statusIe f.pdus))]
  else if cannotRespondState f.base.state || f.musimUnable then
    [.response (if cfg.includeStatus then some (statusIe f.pdus) else none)]
  else respondB f.base

/-- The reaction in case b (clauses 5.6.3.2 and 5.6.3.5 b): a UE with the
unavailability period activated answers with inability; a UE with an ongoing
procedure proceeds with it. -/
@[req "REQ-24501-5.6.3.5-001" "REQ-24501-5.6.3.5-004"]
def reactCaseB (cfg : UeConfig) (f : UeNotifFacts) : List UeOut :=
  if f.unavailability then [.response none]
  else if f.base.ongoing then [.action .deferToOngoing]
  else reactB cfg f

/-- The UE reaction to a NOTIFICATION with the access type: stop T3346, then, for
case a (access type non-3GPP) a service request over 3GPP access, for case b the
reaction above. -/
@[req "REQ-24501-5.6.3.2-013" "REQ-24501-5.6.3.2-014"]
def ueOuts (cfg : UeConfig) (t : Access) (f : UeNotifFacts) : List UeOut :=
  .action .stopT3346 ::
    match t with
    | .nonThreeGpp => [.action (.serviceRequest .threeGpp f.base.cpCiot)]
    | .threeGpp => reactCaseB cfg f

/-- Inputs of the UE. -/
inductive UeIn where
  /-- A NOTIFICATION with the access type IE. -/
  | notification (accessType : Access) (f : UeNotifFacts)
  /-- The lower layers indicate that the access attempt of the ongoing procedure is
  barred. -/
  | attemptBarred (f : UeNotifFacts)
  /-- The lower layers confirm the establishment of the signalling connection. -/
  | connectionEstablished
  deriving DecidableEq, Repr

/-- State of the UE: a NOTIFICATION kept pending during an ongoing procedure. -/
structure UeNotif where
  held : Bool := false
  deriving DecidableEq, Repr

/-- The UE handler, with the abnormal cases of clause 5.6.3.5: a pending
NOTIFICATION is handled as in clause 5.6.3.2 if the access attempt is barred, and
ignored once the signalling connection is established. -/
@[req "REQ-24501-5.6.3.5-002" "REQ-24501-5.6.3.5-003"]
def ueHandle (cfg : UeConfig) (_ : TCtx UeTimer) (s : UeNotif) :
    TEvent UeIn UeTimer → UeNotif × List (TimerCmd UeTimer) × List UeOut
  | .input (.notification t f) =>
    let outs := ueOuts cfg t f
    (⟨outs.contains (.action .deferToOngoing)⟩, [], outs)
  | .input (.attemptBarred f) =>
    if s.held then (⟨false⟩, [], reactCaseB cfg { f with base := { f.base with ongoing := false } })
    else (s, [], [])
  | .input .connectionEstablished =>
    if s.held then (⟨false⟩, [], [.action (.ignore .covered)]) else (s, [], [])
  | .expiry _ => (s, [], [])

/-- The UE. -/
def ue (cfg : UeConfig) : TimedMachine UeNotif UeIn UeOut UeTimer :=
  { init := {}, handle := ueHandle cfg }

end FiveGLean.TS24501.MM.Notif.Notification
