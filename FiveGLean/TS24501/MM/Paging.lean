/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers
import FiveGLean.Core.Timer
import FiveGLean.Core.Spec

/-!
# TS 24.501 clauses 5.6.2.1, 5.6.2.2.1, 5.6.2.2.3: paging procedure

The AMF pages a UE in 5GMM-IDLE mode over 3GPP access when NAS signalling or user
data is pending, and starts T3513. The paging may be associated with non-3GPP
access. The UE answers a paging indication by a service request or registration
procedure (clause 5.6.1, 5.5.1.3.2), by resuming (clause 5.3.1.5), or, for a MUSIM
UE or a paging by TMGI, as the clause describes.

* Network side: `Restriction.permits` (the stored paging restriction of the AMF),
  `decide` (page or not, and what the paging request carries) and the machine
  `amf`, a `TimedMachine` with T3513.
* UE side: `ueActions` (the reaction to a paging indication) and the machine `ue`
  with the abnormal case of clause 5.6.2.2.3.

The service request and registration procedures themselves are not modelled here:
the UE machine outputs `UeAction.serviceRequest`, `UeAction.mobilityRegistration`
and `UeAction.resume`, to be wired to the procedures. The choices that are "may"
or "should" in the specification are fields of `AmfConfig` and `UeConfig`.
-/

namespace FiveGLean.TS24501.MM.Notif

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## Paging restriction -/

/-- The paging restriction type of the stored paging restriction information. -/
inductive Restriction where
  | allRestricted
  | exceptVoice
  | exceptPdu
  | exceptVoiceAndPdu
  deriving DecidableEq, Repr

/-- What is pending to be sent to the UE. For user data: whether the network
considers it voice service related, and whether it is for a PDU session for which
paging is not restricted. For signalling: whether it is 5GMM signalling, whether it
is 5GSM signalling of the PDU session of voice service, and whether it is 5GSM
signalling of a PDU session for which paging is not restricted. -/
inductive Pending where
  | userData (voice : Bool) (onUnrestrictedPdu : Bool)
  | signalling (fiveGmm : Bool) (voiceSession : Bool) (onUnrestrictedPdu : Bool)
  deriving DecidableEq, Repr

/-- Does the stored paging restriction allow the network to page the UE (or to
send a NOTIFICATION) for the pending data? `voiceOk` is false when pending voice
user data does not count as an exception (clause 5.6.3.2: the MUSIM UE supports
and the network has indicated the paging indication for voice services). -/
@[req "REQ-24501-5.6.2.2.1-005" "REQ-24501-5.6.2.2.1-006" "REQ-24501-5.6.2.2.1-007"
  "REQ-24501-5.6.2.2.1-008" "REQ-24501-5.6.2.2.1-009" "REQ-24501-5.6.2.2.1-010"
  "REQ-24501-5.6.2.2.1-011" "REQ-24501-5.6.2.2.1-012" "REQ-24501-5.6.2.2.1-013"
  "REQ-24501-5.6.2.2.1-014" "REQ-24501-5.6.2.2.1-015" "REQ-24501-5.6.2.2.1-016"
  "REQ-24501-5.6.2.2.1-017"]
def Restriction.permitsWith (voiceOk : Bool) : Restriction → Pending → Bool
  | .allRestricted, _ => false
  | .exceptVoice, .userData voice _ => voice && voiceOk
  | .exceptVoice, .signalling gmm vs _ => gmm || vs
  | .exceptPdu, .userData _ unr => unr
  | .exceptPdu, .signalling gmm _ unr => gmm || unr
  | .exceptVoiceAndPdu, .userData voice unr => (voice && voiceOk) || unr
  | .exceptVoiceAndPdu, .signalling gmm vs unr => gmm || vs || unr

/-- The paging restriction check of clause 5.6.2.2.1 (voice user data is always an
exception for a restriction that has one). -/
def Restriction.permits (r : Restriction) (p : Pending) : Bool := r.permitsWith true p

/-! ## Network side -/

/-- Implementation choices of the AMF. -/
structure AmfConfig where
  /-- T3513 in ticks. -/
  t3513 : Nat
  /-- The AMF follows the "should" of the paging restriction. -/
  applyRestriction : Bool := true
  /-- Upon expiry of T3513 the network reinitiates paging ("may"), at most
  `maxRepage` times. -/
  reinitiate : Bool := false
  maxRepage : Nat := 0
  /-- The AMF provides the allowed CAG list and the CAG-only indication to the
  lower layer ("may"). -/
  provideCag : Bool := false
  /-- A new trigger while a paging is ongoing is dropped unless it brings priority
  (implementation choice; the specification is silent). When `false`, the new paging
  replaces the ongoing one and T3513 is restarted. -/
  dropTriggerWhileOngoing : Bool := true

/-- What triggers a paging: facts about the pending data and the UE. -/
structure PageFacts where
  pending : Pending
  /-- The pending downlink signalling or data is associated with non-3GPP access. -/
  nonThreeGppAssoc : Bool := false
  /-- The paging would re-establish user-plane resources of PDU sessions
  associated with non-3GPP access over 3GPP access. -/
  reestablishNon3gppUp : Bool := false
  /-- All PDU sessions of the UE established over 3GPP access are associated with the
  control plane only indication. -/
  all3gppCpOnly : Bool := false
  /-- The S-NSSAIs of the PDU sessions are not in the UE's allowed NSSAI and
  partially allowed NSSAI for a PLMN on 3GPP access. -/
  nssaiNotAllowed : Bool := false
  /-- The UE is in 5GMM-IDLE mode over 3GPP access. -/
  idle3gpp : Bool := true
  /-- The stored paging restriction of the UE, if any. -/
  restriction : Option Restriction := none
  /-- The UE and the network support the paging indication for voice services. -/
  voiceIndSupported : Bool := false
  /-- There is an active emergency PDU session. -/
  emergencyPdu : Bool := false
  /-- Paging with paging priority is wanted (MPS conditions hold and local policy
  allows). -/
  priority : Bool := false
  deriving DecidableEq, Repr

/-- The paging request to the lower layer. -/
structure PageReq where
  nonThreeGppAssoc : Bool
  priority : Bool
  /-- Voice Service Indication in the paging message. -/
  voiceIndication : Bool
  /-- The allowed CAG list and CAG-only indication are provided. -/
  cag : Bool
  deriving DecidableEq, Repr

/-- Why the network does not page. -/
inductive NotPaged where
  | notIdle
  | restricted
  /-- The paging would re-establish non-3GPP user-plane resources, which the
  network shall not do (clause 5.6.2.2.1). -/
  | blockedNon3gppUp
  /-- A paging is already ongoing. -/
  | ongoing
  deriving DecidableEq, Repr

/-- The decision on a trigger. -/
inductive Decision where
  | page (r : PageReq)
  | skip (why : NotPaged)
  deriving DecidableEq, Repr

/-- Is the pending data voice user data? -/
def Pending.isVoiceData : Pending → Bool
  | .userData v _ => v
  | .signalling .. => false

/-- The AMF provides the CAG information to the lower layer only if configured, and
never when there is an active emergency PDU session. -/
@[req "REQ-24501-5.6.2.2.1-018" "REQ-24501-5.6.2.2.1-019"]
def cagProvided (cfg : AmfConfig) (emergencyPdu : Bool) : Bool :=
  cfg.provideCag && !emergencyPdu

/-- Voice Service Indication: pending voice user data, the paging decided from the stored
paging restriction information, if any, and both sides support the indication ("should"). -/
@[req "REQ-24501-5.6.2.1-001"]
def voiceIndication (f : PageFacts) : Bool :=
  f.pending.isVoiceData && f.voiceIndSupported

/-- The paging request for facts. -/
def pageReq (cfg : AmfConfig) (f : PageFacts) : PageReq :=
  { nonThreeGppAssoc := f.nonThreeGppAssoc, priority := f.priority,
    voiceIndication := voiceIndication f, cag := cagProvided cfg f.emergencyPdu }

/-- Is paging prohibited by the stored restriction? -/
def restrictedBy (cfg : AmfConfig) (f : PageFacts) : Bool :=
  cfg.applyRestriction && (match f.restriction with
    | some r => !r.permits f.pending
    | none => false)

/-- The paging decision: page UEs in 5GMM-IDLE mode over 3GPP access when there is
no paging restriction (clause 5.6.2.2.1); associate the paging with non-3GPP
access when the pending data is; never page to re-establish non-3GPP user-plane
resources when all 3GPP PDU sessions are control plane only or the S-NSSAIs are not
allowed. -/
@[req "REQ-24501-5.6.2.2.1-001" "REQ-24501-5.6.2.2.1-003" "REQ-24501-5.6.2.2.1-004"]
def decide (cfg : AmfConfig) (f : PageFacts) : Decision :=
  if !f.idle3gpp then .skip .notIdle
  else if f.reestablishNon3gppUp && (f.all3gppCpOnly || f.nssaiNotAllowed) then .skip .blockedNon3gppUp
  else if restrictedBy cfg f then .skip .restricted
  else .page (pageReq cfg f)

/-- The response to a paging, as far as T3513 is concerned. -/
structure Response where
  /-- The response is integrity protected and the integrity check succeeded. -/
  integrityOk : Bool
  /-- The UE is registered for emergency services. -/
  emergencyReg : Bool := false
  /-- The UE has an emergency PDU session. -/
  emergencyPdu : Bool := false
  /-- The response is a REGISTRATION REQUEST for mobility and periodic registration
  update and the security mode control or authentication procedure performed
  during it has completed successfully. -/
  mobilityRegSecured : Bool := false
  deriving DecidableEq, Repr

/-- Does the response stop T3513? Without integrity protection, T3513 is kept
running unless one of the three exceptions holds. -/
@[req "REQ-24501-5.6.2.2.1-034" "REQ-24501-5.6.2.2.1-035" "REQ-24501-5.6.2.2.1-036"
  "REQ-24501-5.6.2.2.1-037" "REQ-24501-5.6.2.2.1-038"]
def Response.stopsT3513 (r : Response) : Bool :=
  r.integrityOk || r.emergencyReg || r.emergencyPdu || r.mobilityRegSecured

/-- Inputs of the AMF paging machine. -/
inductive AmfIn where
  | trigger (f : PageFacts)
  | response (r : Response)
  /-- The lower layer indicates it received an NGAP UE context resume request or
  path switch request. -/
  | contextResume
  deriving DecidableEq, Repr

/-- Outputs of the AMF paging machine. -/
inductive AmfOut where
  | page (r : PageReq)
  | notPaged (why : NotPaged)
  /-- The paging procedure ended with a response. -/
  | responded
  /-- T3513 expired and the network does not (or no longer) reinitiates paging. -/
  | pagingFailed
  deriving DecidableEq, Repr

/-- A paging in progress: its request and the number of reinitiations. -/
structure Ongoing where
  req : PageReq
  repage : Nat
  deriving DecidableEq, Repr

/-- State of the AMF paging machine. -/
structure AmfPaging where
  ongoing : Option Ongoing := none
  deriving DecidableEq, Repr

/-- Start a paging: request paging, (re)start T3513. With priority, a paging
without priority that waits for a response is stopped first. -/
def startPaging (cfg : AmfConfig) (s : AmfPaging) (r : PageReq) :
    AmfPaging × List (TimerCmd AmfTimer) × List AmfOut :=
  (⟨some ⟨r, 0⟩⟩,
    (if s.ongoing.isSome then [.stop .t3513] else []) ++ [.start .t3513 cfg.t3513], [.page r])

/-- The AMF paging handler. -/
@[req "REQ-24501-5.6.2.2.1-002" "REQ-24501-5.6.2.2.1-034" "REQ-24501-5.6.2.2.1-035"
  "REQ-24501-5.6.2.2.1-039" "REQ-24501-5.6.2.2.1-040" "REQ-24501-5.6.2.2.1-041"]
def amfHandle (cfg : AmfConfig) (_ : TCtx AmfTimer) (s : AmfPaging) :
    TEvent AmfIn AmfTimer → AmfPaging × List (TimerCmd AmfTimer) × List AmfOut
  | .input (.trigger f) =>
    match decide cfg f with
    | .skip why => (s, [], [.notPaged why])
    | .page r =>
      match s.ongoing with
      | none => startPaging cfg s r
      | some o =>
        -- a paging with priority replaces a paging without priority
        if (r.priority && !o.req.priority) || !cfg.dropTriggerWhileOngoing then startPaging cfg s r
        else (s, [], [.notPaged .ongoing])
  | .input (.response r) =>
    match s.ongoing with
    | some _ => if r.stopsT3513 then (⟨none⟩, [.stop .t3513], [.responded]) else (s, [], [])
    | none => (s, [], [])
  | .input .contextResume =>
    match s.ongoing with
    | some _ => (⟨none⟩, [.stop .t3513], [.responded])
    | none => (s, [], [])
  | .expiry .t3513 =>
    match s.ongoing with
    | some o =>
      if cfg.reinitiate && o.repage < cfg.maxRepage then
        (⟨some ⟨o.req, o.repage + 1⟩⟩, [.start .t3513 cfg.t3513], [.page o.req])
      else (⟨none⟩, [], [.pagingFailed])
    | none => (s, [], [])
  | .expiry _ => (s, [], [])

/-- The AMF paging machine. -/
def amf (cfg : AmfConfig) : TimedMachine AmfPaging AmfIn AmfOut AmfTimer :=
  { init := {}, handle := amfHandle cfg }

/-! ## UE side -/

/-- The paging identity of a paging indication. -/
inductive PagingId where
  | sTmsi
  | suci
  | tmgi
  deriving DecidableEq, Repr

/-- What a MUSIM UE decides to do with a paging (implementation choice). -/
inductive MusimChoice where
  | accept
  | reject
  | ignore
  deriving DecidableEq, Repr

/-- UE implementation choices: the MUSIM decision from the paging cause indicated
by the lower layers. -/
structure UeConfig where
  musimPolicy : Option Nat → MusimChoice := fun _ => .accept

/-- The facts about the UE that the reaction to a paging or a NOTIFICATION reads. -/
structure UeFacts where
  /-- The 5GMM state over 3GPP access. -/
  state : UeState
  /-- 5GMM-IDLE mode over 3GPP access. -/
  idle : Bool := true
  /-- The UE is in 5GMM-IDLE mode with suspend indication. -/
  suspend : Bool := false
  /-- Control plane CIoT 5GS optimization is used. -/
  cpCiot : Bool := false
  /-- The UE is in 5GMM-CONNECTED mode over non-3GPP access. -/
  connectedNon3gpp : Bool := false
  /-- A UE-initiated 5GMM specific procedure or service request procedure over
  3GPP access is ongoing. -/
  ongoing : Bool := false
  musim : Bool := false
  /-- The network supports the rejection of paging requests. -/
  networkSupportsReject : Bool := false
  /-- The TMGI of a paging matches a multicast MBS session that the UE joined. -/
  tmgiJoined : Bool := false
  deriving DecidableEq, Repr

/-- Why the UE does not respond. -/
inductive Ignored where
  /-- Paging for non-3GPP access while connected over non-3GPP access. -/
  | connectedNon3gpp
  | musim
  | notForUe
  /-- The UE is in no state in which the clause prescribes a reaction. -/
  | noAction
  /-- The signalling connection was established for an ongoing procedure. -/
  | covered
  deriving DecidableEq, Repr

/-- What the UE does (the procedures are in other modules). -/
inductive UeAction where
  | stopT3346
  /-- Initiate a service request over the access (`ciot`: as in clause 5.6.1.2.2,
  otherwise 5.6.1.2.1 or 5.6.1). -/
  | serviceRequest (access : Access) (ciot : Bool)
  /-- Initiate a registration procedure for mobility and periodic registration
  update over 3GPP access (clause 5.5.1.3.2). -/
  | mobilityRegistration
  /-- Proceed as specified in clause 5.3.1.5 (idle mode with suspend indication). -/
  | resume
  /-- A service request to reject the paging (clause 5.6.1.1). -/
  | rejectPaging
  /-- Respond to a paging by TMGI. -/
  | respondMbs
  /-- Proceed with the ongoing procedure and keep the indication pending until the
  lower layers report the outcome. -/
  | deferToOngoing
  | ignore (why : Ignored)
  deriving DecidableEq, Repr

/-- The UE is in 5GMM-REGISTERED with the given substate. -/
def isReg (s : UeState) (sub : RegSub) : Bool := s == .registered sub

/-- The reaction of the UE to a paging indication for 3GPP access, once it decided
to respond (clause 5.6.2.2.1 a and b). -/
@[req "REQ-24501-5.6.2.2.1-021" "REQ-24501-5.6.2.2.1-022" "REQ-24501-5.6.2.2.1-024"
  "REQ-24501-5.6.2.2.1-025" "REQ-24501-5.6.2.2.1-026" "REQ-24501-5.6.2.2.1-027"
  "REQ-24501-5.6.2.2.1-028" "REQ-24501-5.6.2.2.1-029"]
def respond3gpp (f : UeFacts) : List UeAction :=
  if isReg f.state .attemptingRegistrationUpdate then [.mobilityRegistration]
  else if f.idle && f.suspend then [.resume]
  else if f.idle && !f.suspend &&
      (f.cpCiot || isReg f.state .normalService || isReg f.state .nonAllowedService) then
    [.serviceRequest .threeGpp f.cpCiot]
  else [.ignore .noAction]

/-- The reaction to a paging for the given access, after the MUSIM and TMGI
checks. A paging for non-3GPP access is answered by a service request over
non-3GPP access, unless the UE is connected over non-3GPP access (clause
5.6.2.2.3 a); for 3GPP access with an ongoing procedure the UE proceeds with it
(clause 5.6.2.2.3 b). -/
@[req "REQ-24501-5.6.2.2.1-023" "REQ-24501-5.6.2.2.3-001" "REQ-24501-5.6.2.2.3-002"]
def respondAccess (f : UeFacts) : Access → List UeAction
  | .nonThreeGpp =>
    if f.connectedNon3gpp then [.ignore .connectedNon3gpp]
    else if f.cpCiot then [.ignore .noAction]
    else [.serviceRequest .nonThreeGpp false]
  | .threeGpp => if f.ongoing then [.deferToOngoing] else respond3gpp f

/-- The reaction after the stop of T3346: TMGI, MUSIM, then the access. -/
@[req "REQ-24501-5.6.2.2.1-030" "REQ-24501-5.6.2.2.1-031" "REQ-24501-5.6.2.2.1-032"
  "REQ-24501-5.6.2.2.1-033"]
def decideReaction (cfg : UeConfig) (id : PagingId) (a : Access) (cause : Option Nat)
    (f : UeFacts) : List UeAction :=
  match id with
  | .tmgi => if f.tmgiJoined then [.respondMbs] else [.ignore .notForUe]
  | _ =>
    if f.musim then
      match cfg.musimPolicy cause with
      | .accept => respondAccess f a
      | .reject => if f.networkSupportsReject then [.rejectPaging] else [.ignore .musim]
      | .ignore => [.ignore .musim]
    else respondAccess f a

/-- Upon reception of a paging indication the UE stops T3346, if running, and
reacts. -/
@[req "REQ-24501-5.6.2.2.1-020"]
def ueActions (cfg : UeConfig) (id : PagingId) (a : Access) (cause : Option Nat)
    (f : UeFacts) : List UeAction :=
  .stopT3346 :: decideReaction cfg id a cause f

/-- Inputs of the UE paging machine. -/
inductive UeIn where
  | paging (id : PagingId) (access : Access) (cause : Option Nat) (f : UeFacts)
  /-- The lower layers indicate that the access attempt of the ongoing procedure is
  barred (with the UE facts at that time). -/
  | attemptBarred (f : UeFacts)
  /-- The lower layers confirm the establishment of the signalling connection. -/
  | connectionEstablished
  deriving DecidableEq, Repr

/-- A paging indication kept pending during an ongoing procedure. -/
structure Held where
  id : PagingId
  access : Access
  cause : Option Nat
  deriving DecidableEq, Repr

/-- State of the UE paging machine. -/
structure UePaging where
  held : Option Held := none
  deriving DecidableEq, Repr

/-- The UE paging handler, with the abnormal case of clause 5.6.2.2.3. -/
@[req "REQ-24501-5.6.2.2.3-003" "REQ-24501-5.6.2.2.3-004"]
def ueHandle (cfg : UeConfig) (_ : TCtx UeTimer) (s : UePaging) :
    TEvent UeIn UeTimer → UePaging × List (TimerCmd UeTimer) × List UeAction
  | .input (.paging id a cause f) =>
    let acts := ueActions cfg id a cause f
    if acts.contains .deferToOngoing then (⟨some ⟨id, a, cause⟩⟩, [], acts) else (s, [], acts)
  | .input (.attemptBarred f) =>
    match s.held with
    | some h => (⟨none⟩, [], decideReaction cfg h.id h.access h.cause { f with ongoing := false })
    | none => (s, [], [])
  | .input .connectionEstablished =>
    match s.held with
    | some _ => (⟨none⟩, [], [.ignore .covered])
    | none => (s, [], [])
  | .expiry _ => (s, [], [])

/-- The UE paging machine. -/
def ue (cfg : UeConfig) : TimedMachine UePaging UeIn UeAction UeTimer :=
  { init := {}, handle := ueHandle cfg }

end FiveGLean.TS24501.MM.Notif
