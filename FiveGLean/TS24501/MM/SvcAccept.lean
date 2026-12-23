/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcRequest
import FiveGLean.TS24501.MM.RegReject

/-!
# TS 24.501 clauses 5.6.1.4.1 and 5.6.1.4.2: service request accepted by the network

* The IEs of a SERVICE ACCEPT or SERVICE REJECT come as octets in `Svc.Dl`; `parseIes` walks
  the type 4 (TLV) and type 6 (TLV-E) IEs and `decodeAccept` reads the IEs of the SERVICE
  ACCEPT with the typed codecs of `IE/*.lean`.
* UE side: `acceptActions` is the handling of the SERVICE ACCEPT (local release of the PDU
  sessions the AMF indicates as inactive, the PDU session reactivation result, T3448, the
  forbidden TAIs, the registration after the accept). `acceptHook` is `Hooks.accept`: the core
  already resets the attempt counter, stops T3517 and enters 5GMM-REGISTERED, and `Hooks.Wf`
  requires that the hook neither commands T3517 nor changes the attempt counter, so the hook
  returns the UE context unchanged. The actions for the other layers (the SM layer, T3448,
  which is run by the 5GMM layer, the forbidden TAI lists, which `UeMm` does not hold) are
  returned by `acceptActions`, as the reject modules do.
* The two other events that complete the procedure (the change to S1 mode for case h, the
  release of the RRC connection for case d) are in `SvcCore` (`onChangedToS1Success`,
  `onRrcReleasedCaseD`).
* AMF side: `amfAccept` computes what the AMF does for a service request it accepts: PDU
  session status synchronisation, the user-plane resources and the PDU session reactivation
  result IE with its error causes, the Allowed PDU session status IE, the emergency PDU session
  exception, the paging restriction of a MUSIM UE, T3448, the generic UE configuration update
  before the accept, the container of a CONTROL PLANE SERVICE REQUEST.
-/

namespace FiveGLean.TS24501.MM.Svc.Accept

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Svc
open FiveGLean.TS24501.IE.Mm2 (PsiBitmap PduSessionStatus PduSessionReactivationResult
  PduSessionReactivationResultErrorCause)
open FiveGLean.TS24501.IE.Mm3 (PagingRestrictionDecision AdditionalRequestResult PagingRestriction)
open FiveGLean.TS24501.IE.Mm1 (TaiList Tai ControlPlaneServiceType)
open FiveGLean.TS24501.MM.Reg.Reject (TimerValue)

/-! ## The IEs of the message -/

/-- The IEIs of the messages that are type 6 (TLV-E): the EAP message, the PDU session
reactivation result error cause, the CAG information list and the Extended CAG information
list. The other IEs of the two messages are type 4. -/
def isExtended (iei : Nat) : Bool := iei == 0x72 || iei == 0x78 || iei == 0x75 || iei == 0x71

/-- The IEs of the octets as pairs of IEI and value, in order; a truncated last IE is
cut at the end of the message and a malformed rest is dropped. -/
def parseIes : Nat → Bytes → List (Nat × Bytes)
  | 0, _ => []
  | _, [] => []
  | n + 1, i :: r =>
    if isExtended i.toNat then
      match r with
      | a :: b :: r' =>
        (i.toNat, r'.take (a.toNat * 256 + b.toNat)) :: parseIes n (r'.drop (a.toNat * 256 + b.toNat))
      | _ => []
    else
      match r with
      | a :: r' => (i.toNat, r'.take a.toNat) :: parseIes n (r'.drop a.toNat)
      | [] => []

def ies (b : Bytes) : List (Nat × Bytes) := parseIes b.length b

def findIe (l : List (Nat × Bytes)) (iei : Nat) : Option Bytes := (l.find? (·.1 == iei)).map (·.2)

/-- GPRS timer 2 (T3346): unit in bits 6 to 8 (2 s, 1 min, 6 min, other values are 1 min
and 7 is "deactivated"), value in bits 1 to 5. The coding is that of TS 24.008, which the
specification text refers to without repeating it. The value is in ticks of `tickSeconds`. -/
def timer2 (tickSeconds : Nat) (o : UInt8) : TimerValue :=
  let u := o.toNat / 32
  let v := o.toNat % 32
  if u == 7 then .deactivated
  else if v == 0 then .zero
  else .ticks (v * (if u == 0 then 2 else if u == 2 then 360 else 60) / tickSeconds)

/-- GPRS timer 3 (T3448): unit in bits 6 to 8 (10 min, 1 h, 10 h, 2 s, 30 s, 1 min, 320 h,
7 is "deactivated"), value in bits 1 to 5. -/
def timer3 (tickSeconds : Nat) (o : UInt8) : TimerValue :=
  let u := o.toNat / 32
  let v := o.toNat % 32
  let unit : Nat :=
    match u with
    | 0 => 600 | 1 => 3600 | 2 => 36000 | 3 => 2 | 4 => 30 | 5 => 60 | _ => 1152000
  if u == 7 then .deactivated
  else if v == 0 then .zero
  else .ticks (v * unit / tickSeconds)

/-- The octet of a timer IE. -/
def timerOctet (b : Option Bytes) : Option UInt8 :=
  match b with
  | some [o] => some o
  | _ => none

/-- The PDU sessions (1 to 15) whose bit is set in a PSI bitmap. -/
def psis (p : PsiBitmap) : List Nat := (List.range 16).filter fun i => 1 ≤ i && p.get i

/-- The TAIs of a 5GS tracking area identity list IE as octets (6 octets each). -/
def taisOf (b : Option Bytes) : List Bytes :=
  match b with
  | some x => ((TaiList.decode x).map fun l => l.tais.map Tai.encode).getD []
  | none => []

/-! ## The SERVICE ACCEPT -/

/-- The IEs of a SERVICE ACCEPT, decoded. -/
structure AcceptMsg where
  pduSessionStatus : Option PsiBitmap := none
  reactivationResult : Option PsiBitmap := none
  /-- PDU session ID and 5GMM cause pairs of the PDU session reactivation result error
  cause IE. -/
  errorCauses : List (Nat × Nat) := []
  eap : Option Bytes := none
  t3448 : Option TimerValue := none
  additionalResult : Option PagingRestrictionDecision := none
  forbiddenRoaming : List Bytes := []
  forbiddenRegional : List Bytes := []
  deriving DecidableEq, Repr

/-- Decode the IEs of a SERVICE ACCEPT (`tickSeconds`: the length of a tick). -/
def decodeAccept (tickSeconds : Nat) (b : Bytes) : AcceptMsg :=
  let l := ies b
  { pduSessionStatus := (findIe l 0x50).bind PduSessionStatus.decode
    reactivationResult := (findIe l 0x26).bind PduSessionReactivationResult.decode
    errorCauses :=
      (((findIe l 0x72).bind PduSessionReactivationResultErrorCause.decode).map fun x =>
        x.entries.map fun e => (e.psi.toNat, e.cause.value.toNat)).getD []
    eap := findIe l 0x78
    t3448 := (timerOctet (findIe l 0x6B)).map (timer3 tickSeconds)
    additionalResult := ((findIe l 0x34).bind AdditionalRequestResult.decode).map (·.prd)
    forbiddenRoaming := taisOf (findIe l 0x1D)
    forbiddenRegional := taisOf (findIe l 0x1E) }

/-! ## UE side -/

/-- The 5GSM state of a PDU session as seen by the UE. -/
inductive SmState where
  | inactive
  | pending
  | active
  deriving DecidableEq, Repr

/-- A PDU session of the UE with the facts the release rules of clauses 5.6.1.4 and 5.6.1.5
depend on. -/
structure Sess where
  id : Nat
  ma : Bool := false
  state : SmState := .active
  /-- A single access PDU session associated with the access of the message. -/
  sameAccess : Bool := true
  /-- User-plane resources established on the access of the message (MA PDU session). -/
  upThis : Bool := false
  /-- User-plane resources established on the other access (MA PDU session). -/
  upOther : Bool := false
  /-- Associated with one or more multicast MBS sessions. -/
  mbs : Bool := false
  deriving DecidableEq, Repr

/-- The PDU sessions of the request, in the view of the UE (the default of
`Cfg.view`). -/
def Sess.ofPdu (p : Pdu) : Sess :=
  { id := p.id, ma := p.ma, state := if p.active then .active else .inactive,
    sameAccess := p.sameAccess, upThis := if p.ma then p.maUpOnThisAccess else p.upEstablished }

def Sess.ofReq (s : SvcUe) : List Sess := ((s.ongoing.map (·.sessions)).getD []).map Sess.ofPdu

/-- What the UE does besides the 5GMM state and the counters (the actions for the SM layer,
the timer T3448, the stored lists of forbidden TAIs, the registration procedure). -/
inductive Action where
  /-- Local release of a single access PDU session (the SM layer). -/
  | releasePduSession (psi : Nat)
  /-- Local release of an MA PDU session. -/
  | releaseMaPduSession (psi : Nat)
  /-- Local release of the user-plane resources of an MA PDU session on the access of the
  message. -/
  | releaseUpResources (psi : Nat)
  /-- Locally leave the multicast MBS sessions of a released PDU session. -/
  | leaveMbs (psi : Nat)
  /-- The result of the user-plane resources re-establishment: the PDU sessions
  re-established, and the failures with their 5GMM cause. -/
  | reactivationResult (ok : List Nat) (failed : List (Nat × Nat))
  /-- A PDU session indicated in the Allowed PDU session status IE whose resources could not
  be re-established is considered associated with the non-3GPP access. -/
  | considerNon3gpp (psi : Nat)
  /-- A PDU session indicated in the Allowed PDU session status IE whose user-plane resources
  were re-established is considered associated with the 3GPP access. -/
  | considerThreeGpp (psi : Nat)
  /-- The EAP message IE of a SERVICE ACCEPT sent to a UE registered for emergency services
  conveys an EAP-failure message (clause 8.2.17.5), which is handed to the upper layer. -/
  | forwardEap (e : Bytes)
  | stopT3448
  | startT3448 (ticks : Nat)
  /-- The transport of user data via the control plane is considered successful or
  unsuccessful. -/
  | transportOfUserData (successful : Bool)
  | storeForbiddenTais (roaming : Bool) (tais : List Bytes)
  /-- Remove the TAIs from the stored TAI list, if present. -/
  | removeFromTaiList (tais : List Bytes)
  /-- The CIoT user data of the CONTROL PLANE SERVICE REQUEST was not successfully sent (its PDU
  session was released locally). -/
  | ciotUserDataNotSent
  /-- The UE may initiate the registration procedure for mobility or periodic registration
  update (now, or upon release of the N1 NAS signalling connection). -/
  | mayRegisterUpdate (afterRelease : Bool)
  deriving DecidableEq, Repr

/-- The UE's configuration of the SERVICE ACCEPT handling: the facts that the hook
interface does not carry and the choices of the UE. -/
structure Cfg where
  access : Access := .threeGpp
  /-- The length of a tick in seconds (timer IE values are converted to ticks). -/
  tickSeconds : Nat := 1
  /-- The UE uses 5GS services with control plane CIoT 5GS optimization. -/
  cpCiot : Bool := false
  singleRegistration : Bool := false
  /-- The UE's PDU sessions when the message arrives. -/
  view : SvcUe → List Sess := Sess.ofReq
  /-- A TAI belongs to the serving PLMN or an equivalent PLMN. -/
  belongsToServing : Bytes → Bool := fun _ => true
  storedRoaming : List Bytes := []
  storedRegional : List Bytes := []
  /-- Timer T3540 is started (clause 5.3.1.3, item f) and no CONFIGURATION UPDATE COMMAND
  has been received. -/
  t3540Started : Bool := false
  configUpdateReceived : Bool := false
  /-- The UE chooses to initiate the registration procedure when the AMF did not send a
  CONFIGURATION UPDATE COMMAND ("may"). -/
  registerWithoutConfigUpdate : Bool := false

/-- The local release rules of the UE for a PDU session status IE received in a SERVICE
ACCEPT or SERVICE REJECT: the single access PDU sessions that are neither inactive nor
pending on the UE side but are indicated by the AMF as inactive are released, and so are the
MA PDU sessions with user-plane resources only on this access; the MA PDU sessions with
user-plane resources on both accesses lose those of this access. The multicast MBS sessions
of the released PDU sessions are left; for the user-plane resources of an MA PDU session
the text of the SERVICE ACCEPT says "over 3GPP access" only (`mbsOnBoth` is `false` for
a SERVICE ACCEPT over non-3GPP access), the text of the SERVICE REJECT has no such condition
(`mbsOnBoth` is `true`). -/
@[req "REQ-24501-5.6.1.4.1-018" "REQ-24501-5.6.1.4.1-019" "REQ-24501-5.6.1.4.1-020"
  "REQ-24501-5.6.1.4.1-021" "REQ-24501-5.6.1.4.1-022" "REQ-24501-5.6.1.4.1-023"
  "REQ-24501-5.6.1.5-004" "REQ-24501-5.6.1.5-005" "REQ-24501-5.6.1.5-006"
  "REQ-24501-5.6.1.5-007" "REQ-24501-5.6.1.5-008" "REQ-24501-5.6.1.5-009"]
def ueReleasesWith (mbsOnBoth : Bool) (view : List Sess) (st : PsiBitmap) : List Action :=
  view.flatMap fun p =>
    let ind := st.get p.id
    if p.state == .inactive || p.state == .pending || ind then []
    else if !p.ma then
      if p.sameAccess then .releasePduSession p.id :: (if p.mbs then [.leaveMbs p.id] else []) else []
    else if p.upThis && !p.upOther then
      .releaseMaPduSession p.id :: (if p.mbs then [.leaveMbs p.id] else [])
    else if p.upThis && p.upOther then
      .releaseUpResources p.id :: (if p.mbs && mbsOnBoth then [.leaveMbs p.id] else [])
    else []

/-- The release rules of a SERVICE ACCEPT over `access`: the multicast MBS sessions of an MA
PDU session whose user-plane resources over the access are released are left only over 3GPP
access. -/
def ueReleases (access : Access) (view : List Sess) (st : PsiBitmap) : List Action :=
  ueReleasesWith (access == .threeGpp) view st

/-- The PDU session of the CIoT user data of a CONTROL PLANE SERVICE REQUEST. -/
def ciotPsi (c : Option Content) : Option Nat :=
  match c.bind (·.ciot) with
  | some (.small .ciotUserData psi _ _) => psi
  | some (.payload .ciotUserData psi _) => psi
  | _ => none

/-- The release rules of a SERVICE ACCEPT for a CONTROL PLANE SERVICE REQUEST (clause
5.6.1.4.2): only single access PDU sessions (associated with the 3GPP access) are released; if a
locally released PDU session is the one of the CIoT user data of the request, the UE determines
that the CIoT user data was not successfully sent (`dataPsi`). -/
@[req "REQ-24501-5.6.1.4.2-034" "REQ-24501-5.6.1.4.2-035"]
def ueReleasesCp (dataPsi : Option Nat) (view : List Sess) (st : PsiBitmap) : List Action :=
  view.flatMap fun p =>
    if p.state == .inactive || p.state == .pending || st.get p.id || p.ma || !p.sameAccess then []
    else
      .releasePduSession p.id :: (if p.mbs then [.leaveMbs p.id] else [])
        ++ (if dataPsi == some p.id then [.ciotUserDataNotSent] else [])

/-- The T3448 handling of a SERVICE ACCEPT: a usable value stops T3448 if it is running,
considers the transport of user data via the control plane successful and starts T3448; a
zero or deactivated value is ignored by a UE using control plane CIoT 5GS optimization, which
then proceeds as if the IE was not present; a UE in 5GMM-IDLE mode that sent a CONTROL PLANE
SERVICE REQUEST and receives no T3448 value IE (or an ignored one) stops T3448 (`running`:
T3448 is running). -/
@[req "REQ-24501-5.6.1.4.2-051" "REQ-24501-5.6.1.4.2-052" "REQ-24501-5.6.1.4.2-053"
  "REQ-24501-5.6.1.4.2-054" "REQ-24501-5.6.1.4.2-055" "REQ-24501-5.6.1.4.2-056"]
def t3448Actions (cpCiot idleCp running : Bool) (v : Option TimerValue) : List Action :=
  let absent : List Action := if idleCp && running then [.stopT3448] else []
  match v with
  | some (.ticks n) =>
    if n != 0 then [.stopT3448, .transportOfUserData true, .startT3448 n]
    else if cpCiot then absent else []
  | some _ => if cpCiot then absent else []
  | none => absent

/-- The reactivation result: the PDU sessions re-established and the failures. -/
def reactivationActions (m : AcceptMsg) : List Action :=
  match m.reactivationResult with
  | some r => [.reactivationResult (psis r) m.errorCauses]
  | none => if m.errorCauses.isEmpty then [] else [.reactivationResult [] m.errorCauses]

/-- The forbidden TAIs of a SERVICE ACCEPT (satellite NG-RAN): those of the serving PLMN or an
equivalent PLMN that are not stored yet are stored and removed from the stored TAI list, the
others are ignored. -/
@[req "REQ-24501-5.6.1.4.1-060" "REQ-24501-5.6.1.4.1-061"]
def forbiddenActions (cfg : Cfg) (m : AcceptMsg) : List Action :=
  let sel := fun (l stored : List Bytes) => l.filter fun t => cfg.belongsToServing t && !stored.contains t
  let r := sel m.forbiddenRoaming cfg.storedRoaming
  let g := sel m.forbiddenRegional cfg.storedRegional
  (if r.isEmpty then [] else [.storeForbiddenTais true r, .removeFromTaiList r])
  ++ (if g.isEmpty then [] else [.storeForbiddenTais false g, .removeFromTaiList g])

/-- The cases of clause 5.6.1.1 for which the generic UE configuration update before the SERVICE
ACCEPT and the registration option of the UE apply: a, b and e for a SERVICE REQUEST (`cp` is
`false`), a, b and d for a CONTROL PLANE SERVICE REQUEST. -/
def configCase (cp : Bool) : Case → Bool
  | .a | .b => true
  | .e => !cp
  | .d => cp
  | _ => false

/-- The registration the UE may initiate after the accept, for the cases of `configCase`
(`k`: the case of the request). -/
@[req "REQ-24501-5.6.1.4.1-044" "REQ-24501-5.6.1.4.1-045" "REQ-24501-5.6.1.4.2-044"
  "REQ-24501-5.6.1.4.2-045"]
def registerActions (cfg : Cfg) (cp : Bool) (k : Option Case) : List Action :=
  if (k.map (configCase cp)).getD false && cfg.registerWithoutConfigUpdate && !cfg.configUpdateReceived
  then [.mayRegisterUpdate cfg.t3540Started]
  else []

/-- The effect of the PDU session reactivation result IE on the access a PDU session is
associated with: a PDU session that the UE indicated in the Allowed PDU session status IE (as
allowed to be re-established over 3GPP access) is considered associated with the 3GPP access
if its user-plane resources were re-established, with the non-3GPP access if not (`allowed`:
the Allowed PDU session status IE of the request; these two sentences of clauses 5.6.1.4.1 and
5.6.1.4.2 have no requirement identifier). -/
def accessActions (allowed : Option (List Nat)) (m : AcceptMsg) : List Action :=
  match allowed, m.reactivationResult with
  | some l, some r =>
    l.map fun psi => if (psis r).contains psi then .considerThreeGpp psi else .considerNon3gpp psi
  | _, _ => []

/-- The SERVICE ACCEPT: the actions of the UE (the counter, T3517 and the state are handled by
the core). The EAP message IE is the EAP-failure message of a UE registered for emergency
services (clause 8.2.17.5). -/
@[req "REQ-24501-5.6.1.4.1-001" "REQ-24501-5.6.1.4.1-002" "REQ-24501-5.6.1.4.2-031"
  "REQ-24501-5.6.1.4.2-048" "REQ-24501-5.6.1.4.1-015" "REQ-24501-5.6.1.4.2-008"]
def acceptActions (cfg : Cfg) (s : SvcUe) (ies : Bytes) : List Action :=
  let m := decodeAccept cfg.tickSeconds ies
  let cp := (s.sent.map (·.cp)).getD false
  let idleCp := cp && (s.ongoing.map (·.idle)).getD false
  (match m.pduSessionStatus with
    | some st =>
      if cp then ueReleasesCp (ciotPsi s.sent) (cfg.view s) st else ueReleases cfg.access (cfg.view s) st
    | none => [])
  ++ reactivationActions m
  ++ accessActions (s.sent.bind (·.allowedPduSessionStatus)) m
  ++ (match m.eap with | some e => [.forwardEap e] | none => [])
  ++ t3448Actions cfg.cpCiot idleCp s.startCtx.t3448Running m.t3448
  ++ forbiddenActions cfg m
  ++ registerActions cfg cp (s.ongoing.map (·.kind))

/-- `Hooks.accept`: the UE context is unchanged (the core resets the service request attempt
counter, stops T3517 and enters 5GMM-REGISTERED); the actions are `acceptActions`. -/
def acceptHook (_cfg : Cfg) : UeMm → SvcUe → Bytes → AcceptResult :=
  fun u _ _ => { ue := u }

/-! ## AMF side -/

/-- A PDU session of the UE in the AMF. -/
structure AmfPdu where
  id : Nat
  ma : Bool := false
  /-- Not in 5GSM state PDU SESSION INACTIVE in the AMF. -/
  active : Bool := true
  /-- A single access PDU session associated with the access of the message. -/
  sameAccess : Bool := true
  /-- User-plane resources established on the access of the message (MA PDU session). -/
  upThis : Bool := false
  /-- User-plane resources established on the other access in the AMF (MA PDU session). -/
  upOther : Bool := false
  /-- A PDN connection is established as a user-plane resource of the MA PDU session. -/
  pdnAsUp : Bool := false
  emergency : Bool := false
  ladn : Bool := false
  mbs : Bool := false
  /-- The SMF indicated pending downlink data (re-establishment of user-plane resources over
  3GPP access for a PDU session associated with non-3GPP access). -/
  pendingDl : Bool := false
  /-- The SMF indicated pending downlink signalling (a 5GSM message is waiting). With
  `pendingDl` the SMF indicated pending downlink signalling and data. -/
  pendingDlSignalling : Bool := false
  deriving DecidableEq, Repr

/-- Why the user-plane resources of a PDU session cannot be established. -/
inductive UpFailure where
  | ladnNotAvailable
  | onlyPrioritizedServices
  | upfResourceNotAvailable
  | nsac
  | outsideNsAos
  /-- NB-N1 mode: the result leads to user-plane resources for more than two PDU sessions. -/
  | nbN1Limit
  | other
  deriving DecidableEq, Repr

/-- The 5GMM cause of the PDU session reactivation result error cause IE, where the text
prescribes it (`none` where the AMF "may" include one). -/
@[req "REQ-24501-5.6.1.4.1-037" "REQ-24501-5.6.1.4.1-038" "REQ-24501-5.6.1.4.1-039"
  "REQ-24501-5.6.1.4.1-040" "REQ-24501-5.6.1.4.2-037" "REQ-24501-5.6.1.4.2-038"
  "REQ-24501-5.6.1.4.2-039" "REQ-24501-5.6.1.4.2-040" "REQ-24501-5.6.1.4.2-041"]
def UpFailure.cause : UpFailure → Option Nat
  | .ladnNotAvailable => some 43
  | .onlyPrioritizedServices => some 28
  | .upfResourceNotAvailable => some 92
  | .nsac => some 69
  | .nbN1Limit => some 92
  | .outsideNsAos => none
  | .other => none

/-- The cause the AMF may include for the failures without a prescribed cause (the NS-AoS
case: #69). -/
def UpFailure.optionalCause : UpFailure → Option Nat
  | .outsideNsAos => some 69
  | _ => none

inductive UpOutcome where
  | established
  | failed (f : UpFailure)
  deriving DecidableEq, Repr

/-- Where the AMF forwards the data of a CONTROL PLANE SERVICE REQUEST. -/
inductive Forward where
  | smf (psi : Nat) (ladnPresence : Bool)
  | smsf
  | locationApplication
  | lmf
  deriving DecidableEq, Repr

/-- The paging restriction decision of the AMF for a MUSIM UE (cases o and p). -/
inductive PagingDecision where
  | accept
  | reject
  deriving DecidableEq, Repr

/-- The IE whose value part the AMF deciphers in a CONTROL PLANE SERVICE REQUEST. -/
inductive Decipher where
  | ciotSmallDataContainer
  | nasMessageContainer
  deriving DecidableEq, Repr

/-- What the AMF knows when it accepts a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST. -/
structure AmfIn where
  kind : Case
  access : Access := .threeGpp
  /-- The contents of the request. -/
  req : Content
  sessions : List AmfPdu := []
  /-- The AMF needs to initiate the PDU session status synchronisation. -/
  syncNeeded : Bool := false
  /-- The result of the user-plane resources establishment (from the SMF). -/
  upResult : Nat → UpOutcome := fun _ => .established
  /-- The UE is in NB-N1 mode, and its maximum number of user-plane resources. -/
  nbN1 : Bool := false
  maxUp : Nat := 2
  /-- NB-N1 mode: the number of PDU sessions with established user-plane resources before the
  reactivation of the PDU sessions allowed by the Allowed PDU session status IE (the sessions
  re-established for the Uplink data status IE are counted). -/
  upCountBefore : Nat := 0
  /-- Not allowed in the TA or cell, but the UE has an emergency PDU session: the AMF chooses to
  accept (`due to CAG`: the CAG restriction, whose release concerns the 3GPP access only). -/
  acceptRestrictedEmergency : Bool := false
  restrictedDueToCag : Bool := false
  /-- The UE sent the request from a CAG cell or non-CAG cell where it is not authorized, and has an
  emergency PDU session over 3GPP access. -/
  cagViolationWithEmergency : Bool := false
  /-- The AMF accepts the paging restriction of a MUSIM UE. -/
  pagingDecision : PagingDecision := .accept
  /-- Cases o and p: the AMF releases the N1 NAS signalling connection also when the request has
  no Paging restriction IE. The text of the release is conditioned on "the UE requests
  restriction of paging by including the Paging restriction IE" (the literal reading, `false`). -/
  releaseWithoutPagingRestriction : Bool := false
  /-- DDX field: no further uplink and downlink data expected (case d). -/
  ddxNoFurther : Bool := false
  /-- The AMF decides to forward the uplink data piggybacked in the CONTROL PLANE SERVICE
  REQUEST. -/
  forwardsUplinkData : Bool := true
  /-- The AMF decided to activate the congestion control for transport of user data via the
  control plane, with the back-off time it assigns (clause 5.6.1.5 sends a SERVICE REJECT instead
  when it does not forward the data; here the AMF accepts). `some n`: T3448 value IE with n
  ticks. -/
  t3448 : Option Nat := none
  deactivateT3448 : Bool := false
  /-- A service area list or LADN information applicable to the TAI and not yet provided. -/
  serviceAreaOrLadnPending : Bool := false
  /-- S-NSSAI location validity information applicable to the cell and not yet provided. -/
  sliceValidityPending : Bool := false
  /-- The AMF includes an optional error cause (the "may" cases). -/
  optionalCause : Bool := true
  /-- The common procedures of clause 5.6.1.3 are complete. -/
  commonProceduresDone : Bool := true
  /-- Forbidden TAIs of the satellite NG-RAN list: some but not all TAIs forbidden. -/
  forbiddenRoaming : List Bytes := []
  forbiddenRegional : List Bytes := []
  

/-- What the AMF does. -/
structure Plan where
  sendAccept : Bool := true
  /-- The AMF checks CAG restrictions (it shall not for case h, a request sent after a change
  to S1 mode or E-UTRA connected to 5GCN). -/
  cagChecked : Bool := false
  /-- Single access PDU sessions released locally at the AMF and at the SMF. -/
  smfLocalRelease : List Nat := []
  /-- MA PDU sessions with user-plane resources only on the access of the message and without a
  PDN connection as a user-plane resource, released locally (whole PDU session) at the AMF and at
  the SMF. -/
  smfReleaseMa : List Nat := []
  /-- MA PDU sessions whose user-plane resources on the access of the message are released
  locally at the AMF and at the SMF (the PDU session stays). -/
  smfReleaseUp : List Nat := []
  /-- PDU sessions whose multicast MBS sessions the SMF removes the UE from. -/
  mbsRemoved : List Nat := []
  /-- The PDU session status IE of the SERVICE ACCEPT. -/
  psStatus : Option (List Nat) := none
  /-- The SMF is indicated to re-establish the user-plane resources. -/
  reestablish : List Nat := []
  /-- The UE presence in the LADN service area is forwarded to the SMF for these sessions. -/
  ladnPresence : List Nat := []
  /-- The SMF is notified that the reactivation cannot be performed (not allowed by the UE). -/
  notifyCannotReactivate : List Nat := []
  /-- A 5GSM message of an SMF that indicated pending downlink signalling only is forwarded via
  3GPP access after the SERVICE ACCEPT (Allowed PDU session status IE present): the PDU sessions. -/
  forward5gsm : List Nat := []
  /-- The 5GSM message of an SMF that indicated pending downlink signalling and data is discarded. -/
  discardNon3gppSm : Bool := false
  /-- The PDU session reactivation result IE: the PDU sessions re-established. -/
  reactivationResult : Option (List Nat) := none
  errorCauses : List (Nat × Nat) := []
  smfReleaseNonEmergency : List Nat := []
  asIfRegisteredForEmergency : Bool := false
  configUpdateFirst : Bool := false
  deletePagingRestriction : Bool := false
  storePagingRestriction : Bool := false
  additionalResult : Option PagingRestrictionDecision := none
  /-- The AMF initiates the release of the N1 NAS signalling connection after the completion of
  the service request procedure. -/
  releaseN1Afterwards : Bool := false
  /-- ... after the completion of the generic UE configuration update procedure that is triggered
  after the completion of the service request procedure (case p). -/
  releaseN1AfterConfigUpdate : Bool := false
  /-- The IE whose value part the AMF deciphers. -/
  decipher : Option Decipher := none
  t3448 : Option Nat := none
  deleteBackoffTime : Bool := false
  forbiddenRoaming : List Bytes := []
  forbiddenRegional : List Bytes := []
  forwards : List Forward := []
  deriving DecidableEq, Repr

/-- The sessions of the plan that the UE indicates as inactive in its PDU session status IE
while the AMF has them active, for single access PDU sessions of the access of the message
(the AMF releases them locally and asks the SMF to do so). -/
@[req "REQ-24501-5.6.1.4.1-006" "REQ-24501-5.6.1.4.1-007" "REQ-24501-5.6.1.4.1-008"
  "REQ-24501-5.6.1.4.1-009" "REQ-24501-5.6.1.4.2-032" "REQ-24501-5.6.1.4.2-033"]
def amfSingleReleases (i : AmfIn) : List AmfPdu :=
  match i.req.pduSessionStatus with
  | some l => i.sessions.filter fun p => !p.ma && p.sameAccess && p.active && !l.contains p.id
  | none => []

/-- The MA PDU sessions with user-plane resources on the access of the message that the UE
indicates as not active (no user-plane resources). None for a CONTROL PLANE SERVICE REQUEST,
whose text has only the single access rule. -/
def amfMaReleases (i : AmfIn) : List AmfPdu :=
  match i.req.pduSessionStatus with
  | some l =>
    if i.req.cp then []
    else i.sessions.filter fun p => p.ma && p.active && p.upThis && !l.contains p.id
  | none => []

/-- The MA PDU sessions of `amfMaReleases` with user-plane resources in the AMF only on the access
of the message and without a PDN connection established as a user-plane resource: the AMF and the
SMF release the whole MA PDU session locally and the UE is removed from its multicast MBS
sessions, whatever the access. -/
@[req "REQ-24501-5.6.1.4.1-010" "REQ-24501-5.6.1.4.1-011"]
def amfMaWhole (i : AmfIn) : List AmfPdu :=
  (amfMaReleases i).filter fun p => !p.upOther && !p.pdnAsUp

/-- The MA PDU sessions of `amfMaReleases` that keep existing: with a PDN connection as a
user-plane resource (user-plane resources only on this access), or with user-plane resources on
both accesses. The AMF and the SMF release the user-plane resources on the access of the message
locally; for the sessions with resources on both accesses the UE is removed from the multicast
MBS sessions if the request is sent over 3GPP access. -/
@[req "REQ-24501-5.6.1.4.1-012" "REQ-24501-5.6.1.4.1-013" "REQ-24501-5.6.1.4.1-014"]
def amfMaUpOnly (i : AmfIn) : List AmfPdu :=
  (amfMaReleases i).filter fun p => p.upOther || p.pdnAsUp

/-- The PDU sessions that are active after the releases, for the PDU session status IE: the
single access PDU sessions of the access of the message that are active, and the MA PDU
sessions that are active with user-plane resources on that access. -/
def activeAfter (i : AmfIn) (rel : List Nat) : List Nat :=
  (i.sessions.filter fun p =>
    p.active && !rel.contains p.id && (if p.ma then p.upThis else p.sameAccess)).map (·.id)

/-- The SMF result of a PDU session. -/
def failureOf (i : AmfIn) (id : Nat) : Option UpFailure :=
  match i.upResult id with
  | .failed f => some f
  | .established => none

/-- The user-plane resources the UE requests (Uplink data status IE), restricted to the PDU
sessions the AMF knows. -/
def requested (i : AmfIn) : List Nat :=
  (i.req.uplinkDataStatus.getD []).filter fun id => i.sessions.any (·.id == id)

/-- In NB-N1 mode the request exceeds the maximum number of user-plane resources. -/
def exceedsNbN1 (i : AmfIn) : Bool := i.nbN1 && i.maxUp < (i.req.uplinkDataStatus.getD []).length

/-- The error causes of the failed sessions among `ids`. -/
def errorCausesOf (i : AmfIn) (ids : List Nat) : List (Nat × Nat) :=
  ids.filterMap fun id =>
    match failureOf i id with
    | some f =>
      match f.cause with
      | some c => some (id, c)
      | none => if i.optionalCause then (f.optionalCause.map fun c => (id, c)) else none
    | none => none

/-- The single access PDU sessions of the non-3GPP access for which the SMF indicated pending
downlink data. -/
def pendingNon3gpp (p : AmfPdu) : Bool := !p.ma && !p.sameAccess && p.pendingDl

/-- The PDU sessions pending downlink data over non-3GPP access that the UE does not allow
(Allowed PDU session status IE present). -/
@[req "REQ-24501-5.6.1.4.1-028" "REQ-24501-5.6.1.4.1-029" "REQ-24501-5.6.1.4.1-030"
  "REQ-24501-5.6.1.4.2-019" "REQ-24501-5.6.1.4.2-020" "REQ-24501-5.6.1.4.2-021"]
def notAllowed (i : AmfIn) : List Nat :=
  match i.req.allowedPduSessionStatus with
  | some l => (i.sessions.filter fun p => pendingNon3gpp p && !l.contains p.id).map (·.id)
  | none => []

/-- The PDU sessions pending downlink data over non-3GPP access that the UE allows. -/
def allowedCandidates (i : AmfIn) : List Nat :=
  match i.req.allowedPduSessionStatus with
  | some l => (i.sessions.filter fun p => pendingNon3gpp p && l.contains p.id).map (·.id)
  | none => []

/-- For a UE in NB-N1 mode the reactivation "can be performed" only if the resulting number of
PDU sessions with established user-plane resources does not exceed the UE's maximum number; the
reactivation is all or nothing for the sessions the UE allows. -/
def nbN1Fits (i : AmfIn) : Bool := !i.nbN1 || i.upCountBefore + (allowedCandidates i).length ≤ i.maxUp

/-- The PDU sessions allowed by the UE whose reactivation the AMF notifies as possible. -/
def allowedPending (i : AmfIn) : List Nat := if nbN1Fits i then allowedCandidates i else []

/-- The PDU sessions allowed by the UE whose reactivation cannot be performed because of the
NB-N1 limit. -/
def nbN1Excess (i : AmfIn) : List Nat := if nbN1Fits i then [] else allowedCandidates i

/-- The PDU sessions whose 5GSM message of an SMF with pending downlink signalling only the AMF
forwards via 3GPP access after the SERVICE ACCEPT (Allowed PDU session status IE present). -/
def signallingOnly (i : AmfIn) : List Nat :=
  match i.req.allowedPduSessionStatus with
  | some _ => (i.sessions.filter fun p => !p.ma && !p.sameAccess && p.pendingDlSignalling && !p.pendingDl).map (·.id)
  | none => []

/-- The AMF discards the 5GSM message of an SMF that indicated pending downlink signalling and
data (Allowed PDU session status IE present). -/
def discardsSm (i : AmfIn) : Bool :=
  (i.req.allowedPduSessionStatus).isSome && i.sessions.any fun p => pendingNon3gpp p && p.pendingDlSignalling

/-- The user-plane resources part of the plan: the sessions to re-establish, the result IE and
the error causes. In NB-N1 mode a request that exceeds the maximum number of user-plane
resources is not passed to the SMF (CONTROL PLANE SERVICE REQUEST). -/
@[req "REQ-24501-5.6.1.4.1-024" "REQ-24501-5.6.1.4.1-025" "REQ-24501-5.6.1.4.1-026"
  "REQ-24501-5.6.1.4.1-027" "REQ-24501-5.6.1.4.1-031" "REQ-24501-5.6.1.4.1-032"
  "REQ-24501-5.6.1.4.1-036" "REQ-24501-5.6.1.4.1-041" "REQ-24501-5.6.1.4.1-042"
  "REQ-24501-5.6.1.4.2-009" "REQ-24501-5.6.1.4.2-010" "REQ-24501-5.6.1.4.2-011"
  "REQ-24501-5.6.1.4.2-012" "REQ-24501-5.6.1.4.2-013" "REQ-24501-5.6.1.4.2-014"
  "REQ-24501-5.6.1.4.2-016" "REQ-24501-5.6.1.4.2-017" "REQ-24501-5.6.1.4.2-018"
  "REQ-24501-5.6.1.4.2-022" "REQ-24501-5.6.1.4.2-023" "REQ-24501-5.6.1.4.2-036"
  "REQ-24501-5.6.1.4.2-042"]
def amfUp (i : AmfIn) (p : Plan) : Plan :=
  let req := if i.req.cp && exceedsNbN1 i then [] else requested i
  let ok := (req ++ allowedPending i).filter fun id => (failureOf i id).isNone
  let failed := req.filter fun id => (failureOf i id).isSome
  let failedAllowed := (allowedPending i).filter fun id => (failureOf i id).isSome
  { p with
    reestablish := req ++ allowedPending i
    ladnPresence := (req ++ allowedPending i).filter fun id => i.sessions.any fun s => s.id == id && s.ladn
    notifyCannotReactivate := notAllowed i ++ nbN1Excess i
    forward5gsm := signallingOnly i
    discardNon3gppSm := discardsSm i
    reactivationResult :=
      if req.isEmpty && (allowedPending i).isEmpty && (notAllowed i).isEmpty && (nbN1Excess i).isEmpty then none
      else some ok
    errorCauses := errorCausesOf i (failed ++ failedAllowed) }

/-- The PDU session status synchronisation: the PDU session status IE is included when the AMF
needs to synchronise or the request included one. -/
@[req "REQ-24501-5.6.1.4.1-016" "REQ-24501-5.6.1.4.1-017" "REQ-24501-5.6.1.4.2-008"
  "REQ-24501-8.2.17.2-001"]
def amfSync (i : AmfIn) (p : Plan) : Plan :=
  let single := amfSingleReleases i
  let whole := amfMaWhole i
  let upOnly := amfMaUpOnly i
  let rel := (single ++ amfMaReleases i).map (·.id)
  { p with
    smfLocalRelease := single.map (·.id)
    smfReleaseMa := whole.map (·.id)
    smfReleaseUp := upOnly.map (·.id)
    mbsRemoved := (single.filter (·.mbs)).map (·.id) ++ (whole.filter (·.mbs)).map (·.id) ++
      (if i.access == .threeGpp then (upOnly.filter fun x => x.upOther && x.mbs).map (·.id) else [])
    psStatus := if i.syncNeeded || i.req.pduSessionStatus.isSome then some (activeAfter i rel) else none }

/-- A request sent where the UE is not allowed but has an emergency PDU session: the AMF may
accept it, indicates to the SMF the local release of all non-emergency PDU sessions (of the 3GPP
access when due to CAG restrictions), never the emergency PDU session, informs the UE through the
PDU session status IE, and behaves as if the UE is registered for emergency services. For the CAG
violation of a UE with an emergency PDU session associated with 3GPP access the network shall
accept and release all non-emergency PDU sessions associated with 3GPP access, and shall not
release the emergency PDU session nor the PDU sessions associated with non-3GPP access (so no MA
PDU session, which is also associated with non-3GPP access). -/
@[req "REQ-24501-5.6.1.4.1-033" "REQ-24501-5.6.1.4.1-034" "REQ-24501-5.6.1.4.1-035"
  "REQ-24501-5.6.1.4.1-054" "REQ-24501-5.6.1.4.1-055"]
def amfEmergency (i : AmfIn) (p : Plan) : Plan :=
  let violation := i.cagViolationWithEmergency && i.sessions.any fun s => s.emergency && s.sameAccess && !s.ma
  let optional := i.acceptRestrictedEmergency && i.sessions.any (·.emergency)
  if violation || optional then
    let rel :=
      (i.sessions.filter fun s =>
        !s.emergency && s.active
          && (if violation then s.sameAccess && !s.ma
              else (!i.restrictedDueToCag || s.sameAccess || s.ma))).map (·.id)
    { p with
      smfReleaseNonEmergency := rel
      asIfRegisteredForEmergency := true
      psStatus := some (activeAfter i rel) }
  else p

/-- The MUSIM UE paging restriction: without the Paging restriction IE the AMF deletes any stored
restriction; with it (cases o and p) the AMF accepts (stores it, reports "accepted") or rejects
it (discards it, deletes any stored one, reports "rejected"). Case m with the NAS signalling
connection release request releases the N1 NAS signalling connection after the procedure; for
cases o and p (request type "NAS signalling connection release" or "Rejection of paging" with the
Paging restriction IE) the release follows the procedure (case o) or the generic UE configuration
update that is triggered after it (case p). -/
@[req "REQ-24501-5.6.1.4.1-047" "REQ-24501-5.6.1.4.1-048" "REQ-24501-5.6.1.4.1-049"
  "REQ-24501-5.6.1.4.1-050" "REQ-24501-5.6.1.4.1-051" "REQ-24501-5.6.1.4.1-052"
  "REQ-24501-5.6.1.4.1-053" "REQ-24501-5.6.1.4.2-024" "REQ-24501-5.6.1.4.2-025"
  "REQ-24501-5.6.1.4.2-026" "REQ-24501-5.6.1.4.2-027" "REQ-24501-5.6.1.4.2-028"
  "REQ-24501-5.6.1.4.2-029" "REQ-24501-5.6.1.4.2-030"]
def amfPaging (i : AmfIn) (p : Plan) : Plan :=
  let release := i.req.ueRequestType == some .nasSignallingConnectionRelease
  let musimRequest := release || i.req.ueRequestType == some .rejectionOfPaging
  let p1 :=
    match i.req.pagingRestriction with
    | none => { p with deletePagingRestriction := true }
    | some _ =>
      if i.kind == Case.o || i.kind == Case.p then
        match i.pagingDecision with
        | .accept => { p with storePagingRestriction := true, additionalResult := some .accepted }
        | .reject =>
          { p with deletePagingRestriction := true, additionalResult := some .rejected }
      else p
  let opRelease := musimRequest && (i.req.pagingRestriction.isSome || i.releaseWithoutPagingRestriction)
  { p1 with
    releaseN1Afterwards := (release && i.kind == Case.m) || (opRelease && i.kind == Case.o)
    releaseN1AfterConfigUpdate := opRelease && i.kind == Case.p }

/-- The generic UE configuration update before the SERVICE ACCEPT (cases a, b and e of a SERVICE
REQUEST, a, b and d of a CONTROL PLANE SERVICE REQUEST), and the forbidden TAIs of a satellite
NG-RAN list in the message. -/
@[req "REQ-24501-5.6.1.4.1-043" "REQ-24501-5.6.1.4.1-046" "REQ-24501-5.6.1.4.2-043"
  "REQ-24501-5.6.1.4.2-046" "REQ-24501-5.6.1.4.1-056" "REQ-24501-5.6.1.4.1-057"
  "REQ-24501-5.6.1.4.1-058" "REQ-24501-5.6.1.4.1-059"]
def amfConfig (i : AmfIn) (p : Plan) : Plan :=
  { p with
    configUpdateFirst := configCase i.req.cp i.kind && (i.serviceAreaOrLadnPending || i.sliceValidityPending)
    forbiddenRoaming := i.forbiddenRoaming
    forbiddenRegional := i.forbiddenRegional }

/-- The cases a, c and d of a CONTROL PLANE SERVICE REQUEST whose container the AMF handles. -/
def containerCase (i : AmfIn) : Bool :=
  i.req.cp && (i.kind == .a || i.kind == .c || i.kind == .d)

/-- The IE the AMF deciphers (cases a, c and d): the CIoT small data container IE if it is
included, otherwise the NAS message container IE. -/
@[req "REQ-24501-5.6.1.4.2-003" "REQ-24501-5.6.1.4.2-005"]
def decipherOf (i : AmfIn) : Option Decipher :=
  if containerCase i then
    match i.req.ciot with
    | some (.small ..) => some .ciotSmallDataContainer
    | some (.payload ..) => some .nasMessageContainer
    | none => if i.req.nasMessageContainer then some .nasMessageContainer else none
  else none

/-- The container of a CONTROL PLANE SERVICE REQUEST for the cases a, c and d: where the AMF
forwards the data of the CIoT small data container IE or the Payload container IE (after
deciphering it, `decipherOf`). -/
@[req "REQ-24501-5.6.1.4.2-004" "REQ-24501-5.6.1.4.2-006"
  "REQ-24501-5.6.1.4.2-007" "REQ-24501-5.6.1.4.2-015"]
def forwardsOf (ladn : Nat → Bool) : Option Container → List Forward
  | some (.small .ciotUserData (some psi) _ _) => [.smf psi (ladn psi)]
  | some (.small .sms _ _ _) => [.smsf]
  | some (.small .locationServices _ _ none) => [.locationApplication]
  | some (.small .locationServices _ _ (some _)) => [.lmf]
  | some (.payload .ciotUserData (some psi) _) => [.smf psi (ladn psi)]
  | some (.payload .sms _ _) => [.smsf]
  | some (.payload .locationServices _ _) => [.lmf]
  | _ => []

/-- Upon receipt of a CONTROL PLANE SERVICE REQUEST with uplink data whose DDX field indicates "No
further uplink and no further downlink data transmission", if the AMF forwards the uplink data and
decides to activate the congestion control for transport of user data via the control plane, the
AMF sends a SERVICE ACCEPT with the T3448 value IE. -/
def t3448Forced (i : AmfIn) : Bool :=
  i.req.cp && i.ddxNoFurther && i.forwardsUplinkData && i.t3448.isSome && !i.deactivateT3448

/-- The T3448 value IE of the CONTROL PLANE SERVICE REQUEST accept: included when the three
conditions of `t3448Forced` hold (the text prescribes no other inclusion); if the AMF decides to
deactivate the congestion control, the stored time is deleted and no T3448 value IE is sent. -/
@[req "REQ-24501-5.6.1.4.2-049" "REQ-24501-5.6.1.4.2-050"]
def amfT3448 (i : AmfIn) (p : Plan) : Plan :=
  if i.deactivateT3448 then { p with deleteBackoffTime := true, t3448 := none }
  else if t3448Forced i then { p with t3448 := i.t3448 }
  else { p with t3448 := none }

/-- Whether the AMF sends a SERVICE ACCEPT: for a CONTROL PLANE SERVICE REQUEST of case a
(mobile terminating) and cases c, d and m (mobile originating) after the common procedures, except
for case d with the DDX field indicating that no further data is expected (unless the AMF sends
the T3448 value IE, `t3448Forced`). -/
@[req "REQ-24501-5.6.1.4.2-001" "REQ-24501-5.6.1.4.2-002"]
def sendsAccept (i : AmfIn) : Bool :=
  i.commonProceduresDone
    && (!i.req.cp
      || (i.kind == .a && i.req.cpServiceType == some .mobileTerminating)
      || ((i.kind == .c || i.kind == .m) && i.req.cpServiceType == some .mobileOriginating)
      || (i.kind == .d && i.req.cpServiceType == some .mobileOriginating && (!i.ddxNoFurther || t3448Forced i))
      || !(i.kind == Case.a || i.kind == Case.c || i.kind == Case.d || i.kind == Case.m))

/-- The AMF accepts a service request. It does not check CAG restrictions for case h. -/
@[req "REQ-24501-5.6.1.4.1-005" "REQ-24501-5.6.1.4.2-059"]
def amfAccept (i : AmfIn) : Plan :=
  let p : Plan :=
    { sendAccept := sendsAccept i
      cagChecked := i.kind != .h
      decipher := decipherOf i
      forwards :=
        if containerCase i then forwardsOf (fun psi => i.sessions.any fun s => s.id == psi && s.ladn) i.req.ciot
        else [] }
  amfT3448 i (amfConfig i (amfPaging i (amfEmergency i (amfUp i (amfSync i p)))))

end FiveGLean.TS24501.MM.Svc.Accept
