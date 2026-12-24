/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcAccept
import FiveGLean.TS24501.MM.UpdReject

/-!
# TS 24.501 clause 5.6.1.5: service request not accepted by the network

Clause 5.6.1.5 lists the 5GMM causes of the SERVICE REJECT and repeats the handling of
clauses 5.5.1.2.5 and 5.5.1.3.5 for #3, #6, #7, #9, #10, #11, #12, #13, #15, #27, #31, #36,
#72 to #78 (the UE is registered, so the states are those of the update, `Upd.Reject`). This
module reuses the per-cause functions of `Upd.Reject` (which wrap those of `Reg.Reject`) for these
causes and writes the ones that differ:

* #12, #13, #15 and #31 (`cause12`, `cause13`, `cause15`, `cause31`): the text of clause 5.6.1.5
  differs from that of clauses 5.5.1.2.5 and 5.5.1.3.5 (the current TAI is stored without the
  forbidden TAI IE condition for #12 and #13, the list of equivalent PLMNs is kept for #13, #15
  has neither the update status 5U3 nor the satellite NG-RAN disabling, #31 only needs the
  support of CIoT optimizations);
* #22 (congestion): T3346 and, for control plane CIoT 5GS optimization, T3448 (`cause22`);
* #28 (restricted service area): 5GMM-REGISTERED.NON-ALLOWED-SERVICE (`cause28`);
* #62, #79, #80, #81 and #82 do not exist in clause 5.6.1.5: abnormal cases (clause 5.6.1.7
  case i), like every unlisted cause.

The registration attempt counter and the service request attempt counter are never changed by
`handle` itself (`keep`): the core resets the service request attempt counter on a handled
cause, as clause 5.6.1.5 says on receipt of the message.

`rejectHook` is `Hooks.reject`. The message IEs come as octets: `decode` reads the IEs of the
SERVICE REJECT (T3346, T3448, PDU session status, forbidden TAIs, access technology utilization
control, CAG information list, disaster return wait range) over a context template (`Cfg.ctx`: the
integrity check, the TAI, the lists) and `withRequest` adds the facts of the request (emergency
services fallback, emergency PDU session, access category). The actions for the other layers
(T3346, T3448, the lists, the selections) are `rejectActions`.

The second part is the AMF side: `decide` chooses the cause and the IEs of the SERVICE REJECT.
-/

namespace FiveGLean.TS24501.MM.Svc.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Svc
open FiveGLean.TS24501.MM.Svc.Accept
open FiveGLean.TS24501.IE.Mm2 (PsiBitmap PduSessionStatus ServiceType)
open FiveGLean.TS24501.MM.Reg (RejectOutcome)
open FiveGLean.TS24501.MM.Reg.Reject (RejectFacts TimerValue Wireline)
open FiveGLean.TS24501.MM.Upd.Reject (Facts)

/-! ## UE side: facts, configuration and actions -/

/-- The message and its context. -/
structure RFacts where
  upd : Facts := {}
  t3448 : Option TimerValue := none
  pduStatus : Option PsiBitmap := none
  /-- The network indicates "High priority access UEs are not exempt from service area
  restrictions". -/
  hpaNotExempt : Bool := false

/-- The UE's configuration. -/
structure Cfg where
  upd : Upd.Reject.Config := {}
  /-- The UE uses 5GS services with control plane CIoT 5GS optimization. -/
  cpCiot : Bool := false
  tickSeconds : Nat := 1
  view : SvcUe → List Sess := Sess.ofReq
  /-- The context of the message that is not in the IEs: the integrity check, the TAI, the
  PLMN lists. -/
  ctx : Facts := {}
  hpaNotExempt : Bool := false
  /-- The stored lists of "5GS forbidden tracking areas for roaming" and "for regional provision of
  service" (the TAIs of a satellite NG-RAN reject are stored "if not already stored"). -/
  storedRoaming : List Bytes := []
  storedRegional : List Bytes := []
  /-- #22: a UE using control plane CIoT 5GS optimization treats a message with a T3448 value IE
  and without a usable T3346 value IE as a normal #22 (the AMF sends only T3448 when it activates
  the congestion control for the user data). The text of #22 makes a missing or unusable T3346 value
  IE an abnormal case (the literal reading, `false`). -/
  t3448OnlyIsNormal : Bool := false

/-- The actions for the other layers: those of `Upd.Reject`, those of the SERVICE ACCEPT
(the PDU session status), and the ones of clause 5.6.1.5. -/
inductive Action where
  | upd (a : Upd.Reject.Action)
  | sess (a : Accept.Action)
  /-- Start T3448 with the value of the IE (integrity protected) or a random value of the default
  range (`none`). -/
  | startT3448 (value : Option Nat)
  | stopT3448
  | transportOfUserData (successful : Bool)
  /-- #22: the UE aborts the service request procedure (and enters 5GMM-REGISTERED, stops T3517);
  not for the rejection of a request for initiating an emergency PDU session. -/
  | abortServiceRequest
  /-- #28: wait for the release of the N1 NAS signalling connection and perform the registration
  procedure for mobility and periodic registration update. -/
  | registerAfterRelease
  /-- #28, elevated signalling: no service request until the UE enters an allowed area or leaves a
  non-allowed area, except for emergency services, high priority access or responding to paging
  or notification. -/
  | noServiceRequestUntilAllowedArea
  /-- #28, high priority access: neither the registration procedure for mobility and periodic
  registration update nor the service request procedure until the UE enters an allowed area or
  leaves a non-allowed area. -/
  | noRegistrationNorServiceUntilAllowedArea
  /-- #28, high priority access, the network does not indicate that the UE is not exempt: the UE
  may perform the registration procedure or the service request procedure. -/
  | mayRegisterOrServe
  /-- Single-registration mode over 3GPP access: handle the EMM parameters as specified in
  TS 24.301 for the case when the service request procedure is rejected with the EMM cause with
  the same value. -/
  | emmAsServiceRejected (cause : Nat)
  deriving DecidableEq

/-- The result of the cause handling. -/
abbrev Res := UeMm × RejectKind × List Action

def kindOf : RejectOutcome → RejectKind
  | .discarded => .discarded
  | .handled => .handled
  | .abnormal _ => .abnormal

/-- The actions of `Upd.Reject` as service request actions. The EMM parameters that the update
handles "as for a rejected tracking area updating" are handled here as for a rejected service
request (clause 5.6.1.5). -/
def ofUpd : Upd.Reject.Action → Action
  | .emm (.tauRejected c) => .emmAsServiceRejected c
  | a => .upd a

def lift (l : List Upd.Reject.Action) : List Action := l.map ofUpd

/-- Neither attempt counter is changed by the handling of the cause (clause 5.6.1.5 resets the
service request attempt counter on receipt of the message, which the core does, and the
registration attempt counter is not concerned). -/
def keep (u r : UeMm) : UeMm :=
  { r with serviceRequestAttempts := u.serviceRequestAttempts, registrationAttempts := u.registrationAttempts }

def abn (u : UeMm) : Res := (u, .abnormal, [])

/-! ## Decoding -/

/-- Read the IEs of a SERVICE REJECT over the context template. -/
def decode (cfg : Cfg) (ctx : Facts) (b : Bytes) : RFacts :=
  let l := ies b
  let base := ctx.base
  let cagIe := (findIe l 0x75).orElse fun _ => findIe l 0x71
  let tai := fun (x : Option Bytes) => (x.map fun _ => taisOf x)
  { upd :=
      { ctx with
        base := { base with
          t3346 := (timerOctet (findIe l 0x5F)).map (timer2 cfg.tickSeconds)
          forbiddenRoaming := tai (findIe l 0x1D)
          forbiddenRegional := tai (findIe l 0x1E)
          accessTechControl := findIe l 0x63
          cag := { base.cag with received := cagIe } }
        disasterReturnWait := findIe l 0x2C }
    t3448 := (timerOctet (findIe l 0x6B)).map (timer3 cfg.tickSeconds)
    pduStatus := (findIe l 0x50).bind PduSessionStatus.decode
    hpaNotExempt := cfg.hpaNotExempt }

/-- Add the facts of the request that was rejected. -/
def withRequest (_cfg : Cfg) (s : SvcUe) (f : RFacts) : RFacts :=
  let q := s.ongoing
  let emergencyPdu := (q.map (·.emergencyPdu)).getD false
  { f with
    upd := { f.upd with
      esFallback := (s.sent.map Content.isEsFallback).getD false
      emergencyPdu := emergencyPdu
      accessCategory := (q.map (·.accessCategory)).getD 0
      base := { f.upd.base with emergencyRequest := emergencyPdu } } }

/-! ## Causes #22 and #28 -/

/-- The timer value is neither zero nor deactivated. -/
def usable : Option TimerValue → Bool
  | some v => v.usable
  | none => false

def ticksOf : Option TimerValue → Option Nat
  | some (.ticks n) => some n
  | _ => none

/-- Cause #22 (Congestion). A T3346 value IE with a value that is neither zero nor deactivated: T3346
is stopped and started with the value (integrity protected) or a random value, the UE stays in the
cell, and the upper layers are told for the access categories 4, 5 and 9; unless the request was for
initiating an emergency PDU session the procedure is aborted and the UE enters 5GMM-REGISTERED
(`abortServiceRequest`, the core does it for a handled cause). For a UE using control plane CIoT 5GS
optimization with a T3448 value IE: a usable value stops T3448, considers the transport of user data
via the control plane unsuccessful and starts T3448 (the value, or a random one when the message is
not integrity protected); a zero or deactivated value is ignored (T3448 is stopped, the transport
is unsuccessful). A message without a usable T3346 value IE is an abnormal case (a CIoT UE with a
T3448 value IE is exempt when `t3448OnlyIsNormal`); a UE using control plane CIoT 5GS optimization
and no T3448 value IE is in an abnormal case too. -/
@[req "REQ-24501-5.6.1.5-107" "REQ-24501-5.6.1.5-108" "REQ-24501-5.6.1.5-109"
  "REQ-24501-5.6.1.5-110" "REQ-24501-5.6.1.5-111" "REQ-24501-5.6.1.5-112"
  "REQ-24501-5.6.1.5-113" "REQ-24501-5.6.1.5-114" "REQ-24501-5.6.1.5-115"
  "REQ-24501-5.6.1.5-116" "REQ-24501-5.6.1.5-117" "REQ-24501-5.6.1.5-118"
  "REQ-24501-5.6.1.5-119" "REQ-24501-5.6.1.5-120" "REQ-24501-5.6.1.5-121"
  "REQ-24501-5.6.1.5-122"]
def cause22 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  let b := f.upd.base
  let t3346ok := usable b.t3346
  let t3448Present := f.t3448.isSome
  if cfg.cpCiot && !t3448Present then abn u
  else if !t3346ok && !(cfg.t3448OnlyIsNormal && cfg.cpCiot && t3448Present) then abn u
  else
    let integ := b.integrityChecked
    let abort : List Action := if f.upd.emergencyPdu then [] else [.abortServiceRequest]
    let t3346 : List Action :=
      if t3346ok then
        lift [.base .stopT3346, .base (.startT3346 (if integ then ticksOf b.t3346 else none)),
          .base .stayInCellReselection] ++ lift (Upd.Reject.emmU cfg.upd (.tauRejected 22))
      else []
    let notify : List Action :=
      if f.upd.accessCategory == 4 || f.upd.accessCategory == 5 || f.upd.accessCategory == 9 then
        [.upd .notifyCongestion] else []
    let t3448 : List Action :=
      if cfg.cpCiot then
        match f.t3448 with
        | some (.ticks n) =>
          if n != 0 then [.stopT3448, .transportOfUserData false, .startT3448 (if integ then some n else none)]
          else [.stopT3448, .transportOfUserData false]
        | some _ => [.stopT3448, .transportOfUserData false]
        | none => []
      else []
    (u, .handled, abort ++ t3346 ++ notify ++ t3448)

/-- Cause #28 (Restricted service area). Over non-3GPP access other than wireline access an
abnormal case. Otherwise the UE enters 5GMM-REGISTERED.NON-ALLOWED-SERVICE (adapted for non-3GPP
access) and: unless the service type of the request was "elevated signalling", over 3GPP access it
waits for the release of the N1 NAS signalling connection and performs the registration procedure
for mobility and periodic registration update; for "elevated signalling" it does not re-initiate
the service request until it is in an allowed area; for "high priority access" it does not
perform the registration or service request procedures until it is in an allowed area when the
network indicates "not exempt", otherwise it may. -/
@[req "REQ-24501-5.6.1.5-130" "REQ-24501-5.6.1.5-131" "REQ-24501-5.6.1.5-132"
  "REQ-24501-5.6.1.5-133"]
def cause28 (cfg : Cfg) (f : RFacts) (st : Option ServiceType) (u : UeMm) : Res :=
  let c := cfg.upd.base
  if c.access == .nonThreeGpp && f.upd.base.wireline == Wireline.notWireline then abn u
  else
    let u1 := Upd.Reject.onAcc cfg.upd u id (Reg.Reject.adapt c.access (.registered .nonAllowedService))
    let a1 : List Action :=
      if st != some .elevatedSignalling && c.access == .threeGpp then [.registerAfterRelease] else []
    let a2 : List Action := if st == some .elevatedSignalling then [.noServiceRequestUntilAllowedArea] else []
    let a3 : List Action :=
      if st == some .highPriorityAccess then
        (if f.hpaNotExempt then [.noRegistrationNorServiceUntilAllowedArea] else [.mayRegisterOrServe])
      else []
    (u1, .handled, a1 ++ a2 ++ a3)

/-! ## The causes handled as in clauses 5.5.1.2.5 and 5.5.1.3.5 -/

/-- The result of `Upd.Reject` for the service request. -/
def fromUpd (r : Upd.Reject.Res) : Res := (r.1, kindOf r.2.1, lift r.2.2)

/-- Causes #3 (Illegal UE), #6 (Illegal ME) and #7 (5GS services not allowed): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.6.1.5-033" "REQ-24501-5.6.1.5-034" "REQ-24501-5.6.1.5-035"
  "REQ-24501-5.6.1.5-036" "REQ-24501-5.6.1.5-037" "REQ-24501-5.6.1.5-038"
  "REQ-24501-5.6.1.5-039" "REQ-24501-5.6.1.5-040" "REQ-24501-5.6.1.5-041"
  "REQ-24501-5.6.1.5-042" "REQ-24501-5.6.1.5-043" "REQ-24501-5.6.1.5-044"
  "REQ-24501-5.6.1.5-045" "REQ-24501-5.6.1.5-046" "REQ-24501-5.6.1.5-047"
  "REQ-24501-5.6.1.5-048" "REQ-24501-5.6.1.5-049" "REQ-24501-5.6.1.5-050"
  "REQ-24501-5.6.1.5-051" "REQ-24501-5.6.1.5-052" "REQ-24501-5.6.1.5-053"
  "REQ-24501-5.6.1.5-054" "REQ-24501-5.6.1.5-055" "REQ-24501-5.6.1.5-056"
  "REQ-24501-5.6.1.5-057" "REQ-24501-5.6.1.5-058" "REQ-24501-5.6.1.5-059"
  "REQ-24501-5.6.1.5-060"]
def cause367 (cfg : Cfg) (f : RFacts) (u : UeMm) (illegal : Bool) (emmCause : Nat) : Res :=
  fromUpd (Upd.Reject.cause367 cfg.upd f.upd u illegal emmCause)

/-- Cause #9 (UE identity cannot be derived by the network): as in clause 5.5.1.3.5. -/
@[req "REQ-24501-5.6.1.5-061" "REQ-24501-5.6.1.5-062" "REQ-24501-5.6.1.5-063"
  "REQ-24501-5.6.1.5-064" "REQ-24501-5.6.1.5-065" "REQ-24501-5.6.1.5-066"]
def cause9 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause9 cfg.upd f.upd u)

/-- Cause #10 (Implicitly de-registered): as in clause 5.5.1.3.5. -/
@[req "REQ-24501-5.6.1.5-067" "REQ-24501-5.6.1.5-068" "REQ-24501-5.6.1.5-069"
  "REQ-24501-5.6.1.5-070" "REQ-24501-5.6.1.5-071" "REQ-24501-5.6.1.5-072"]
def cause10 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause10 cfg.upd f.upd u)

/-- Cause #11 (PLMN not allowed): as in clause 5.5.1.2.5, with the Disaster return wait range. -/
@[req "REQ-24501-5.6.1.5-073" "REQ-24501-5.6.1.5-074" "REQ-24501-5.6.1.5-075"
  "REQ-24501-5.6.1.5-076" "REQ-24501-5.6.1.5-077" "REQ-24501-5.6.1.5-078"
  "REQ-24501-5.6.1.5-079"]
def cause11 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause11 cfg.upd f.upd u)

/-- Cause #12 (Tracking area not allowed): 5U3, delete the last visited registered TAI and the TAI
list (and the 5G-GUTI and ngKSI unless registered to the same PLMN over both accesses), store the
current TAI in the list of "5GS forbidden tracking areas for regional provision of service"
(without the condition of clause 5.5.1.2.5 on the forbidden TAI IE) and enter
5GMM-DEREGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24501-5.6.1.5-080" "REQ-24501-5.6.1.5-081" "REQ-24501-5.6.1.5-082"
  "REQ-24501-5.6.1.5-083" "REQ-24501-5.6.1.5-084" "REQ-24501-5.6.1.5-085"
  "REQ-24501-5.6.1.5-086"]
def cause12 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  let c := cfg.upd.base
  let b := f.upd.base
  let upd := fun (d : AccessData) =>
    if b.samePlmnBothAccesses then Reg.Reject.delTai (Reg.Reject.set5U3 d)
    else Reg.Reject.delGutiKsi (Reg.Reject.delTai (Reg.Reject.set5U3 d))
  let u1 := Reg.Reject.onAccess c u upd (.deregistered .limitedService) false
  (u1, .handled, lift (Upd.Reject.lift (Reg.Reject.storeTai c b u .tai5gsRegional)) ++ lift (Upd.Reject.emmU cfg.upd (.tauRejected 12)))

/-- Cause #13 (Roaming not allowed in this tracking area): 5U3, enter 5GMM-REGISTERED.PLMN-SEARCH
(3GPP) or 5GMM-REGISTERED.LIMITED-SERVICE (non-3GPP), store the current TAI in the list of
"5GS forbidden tracking areas for roaming" and remove it from the stored TAI list (always, in a
PLMN and in an SNPN), then a PLMN or SNPN selection (3GPP) or network selection (non-3GPP). The
list of equivalent PLMNs is not deleted. -/
@[req "REQ-24501-5.6.1.5-087" "REQ-24501-5.6.1.5-088" "REQ-24501-5.6.1.5-089"
  "REQ-24501-5.6.1.5-090" "REQ-24501-5.6.1.5-091" "REQ-24501-5.6.1.5-092"
  "REQ-24501-5.6.1.5-093" "REQ-24501-5.6.1.5-094" "REQ-24501-5.6.1.5-095"]
def cause13 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  let c := cfg.upd.base
  let b := f.upd.base
  let st : UeState := if c.access == .threeGpp then .registered .plmnSearch else .registered .limitedService
  let u1 := Upd.Reject.onAcc cfg.upd u (fun d => Upd.Reject.removeTai b.currentTai (Reg.Reject.set5U3 d)) st
  let sel : List Reg.Reject.UeAction :=
    if c.access == .nonThreeGpp then [.networkSelectionNon3gpp]
    else if Reg.Reject.snpnMode u then [.snpnSelection] else [.plmnSelection]
  (u1, .handled,
    lift (Upd.Reject.lift (Reg.Reject.storeTai c b u .tai5gsRoaming ++ sel))
      ++ lift (Upd.Reject.emmU cfg.upd (.tauRejected 13)) ++ lift (Upd.Reject.disasterStore cfg.upd f.upd))

/-- Cause #15 (No suitable cells in tracking area): enter 5GMM-REGISTERED.LIMITED-SERVICE (the text
has no update status 5U3 and no satellite NG-RAN disabling). The current TAI is stored in the list of
"5GS forbidden tracking areas for roaming" and removed from the stored TAI list in an SNPN, and in a
PLMN when the forbidden TAI IE is absent and the Access technology utilization control IE is
absent or the message is not integrity protected; the access technology restriction is stored for
an integrity checked message; for an emergency services fallback the UE selects an E-UTRA cell,
otherwise it searches for a suitable cell in another tracking area. Abnormal over non-3GPP
access. -/
@[req "REQ-24501-5.6.1.5-096" "REQ-24501-5.6.1.5-097" "REQ-24501-5.6.1.5-098"
  "REQ-24501-5.6.1.5-099" "REQ-24501-5.6.1.5-100" "REQ-24501-5.6.1.5-101"
  "REQ-24501-5.6.1.5-102" "REQ-24501-5.6.1.5-103" "REQ-24501-5.6.1.5-104"
  "REQ-24501-5.6.1.5-105" "REQ-24501-5.6.1.5-106"]
def cause15 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  let c := cfg.upd.base
  let b := f.upd.base
  if c.access == .nonThreeGpp then abn u
  else
    let cond := b.forbiddenRoaming.isNone && (b.accessTechControl.isNone || !b.integrityChecked)
    let stored := Reg.Reject.snpnMode u || cond
    let u1 := Upd.Reject.onAcc cfg.upd u (fun d => if stored then Upd.Reject.removeTai b.currentTai d else d)
      (.registered .limitedService)
    let st : List Reg.Reject.UeAction := if stored then Reg.Reject.storeTai c b u .tai5gsRoaming else []
    let atc : List Reg.Reject.UeAction :=
      match b.accessTechControl with
      | some x =>
        if b.integrityChecked then
          [.storeForbidden .plmnAccessTechRestrictions u.servingNet { accessTechControl := some x }]
        else []
      | none => []
    let tail : List Upd.Reject.Action :=
      if f.upd.esFallback then Upd.Reject.esFallbackActions cfg.upd f.upd else [.base .searchSuitableCell]
    (u1, .handled, lift (Upd.Reject.lift (st ++ atc) ++ tail ++ Upd.Reject.emmU cfg.upd (.tauRejected 15)))

/-- Cause #27 (N1 mode not allowed): as in clause 5.5.1.3.5. -/
@[req "REQ-24501-5.6.1.5-123" "REQ-24501-5.6.1.5-124" "REQ-24501-5.6.1.5-125"
  "REQ-24501-5.6.1.5-126" "REQ-24501-5.6.1.5-127" "REQ-24501-5.6.1.5-128"
  "REQ-24501-5.6.1.5-129"]
def cause27 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause27 cfg.upd f.upd u)

/-- Cause #31 (Redirection to EPC required): abnormal for a UE that has not indicated support for CIoT
optimizations (the text names no S1 mode condition), over non-3GPP access, or in an SNPN. Otherwise
5U3, enter 5GMM-REGISTERED.LIMITED-SERVICE, enable E-UTRA and disable the N1 mode capability for 3GPP
access. -/
@[req "REQ-24501-5.6.1.5-134" "REQ-24501-5.6.1.5-136" "REQ-24501-5.6.1.5-137"]
def cause31 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  let c := cfg.upd.base
  if !c.indicatedCiot || c.access == .nonThreeGpp || (f.upd.base.cellSnpn && Reg.Reject.snpnMode u) then abn u
  else
    (Upd.Reject.onAcc cfg.upd u Reg.Reject.set5U3 (.registered .limitedService), .handled,
      [.upd (.base .enableEutra), .upd (.base (.disableN1 .threeGpp))] ++ lift (Upd.Reject.emmU cfg.upd (.tauRejected 31)))

/-- Cause #36 (IAB-node operation not authorized): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.6.1.5-138" "REQ-24501-5.6.1.5-139" "REQ-24501-5.6.1.5-140"
  "REQ-24501-5.6.1.5-141" "REQ-24501-5.6.1.5-142" "REQ-24501-5.6.1.5-143"
  "REQ-24501-5.6.1.5-144" "REQ-24501-5.6.1.5-145" "REQ-24501-5.6.1.5-146"
  "REQ-24501-5.6.1.5-147" "REQ-24501-5.6.1.5-148"]
def cause36 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause36 cfg.upd f.upd u)

/-- Cause #72 (Non-3GPP access to 5GCN not allowed): as in clause 5.5.1.3.5. -/
@[req "REQ-24501-5.6.1.5-149" "REQ-24501-5.6.1.5-150" "REQ-24501-5.6.1.5-151"
  "REQ-24501-5.6.1.5-152" "REQ-24501-5.6.1.5-153" "REQ-24501-5.6.1.5-154"
  "REQ-24501-5.6.1.5-155" "REQ-24501-5.6.1.5-156" "REQ-24501-5.6.1.5-157"]
def cause72 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause72 cfg.upd f.upd u)

/-- Cause #73 (Serving network not authorized): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.6.1.5-158" "REQ-24501-5.6.1.5-159" "REQ-24501-5.6.1.5-160"
  "REQ-24501-5.6.1.5-161" "REQ-24501-5.6.1.5-162"]
def cause73 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause73 cfg.upd f.upd u)

/-- Cause #74 (Temporarily not authorized for this SNPN): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.6.1.5-163" "REQ-24501-5.6.1.5-164" "REQ-24501-5.6.1.5-165"
  "REQ-24501-5.6.1.5-166" "REQ-24501-5.6.1.5-167" "REQ-24501-5.6.1.5-168"
  "REQ-24501-5.6.1.5-169" "REQ-24501-5.6.1.5-170"]
def cause74 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause74 cfg.upd f.upd u)

/-- Cause #75 (Permanently not authorized for this SNPN): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.6.1.5-171" "REQ-24501-5.6.1.5-172" "REQ-24501-5.6.1.5-173"
  "REQ-24501-5.6.1.5-174" "REQ-24501-5.6.1.5-175" "REQ-24501-5.6.1.5-176"
  "REQ-24501-5.6.1.5-177" "REQ-24501-5.6.1.5-178"]
def cause75 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause75 cfg.upd f.upd u)

/-- Cause #76 (Not authorized for this CAG or authorized for CAG cells only): as in clause 5.5.1.3.5. -/
@[req "REQ-24501-5.6.1.5-179" "REQ-24501-5.6.1.5-180" "REQ-24501-5.6.1.5-181"
  "REQ-24501-5.6.1.5-182" "REQ-24501-5.6.1.5-183" "REQ-24501-5.6.1.5-184" "REQ-24501-5.6.1.5-185"
  "REQ-24501-5.6.1.5-186" "REQ-24501-5.6.1.5-187" "REQ-24501-5.6.1.5-188" "REQ-24501-5.6.1.5-189"
  "REQ-24501-5.6.1.5-190" "REQ-24501-5.6.1.5-193" "REQ-24501-5.6.1.5-194"]
def cause76 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause76 cfg.upd f.upd u)

/-- Cause #77 (Wireline access area not allowed): as in clause 5.5.1.2.5. -/
@[req "REQ-24501-5.6.1.5-196"]
def cause77 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause77 cfg.upd f.upd u)

/-- Cause #78 (PLMN not allowed to operate at the present UE location): as in clause 5.5.1.3.5. -/
@[req "REQ-24501-5.6.1.5-197" "REQ-24501-5.6.1.5-198" "REQ-24501-5.6.1.5-199"
  "REQ-24501-5.6.1.5-201" "REQ-24501-5.6.1.5-202" "REQ-24501-5.6.1.5-203" "REQ-24501-5.6.1.5-204"]
def cause78 (cfg : Cfg) (f : RFacts) (u : UeMm) : Res :=
  fromUpd (Upd.Reject.cause78 cfg.upd f.upd u)

/-! ## Dispatch -/

/-- The cause handlers: those of `Upd.Reject` for the causes that clause 5.6.1.5 treats as clauses
5.5.1.2.5 and 5.5.1.3.5 do. -/
def dispatch (cfg : Cfg) (f : RFacts) (s : SvcUe) (u : UeMm) : Nat → Res
  | 3 => cause367 cfg f u true 3
  | 6 => cause367 cfg f u true 6
  | 7 => cause367 cfg f u false 7
  | 9 => cause9 cfg f u
  | 10 => cause10 cfg f u
  | 11 => cause11 cfg f u
  | 12 => cause12 cfg f u
  | 13 => cause13 cfg f u
  | 15 => cause15 cfg f u
  | 22 => cause22 cfg f u
  | 27 => cause27 cfg f u
  | 28 => cause28 cfg f (s.sent.bind (·.serviceType)) u
  | 31 => cause31 cfg f u
  | 36 => cause36 cfg f u
  | 72 => cause72 cfg f u
  | 73 => cause73 cfg f u
  | 74 => cause74 cfg f u
  | 75 => cause75 cfg f u
  | 76 => cause76 cfg f u
  | 77 => cause77 cfg f u
  | 78 => cause78 cfg f u
  | _ => abn u

/-- The causes that clause 5.6.1.5 lists. -/
def listedCauses : List Nat :=
  [3, 6, 7, 9, 10, 11, 12, 13, 15, 22, 27, 28, 31, 36, 72, 73, 74, 75, 76, 77, 78]

/-- A SERVICE REJECT with #76 or #78 without integrity protection is discarded. -/
def discards (f : RFacts) (c : Nat) : Bool :=
  !f.upd.base.integrityChecked && (c == 76 || c == 78)

/-- The TAIs of the forbidden TAI IEs of a reject received via satellite NG-RAN, whatever the cause:
those of the serving PLMN or an equivalent PLMN that are not stored yet are stored (the roaming IE
only when the Access technology utilization control IE is absent), the others are ignored. -/
@[req "REQ-24501-5.6.1.5-030" "REQ-24501-5.6.1.5-031"]
def satelliteStore (cfg : Cfg) (f : RFacts) : List Action :=
  let b := f.upd.base
  if b.satelliteAccess then
    let sel := fun (l : Option (List Bytes)) (stored : List Bytes) =>
      (l.getD []).filter fun t => b.belongsToServing t && !stored.contains t
    let ro : List Action :=
      if b.accessTechControl.isNone then
        (sel b.forbiddenRoaming cfg.storedRoaming).map fun t => Action.upd (.base (.storeForbidden .tai5gsRoaming t {}))
      else []
    let rg : List Action :=
      (sel b.forbiddenRegional cfg.storedRegional).map fun t => Action.upd (.base (.storeForbidden .tai5gsRegional t {}))
    ro ++ rg
  else []

/-- The PDU session status IE of an integrity protected SERVICE REJECT: the local releases (the
multicast MBS sessions of an MA PDU session whose user-plane resources are released are left over
either access: the text of the SERVICE REJECT has no access condition). -/
def pduStatusActions (cfg : Cfg) (s : SvcUe) (f : RFacts) : List Action :=
  match f.pduStatus with
  | some st => if f.upd.base.integrityChecked then (ueReleasesWith true (cfg.view s) st).map .sess else []
  | none => []

/-- The UE's handling of a SERVICE REJECT with 5GMM cause `c` and IEs `ies` (clause 5.6.1.5). The
forbidden TAI IEs of a satellite reject are stored whatever the cause (but not from a discarded
message), and the PDU session status IE is applied when the message is integrity protected. -/
@[req "REQ-24501-5.6.1.5-002" "REQ-24501-5.6.1.5-032"]
def handle (cfg : Cfg) (u : UeMm) (s : SvcUe) (c : Nat) (ies : Bytes) : Res :=
  let f := withRequest cfg s (decode cfg cfg.ctx ies)
  if discards f c then (u, .discarded, [])
  else
    let r := dispatch cfg f s u c
    (keep u r.1, r.2.1, satelliteStore cfg f ++ r.2.2 ++ pduStatusActions cfg s f)

/-- The outputs for the core that the actions imply. -/
def outsOf (l : List Action) : List UeOut :=
  l.filterMap fun
    | .upd .selectEutraForEsFallback => some .selectEutra
    | .upd (.base .stayInCellReselection) => some .stayInCellReselect
    | .upd .notifyCongestion => some .notInitiatedCongestion
    | .upd (.base .snpnSelection) => some .snpnSelection
    | _ => none

/-- `Hooks.reject`. -/
def rejectHook (cfg : Cfg) : UeMm → SvcUe → Nat → Bytes → RejectResult :=
  fun u s c ies =>
    let r := handle cfg u s c ies
    { ue := r.1, kind := r.2.1, cmds := [], outs := outsOf r.2.2 }

/-- The actions of the same handler, for the other layers. -/
def rejectActions (cfg : Cfg) : UeMm → SvcUe → Nat → Bytes → List Action :=
  fun u s c ies => (handle cfg u s c ies).2.2

/-! ## AMF side -/

/-- What the AMF knows when the service request cannot be accepted. -/
structure NetIn where
  /-- Mobile originated services (the congestion causes apply to them). -/
  mobileOriginated : Bool := true
  /-- General NAS level mobility management congestion control. -/
  nasCongestion : Bool := false
  /-- The SNPN is selected for localized services in SNPN. -/
  localizedSnpn : Bool := false
  /-- The cause the AMF chooses instead of #22 in that case ("may"); #22 is not "another cause", so
  `some 22` and `none` both mean the general rule (#22 with T3346). -/
  localizedCause : Option Nat := none
  /-- NB-N1 mode and operator determined barring. -/
  nbN1 : Bool := false
  operatorBarring : Bool := false
  /-- The back-off time T3346 assigned (ticks). -/
  t3346 : Nat := 1
  /-- CAG restrictions. The AMF does not check them for case h (a request after a change to S1
  mode or E-UTRA connected to 5GCN): `caseH`. -/
  cagRestricted : Bool := false
  caseH : Bool := false
  ueSupportsCag : Bool := true
  ueSupportsExtendedCag : Bool := false
  /-- The AMF includes the CAG information list ("should"). -/
  includeCagList : Bool := true
  /-- A UE that supports the extended CAG information list may be sent the list in the CAG
  information list IE or in the Extended CAG information list IE (choice of the AMF). -/
  preferExtendedCag : Bool := true
  /-- The cause the AMF uses for a UE that does not support CAG (clause 5.6.1.8 h); it is replaced
  by #7 if it is #76. -/
  nonCagCause : Nat := 7
  /-- A CONTROL PLANE SERVICE REQUEST with uplink data that the AMF does not forward, and the AMF
  activates the congestion control for transport of user data via the control plane (T3448 value). -/
  cpDataCongestion : Option Nat := none
  /-- The UE is in a non-allowed area or not in an allowed area, with the service type of the
  request, and whether service area restrictions apply to high priority access. -/
  restrictedArea : Bool := false
  serviceType : ServiceType := .signalling
  hpaRestricted : Bool := false
  /-- Service gap control: T3447 is running in the AMF; the AMF may include its remaining time as
  the T3346 value (`some`). -/
  serviceGap : Bool := false
  t3447Remaining : Option Nat := none
  ciotRedirection : Bool := false
  /-- The UE is in a location where the network is not allowed to operate. -/
  locationNotAllowed : Bool := false
  /-- A UE supporting MINT: the disaster condition is no longer applicable. -/
  mintDisasterEnded : Bool := false
  plmnForbiddenForUe : Bool := false
  includeDisasterReturnWait : Bool := false
  /-- Access technology utilization control: the UE supports it, the operator policy applies it and
  the NAS security is established. -/
  atcApplies : Bool := false
  /-- The PDU session status synchronisation is needed, or the request included the IE. -/
  syncNeeded : Bool := false
  requestHadPduStatus : Bool := false
  /-- The PDU sessions associated with the access of the message that are active in the AMF. -/
  activeSessions : List Nat := []
  /-- All the TAIs received from the satellite NG-RAN are forbidden. -/
  forbiddenRoaming : List Bytes := []
  forbiddenRegional : List Bytes := []

/-- The SERVICE REJECT the AMF sends. -/
structure Plan where
  cause : Nat
  t3346 : Option Nat := none
  t3448 : Option Nat := none
  /-- The CAG information list is included: in the Extended CAG information list IE (`true`) or the
  CAG information list IE. -/
  cagList : Option Bool := none
  /-- The Access technology utilization control IE (the current cell's access technology is
  restricted); the message is integrity protected. -/
  atc : Bool := false
  integrityProtected : Bool := false
  disasterReturnWait : Bool := false
  pduStatus : Bool := false
  /-- The PDU sessions the PDU session status IE indicates as active in the AMF (for the access of
  the message). -/
  pduStatusSessions : List Nat := []
  forbiddenRoaming : List Bytes := []
  forbiddenRegional : List Bytes := []
  deriving DecidableEq, Repr

/-- The outcome of the AMF decision. -/
inductive NetDecision where
  | reject (p : Plan)
  /-- The AMF continues with clause 5.6.1.4 (the restriction does not apply to the service type). -/
  | continueAccept
  deriving DecidableEq, Repr

/-- The SERVICE REJECT of a decision, if any. -/
def NetDecision.plan? : NetDecision → Option Plan
  | .reject p => some p
  | .continueAccept => none

/-- The cause the AMF uses for a UE that does not support CAG: never #76. -/
def nonCagCause (c : Nat) : Nat := if c == 76 then 7 else c

/-- The plan with the IEs of every reject: the PDU session status IE and the forbidden TAIs of a
satellite NG-RAN list. -/
def withCommon (i : NetIn) (p : Plan) : Plan :=
  { p with pduStatus := i.syncNeeded || i.requestHadPduStatus
           pduStatusSessions := if i.syncNeeded || i.requestHadPduStatus then i.activeSessions else []
           forbiddenRoaming := i.forbiddenRoaming, forbiddenRegional := i.forbiddenRegional }

/-- Each case of clause 5.6.1.5 in the order of the text. The text gives no priority between
the cases; the order is that of the text, except that the MINT disaster ending and the access
technology utilization control come first (they are about the UE's situation). In a non-allowed
area a request of a service type that the restriction does not apply to continues as in
clause 5.6.1.4 "unless for other reasons the service request cannot be accepted": the later
reasons (service gap, congestion, barring) are examined, and only without one the AMF continues.
For case h the AMF does not check CAG restrictions (clause 5.6.1.4.1). -/
@[req "REQ-24501-5.6.1.5-001" "REQ-24501-5.6.1.5-003" "REQ-24501-5.6.1.5-010"
  "REQ-24501-5.6.1.5-011" "REQ-24501-5.6.1.5-012" "REQ-24501-5.6.1.5-013" "REQ-24501-5.6.1.5-014"
  "REQ-24501-5.6.1.5-015" "REQ-24501-5.6.1.5-016" "REQ-24501-5.6.1.5-017" "REQ-24501-5.6.1.5-018"
  "REQ-24501-5.6.1.5-019" "REQ-24501-5.6.1.5-020" "REQ-24501-5.6.1.5-021" "REQ-24501-5.6.1.5-022"
  "REQ-24501-5.6.1.5-024" "REQ-24501-5.6.1.5-025"]
def decide (i : NetIn) : Option NetDecision :=
  let areaReject : Bool :=
    i.restrictedArea &&
      (match i.serviceType with
       | .signalling | .data => true
       | .highPriorityAccess => i.hpaRestricted
       | _ => false)
  if i.mintDisasterEnded then
    some (.reject (withCommon i
      { cause := if i.plmnForbiddenForUe then 11 else 13, disasterReturnWait := i.includeDisasterReturnWait }))
  else if i.atcApplies then
    some (.reject (withCommon i { cause := 15, atc := true, integrityProtected := true }))
  else if i.cagRestricted && !i.caseH then
    if i.ueSupportsCag then
      some (.reject (withCommon i
        { cause := 76,
          cagList := if i.includeCagList then some (i.ueSupportsExtendedCag && i.preferExtendedCag) else none }))
    else some (.reject (withCommon i { cause := nonCagCause i.nonCagCause }))
  else if i.locationNotAllowed then some (.reject (withCommon i { cause := 78 }))
  else if i.ciotRedirection then some (.reject (withCommon i { cause := 31 }))
  else if areaReject then some (.reject (withCommon i { cause := 28 }))
  else if i.serviceGap && i.mobileOriginated then
    some (.reject (withCommon i { cause := 22, t3346 := i.t3447Remaining }))
  else if i.cpDataCongestion.isSome then
    some (.reject (withCommon i { cause := 22, t3448 := i.cpDataCongestion }))
  else if i.nasCongestion && i.mobileOriginated then
    match (if i.localizedSnpn then i.localizedCause else none) with
    | some c => if c != 22 then some (.reject (withCommon i { cause := c }))
                else some (.reject (withCommon i { cause := 22, t3346 := some i.t3346 }))
    | none => some (.reject (withCommon i { cause := 22, t3346 := some i.t3346 }))
  else if i.nbN1 && i.operatorBarring && i.mobileOriginated then
    some (.reject (withCommon i { cause := 22, t3346 := some i.t3346 }))
  else if i.restrictedArea then some .continueAccept
  else none

end FiveGLean.TS24501.MM.Svc.Reject
