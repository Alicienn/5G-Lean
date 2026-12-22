/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29503.UeAuth
import FiveGLean.TS29503.OpsUecm

/-!
# TS 29.503 clause 5.3: the `Nudm_UEContextManagement` service

An executable model of the UDM as the keeper of the serving NFs of one UE: AMF,
SMF, SMSF, IP-SM-GW and NWDAF registrations. Each operation is a function from
the UE record to a new record, a reply and the requests the UDM sends to other
NFs (deregistration notifications, event subscriptions, reachability reports).
The stateless UDM of clause 5.1 reads and writes this record in the UDR.
-/

namespace FiveGLean.TS29503.Uecm

open FiveGLean.Spec
open FiveGLean.TS29503.Ueau (Failure Reply)

/-! ## Data -/

inductive Access where
  | threeGpp
  | non3gpp
  deriving DecidableEq, Repr

/-- `DeregistrationReason` (Table 6.2.6.3.3-1). -/
inductive DeregReason where
  | ueInitialRegistration
  | ueRegistrationAreaChange
  | subscriptionWithdrawn
  | fiveGsToEpsMobility
  | fiveGsToEpsInitialRegistration
  | reregistrationRequired
  | smfContextTransferred
  | duplicatePduSession
  | pduSessionReactivationRequired
  | disasterConditionTerminated
  | operatorDeterminedBarring
  | duplicatePduSessionEpdg
  | threeGppAccessNotAllowed
  | non3gppAccessNotAllowed
  deriving DecidableEq, Repr

def DeregReason.wire : DeregReason → String
  | .ueInitialRegistration => "UE_INITIAL_REGISTRATION"
  | .ueRegistrationAreaChange => "UE_REGISTRATION_AREA_CHANGE"
  | .subscriptionWithdrawn => "SUBSCRIPTION_WITHDRAWN"
  | .fiveGsToEpsMobility => "5GS_TO_EPS_MOBILITY"
  | .fiveGsToEpsInitialRegistration => "5GS_TO_EPS_MOBILITY_UE_INITIAL_REGISTRATION"
  | .reregistrationRequired => "REREGISTRATION_REQUIRED"
  | .smfContextTransferred => "SMF_CONTEXT_TRANSFERRED"
  | .duplicatePduSession => "DUPLICATE_PDU_SESSION"
  | .pduSessionReactivationRequired => "PDU_SESSION_REACTIVATION_REQUIRED"
  | .disasterConditionTerminated => "DISASTER_CONDITION_TERMINATED"
  | .operatorDeterminedBarring => "OPERATOR_DETERMINED_BARRING"
  | .duplicatePduSessionEpdg => "DUPLICATE_PDU_SESSION_EPDG"
  | .threeGppAccessNotAllowed => "3GPP_ACCESS_NOT_ALLOWED"
  | .non3gppAccessNotAllowed => "NON_3GPP_ACCESS_NOT_ALLOWED"

/-- `UeReachableInd`; an absent indication means reachable. -/
inductive Reachability where
  | reachable
  | notReachable
  | unknown
  deriving DecidableEq, Repr

structure Guami where
  plmn : String
  amfId : String
  deriving DecidableEq, Repr

/-- `Amf3GppAccessRegistration` / `AmfNon3GppAccessRegistration`, the parts the UDM acts on. -/
structure AmfReg where
  amfInstanceId : String
  deregCallbackUri : String
  guami : Guami
  servingPlmn : String := ""
  initialRegistration : Bool := false
  cagSupported : Bool := true
  /-- `SharedData` feature of the consumer. -/
  sharedDataSupported : Bool := true
  purgeFlag : Bool := false
  reachability : Reachability := .reachable
  noEeSubscriptionInd : Bool := false
  drFlag : Bool := false
  eps5GsMobilityWoN26 : Bool := false
  backupAmfInfo : List (Guami × String) := []
  ueSnpnSubscriptionInd : Bool := false
  selectedPgwByDnn : List (String × String) := []
  pei : Option String := none
  reauthCallbackUri : Option String := none
  pcscfCallbackUri : Option String := none
  dataRestorationCallbackUri : Option String := none
  deriving DecidableEq, Repr

structure Snssai where
  sst : Nat
  sd : Option Nat := none
  deriving DecidableEq, Repr

structure SmfReg where
  smfInstanceId : String
  smfSetId : Option String := none
  pduSessionId : Nat
  snssai : Snssai
  dnn : String
  deregCallbackUri : Option String := none
  /-- `registrationReason` set to `SMF_CONTEXT_TRANSFERRED`. -/
  contextTransferred : Bool := false
  epdgInd : Bool := false
  pcfId : Option String := none
  plmnId : String := ""
  pcscfCallbackUri : Option String := none
  deriving DecidableEq, Repr

structure SmsfReg where
  smsfInstanceId : String
  smsfSetId : Option String := none
  sbiSupport : Bool := false
  deriving DecidableEq, Repr

structure IpSmGwReg where
  sbiSupport : Bool := false
  deriving DecidableEq, Repr

structure NwdafReg where
  regId : String
  nwdafInstanceId : String
  analyticsIds : List String := []
  deriving DecidableEq, Repr

/-- Subscription facts that authorize a registration. -/
structure UeData where
  barred : Bool := false
  /-- Serving PLMNs or SNPNs with no roaming restriction; `none`: no restriction. -/
  allowedPlmns : Option (List String) := none
  cagOnly : Bool := false
  coreNetworkRestricted : Bool := false
  /-- The UE uses Credentials Holder credentials in an SNPN it may not access. -/
  snpnNotAuthorized : Bool := false
  smsSubscribed : Bool := true
  smsBarred : Bool := false
  /-- Per DNN permission, `"*"` for the wildcard DNN. -/
  dnnAllowed : List (String × Bool) := []
  sharedData : Bool := false

/-- The UE record kept in the UDR. -/
structure Ue where
  supi : String
  data : UeData := {}
  amf3gpp : Option AmfReg := none
  amfNon3gpp : Option AmfReg := none
  smf : List SmfReg := []
  smsf3gpp : Option SmsfReg := none
  smsfNon3gpp : Option SmsfReg := none
  ipSmGw : Option IpSmGwReg := none
  nwdaf : List NwdafReg := []
  /-- Event exposure subscriptions stored for the UE. -/
  eeSubscriptions : List String := []

/-- Requests that the UDM sends to other NFs. -/
inductive Action where
  | deregNotify (callback : String) (reason : DeregReason) (access : Access)
  | smfDeregNotify (callback : String) (reason : DeregReason) (pduSessionId : Nat)
  /-- `Namf_EventExposure_Subscribe` on behalf of the NEF. -/
  | eeSubscribe (amf sub : String)
  | reachabilityReport
  | smfEeUnsubscribe (smf : String)
  deriving DecidableEq, Repr

def Ue.amf (u : Ue) : Access → Option AmfReg
  | .threeGpp => u.amf3gpp
  | .non3gpp => u.amfNon3gpp

def Ue.setAmf (u : Ue) (a : Access) (r : Option AmfReg) : Ue :=
  match a with
  | .threeGpp => { u with amf3gpp := r }
  | .non3gpp => { u with amfNon3gpp := r }

theorem setAmf_amf (u : Ue) (a : Access) (r : Option AmfReg) : (u.setAmf a r).amf a = r := by
  cases a <;> rfl

def forbidden : Failure := ⟨403, "UNKNOWN_5GS_SUBSCRIPTION"⟩
def notFound : Failure := ⟨404, "CONTEXT_NOT_FOUND"⟩

/-! ## AMF registration (clauses 5.3.2.2.2, 5.3.2.2.3 and 6.2.8) -/

/-- The AMF registration is authorized: the UE is not barred, the serving PLMN is
not restricted, there is no core network restriction, the SNPN accepts the
credentials, and a UE allowed through CAG cells only is not registered by an AMF
without the CAG feature. -/
@[req "REQ-29503-6.2.8-004"]
def amfAuthorized (d : UeData) (r : AmfReg) : Bool :=
  !d.barred && !d.coreNetworkRestricted && !d.snpnNotAuthorized &&
    (match d.allowedPlmns with | none => true | some l => l.contains r.servingPlmn) &&
    (r.cagSupported || !d.cagOnly)

/-- An AMF without the CAG feature cannot register a CAG-only UE. -/
theorem cagOnly_needs_feature (d : UeData) (r : AmfReg) (h : d.cagOnly = true)
    (hr : r.cagSupported = false) : amfAuthorized d r = false := by
  simp [amfAuthorized, h, hr]

/-- A UDM may refuse a consumer without `SharedData` for a UE whose data is shared,
if operator policy says so. -/
@[req "REQ-29503-6.2.8-002" "REQ-29503-6.2.8-003"]
def sharedDataRefused (policyRejects : Bool) (d : UeData) (r : AmfReg) : Bool :=
  policyRejects && d.sharedData && !r.sharedDataSupported

/-- The deregistration notification sent to the previous AMF: none if the new AMF
instance is the one already registered. -/
@[req "REQ-29503-5.3.2.2.2-008" "REQ-29503-5.3.2.2.3-004" "REQ-29503-5.3.2.3.2-002"]
def oldAmfNotification (a : Access) (old : Option AmfReg) (r : AmfReg) : List Action :=
  match old with
  | none => []
  | some o =>
    if o.amfInstanceId = r.amfInstanceId then []
    else
      [.deregNotify o.deregCallbackUri
        (if r.initialRegistration then .ueInitialRegistration else .ueRegistrationAreaChange) a]

/-- When the AMF reports no event subscriptions (initial registration, or to ask
the UDM to create them again), one subscription per stored one is created. -/
@[req "REQ-29503-5.3.2.2.2-009" "REQ-29503-5.3.2.2.2-010" "REQ-29503-5.3.2.2.3-005" "REQ-29503-5.3.2.2.3-006"]
def eeResubscriptions (subs : List String) (r : AmfReg) : List Action :=
  if r.noEeSubscriptionInd then subs.map (.eeSubscribe r.amfInstanceId) else []

theorem eeResubscriptions_length (subs : List String) (r : AmfReg) (h : r.noEeSubscriptionInd = true) :
    (eeResubscriptions subs r).length = subs.length := by
  simp [eeResubscriptions, h]

/-- The Reachability Report triggered by a registration: none while the UE is not
reachable (the AMF reports it later); with unknown reachability it is up to the
operator policy. -/
@[req "REQ-29503-5.3.2.2.2-011" "REQ-29503-5.3.2.2.2-013"]
def reachabilityOnRegistration (policyOnUnknown : Bool) (r : AmfReg) : List Action :=
  match r.reachability with
  | .reachable => [.reachabilityReport]
  | .notReachable => []
  | .unknown => if policyOnUnknown then [.reachabilityReport] else []

theorem no_report_when_unreachable (p : Bool) (r : AmfReg) (h : r.reachability = .notReachable) :
    reachabilityOnRegistration p r = [] := by
  simp [reachabilityOnRegistration, h]

/-- The report made by the AMF when it later detects the UE reachable. -/
@[req "REQ-29503-5.3.2.2.2-012"]
def onUeReachable (stored : AmfReg) : AmfReg × List Action :=
  ({ stored with reachability := .reachable }, [.reachabilityReport])

/-- Registration answers: a representation is returned (features of the UDM). -/
@[req "REQ-29503-5.3.2.2.2-014" "REQ-29503-5.3.2.2.3-007"]
def registrationAnswer (existed : Bool) : Nat := if existed then 200 else 201

/-- `PUT /{ueId}/registrations/amf-(non-)3gpp-access`. -/
@[req "REQ-29503-5.3.2.2.2-015" "REQ-29503-5.3.2.2.2-016" "REQ-29503-5.3.2.2.3-008" "REQ-29503-5.3.2.2.3-009"]
def registerAmf (policyUnknown : Bool) (u : Ue) (a : Access) (r : AmfReg) :
    Ue × Reply Nat × List Action :=
  if amfAuthorized u.data r then
    (u.setAmf a (some r), .ok (registrationAnswer (u.amf a).isSome),
      oldAmfNotification a (u.amf a) r ++ eeResubscriptions u.eeSubscriptions r ++
        reachabilityOnRegistration policyUnknown r)
  else (u, .error forbidden, [])

/-- A refused registration changes nothing and notifies nobody. -/
theorem registerAmf_refused (p : Bool) (u : Ue) (a : Access) (r : AmfReg)
    (h : amfAuthorized u.data r = false) :
    registerAmf p u a r = (u, .error forbidden, []) := by
  simp [registerAmf, h]

/-- An accepted registration stores the new AMF. -/
theorem registerAmf_stores (p : Bool) (u : Ue) (a : Access) (r : AmfReg)
    (h : amfAuthorized u.data r = true) : (registerAmf p u a r).1.amf a = some r := by
  simp [registerAmf, h, setAmf_amf]

/-- Re-registration of the same AMF instance sends no deregistration. -/
theorem same_amf_not_deregistered (a : Access) (o r : AmfReg)
    (h : o.amfInstanceId = r.amfInstanceId) : oldAmfNotification a (some o) r = [] := by
  simp [oldAmfNotification, h]

/-! ## What the AMF puts in the registration -/

/-- The facts of the AMF at registration. -/
structure AmfSituation where
  /-- EPS interworking with N26. -/
  n26 : Bool
  /-- UE status IE with `EMM-REGISTERED` in an initial registration. -/
  initialFromEpsRegistered : Bool
  /-- UE status IE with `EMM-REGISTERED` in a mobility registration from EPC. -/
  mobilityFromEps : Bool
  pgwSelections : List (String × String) := []
  notAllowedArea : Bool := false
  reachabilityKnown : Bool := true
  managedWithoutUdsf : Bool := false
  servedGuamis : List (Guami × String) := []
  equivalentSnpnWithoutSorSi : Bool := false

/-- The indications of the AMF registration request built from its situation. -/
@[req "REQ-29503-5.3.2.2.2-001" "REQ-29503-5.3.2.2.2-002" "REQ-29503-5.3.2.2.2-003" "REQ-29503-5.3.2.2.2-004"]
def amfRegistration (s : AmfSituation) (base : AmfReg) : AmfReg :=
  { base with
    selectedPgwByDnn := if s.n26 then s.pgwSelections else [],
    drFlag := !s.n26 && s.initialFromEpsRegistered,
    eps5GsMobilityWoN26 := !s.n26 && s.mobilityFromEps,
    reachability := if s.notAllowedArea then .notReachable
      else if s.reachabilityKnown then base.reachability else .unknown,
    backupAmfInfo := if s.managedWithoutUdsf then s.servedGuamis else [],
    ueSnpnSubscriptionInd := s.equivalentSnpnWithoutSorSi }

/-- The reachability, backup AMF and equivalent SNPN indications. -/
@[req "REQ-29503-5.3.2.2.2-005" "REQ-29503-5.3.2.2.2-006" "REQ-29503-5.3.2.2.2-007"]
theorem amfRegistration_indications (s : AmfSituation) (b : AmfReg) :
    (s.notAllowedArea = true → (amfRegistration s b).reachability = .notReachable) ∧
      (s.managedWithoutUdsf = true → (amfRegistration s b).backupAmfInfo = s.servedGuamis) ∧
      (s.equivalentSnpnWithoutSorSi = true → (amfRegistration s b).ueSnpnSubscriptionInd = true) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [amfRegistration, h]

/-- The non-3GPP registration request: SUPI, registration data, backup AMF
and equivalent SNPN indications, as for 3GPP access. -/
@[req "REQ-29503-5.3.2.2.3-001" "REQ-29503-5.3.2.2.3-002" "REQ-29503-5.3.2.2.3-003"]
def amfNon3gppRegistration (s : AmfSituation) (base : AmfReg) : AmfReg :=
  { base with
    backupAmfInfo := if s.managedWithoutUdsf then s.servedGuamis else [],
    ueSnpnSubscriptionInd := s.equivalentSnpnWithoutSorSi }

/-! ## SMF registration (clauses 5.3.2.2.4 and 5.3.2.3.2) -/

/-- Permission of a DNN: the specific entry takes precedence over the wildcard. -/
@[req "REQ-29503-5.3.2.2.4-008"]
def dnnPermitted (entries : List (String × Bool)) (dnn : String) : Bool :=
  match entries.lookup dnn with
  | some b => b
  | none => (entries.lookup "*").getD true

theorem specific_dnn_wins (entries : List (String × Bool)) (dnn : String) (b : Bool)
    (h : entries.lookup dnn = some b) : dnnPermitted entries dnn = b := by
  simp [dnnPermitted, h]

def smfAuthorized (d : UeData) (r : SmfReg) : Bool :=
  !d.barred && (match d.allowedPlmns with | none => true | some l => l.contains r.plmnId) &&
    dnnPermitted d.dnnAllowed r.dnn

/-- The SMF registration request: the SMF set if any, the reason of an SM context
transfer, the PCF ID with EPS interworking, and only the replaced S-NSSAI in a
network slice replacement. -/
@[req "REQ-29503-5.3.2.2.4-001" "REQ-29503-5.3.2.2.4-002" "REQ-29503-5.3.2.2.4-003" "REQ-29503-5.3.2.2.4-004"]
def smfRegistration (setId : Option String) (contextTransfer epsInterworking : Bool)
    (selectedPcf : Option String) (base : SmfReg) : SmfReg :=
  { base with
    smfSetId := setId, contextTransferred := contextTransfer,
    pcfId := if epsInterworking then selectedPcf else none }

/-- In a network slice replacement only the replaced S-NSSAI is sent. -/
@[req "REQ-29503-5.3.2.2.4-005"]
def reportedSnssai (replaced : Option (Snssai × Snssai)) (current : Snssai) : Snssai :=
  match replaced with
  | some (original, _) => original
  | none => current

/-- The reason of the deregistration of the previous SMF of a PDU session. -/
@[req "REQ-29503-5.3.2.3.2-003" "REQ-29503-5.3.2.3.2-004" "REQ-29503-5.3.2.3.2-005" "REQ-29503-5.3.2.3.2-006"]
def smfDeregReason (reactivationByUdm : Bool) (r : SmfReg) : DeregReason :=
  if reactivationByUdm then .pduSessionReactivationRequired
  else if r.contextTransferred then .smfContextTransferred
  else if r.epdgInd then .duplicatePduSessionEpdg
  else .duplicatePduSession

/-- Two SMF instances of the same SMF set. -/
def sameSet (a b : SmfReg) : Bool := a.smfSetId.isSome && a.smfSetId == b.smfSetId

/-- The previous SMF of the session is deregistered if the new one is another
instance outside its set. -/
@[req "REQ-29503-5.3.2.2.4-006"]
def oldSmfNotification (old : Option SmfReg) (r : SmfReg) : List Action :=
  match old with
  | some o =>
    if o.smfInstanceId = r.smfInstanceId || sameSet o r then []
    else
      match o.deregCallbackUri with
      | some c => [.smfDeregNotify c (smfDeregReason false r) r.pduSessionId]
      | none => []
  | none => []

theorem same_set_smf_not_deregistered (o r : SmfReg) (h : sameSet o r = true) :
    oldSmfNotification (some o) r = [] := by
  simp [oldSmfNotification, h]

def Ue.findSmf (u : Ue) (pduSessionId : Nat) : Option SmfReg :=
  u.smf.find? (·.pduSessionId == pduSessionId)

/-- `PUT /{ueId}/registrations/smf-registrations/{pduSessionId}`. -/
@[req "REQ-29503-5.3.2.2.4-007" "REQ-29503-5.3.2.2.4-009"]
def registerSmf (u : Ue) (r : SmfReg) : Ue × Reply Nat × List Action :=
  if smfAuthorized u.data r then
    let old := u.findSmf r.pduSessionId
    ({ u with smf := r :: u.smf.filter (·.pduSessionId != r.pduSessionId) },
      .ok (registrationAnswer old.isSome), oldSmfNotification old r)
  else (u, .error forbidden, [])

/-- There is at most one SMF registration per PDU session. -/
theorem smf_unique (u : Ue) (r : SmfReg) (h : smfAuthorized u.data r = true) :
    (registerSmf u r).1.smf.filter (·.pduSessionId == r.pduSessionId) = [r] := by
  simp [registerSmf, h, List.filter_filter]

/-- What the old SMF does on a deregistration notification. -/
inductive SmfTask where
  | releaseSession (nasCause : Option String)
  | releaseRanResource
  | smContextStatusNotifyToAmf
  | statusNotifyIntermediate
  deriving DecidableEq, Repr

/-- The behaviour of the SMF that receives the notification; `intermediate` is a
session with an I-SMF or V-SMF. -/
@[req "REQ-29503-5.3.2.3.2-007" "REQ-29503-5.3.2.3.2-008" "REQ-29503-5.3.2.3.2-009" "REQ-29503-5.3.2.3.2-010"]
def smfOnDeregistration (reason : DeregReason) (intermediate : Bool) : List SmfTask :=
  match reason with
  | .pduSessionReactivationRequired => [.releaseSession (some "Reactivation requested")]
  | .smfContextTransferred => [.releaseSession none]
  | .duplicatePduSession =>
    .releaseSession none :: (if intermediate then [.statusNotifyIntermediate] else [])
  | .duplicatePduSessionEpdg =>
    [.releaseSession none, .releaseRanResource, .smContextStatusNotifyToAmf] ++
      (if intermediate then [.statusNotifyIntermediate] else [])
  | _ => []

/-- A transferred or duplicated session is released silently towards the AMF,
except for a session duplicated through an ePDG. -/
@[req "REQ-29503-5.3.2.3.2-011" "REQ-29503-5.3.2.3.2-012"]
theorem smContext_notify_only_epdg (reason : DeregReason) (i : Bool)
    (h : SmfTask.smContextStatusNotifyToAmf ∈ smfOnDeregistration reason i) :
    reason = .duplicatePduSessionEpdg := by
  cases reason <;> cases i <;> simp_all [smfOnDeregistration]

/-- The UDM may start a deregistration of disaster inbound roamers once the
disaster condition ends. -/
@[req "REQ-29503-5.3.2.3.2-001"]
def disasterDeregistration (conditionEnded : Bool) (u : Ue) : List Action :=
  match u.amf3gpp with
  | some r =>
    if conditionEnded then [.deregNotify r.deregCallbackUri .disasterConditionTerminated .threeGpp]
    else []
  | none => []

/-- The answers to a deregistration notification: success, redirection or the
failures of Table 6.2.5.2-3; a body only for `4xx` and `5xx`. -/
@[req "REQ-29503-5.3.2.3.2-013" "REQ-29503-5.3.2.3.2-014"]
def deregistrationAnswerOk (status : Nat) (problemBody : Bool) : Bool :=
  Uecm.c6_2_5_2.responses.any (·.2 == status) && (!problemBody || 400 ≤ status)

/-! ## SMSF, IP-SM-GW and NWDAF registration (clauses 5.3.2.2.5 to 5.3.2.2.8) -/

def smsAuthorized (d : UeData) : Bool := !d.barred && d.smsSubscribed && !d.smsBarred

def Ue.smsf (u : Ue) : Access → Option SmsfReg
  | .threeGpp => u.smsf3gpp
  | .non3gpp => u.smsfNon3gpp

def Ue.setSmsf (u : Ue) (a : Access) (r : Option SmsfReg) : Ue :=
  match a with
  | .threeGpp => { u with smsf3gpp := r }
  | .non3gpp => { u with smsfNon3gpp := r }

/-- The SMSF registration request states its SMF set and SBI support. -/
@[req "REQ-29503-5.3.2.2.5-001" "REQ-29503-5.3.2.2.5-003" "REQ-29503-5.3.2.2.5-004" "REQ-29503-5.3.2.2.6-001"]
def smsfRegistration (instanceId : String) (setId : Option String) (sbiMtSm : Bool) : SmsfReg :=
  ⟨instanceId, setId, sbiMtSm⟩

@[req "REQ-29503-5.3.2.2.6-003" "REQ-29503-5.3.2.2.6-004"]
theorem smsfRegistration_fields (i : String) (s : Option String) (b : Bool) :
    (smsfRegistration i s b).smsfSetId = s ∧ (smsfRegistration i s b).sbiSupport = b := ⟨rfl, rfl⟩

/-- `PUT /{ueId}/registrations/smsf-(non-)3gpp-access`. -/
@[req "REQ-29503-5.3.2.2.5-005" "REQ-29503-5.3.2.2.5-006" "REQ-29503-5.3.2.2.6-005" "REQ-29503-5.3.2.2.6-006"]
def registerSmsf (u : Ue) (a : Access) (r : SmsfReg) : Ue × Reply Nat :=
  if smsAuthorized u.data then
    (u.setSmsf a (some r), .ok (registrationAnswer (u.smsf a).isSome))
  else (u, .error forbidden)

/-- The SMSF registers separately for each access type from which the UE asks
for SMS. -/
@[req "REQ-29503-5.3.2.2.5-002" "REQ-29503-5.3.2.2.6-002"]
def registerSmsfAll (u : Ue) (accesses : List Access) (r : SmsfReg) : Ue :=
  accesses.foldl (fun u a => (registerSmsf u a r).1) u

/-- `PUT .../registrations/ip-sm-gw`, with the SBI support indication of an
IP-SM-GW that supports SMS over SBI. -/
@[req "REQ-29503-5.3.2.2.7-001" "REQ-29503-5.3.2.2.7-002" "REQ-29503-5.3.2.2.7-003" "REQ-29503-5.3.2.2.7-004"]
def registerIpSmGw (u : Ue) (sbiInHss : Bool) : Ue × Reply Nat :=
  if u.data.barred then (u, .error forbidden)
  else ({ u with ipSmGw := some ⟨sbiInHss⟩ }, .ok (registrationAnswer u.ipSmGw.isSome))

/-- `PUT .../registrations/nwdaf-registrations/{nwdafRegistrationId}`. -/
@[req "REQ-29503-5.3.2.2.8-001" "REQ-29503-5.3.2.2.8-002" "REQ-29503-5.3.2.2.8-003"]
def registerNwdaf (u : Ue) (r : NwdafReg) : Ue × Reply Nat :=
  if u.data.barred then (u, .error forbidden)
  else
    ({ u with nwdaf := r :: u.nwdaf.filter (·.regId != r.regId) },
      .ok (registrationAnswer (u.nwdaf.any (·.regId == r.regId))))

/-- Registration identifiers are unique per UE. -/
theorem nwdaf_unique (u : Ue) (r : NwdafReg) (h : u.data.barred = false) :
    (registerNwdaf u r).1.nwdaf.filter (·.regId == r.regId) = [r] := by
  simp [registerNwdaf, h, List.filter_filter]

/-! ## Deregistration (clause 5.3.2.4) -/

/-- `PATCH` of the `purgeFlag`: only the registered GUAMI may purge. -/
@[req "REQ-29503-5.3.2.4.2-001" "REQ-29503-5.3.2.4.2-002" "REQ-29503-5.3.2.4.2-003" "REQ-29503-5.3.2.4.2-004"]
def purge (u : Ue) (a : Access) (guami : Guami) : Ue × Reply Nat :=
  match u.amf a with
  | none => (u, .error notFound)
  | some r =>
    if r.guami = guami then (u.setAmf a (some { r with purgeFlag := true }), .ok 204)
    else (u, .error ⟨422, "UNPROCESSABLE_REQUEST"⟩)

/-- The non-3GPP purge request. -/
@[req "REQ-29503-5.3.2.4.3-001" "REQ-29503-5.3.2.4.3-002" "REQ-29503-5.3.2.4.3-003" "REQ-29503-5.3.2.4.3-004"]
def purgeNon3gpp (u : Ue) (guami : Guami) : Ue × Reply Nat := purge u .non3gpp guami

/-- A purge request from another AMF leaves the record unchanged. -/
theorem purge_wrong_guami (u : Ue) (a : Access) (g : Guami) (r : AmfReg)
    (h : u.amf a = some r) (hg : r.guami ≠ g) : (purge u a g).1 = u := by
  simp [purge, h, hg]

/-- `DELETE .../smf-registrations/{pduSessionId}`. The deregistering SMF may state
that the SMF event subscriptions are gone; then the UDM does not unsubscribe
them. -/
@[req "REQ-29503-5.3.2.4.4-001" "REQ-29503-5.3.2.4.4-003" "REQ-29503-5.3.2.4.4-004"]
def deregisterSmf (u : Ue) (pduSessionId : Nat) (implicitlyUnsubscribed : Bool) :
    Ue × Reply Nat × List Action :=
  match u.findSmf pduSessionId with
  | none => (u, .error notFound, [])
  | some r =>
    let u' := { u with smf := u.smf.filter (·.pduSessionId != pduSessionId) }
    let last := !u'.smf.any (·.smfInstanceId == r.smfInstanceId)
    (u', .ok 204,
      if last && !implicitlyUnsubscribed && !u.eeSubscriptions.isEmpty then
        [.smfEeUnsubscribe r.smfInstanceId]
      else [])

theorem no_unsubscribe_when_implicit (u : Ue) (p : Nat) :
    (deregisterSmf u p true).2.2 = [] := by
  unfold deregisterSmf
  split <;> simp

/-- The last PDU session of the UE: the SMF reports whether its event
subscriptions were implicitly removed. -/
@[req "REQ-29503-5.3.2.4.4-002"]
def implicitIndication (lastSession removedSubscriptions : Bool) : Option Bool :=
  if lastSession && removedSubscriptions then some true else none

/-- The SMSF registrations to delete when SMS is disabled on some accesses: each
disabled access only, both if both are disabled. -/
@[req "REQ-29503-5.3.2.4.5-002" "REQ-29503-5.3.2.4.5-003" "REQ-29503-5.3.2.4.6-002" "REQ-29503-5.3.2.4.6-003"]
def deregisterSmsf (u : Ue) (disabled : List Access) : Ue :=
  disabled.foldl (fun u a => u.setSmsf a none) u

theorem smsf_other_access_kept (u : Ue) : (deregisterSmsf u [.threeGpp]).smsfNon3gpp = u.smsfNon3gpp :=
  rfl

theorem smsf_both_deleted (u : Ue) :
    (deregisterSmsf u [.threeGpp, .non3gpp]).smsf3gpp = none ∧
      (deregisterSmsf u [.threeGpp, .non3gpp]).smsfNon3gpp = none := ⟨rfl, rfl⟩

/-- `DELETE .../smsf-(non-)3gpp-access`. -/
@[req "REQ-29503-5.3.2.4.5-001" "REQ-29503-5.3.2.4.5-004" "REQ-29503-5.3.2.4.6-001" "REQ-29503-5.3.2.4.6-004"]
def deleteSmsf (u : Ue) (a : Access) : Ue × Reply Nat :=
  match u.smsf a with
  | none => (u, .error notFound)
  | some _ => (u.setSmsf a none, .ok 204)

/-- `DELETE .../registrations/ip-sm-gw`. -/
@[req "REQ-29503-5.3.2.4.7-001" "REQ-29503-5.3.2.4.7-002"]
def deleteIpSmGw (u : Ue) : Ue × Reply Nat :=
  match u.ipSmGw with
  | none => (u, .error notFound)
  | some _ => ({ u with ipSmGw := none }, .ok 204)

/-- `DELETE .../nwdaf-registrations/{nwdafRegistrationId}`. -/
@[req "REQ-29503-5.3.2.4.8-001" "REQ-29503-5.3.2.4.8-002"]
def deleteNwdaf (u : Ue) (regId : String) : Ue × Reply Nat :=
  if u.nwdaf.any (·.regId == regId) then
    ({ u with nwdaf := u.nwdaf.filter (·.regId != regId) }, .ok 204)
  else (u, .error notFound)

/-! ## Retrieval (clause 5.3.2.5) -/

/-- `GET .../amf-3gpp-access`. -/
@[req "REQ-29503-5.3.2.5.2-001" "REQ-29503-5.3.2.5.2-002" "REQ-29503-5.3.2.5.3-001" "REQ-29503-5.3.2.5.3-002"]
def getAmf (u : Ue) (a : Access) : Reply AmfReg :=
  match u.amf a with
  | some r => .ok r
  | none => .error notFound

/-- `GET .../smsf-(non-)3gpp-access`: forbidden without SMS subscription. -/
@[req "REQ-29503-5.3.2.5.5-001" "REQ-29503-5.3.2.5.5-002" "REQ-29503-5.3.2.5.5-003" "REQ-29503-5.3.2.5.6-001"]
def getSmsf (u : Ue) (a : Access) : Reply SmsfReg :=
  if !u.data.smsSubscribed || u.data.smsBarred then .error forbidden
  else
    match u.smsf a with
    | some r => .ok r
    | none => .error notFound

/-- A barred SMS service is `403`, for both access types. -/
@[req "REQ-29503-5.3.2.5.6-002" "REQ-29503-5.3.2.5.6-003"]
theorem getSmsf_barred (u : Ue) (a : Access) (h : u.data.smsBarred = true) :
    getSmsf u a = .error forbidden := by
  simp [getSmsf, h]

/-- The `single-nssai` filter: without `sd` every slice of the SST matches; the
reserved `sd` value `FFFFFF` matches only the slice without `sd`. -/
def nssaiMatches (q s : Snssai) : Bool :=
  q.sst == s.sst &&
    match q.sd with
    | none => true
    | some d => if d = 0xFFFFFF then s.sd.isNone else s.sd == some d

theorem nssai_no_sd (q s : Snssai) (h : q.sd = none) : nssaiMatches q s = (q.sst == s.sst) := by
  simp [nssaiMatches, h]

/-- `GET .../smf-registrations` with the `single-nssai` and `dnn` filters. -/
@[req "REQ-29503-5.3.2.5.7-001" "REQ-29503-5.3.2.5.7-002" "REQ-29503-5.3.2.5.7-003" "REQ-29503-5.3.2.5.7-004"]
def getSmfs (u : Ue) (nssai : Option Snssai) (dnn : Option String) : Reply (List SmfReg) :=
  let found := u.smf.filter fun r =>
    nssai.all (nssaiMatches · r.snssai) && dnn.all (· == r.dnn)
  if found.isEmpty then .error notFound else .ok found

/-- `GET .../smf-registrations/{pduSessionId}`. -/
@[req "REQ-29503-5.3.2.5.8-001" "REQ-29503-5.3.2.5.8-002" "REQ-29503-5.3.2.5.8-003"]
def getSmf (u : Ue) (pduSessionId : Nat) : Reply SmfReg :=
  match u.findSmf pduSessionId with
  | some r => .ok r
  | none => .error notFound

/-- `LocationInfo`: the serving AMF instance, optionally the GUAMI and VGMLC. -/
structure LocationInfo where
  amfInstanceId : String
  guami : Option Guami := none
  vgmlc : Option String := none
  deriving DecidableEq, Repr

/-- `GET .../location` (the location information of the registrations). -/
@[req "REQ-29503-5.3.2.5.9-001" "REQ-29503-5.3.2.5.9-002" "REQ-29503-5.3.2.5.9-003" "REQ-29503-5.3.2.5.9-004"]
def getLocation (u : Ue) (includeGuami : Bool) (vgmlc : Option String) : Reply LocationInfo :=
  match u.amf3gpp.or u.amfNon3gpp with
  | some r =>
    .ok { amfInstanceId := r.amfInstanceId, guami := if includeGuami then some r.guami else none,
          vgmlc }
  | none => .error notFound

theorem location_has_amf (u : Ue) (b : Bool) (v : Option String) (r : AmfReg)
    (h : u.amf3gpp = some r) : getLocation u b v =
      .ok { amfInstanceId := r.amfInstanceId, guami := if b then some r.guami else none, vgmlc := v } := by
  simp [getLocation, h]

/-- `GET .../registrations` of several data sets and the IP-SM-GW registration. -/
@[req "REQ-29503-5.3.2.5.10-001"]
def getIpSmGw (u : Ue) : Reply IpSmGwReg :=
  match u.ipSmGw with
  | some r => .ok r
  | none => .error notFound

/-- `GET .../nwdaf-registrations` filtered by analytics identifiers. -/
@[req "REQ-29503-5.3.2.5.12-001" "REQ-29503-5.3.2.5.12-002" "REQ-29503-5.3.2.5.12-003"]
def getNwdaf (u : Ue) (analyticsIds : List String) : Reply (List NwdafReg) :=
  let found := u.nwdaf.filter fun r =>
    analyticsIds.isEmpty || r.analyticsIds.any (analyticsIds.contains ·)
  if found.isEmpty then .error notFound else .ok found

/-- Retrieval of several registration data sets by SUPI. -/
@[req "REQ-29503-5.3.2.5.11-001" "REQ-29503-5.3.2.5.11-002"]
def getRegistrations (u : Ue) : Option AmfReg × Option AmfReg × List SmfReg :=
  (u.amf3gpp, u.amfNon3gpp, u.smf)

/-! ## Updates (clause 5.3.2.6) -/

/-- The result of a `PATCH` with modification instructions, of which the UDM
accepts those on the modifiable attributes. -/
inductive PatchAnswer where
  /-- `204 No Content`: every instruction implemented. -/
  | noContent
  /-- `200 OK` with a `PatchResult` listing the discarded attributes. -/
  | patchResult (discarded : List String)
  /-- `200 OK` with the whole representation (consumer without `PatchReport`). -/
  | representation
  deriving DecidableEq, Repr

def discardedOf (modifiable : List String) (changes : List String) : List String :=
  changes.filter (fun c => !modifiable.contains c)

/-- The answer to a `PATCH` of the current registration: `404` without one,
`422` when another NF instance asks, else `204`, or `200` for a partial
implementation according to the `PatchReport` feature. -/
@[req "REQ-29503-5.3.2.6.2-003" "REQ-29503-5.3.2.6.2-004" "REQ-29503-5.3.2.6.2-005" "REQ-29503-5.3.2.6.2-006"]
def patchAnswer (current : Option String) (requester : String) (modifiable changes : List String)
    (patchReport : Bool) : Reply PatchAnswer :=
  match current with
  | none => .error notFound
  | some c =>
    if c != requester then .error ⟨422, "UNPROCESSABLE_REQUEST"⟩
    else if (discardedOf modifiable changes).isEmpty then .ok .noContent
    else if patchReport then .ok (.patchResult (discardedOf modifiable changes))
    else .ok .representation

theorem patch_all_accepted (c : String) (m ch : List String) (b : Bool)
    (h : discardedOf m ch = []) : patchAnswer (some c) c m ch b = .ok .noContent := by
  simp [patchAnswer, h]

theorem patch_wrong_requester (c r : String) (m ch : List String) (b : Bool) (h : c ≠ r) :
    patchAnswer (some c) r m ch b = .error ⟨422, "UNPROCESSABLE_REQUEST"⟩ := by
  simp [patchAnswer, h]

/-- The attributes of an AMF registration that a `PATCH` may change. -/
def amfModifiable : List String := ["guami", "purgeFlag", "pei", "imsVoPs", "backupAmfInfo", "epsInterworkingInfo"]

/-- `PATCH .../amf-3gpp-access`: PEI, backup AMF information and similar. -/
@[req "REQ-29503-5.3.2.6.2-001" "REQ-29503-5.3.2.6.2-002" "REQ-29503-5.3.2.6.2-007" "REQ-29503-5.3.2.6.3-001"]
def patchAmf (u : Ue) (a : Access) (requester : String) (changes : List String)
    (patchReport : Bool) : Reply PatchAnswer :=
  patchAnswer ((u.amf a).map (·.amfInstanceId)) requester amfModifiable changes patchReport

/-- The same answers for the non-3GPP registration. -/
@[req "REQ-29503-5.3.2.6.3-002" "REQ-29503-5.3.2.6.3-003" "REQ-29503-5.3.2.6.3-004" "REQ-29503-5.3.2.6.3-005"]
theorem patchAmf_unregistered (u : Ue) (a : Access) (r : String) (c : List String) (b : Bool)
    (h : u.amf a = none) : patchAmf u a r c b = .error notFound := by
  simp [patchAmf, patchAnswer, h]

/-- A non-3GPP `PATCH` from a non registered AMF is `422`. -/
@[req "REQ-29503-5.3.2.6.3-006" "REQ-29503-5.3.2.6.3-007"]
theorem patchAmf_other (u : Ue) (a : Access) (r : AmfReg) (q : String) (c : List String) (b : Bool)
    (h : u.amf a = some r) (hq : r.amfInstanceId ≠ q) :
    patchAmf u a q c b = .error ⟨422, "UNPROCESSABLE_REQUEST"⟩ := by
  simp [patchAmf, patchAnswer, h, hq]

/-- `PATCH .../nwdaf-registrations/{id}`, such as the analytics identifiers. -/
@[req "REQ-29503-5.3.2.6.4-001" "REQ-29503-5.3.2.6.4-002" "REQ-29503-5.3.2.6.4-003" "REQ-29503-5.3.2.6.4-004"]
def patchNwdaf (u : Ue) (regId requester : String) (changes : List String) (patchReport : Bool) :
    Reply PatchAnswer :=
  patchAnswer ((u.nwdaf.find? (·.regId == regId)).map (·.nwdafInstanceId)) requester
    ["analyticsIds"] changes patchReport

/-- A modified NWDAF registration that does not exist or belongs to another
NWDAF is refused. -/
@[req "REQ-29503-5.3.2.6.4-005" "REQ-29503-5.3.2.6.4-006" "REQ-29503-5.3.2.6.4-007"]
theorem patchNwdaf_missing (u : Ue) (i q : String) (c : List String) (b : Bool)
    (h : u.nwdaf.find? (·.regId == i) = none) : patchNwdaf u i q c b = .error notFound := by
  simp [patchNwdaf, patchAnswer, h]

/-- `PATCH` of an SMF registration (PGW FQDN and similar). -/
@[req "REQ-29503-5.3.2.6.5-001" "REQ-29503-5.3.2.6.5-002" "REQ-29503-5.3.2.6.5-003" "REQ-29503-5.3.2.6.5-004"]
def patchSmf (u : Ue) (pduSessionId : Nat) (requester : String) (changes : List String) :
    Reply PatchAnswer :=
  patchAnswer ((u.findSmf pduSessionId).map (·.smfInstanceId)) requester ["pgwFqdn"] changes true

@[req "REQ-29503-5.3.2.6.5-005"]
theorem patchSmf_missing (u : Ue) (p : Nat) (q : String) (c : List String)
    (h : u.findSmf p = none) : patchSmf u p q c = .error notFound := by
  simp [patchSmf, patchAnswer, h]

/-- `PATCH` of an SMSF registration (memory available). -/
@[req "REQ-29503-5.3.2.6.6-001" "REQ-29503-5.3.2.6.6-002" "REQ-29503-5.3.2.6.6-003" "REQ-29503-5.3.2.6.6-004"]
def patchSmsf (u : Ue) (a : Access) (requester : String) (changes : List String) :
    Reply PatchAnswer :=
  patchAnswer ((u.smsf a).map (·.smsfInstanceId)) requester ["memoryAvailableIndication"] changes true

/-- The non-3GPP SMSF patch request and its errors. -/
@[req "REQ-29503-5.3.2.6.7-001" "REQ-29503-5.3.2.6.7-002" "REQ-29503-5.3.2.6.7-003" "REQ-29503-5.3.2.6.7-004"]
def patchSmsfNon3gpp (u : Ue) (requester : String) (changes : List String) : Reply PatchAnswer :=
  patchSmsf u .non3gpp requester changes

@[req "REQ-29503-5.3.2.6.6-005" "REQ-29503-5.3.2.6.7-005"]
theorem patchSmsf_missing (u : Ue) (a : Access) (q : String) (c : List String)
    (h : u.smsf a = none) : patchSmsf u a q c = .error notFound := by
  simp [patchSmsf, patchAnswer, h]

/-! ## Notifications and other operations (clauses 5.3.2.7 to 5.3.2.16) -/

/-- A request of the UDM to a callback of a serving NF. -/
structure Notification where
  callback : String
  kind : String
  deriving DecidableEq, Repr

/-- Answer of a notification: success, redirection or the listed failures, with a
`ProblemDetails` body only for `4xx` and `5xx`. -/
def notificationAnswerOk (listed : List Nat) (status : Nat) (problemBody : Bool) : Bool :=
  listed.contains status && (!problemBody || 400 ≤ status)

/-- P-CSCF restoration is notified to the AMF and SMF registrations that gave a
callback. -/
@[req "REQ-29503-5.3.2.7.2-001" "REQ-29503-5.3.2.7.2-002"]
def pcscfRestoration (u : Ue) : List Notification :=
  ((u.amf3gpp.toList ++ u.amfNon3gpp.toList).filterMap fun a =>
      a.pcscfCallbackUri.map (⟨·, "pcscf-restoration"⟩)) ++
    u.smf.filterMap fun s => s.pcscfCallbackUri.map (⟨·, "pcscf-restoration"⟩)

/-- `POST .../amf-3gpp-access/pcscf-restoration` triggered by the P-CSCF side. -/
@[req "REQ-29503-5.3.2.8.2-001" "REQ-29503-5.3.2.8.2-002"]
def triggerPcscfRestoration (u : Ue) : Reply (List Notification) :=
  match pcscfRestoration u with
  | [] => .error notFound
  | l => .ok l

/-- `AMF deregistration` from the HSS (by IMSI): the AMF is notified and the
`purgeFlag` set in the stored registration. -/
@[req "REQ-29503-5.3.2.9.2-001" "REQ-29503-5.3.2.9.2-002" "REQ-29503-5.3.2.9.2-003" "REQ-29503-5.3.2.9.2-004"]
def hssAmfDeregistration (u : Ue) (reason : DeregReason) : Ue × Reply Nat × List Action :=
  match u.amf3gpp with
  | none => (u, .error ⟨404, "USER_NOT_FOUND"⟩, [])
  | some r =>
    ({ u with amf3gpp := some { r with purgeFlag := true } }, .ok 204,
      [.deregNotify r.deregCallbackUri reason .threeGpp])

theorem hssDeregistration_purges (u : Ue) (r : AmfReg) (d : DeregReason) (h : u.amf3gpp = some r) :
    (hssAmfDeregistration u d).1.amf3gpp = some { r with purgeFlag := true } := by
  simp [hssAmfDeregistration, h]

/-- `PEI update` from the HSS (by IMSI) stores the new PEI. -/
@[req "REQ-29503-5.3.2.10.2-001" "REQ-29503-5.3.2.10.2-002" "REQ-29503-5.3.2.10.2-003" "REQ-29503-5.3.2.10.2-004"]
def updatePei (u : Ue) (pei : String) : Ue × Reply Nat :=
  match u.amf3gpp with
  | none => (u, .error ⟨404, "USER_NOT_FOUND"⟩)
  | some r => ({ u with amf3gpp := some { r with pei := some pei } }, .ok 204)

theorem updatePei_stores (u : Ue) (r : AmfReg) (p : String) (h : u.amf3gpp = some r) :
    (updatePei u p).1.amf3gpp.bind (·.pei) = some p := by
  simp [updatePei, h]

/-- `Roaming information update` from the HSS (by IMSI). -/
@[req "REQ-29503-5.3.2.11.2-001" "REQ-29503-5.3.2.11.2-002"]
def updateRoaming (u : Ue) (plmn : String) : Ue × Reply Nat :=
  match u.amf3gpp with
  | none => (u, .error notFound)
  | some r => ({ u with amf3gpp := some { r with servingPlmn := plmn } }, .ok 204)

/-- The data restoration callback: the one given at registration, else the one
discovered in the NRF profile. -/
@[req "REQ-29503-5.3.2.12.2-001" "REQ-29503-5.3.2.12.2-002" "REQ-29503-5.3.2.12.2-003"]
def restorationTarget (r : AmfReg) (fromNrfProfile : Option String) : Option String :=
  r.dataRestorationCallbackUri.orElse fun _ => fromNrfProfile

/-- `SendRoutingInfoForSM`: the serving SMSF or AMF for short message delivery;
with MPS for Messaging set and allowed by local policy the response has priority. -/
structure RoutingInfo where
  amf : Option String
  smsf : Option String
  priority : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29503-5.3.2.13.2-001" "REQ-29503-5.3.2.13.2-002" "REQ-29503-5.3.2.13.2-003"]
def sendRoutingInfoForSm (u : Ue) (mpsForMessaging localPolicyAllows : Bool) : Reply RoutingInfo :=
  if u.amf3gpp.isNone && u.smsf3gpp.isNone then .error notFound
  else
    .ok { amf := u.amf3gpp.map (·.amfInstanceId), smsf := u.smsf3gpp.map (·.smsfInstanceId),
          priority := mpsForMessaging && localPolicyAllows }

/-- A stale check notification asks which PDU sessions are still in use. -/
@[req "REQ-29503-5.3.2.14.2-001" "REQ-29503-5.3.2.14.2-002"]
def stalePduSessions (inUse asked : List Nat) : List Nat := asked.filter (fun p => !inUse.contains p)

theorem stale_empty_when_all_used (inUse asked : List Nat) (h : ∀ p ∈ asked, p ∈ inUse) :
    stalePduSessions inUse asked = [] := by
  simp [stalePduSessions, List.filter_eq_nil_iff]
  exact h

/-- Re-authentication notification to the callback given at registration. -/
@[req "REQ-29503-5.3.2.15.2-001" "REQ-29503-5.3.2.15.2-002" "REQ-29503-5.3.2.15.2-003"]
def reauthNotification (r : AmfReg) : Option Notification :=
  r.reauthCallbackUri.map (⟨·, "reauthentication"⟩)

/-- `AuthTrigger` of an unknown user. -/
@[req "REQ-29503-5.3.2.16.2-001" "REQ-29503-5.3.2.16.2-002"]
def authTrigger (u : Ue) : Reply (List Notification) :=
  match u.amf3gpp with
  | none => .error ⟨404, "USER_NOT_FOUND"⟩
  | some r => .ok (reauthNotification r).toList

/-! ## Resource rules (clauses 6.2.3 to 6.2.5 and 6.2.8) -/

/-- The DNN of a query is the Network Identifier only (no Operator Identifier,
which ends in `.gprs`). -/
@[req "REQ-29503-6.2.3.4.3.1-004" "REQ-29503-6.2.3.9.3.1-005"]
def dnnIsNetworkIdentifier (dnn : String) : Bool := !dnn.endsWith ".gprs"

/-- The `single-nssai` query parameter of the SMF registrations follows the `sd`
wildcard rules. -/
@[req "REQ-29503-6.2.3.4.3.1-002" "REQ-29503-6.2.3.4.3.1-003" "REQ-29503-6.2.3.9.3.1-003" "REQ-29503-6.2.3.9.3.1-004"]
theorem nssai_reserved_sd (q s : Snssai) (h : q.sd = some 0xFFFFFF) :
    nssaiMatches q s = (q.sst == s.sst && s.sd.isNone) := by
  simp [nssaiMatches, h]

/-- JSON values in query parameters are encoded as `application/json`. -/
@[req "REQ-29503-6.2.3.4.3.1-005"]
def queryJsonContentType (param : String) : Option String :=
  if param = "single-nssai" || param = "dnn" then some "application/json" else none

/-- The four combinations of the `single-nssai` and `dnn` query parameters. -/
@[req "REQ-29503-6.2.3.4.3.1-006" "REQ-29503-6.2.3.4.3.1-007" "REQ-29503-6.2.3.4.3.1-008" "REQ-29503-6.2.3.4.3.1-009"]
theorem getSmfs_filters (u : Ue) (n : Option Snssai) (d : Option String) (l : List SmfReg)
    (h : getSmfs u n d = .ok l) (r : SmfReg) (hr : r ∈ l) :
    r ∈ u.smf ∧ n.all (nssaiMatches · r.snssai) = true ∧ d.all (· == r.dnn) = true := by
  unfold getSmfs at h
  simp only at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    have := List.mem_filter.mp hr
    exact ⟨this.1, (Bool.and_eq_true _ _ ▸ this.2)⟩

/-- A `DELETE` of an SMF registration guarded by the SMF set, else by the SMF
instance. -/
@[req "REQ-29503-6.2.3.5.2.2-002" "REQ-29503-6.2.3.5.2.2-003"]
def smfDeleteAllowed (stored : SmfReg) (smfSetId smfInstanceId : Option String) : Bool :=
  match smfSetId with
  | some s => stored.smfSetId == some s
  | none =>
    match smfInstanceId with
    | some i => stored.smfInstanceId == i
    | none => true

theorem smfDelete_other_instance (r : SmfReg) (i : String) (h : r.smfInstanceId ≠ i) :
    smfDeleteAllowed r none (some i) = false := by
  simp [smfDeleteAllowed, h]

/-- The indication of implicitly removed event subscriptions of the last session,
and its effect. -/
@[req "REQ-29503-6.2.3.5.2.2-004" "REQ-29503-6.2.3.5.2.2-005" "REQ-29503-6.2.3.5.2.2-006" "REQ-29503-6.2.3.5.2.2-008"]
theorem implicit_suppresses_unsubscribe (u : Ue) (p : Nat) :
    implicitIndication true true = some true ∧ (deregisterSmf u p true).2.2 = [] :=
  ⟨rfl, no_unsubscribe_when_implicit u p⟩

/-- A request body that shall be empty. -/
@[req "REQ-29503-6.2.3.5.2.3-003" "REQ-29503-6.2.3.6.3.2-004" "REQ-29503-6.2.3.7.3.2-004" "REQ-29503-6.2.3.10.3.2-003"]
def emptyBody (body : String) : Bool := body.isEmpty

@[req "REQ-29503-6.2.3.11.2.2-003" "REQ-29503-6.2.3.12.3.1-003"]
def emptyBodyNwdaf : String → Bool := emptyBody

/-- A `DELETE` of an SMSF registration guarded by the SMSF set. -/
@[req "REQ-29503-6.2.3.6.3.2-002" "REQ-29503-6.2.3.7.3.2-002"]
def smsfDeleteAllowed (stored : SmsfReg) (smsfSetId : Option String) : Bool :=
  match smsfSetId with
  | some s => stored.smsfSetId == some s
  | none => true

/-- The registration data sets of a retrieval, when named. -/
@[req "REQ-29503-6.2.3.9.3.1-002" "REQ-29503-6.2.3.9.4.2.2-002"]
def dataSetRequested (names : Option (List String)) (name : String) : Bool :=
  names.all (·.contains name)

/-- NWDAF registration identifiers are unique: a `PUT` with an existing one
replaces it. -/
@[req "REQ-29503-6.2.3.11.1-002"]
theorem nwdaf_ids_unique (u : Ue) (r : NwdafReg) (h : u.data.barred = false) :
    ((registerNwdaf u r).1.nwdaf.filter (·.regId == r.regId)).length = 1 := by
  rw [nwdaf_unique u r h]
  rfl

/-- Custom operation on registrations (clause 6.2.4): an empty body on success. -/
@[req "REQ-29503-6.2.4.2.2-001" "REQ-29503-6.2.4.2.2-002" "REQ-29503-6.2.4.2.2-003"]
def customRegistrationOk (status : Nat) (body : String) : Bool :=
  (status == 204 && body.isEmpty) || 400 ≤ status

/-- Notifications use `POST` on the URI given at registration; a redirection
answer carries an alternative URI in `Location`. -/
@[req "REQ-29503-6.2.5.2-001" "REQ-29503-6.2.5.3-001" "REQ-29503-6.2.5.4-001" "REQ-29503-6.2.5.5-001"]
def notificationRequest (registeredUri : String) : String × String := ("POST", registeredUri)

@[req "REQ-29503-6.2.5.6-001"]
def reauthRequest : String → String × String := notificationRequest

/-- With `SUBDMIG` the data restoration notification may carry the subscriber data
migration attributes; with the SMF event feature the SMF may return a body. -/
@[req "REQ-29503-6.2.8-005" "REQ-29503-6.2.8-006"]
def featureBodyAllowed (udmSupports consumerSupports : Bool) : Bool :=
  udmSupports && consumerSupports

end FiveGLean.TS29503.Uecm
