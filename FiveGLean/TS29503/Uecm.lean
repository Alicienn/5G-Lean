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

`Request` and `step` run any sequence of these operations; the last section proves
what holds for every sequence: a refused request changes nothing, a serving AMF is
never replaced without a deregistration notification, and there is at most one SMF
registration per PDU session. Refusal causes follow Table 6.2.7.3-1 and the response
tables of clause 6.2.3; where the specification does not say which cause applies,
see AMB-2950303 to AMB-2950305.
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

/-- GUAMI: PLMN and AMF identifier (region 8 bits, set 10 bits, pointer 6 bits). -/
structure Guami where
  plmn : String
  region : Nat
  set : Nat
  pointer : Nat
  deriving DecidableEq, Repr

/-- The granularity at which a modification is accepted: MCC, MNC, AMF Region ID
and AMF Set ID. The pointer is not compared, so any AMF of the set may modify. -/
def Guami.sameSet (a b : Guami) : Bool :=
  a.plmn == b.plmn && a.region == b.region && a.set == b.set

theorem Guami.sameSet_refl (a : Guami) : a.sameSet a = true := by
  simp [Guami.sameSet]

theorem Guami.sameSet_pointer (a : Guami) (p : Nat) : a.sameSet { a with pointer := p } = true := by
  simp [Guami.sameSet]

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
  pcscfRestorationCallbackUri : Option String := none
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
  singleNssai : Snssai
  dnn : String
  deregCallbackUri : Option String := none
  /-- `registrationReason` set to `SMF_CONTEXT_TRANSFERRED`. -/
  contextTransferred : Bool := false
  epdgInd : Bool := false
  pcfId : Option String := none
  plmnId : String := ""
  pcscfRestorationCallbackUri : Option String := none
  deriving DecidableEq, Repr

structure SmsfReg where
  smsfInstanceId : String
  smsfSetId : Option String := none
  smsfSbiSupInd : Bool := false
  plmnId : String := ""
  deriving DecidableEq, Repr

structure IpSmGwReg where
  ipSmGwSbiSupInd : Bool := false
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
  /-- A 5GS subscription is associated with the user. -/
  fiveGsSubscribed : Bool := true
  /-- MPS for Messaging indication of the UE. -/
  mpsForMessaging : Bool := false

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
  /-- The `RoamingInfoUpdate` resource stored by the HSS: the serving PLMN. -/
  roaming : Option String := none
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

/-! ## Application errors (Table 6.2.7.3-1) -/

def forbidden : Failure := ⟨403, "UNKNOWN_5GS_SUBSCRIPTION"⟩
def notFound : Failure := ⟨404, "CONTEXT_NOT_FOUND"⟩
def accessNotAllowed : Failure := ⟨403, "ACCESS_NOT_ALLOWED"⟩
def roamingNotAllowed : Failure := ⟨403, "ROAMING_NOT_ALLOWED"⟩
def dnnNotAllowed : Failure := ⟨403, "DNN_NOT_ALLOWED"⟩
def snpnNotAllowed : Failure := ⟨403, "SNPN_NOT_ALLOWED"⟩
def invalidGuami : Failure := ⟨403, "INVALID_GUAMI"⟩
def unprocessable : Failure := ⟨422, "UNPROCESSABLE_REQUEST"⟩
def serviceNotProvisioned : Failure := ⟨403, "SERVICE_NOT_PROVISIONED"⟩
def serviceNotAllowed : Failure := ⟨403, "SERVICE_NOT_ALLOWED"⟩
def absentSubscriberSm : Failure := ⟨404, "ABSENT_SUBSCRIBER_SM"⟩
def reauthNotAllowed : Failure := ⟨403, "REAUTHENTICATION_NOT_ALLOWED"⟩

/-- No roaming restriction forbids the serving PLMN. -/
def plmnAllowed (d : UeData) (plmn : String) : Bool :=
  match d.allowedPlmns with
  | none => true
  | some l => l.contains plmn

/-! ## AMF registration (clauses 5.3.2.2.2, 5.3.2.2.3 and 6.2.8) -/

/-- Why an AMF registration is refused: no 5GS subscription, SNPN credentials not
accepted, roaming restriction, access barring, core network restriction, or a UE
allowed through CAG cells only registered by an AMF without the CAG feature. -/
@[req "REQ-29503-6.2.8-004"]
def amfRefusal (d : UeData) (r : AmfReg) : Option Failure :=
  if !d.fiveGsSubscribed then some forbidden
  else if d.snpnNotAuthorized then some snpnNotAllowed
  else if !plmnAllowed d r.servingPlmn then some roamingNotAllowed
  else if d.barred || d.coreNetworkRestricted || (!r.cagSupported && d.cagOnly) then
    some accessNotAllowed
  else none

/-- The AMF registration is authorized. -/
def amfAuthorized (d : UeData) (r : AmfReg) : Bool := (amfRefusal d r).isNone

/-- An AMF without the CAG feature cannot register a CAG-only UE. -/
theorem cagOnly_needs_feature (d : UeData) (r : AmfReg) (h : d.cagOnly = true)
    (hr : r.cagSupported = false) : amfAuthorized d r = false := by
  unfold amfAuthorized amfRefusal
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp [h, hr]

/-- A roaming restriction is answered `ROAMING_NOT_ALLOWED`. -/
theorem amfRefusal_roaming (d : UeData) (r : AmfReg) (h5 : d.fiveGsSubscribed = true)
    (hs : d.snpnNotAuthorized = false) (h : plmnAllowed d r.servingPlmn = false) :
    amfRefusal d r = some roamingNotAllowed := by
  simp [amfRefusal, h5, hs, h]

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

/-- `PUT /{ueId}/registrations/amf-(non-)3gpp-access`. The purge flag is not part
of a registration: the stored registration is not purged. -/
@[req "REQ-29503-5.3.2.2.2-015" "REQ-29503-5.3.2.2.2-016" "REQ-29503-5.3.2.2.3-008"
  "REQ-29503-5.3.2.2.3-009" "REQ-29503-6.2.6.2.2-006"]
def registerAmf (policyUnknown : Bool) (u : Ue) (a : Access) (r : AmfReg) :
    Ue × Reply Nat × List Action :=
  match amfRefusal u.data r with
  | some f => (u, .error f, [])
  | none =>
    (u.setAmf a (some { r with purgeFlag := false }), .ok (registrationAnswer (u.amf a).isSome),
      oldAmfNotification a (u.amf a) r ++ eeResubscriptions u.eeSubscriptions r ++
        reachabilityOnRegistration policyUnknown r)

/-- A refused registration changes nothing and notifies nobody. -/
theorem registerAmf_refused (p : Bool) (u : Ue) (a : Access) (r : AmfReg)
    (h : amfAuthorized u.data r = false) :
    ∃ f, registerAmf p u a r = (u, .error f, []) := by
  unfold amfAuthorized at h
  unfold registerAmf
  cases hf : amfRefusal u.data r with
  | none => simp [hf] at h
  | some f => exact ⟨f, rfl⟩

/-- An accepted registration stores the new AMF. -/
theorem registerAmf_stores (p : Bool) (u : Ue) (a : Access) (r : AmfReg)
    (h : amfAuthorized u.data r = true) :
    (registerAmf p u a r).1.amf a = some { r with purgeFlag := false } := by
  unfold amfAuthorized at h
  unfold registerAmf
  cases hf : amfRefusal u.data r with
  | none => simp [setAmf_amf]
  | some f => simp [hf] at h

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

/-- Why an SMF registration is refused. A DNN that is not authorized is
`DNN_NOT_ALLOWED`. -/
def smfRefusal (d : UeData) (r : SmfReg) : Option Failure :=
  if !d.fiveGsSubscribed then some forbidden
  else if d.snpnNotAuthorized then some snpnNotAllowed
  else if !plmnAllowed d r.plmnId then some roamingNotAllowed
  else if d.barred then some accessNotAllowed
  else if !dnnPermitted d.dnnAllowed r.dnn then some dnnNotAllowed
  else none

def smfAuthorized (d : UeData) (r : SmfReg) : Bool := (smfRefusal d r).isNone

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
  match smfRefusal u.data r with
  | some f => (u, .error f, [])
  | none =>
    let old := u.findSmf r.pduSessionId
    ({ u with smf := r :: u.smf.filter (·.pduSessionId != r.pduSessionId) },
      .ok (registrationAnswer old.isSome), oldSmfNotification old r)

/-- There is at most one SMF registration per PDU session. -/
theorem smf_unique (u : Ue) (r : SmfReg) (h : smfAuthorized u.data r = true) :
    (registerSmf u r).1.smf.filter (·.pduSessionId == r.pduSessionId) = [r] := by
  unfold smfAuthorized at h
  unfold registerSmf
  cases hf : smfRefusal u.data r with
  | none => simp [List.filter_filter]
  | some f => simp [hf] at h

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

/-- Why an SMSF registration is refused: no SMS subscription, SNPN or roaming
restriction, access or SMS barring. -/
def smsfRefusal (d : UeData) (r : SmsfReg) : Option Failure :=
  if !d.fiveGsSubscribed || !d.smsSubscribed then some forbidden
  else if d.snpnNotAuthorized then some snpnNotAllowed
  else if !plmnAllowed d r.plmnId then some roamingNotAllowed
  else if d.barred || d.smsBarred then some accessNotAllowed
  else none

def Ue.smsf (u : Ue) : Access → Option SmsfReg
  | .threeGpp => u.smsf3gpp
  | .non3gpp => u.smsfNon3gpp

def Ue.setSmsf (u : Ue) (a : Access) (r : Option SmsfReg) : Ue :=
  match a with
  | .threeGpp => { u with smsf3gpp := r }
  | .non3gpp => { u with smsfNon3gpp := r }

/-- The SMSF registration request states its SMF set and SBI support. -/
@[req "REQ-29503-5.3.2.2.5-001" "REQ-29503-5.3.2.2.5-003" "REQ-29503-5.3.2.2.5-004" "REQ-29503-5.3.2.2.6-001"]
def smsfRegistration (instanceId : String) (setId : Option String) (sbiMtSm : Bool)
    (plmnId : String := "") : SmsfReg :=
  ⟨instanceId, setId, sbiMtSm, plmnId⟩

@[req "REQ-29503-5.3.2.2.6-003" "REQ-29503-5.3.2.2.6-004"]
theorem smsfRegistration_fields (i : String) (s : Option String) (b : Bool) :
    (smsfRegistration i s b).smsfSetId = s ∧ (smsfRegistration i s b).smsfSbiSupInd = b := ⟨rfl, rfl⟩

/-- `PUT /{ueId}/registrations/smsf-(non-)3gpp-access`. -/
@[req "REQ-29503-5.3.2.2.5-005" "REQ-29503-5.3.2.2.5-006" "REQ-29503-5.3.2.2.6-005" "REQ-29503-5.3.2.2.6-006"]
def registerSmsf (u : Ue) (a : Access) (r : SmsfReg) : Ue × Reply Nat :=
  match smsfRefusal u.data r with
  | some f => (u, .error f)
  | none => (u.setSmsf a (some r), .ok (registrationAnswer (u.smsf a).isSome))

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

/-- A modification of an AMF registration is accepted from the registered AMF set
only. -/
def registeredAmf (u : Ue) (a : Access) (guami : Guami) : Reply AmfReg :=
  match u.amf a with
  | none => .error notFound
  | some r => if r.guami.sameSet guami then .ok r else .error invalidGuami

/-- `PATCH` of the `purgeFlag`: only the registered GUAMI may purge, others are
answered `403 Forbidden`. -/
@[req "REQ-29503-5.3.2.4.2-001" "REQ-29503-5.3.2.4.2-002" "REQ-29503-5.3.2.4.2-003" "REQ-29503-5.3.2.4.2-004"]
def purge (u : Ue) (a : Access) (guami : Guami) : Ue × Reply Nat :=
  match registeredAmf u a guami with
  | .error f => (u, .error f)
  | .ok r => (u.setAmf a (some { r with purgeFlag := true }), .ok 204)

/-- The non-3GPP purge request. -/
@[req "REQ-29503-5.3.2.4.3-001" "REQ-29503-5.3.2.4.3-002" "REQ-29503-5.3.2.4.3-003" "REQ-29503-5.3.2.4.3-004"]
def purgeNon3gpp (u : Ue) (guami : Guami) : Ue × Reply Nat := purge u .non3gpp guami

/-- A purge request from an AMF outside the registered set is refused and leaves
the record unchanged. -/
theorem purge_wrong_guami (u : Ue) (a : Access) (g : Guami) (r : AmfReg)
    (h : u.amf a = some r) (hg : r.guami.sameSet g = false) :
    purge u a g = (u, .error invalidGuami) := by
  simp [purge, registeredAmf, h, hg]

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

/-- `DELETE .../smf-registrations/{pduSessionId}`, guarded by the query parameters
`smf-set-id` and `smf-instance-id`. The deregistering SMF may state that the SMF
event subscriptions are gone; then the UDM does not unsubscribe them. -/
@[req "REQ-29503-5.3.2.4.4-001" "REQ-29503-5.3.2.4.4-003" "REQ-29503-5.3.2.4.4-004"]
def deregisterSmf (u : Ue) (pduSessionId : Nat) (implicitlyUnsubscribed : Bool)
    (smfSetId smfInstanceId : Option String := none) : Ue × Reply Nat × List Action :=
  match u.findSmf pduSessionId with
  | none => (u, .error notFound, [])
  | some r =>
    if !smfDeleteAllowed r smfSetId smfInstanceId then (u, .error unprocessable, [])
    else
      let u' := { u with smf := u.smf.filter (·.pduSessionId != pduSessionId) }
      let last := !u'.smf.any (·.smfInstanceId == r.smfInstanceId)
      (u', .ok 204,
        if last && !implicitlyUnsubscribed && !u.eeSubscriptions.isEmpty then
          [.smfEeUnsubscribe r.smfInstanceId]
        else [])

theorem no_unsubscribe_when_implicit (u : Ue) (p : Nat) (s i : Option String) :
    (deregisterSmf u p true s i).2.2 = [] := by
  unfold deregisterSmf
  split
  · rfl
  · split <;> simp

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

/-- A `DELETE` of an SMSF registration guarded by the SMSF set. -/
@[req "REQ-29503-6.2.3.6.3.2-002" "REQ-29503-6.2.3.7.3.2-002"]
def smsfDeleteAllowed (stored : SmsfReg) (smsfSetId : Option String) : Bool :=
  match smsfSetId with
  | some s => stored.smsfSetId == some s
  | none => true

/-- `DELETE .../smsf-(non-)3gpp-access`. -/
@[req "REQ-29503-5.3.2.4.5-001" "REQ-29503-5.3.2.4.5-004" "REQ-29503-5.3.2.4.6-001" "REQ-29503-5.3.2.4.6-004"]
def deleteSmsf (u : Ue) (a : Access) (smsfSetId : Option String := none) : Ue × Reply Nat :=
  match u.smsf a with
  | none => (u, .error notFound)
  | some r =>
    if smsfDeleteAllowed r smsfSetId then (u.setSmsf a none, .ok 204)
    else (u, .error unprocessable)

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

/-- `GET .../smsf-(non-)3gpp-access`: forbidden without SMS subscription or with
SMS barred. -/
@[req "REQ-29503-5.3.2.5.5-001" "REQ-29503-5.3.2.5.5-002" "REQ-29503-5.3.2.5.5-003" "REQ-29503-5.3.2.5.6-001"]
def getSmsf (u : Ue) (a : Access) : Reply SmsfReg :=
  if !u.data.smsSubscribed then .error serviceNotProvisioned
  else if u.data.smsBarred then .error serviceNotAllowed
  else
    match u.smsf a with
    | some r => .ok r
    | none => .error notFound

/-- A barred SMS service is `403`, for both access types. -/
@[req "REQ-29503-5.3.2.5.6-002" "REQ-29503-5.3.2.5.6-003"]
theorem getSmsf_barred (u : Ue) (a : Access) (hs : u.data.smsSubscribed = true)
    (h : u.data.smsBarred = true) : getSmsf u a = .error serviceNotAllowed := by
  simp [getSmsf, hs, h]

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
    nssai.all (nssaiMatches · r.singleNssai) && dnn.all (· == r.dnn)
  if found.isEmpty then .error notFound else .ok found

/-- `single-nssai` and `dnn` only restrict the registrations, and without them all are
returned. -/
theorem getSmfs_narrows (u : Ue) (nssai : Option Snssai) (dnn : Option String) (l : List SmfReg)
    (h : getSmfs u nssai dnn = .ok l) : l.Sublist u.smf := by
  unfold getSmfs at h
  simp only at h
  split at h
  · simp at h
  · obtain rfl := Except.ok.inj h
    exact List.filter_sublist

theorem getSmfs_omitted (u : Ue) (h : u.smf ≠ []) : getSmfs u none none = .ok u.smf := by
  have hf : (u.smf.filter fun _ => true) = u.smf := List.filter_eq_self.2 (by simp)
  simp only [getSmfs, Option.all_none, Bool.and_self, hf, List.isEmpty_iff, h, ite_false]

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

/-- The serving AMF of an access: a purged registration no longer serves the UE. -/
def servingAmf (u : Ue) (a : Access) : Option AmfReg := (u.amf a).filter (!·.purgeFlag)

/-- `GET .../location` (the location information of the registrations). -/
@[req "REQ-29503-5.3.2.5.9-001" "REQ-29503-5.3.2.5.9-002" "REQ-29503-5.3.2.5.9-003" "REQ-29503-5.3.2.5.9-004"]
def getLocation (u : Ue) (includeGuami : Bool) (vgmlc : Option String) : Reply LocationInfo :=
  match (servingAmf u .threeGpp).or (servingAmf u .non3gpp) with
  | some r =>
    .ok { amfInstanceId := r.amfInstanceId, guami := if includeGuami then some r.guami else none,
          vgmlc }
  | none => .error notFound

theorem location_has_amf (u : Ue) (b : Bool) (v : Option String) (r : AmfReg)
    (h : u.amf3gpp = some r) (hp : r.purgeFlag = false) : getLocation u b v =
      .ok { amfInstanceId := r.amfInstanceId, guami := if b then some r.guami else none, vgmlc := v } := by
  simp [getLocation, servingAmf, Ue.amf, h, hp, Option.filter]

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

/-- `analytics-ids` only restricts the registrations. -/
theorem getNwdaf_narrows (u : Ue) (ids : List String) (l : List NwdafReg)
    (h : getNwdaf u ids = .ok l) : l.Sublist u.nwdaf := by
  unfold getNwdaf at h
  simp only at h
  split at h
  · simp at h
  · obtain rfl := Except.ok.inj h
    exact List.filter_sublist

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

/-- The answer once the requester is accepted: `204`, or `200` for a partial
implementation according to the `PatchReport` feature. -/
def patchOutcome (modifiable changes : List String) (patchReport : Bool) : PatchAnswer :=
  if (discardedOf modifiable changes).isEmpty then .noContent
  else if patchReport then .patchResult (discardedOf modifiable changes)
  else .representation

/-- The answer to a `PATCH` of an SMF, SMSF or NWDAF registration: `404` without
one, `422` when another NF instance asks. -/
def patchAnswer (current : Option String) (requester : String) (modifiable changes : List String)
    (patchReport : Bool) : Reply PatchAnswer :=
  match current with
  | none => .error notFound
  | some c =>
    if c != requester then .error unprocessable
    else .ok (patchOutcome modifiable changes patchReport)

theorem patch_all_accepted (c : String) (m ch : List String) (b : Bool)
    (h : discardedOf m ch = []) : patchAnswer (some c) c m ch b = .ok .noContent := by
  simp [patchAnswer, patchOutcome, h]

theorem patch_wrong_requester (c r : String) (m ch : List String) (b : Bool) (h : c ≠ r) :
    patchAnswer (some c) r m ch b = .error unprocessable := by
  simp [patchAnswer, h]

/-- The attributes of an AMF registration that a `PATCH` may change. -/
def amfModifiable : List String := ["guami", "purgeFlag", "pei", "imsVoPs", "backupAmfInfo", "epsInterworkingInfo"]

/-- `Amf3GppAccessRegistrationModification`: the GUAMI of the requesting AMF, the
new values and the names of the attributes of the request. -/
structure AmfModification where
  guami : Guami
  pei : Option String := none
  backupAmfInfo : Option (List (Guami × String)) := none
  changes : List String := []

def applyModification (m : AmfModification) (r : AmfReg) : AmfReg :=
  { r with pei := m.pei.or r.pei, backupAmfInfo := m.backupAmfInfo.getD r.backupAmfInfo }

/-- `PATCH .../amf-(non-)3gpp-access`: PEI, backup AMF information and similar. An
AMF outside the registered set is refused with `403 INVALID_GUAMI`
(AMB-2950303). -/
@[req "REQ-29503-5.3.2.6.2-001" "REQ-29503-5.3.2.6.2-002" "REQ-29503-5.3.2.6.2-003"
  "REQ-29503-5.3.2.6.2-004" "REQ-29503-5.3.2.6.2-005" "REQ-29503-5.3.2.6.2-007"
  "REQ-29503-5.3.2.6.3-001"]
def patchAmf (u : Ue) (a : Access) (m : AmfModification) (patchReport : Bool) :
    Ue × Reply PatchAnswer :=
  match registeredAmf u a m.guami with
  | .error f => (u, .error f)
  | .ok r =>
    (u.setAmf a (some (applyModification m r)), .ok (patchOutcome amfModifiable m.changes patchReport))

/-- The same answers for the non-3GPP registration. -/
@[req "REQ-29503-5.3.2.6.3-002" "REQ-29503-5.3.2.6.3-003" "REQ-29503-5.3.2.6.3-004" "REQ-29503-5.3.2.6.3-005"]
theorem patchAmf_unregistered (u : Ue) (a : Access) (m : AmfModification) (b : Bool)
    (h : u.amf a = none) : patchAmf u a m b = (u, .error notFound) := by
  simp [patchAmf, registeredAmf, h]

/-- A `PATCH` from an AMF of another set is refused and changes nothing. -/
@[req "REQ-29503-5.3.2.6.2-006" "REQ-29503-5.3.2.6.3-006" "REQ-29503-5.3.2.6.3-007"]
theorem patchAmf_other (u : Ue) (a : Access) (r : AmfReg) (m : AmfModification) (b : Bool)
    (h : u.amf a = some r) (hg : r.guami.sameSet m.guami = false) :
    patchAmf u a m b = (u, .error invalidGuami) := by
  simp [patchAmf, registeredAmf, h, hg]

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
  patchAnswer ((u.smsf a).map (·.smsfInstanceId)) requester ["ueMemoryAvailableInd"] changes true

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
      a.pcscfRestorationCallbackUri.map (⟨·, "pcscf-restoration"⟩)) ++
    u.smf.filterMap fun s => s.pcscfRestorationCallbackUri.map (⟨·, "pcscf-restoration"⟩)

/-- `POST .../amf-3gpp-access/pcscf-restoration` triggered by the P-CSCF side. -/
@[req "REQ-29503-5.3.2.8.2-001" "REQ-29503-5.3.2.8.2-002"]
def triggerPcscfRestoration (u : Ue) : Reply (List Notification) :=
  match pcscfRestoration u with
  | [] => .error notFound
  | l => .ok l

/-- `AMF deregistration` from the HSS (by IMSI): the AMF is notified and the
`purgeFlag` set in the stored registration. An unknown user is answered by the
dispatcher (`serve`). -/
@[req "REQ-29503-5.3.2.9.2-001" "REQ-29503-5.3.2.9.2-002" "REQ-29503-5.3.2.9.2-003" "REQ-29503-5.3.2.9.2-004"]
def hssAmfDeregistration (u : Ue) (reason : DeregReason) : Ue × Reply Nat × List Action :=
  match u.amf3gpp with
  | none => (u, .error notFound, [])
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
  | none => (u, .error notFound)
  | some r => ({ u with amf3gpp := some { r with pei := some pei } }, .ok 204)

theorem updatePei_stores (u : Ue) (r : AmfReg) (p : String) (h : u.amf3gpp = some r) :
    (updatePei u p).1.amf3gpp.bind (·.pei) = some p := by
  simp [updatePei, h]

/-- `Roaming information update` from the HSS (by IMSI): the `RoamingInfoUpdate`
resource is created (`201`) or replaced (`204`). It needs no AMF registration. -/
@[req "REQ-29503-5.3.2.11.2-001" "REQ-29503-5.3.2.11.2-002"]
def updateRoaming (u : Ue) (plmn : String) : Ue × Reply Nat :=
  ({ u with roaming := some plmn }, .ok (if u.roaming.isSome then 204 else 201))

theorem updateRoaming_creates (u : Ue) (p : String) (h : u.roaming = none) :
    updateRoaming u p = ({ u with roaming := some p }, .ok 201) := by
  simp [updateRoaming, h]

/-- The data restoration callback: the one given at registration, else the one
discovered in the NRF profile. -/
@[req "REQ-29503-5.3.2.12.2-001" "REQ-29503-5.3.2.12.2-002" "REQ-29503-5.3.2.12.2-003"]
def restorationTarget (r : AmfReg) (fromNrfProfile : Option String) : Option String :=
  r.dataRestorationCallbackUri.orElse fun _ => fromNrfProfile

/-- `RoutingInfoSmResponse`: the nodes that can deliver a short message. -/
structure RoutingInfo where
  smsf3gpp : Option SmsfReg := none
  smsfNon3gpp : Option SmsfReg := none
  ipSmGw : Option IpSmGwReg := none
  smsRouter : Option String := none
  mpsMsgIndication : Bool := false
  deriving DecidableEq, Repr

def RoutingInfo.empty (i : RoutingInfo) : Bool :=
  i.smsf3gpp.isNone && i.smsfNon3gpp.isNone && i.ipSmGw.isNone && i.smsRouter.isNone

/-- `SendRoutingInfoForSM`: the answer and whether it is sent with MPS priority.
The IP-SM-GW is returned only to a consumer that asked for it (`ipSmGwInd`); the
SMS router is operator configuration. -/
@[req "REQ-29503-5.3.2.13.2-001" "REQ-29503-5.3.2.13.2-002" "REQ-29503-5.3.2.13.2-003"]
def sendRoutingInfoForSm (u : Ue) (ipSmGwInd : Bool) (smsRouter : Option String)
    (localPolicyAllows : Bool) : Reply (RoutingInfo × Bool) :=
  if !u.data.smsSubscribed then .error serviceNotProvisioned
  else if u.data.smsBarred then .error serviceNotAllowed
  else
    let info : RoutingInfo :=
      { smsf3gpp := u.smsf3gpp, smsfNon3gpp := u.smsfNon3gpp,
        ipSmGw := if ipSmGwInd then u.ipSmGw else none, smsRouter,
        mpsMsgIndication := u.data.mpsForMessaging }
    if info.empty then .error absentSubscriberSm
    else .ok (info, u.data.mpsForMessaging && localPolicyAllows)

/-- A UE with no node to reach it is `404 ABSENT_SUBSCRIBER_SM`. -/
theorem absent_without_node (u : Ue) (i b : Bool) (hs : u.data.smsSubscribed = true)
    (hb : u.data.smsBarred = false) (h3 : u.smsf3gpp = none) (hn : u.smsfNon3gpp = none)
    (hi : u.ipSmGw = none) : sendRoutingInfoForSm u i none b = .error absentSubscriberSm := by
  simp [sendRoutingInfoForSm, hs, hb, h3, hn, hi, RoutingInfo.empty]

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

/-- `AuthTrigger`: `204` and a re-authentication notification to the serving AMF
(3GPP access first); `403` if the UDM does not allow it, `404` without a serving
AMF. An unknown user is answered by the dispatcher (`serve`). -/
@[req "REQ-29503-5.3.2.16.2-001" "REQ-29503-5.3.2.16.2-002"]
def authTrigger (allowed : Bool) (u : Ue) : Reply Nat × List Notification :=
  if !allowed then (.error reauthNotAllowed, [])
  else
    match (servingAmf u .threeGpp).or (servingAmf u .non3gpp) with
    | none => (.error notFound, [])
    | some r => (.ok 204, (reauthNotification r).toList)

theorem authTrigger_refused (u : Ue) : authTrigger false u = (.error reauthNotAllowed, []) := rfl

/-! ## UDM-initiated changes of the record (clauses 5.3.2.3.2 and 6.2.6) -/

/-- The flags of a data change notification of the UDR on an AMF registration. -/
structure UdrChange where
  purgeFlag : Bool
  reRegistrationRequired : Bool := false
  adminDeregSubWithdrawn : Bool := false
  deriving DecidableEq, Repr

/-- The deregistration reason the UDM uses towards the AMF. When both
indications are set, the withdrawal wins (AMB-2950304). -/
@[req "REQ-29503-6.2.6.2.2-033" "REQ-29503-6.2.6.2.2-037"]
def udrReason (c : UdrChange) : Option DeregReason :=
  if !c.purgeFlag then none
  else if c.adminDeregSubWithdrawn then some .subscriptionWithdrawn
  else if c.reRegistrationRequired then some .reregistrationRequired
  else none

/-- Without the purge flag the indications have no effect. -/
theorem udrReason_needs_purge (c : UdrChange) (h : c.purgeFlag = false) : udrReason c = none := by
  simp [udrReason, h]

def onUdrChange (u : Ue) (a : Access) (c : UdrChange) : Ue × List Action :=
  match udrReason c, u.amf a with
  | some reason, some r =>
    (u.setAmf a (some { r with purgeFlag := true }), [.deregNotify r.deregCallbackUri reason a])
  | _, _ => (u, [])

/-- The deregistration of one access when the CAG subscription changes: the AMF
without the CAG feature is deregistered if the UE is now allowed through CAG
cells only. The specification does not name the reason (AMB-2950304). -/
def cagDeregister (reason : DeregReason) (u : Ue) (a : Access) : Ue × List Action :=
  match u.amf a with
  | some r =>
    if u.data.cagOnly && !r.cagSupported && !r.purgeFlag then
      (u.setAmf a (some { r with purgeFlag := true }), [.deregNotify r.deregCallbackUri reason a])
    else (u, [])
  | none => (u, [])

/-- A change of the CAG subscription of the UE, on both accesses. -/
def onCagChange (reason : DeregReason) (cagOnly : Bool) (u : Ue) : Ue × List Action :=
  let first := cagDeregister reason { u with data := { u.data with cagOnly } } .threeGpp
  let second := cagDeregister reason first.1 .non3gpp
  (second.1, first.2 ++ second.2)

/-- The stale SMF registrations that the SMF does not know are deleted; those of
other SMF instances are kept. -/
@[req "REQ-29503-6.2.6.2.4-026"]
def deleteStale (u : Ue) (smfInstanceId : String) (unknown : List Nat) : Ue :=
  { u with smf := u.smf.filter fun r =>
      !(r.smfInstanceId == smfInstanceId && unknown.contains r.pduSessionId) }

theorem deleteStale_keeps_others (u : Ue) (i : String) (l : List Nat) (r : SmfReg)
    (hr : r ∈ u.smf) (h : r.smfInstanceId ≠ i) : r ∈ (deleteStale u i l).smf := by
  unfold deleteStale
  exact List.mem_filter.mpr ⟨hr, by simp [h]⟩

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
    r ∈ u.smf ∧ n.all (nssaiMatches · r.singleNssai) = true ∧ d.all (· == r.dnn) = true := by
  unfold getSmfs at h
  simp only at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    have := List.mem_filter.mp hr
    exact ⟨this.1, (Bool.and_eq_true _ _ ▸ this.2)⟩

/-- The indication of implicitly removed event subscriptions of the last session,
and its effect. -/
@[req "REQ-29503-6.2.3.5.2.2-004" "REQ-29503-6.2.3.5.2.2-005" "REQ-29503-6.2.3.5.2.2-006" "REQ-29503-6.2.3.5.2.2-008"]
theorem implicit_suppresses_unsubscribe (u : Ue) (p : Nat) :
    implicitIndication true true = some true ∧ (deregisterSmf u p true).2.2 = [] :=
  ⟨rfl, no_unsubscribe_when_implicit u p none none⟩

/-- A request body that shall be empty. -/
@[req "REQ-29503-6.2.3.5.2.3-003" "REQ-29503-6.2.3.6.3.2-004" "REQ-29503-6.2.3.7.3.2-004" "REQ-29503-6.2.3.10.3.2-003"]
def emptyBody (body : String) : Bool := body.isEmpty

@[req "REQ-29503-6.2.3.11.2.2-003" "REQ-29503-6.2.3.12.3.1-003"]
def emptyBodyNwdaf : String → Bool := emptyBody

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

/-! ## Sequences of requests -/

/-- Every operation that may change the record of a UE. -/
inductive Request where
  | registerAmf (policyUnknown : Bool) (a : Access) (r : AmfReg)
  | registerSmf (r : SmfReg)
  | registerSmsf (a : Access) (r : SmsfReg)
  | registerIpSmGw (sbiInHss : Bool)
  | registerNwdaf (r : NwdafReg)
  | purge (a : Access) (guami : Guami)
  | patchAmf (a : Access) (m : AmfModification) (patchReport : Bool)
  | deregisterSmf (pduSessionId : Nat) (implicit : Bool) (setId instanceId : Option String)
  | deleteSmsf (a : Access) (setId : Option String)
  | deleteIpSmGw
  | deleteNwdaf (regId : String)
  | hssDeregister (reason : DeregReason)
  | updatePei (pei : String)
  | updateRoaming (plmn : String)
  | udrChange (a : Access) (c : UdrChange)
  | cagChange (reason : DeregReason) (cagOnly : Bool)
  | staleResult (smfInstanceId : String) (unknown : List Nat)

/-- The new record, the error answered if any, and what the UDM sends. -/
structure Outcome where
  ue : Ue
  error : Option Failure := none
  actions : List Action := []

def errorOf {α : Type} : Reply α → Option Failure
  | .error f => some f
  | .ok _ => none

def ofReply {α : Type} (p : Ue × Reply α) : Outcome := { ue := p.1, error := errorOf p.2 }

def ofActions {α : Type} (p : Ue × Reply α × List Action) : Outcome :=
  { ue := p.1, error := errorOf p.2.1, actions := p.2.2 }

def step (u : Ue) : Request → Outcome
  | .registerAmf p a r => ofActions (registerAmf p u a r)
  | .registerSmf r => ofActions (registerSmf u r)
  | .registerSmsf a r => ofReply (registerSmsf u a r)
  | .registerIpSmGw b => ofReply (registerIpSmGw u b)
  | .registerNwdaf r => ofReply (registerNwdaf u r)
  | .purge a g => ofReply (purge u a g)
  | .patchAmf a m b => ofReply (patchAmf u a m b)
  | .deregisterSmf p i s n => ofActions (deregisterSmf u p i s n)
  | .deleteSmsf a s => ofReply (deleteSmsf u a s)
  | .deleteIpSmGw => ofReply (deleteIpSmGw u)
  | .deleteNwdaf i => ofReply (deleteNwdaf u i)
  | .hssDeregister d => ofActions (hssAmfDeregistration u d)
  | .updatePei p => ofReply (updatePei u p)
  | .updateRoaming p => ofReply (updateRoaming u p)
  | .udrChange a c => { ue := (onUdrChange u a c).1, actions := (onUdrChange u a c).2 }
  | .cagChange d b => { ue := (onCagChange d b u).1, actions := (onCagChange d b u).2 }
  | .staleResult i l => { ue := deleteStale u i l }

/-- A request for the UE of the URI: an unknown user is `404 USER_NOT_FOUND`. -/
def serve (store : String → Option Ue) (supi : String) (q : Request) : Except Failure Outcome :=
  match store supi with
  | none => .error FiveGLean.TS29503.Ueau.userNotFound
  | some u => .ok (step u q)

theorem serve_unknown (store : String → Option Ue) (s : String) (q : Request)
    (h : store s = none) : serve store s q = .error FiveGLean.TS29503.Ueau.userNotFound := by
  simp [serve, h]

/-- A sequence of requests. -/
def run (u : Ue) (qs : List Request) : Ue := qs.foldl (fun u q => (step u q).ue) u

/-! ## What holds for every request and every sequence -/

/-- A refused request changes nothing and sends nothing. -/
theorem step_refused (u : Ue) (q : Request) (f : Failure) (h : (step u q).error = some f) :
    (step u q).ue = u ∧ (step u q).actions = [] := by
  cases q <;>
    simp only [step, ofReply, ofActions, registerAmf, registerSmf, registerSmsf, registerIpSmGw,
      registerNwdaf, purge, patchAmf, deregisterSmf, deleteSmsf, deleteIpSmGw, deleteNwdaf,
      hssAmfDeregistration, updatePei, updateRoaming] at h ⊢ <;>
    (repeat' split at h) <;> (repeat' split) <;> simp_all [errorOf]

theorem setAmf_amf_other (u : Ue) (a b : Access) (r : Option AmfReg) (h : b ≠ a) :
    (u.setAmf a r).amf b = u.amf b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

theorem setSmsf_amf (u : Ue) (a b : Access) (r : Option SmsfReg) :
    (u.setSmsf a r).amf b = u.amf b := by
  cases a <;> cases b <;> rfl

theorem setAmf_smf (u : Ue) (a : Access) (r : Option AmfReg) : (u.setAmf a r).smf = u.smf := by
  cases a <;> rfl

theorem setSmsf_smf (u : Ue) (a : Access) (r : Option SmsfReg) : (u.setSmsf a r).smf = u.smf := by
  cases a <;> rfl

/-- `n` is the registration `o`, possibly purged or modified, but of the same AMF
instance. -/
def SameAmf (o : Option AmfReg) (n : Option AmfReg) : Prop :=
  ∀ r, o = some r → ∃ s, n = some s ∧ s.amfInstanceId = r.amfInstanceId

theorem SameAmf.refl (o : Option AmfReg) : SameAmf o o := fun r h => ⟨r, h, rfl⟩

theorem SameAmf.trans {a b c : Option AmfReg} (h : SameAmf a b) (k : SameAmf b c) : SameAmf a c := by
  intro r hr
  obtain ⟨s, hs, e⟩ := h r hr
  obtain ⟨t, ht, e'⟩ := k s hs
  exact ⟨t, ht, e'.trans e⟩

/-- Replacing the registration of one access by one of the same instance keeps
both accesses. -/
theorem sameAmf_setAmf (u : Ue) (a b : Access) (r s : AmfReg) (h : u.amf a = some r)
    (e : s.amfInstanceId = r.amfInstanceId) : SameAmf (u.amf b) ((u.setAmf a (some s)).amf b) := by
  by_cases hb : b = a
  · subst hb
    intro t ht
    rw [h] at ht
    cases ht
    exact ⟨s, setAmf_amf _ _ _, e⟩
  · rw [setAmf_amf_other _ _ _ _ hb]
    exact SameAmf.refl _

theorem cagDeregister_sameAmf (d : DeregReason) (u : Ue) (a b : Access) :
    SameAmf (u.amf b) ((cagDeregister d u a).1.amf b) := by
  unfold cagDeregister
  split
  · rename_i r hr
    split
    · exact sameAmf_setAmf u a b r _ hr rfl
    · exact SameAmf.refl _
  · exact SameAmf.refl _

theorem registeredAmf_ok (u : Ue) (a : Access) (g : Guami) (r : AmfReg)
    (h : registeredAmf u a g = .ok r) : u.amf a = some r ∧ r.guami.sameSet g = true := by
  unfold registeredAmf at h
  split at h
  · simp at h
  · split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨by assumption, by assumption⟩
    · simp at h

/-- A serving AMF is never dropped or replaced silently: whatever the request, the
registration of an access still belongs to the same AMF instance, or the old AMF
gets a deregistration notification. -/
theorem amf_never_replaced_silently (u : Ue) (q : Request) (a : Access) (o : AmfReg)
    (h : u.amf a = some o) :
    (∃ n, (step u q).ue.amf a = some n ∧ n.amfInstanceId = o.amfInstanceId) ∨
      ∃ reason, Action.deregNotify o.deregCallbackUri reason a ∈ (step u q).actions := by
  have keep : SameAmf (u.amf a) ((step u q).ue.amf a) →
      (∃ n, (step u q).ue.amf a = some n ∧ n.amfInstanceId = o.amfInstanceId) ∨
        ∃ reason, Action.deregNotify o.deregCallbackUri reason a ∈ (step u q).actions :=
    fun k => .inl (k o h)
  cases q with
  | registerAmf p b r =>
    cases hf : amfRefusal u.data r with
    | some f => exact keep (by simpa [step, ofActions, registerAmf, hf] using SameAmf.refl _)
    | none =>
      by_cases hb : a = b
      · subst hb
        by_cases hi : o.amfInstanceId = r.amfInstanceId
        · refine .inl ⟨{ r with purgeFlag := false }, ?_, hi.symm⟩
          simp [step, ofActions, registerAmf, hf, setAmf_amf]
        · refine .inr ⟨if r.initialRegistration then .ueInitialRegistration
            else .ueRegistrationAreaChange, ?_⟩
          simp [step, ofActions, registerAmf, hf, h, oldAmfNotification, hi]
      · refine keep ?_
        simp only [step, ofActions, registerAmf, hf]
        rw [setAmf_amf_other _ _ _ _ hb]
        exact SameAmf.refl _
  | registerSmf r =>
    refine keep ?_
    simp only [step, ofActions, registerSmf]
    split <;> exact SameAmf.refl _
  | registerSmsf b r =>
    refine keep ?_
    simp only [step, ofReply, registerSmsf]
    split
    · exact SameAmf.refl _
    · simpa [setSmsf_amf] using SameAmf.refl _
  | registerIpSmGw b =>
    refine keep ?_
    simp only [step, ofReply, registerIpSmGw]
    split <;> exact SameAmf.refl _
  | registerNwdaf r =>
    refine keep ?_
    simp only [step, ofReply, registerNwdaf]
    split <;> exact SameAmf.refl _
  | purge b g =>
    refine keep ?_
    simp only [step, ofReply, purge]
    split
    · exact SameAmf.refl _
    · rename_i r hr
      exact sameAmf_setAmf u b a r _ (registeredAmf_ok u b g r hr).1 rfl
  | patchAmf b m p =>
    refine keep ?_
    simp only [step, ofReply, patchAmf]
    split
    · exact SameAmf.refl _
    · rename_i r hr
      exact sameAmf_setAmf u b a r _ (registeredAmf_ok u b m.guami r hr).1 rfl
  | deregisterSmf p i s n =>
    refine keep ?_
    simp only [step, ofActions, deregisterSmf]
    repeat' split
    all_goals exact SameAmf.refl _
  | deleteSmsf b s =>
    refine keep ?_
    simp only [step, ofReply, deleteSmsf]
    repeat' split
    all_goals first
      | exact SameAmf.refl _
      | simpa [setSmsf_amf] using SameAmf.refl _
  | deleteIpSmGw =>
    refine keep ?_
    simp only [step, ofReply, deleteIpSmGw]
    split <;> exact SameAmf.refl _
  | deleteNwdaf i =>
    refine keep ?_
    simp only [step, ofReply, deleteNwdaf]
    split <;> exact SameAmf.refl _
  | hssDeregister d =>
    refine keep ?_
    simp only [step, ofActions, hssAmfDeregistration]
    split
    · exact SameAmf.refl _
    · rename_i r hr
      exact sameAmf_setAmf u .threeGpp a r _ hr rfl
  | updatePei p =>
    refine keep ?_
    simp only [step, ofReply, updatePei]
    split
    · exact SameAmf.refl _
    · rename_i r hr
      exact sameAmf_setAmf u .threeGpp a r _ hr rfl
  | updateRoaming p =>
    refine keep ?_
    cases a <;> exact SameAmf.refl _
  | udrChange b c =>
    refine keep ?_
    simp only [step, onUdrChange]
    split
    · rename_i reason r _ hr
      exact sameAmf_setAmf u b a r _ hr rfl
    · exact SameAmf.refl _
  | cagChange d b =>
    refine keep ?_
    simp only [step, onCagChange]
    refine SameAmf.trans ?_ (cagDeregister_sameAmf _ _ _ _)
    refine SameAmf.trans ?_ (cagDeregister_sameAmf _ _ _ _)
    cases a <;> exact SameAmf.refl _
  | staleResult i l =>
    refine keep ?_
    cases a <;> exact SameAmf.refl _

/-- At most one SMF registration per PDU session. -/
def SmfUnique (u : Ue) : Prop := (u.smf.map (·.pduSessionId)).Nodup

theorem SmfUnique.filter (u : Ue) (p : SmfReg → Bool) (h : SmfUnique u) :
    ((u.smf.filter p).map (·.pduSessionId)).Nodup :=
  List.Nodup.sublist (List.filter_sublist.map _) h

theorem cagDeregister_smf (d : DeregReason) (u : Ue) (a : Access) :
    (cagDeregister d u a).1.smf = u.smf := by
  unfold cagDeregister
  repeat' split
  all_goals first
    | rfl
    | exact setAmf_smf _ _ _

theorem step_smfUnique (u : Ue) (q : Request) (h : SmfUnique u) : SmfUnique (step u q).ue := by
  unfold SmfUnique at h ⊢
  cases q with
  | registerSmf r =>
    simp only [step, ofActions, registerSmf]
    split
    · exact h
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, SmfUnique.filter u _ h⟩
      simp [List.mem_map, List.mem_filter]
  | deregisterSmf p i s n =>
    simp only [step, ofActions, deregisterSmf]
    repeat' split
    all_goals first
      | exact h
      | exact SmfUnique.filter u _ h
  | staleResult i l => exact SmfUnique.filter u _ h
  | registerAmf p a r =>
    simp only [step, ofActions, registerAmf]
    split
    · exact h
    · simpa [setAmf_smf] using h
  | registerSmsf a r =>
    simp only [step, ofReply, registerSmsf]
    split
    · exact h
    · simpa [setSmsf_smf] using h
  | registerIpSmGw b =>
    simp only [step, ofReply, registerIpSmGw]
    split <;> exact h
  | registerNwdaf r =>
    simp only [step, ofReply, registerNwdaf]
    split <;> exact h
  | purge a g =>
    simp only [step, ofReply, purge]
    split
    · exact h
    · simpa [setAmf_smf] using h
  | patchAmf a m b =>
    simp only [step, ofReply, patchAmf]
    split
    · exact h
    · simpa [setAmf_smf] using h
  | deleteSmsf a s =>
    simp only [step, ofReply, deleteSmsf]
    repeat' split
    all_goals first
      | exact h
      | simpa [setSmsf_smf] using h
  | deleteIpSmGw =>
    simp only [step, ofReply, deleteIpSmGw]
    split <;> exact h
  | deleteNwdaf i =>
    simp only [step, ofReply, deleteNwdaf]
    split <;> exact h
  | hssDeregister d =>
    simp only [step, ofActions, hssAmfDeregistration]
    split <;> exact h
  | updatePei p =>
    simp only [step, ofReply, updatePei]
    split <;> exact h
  | updateRoaming p => exact h
  | udrChange a c =>
    simp only [step, onUdrChange]
    split
    · simpa [setAmf_smf] using h
    · exact h
  | cagChange d b =>
    simp only [step, onCagChange, cagDeregister_smf]
    exact h

/-- Whatever the sequence of requests, a PDU session keeps at most one SMF. -/
theorem run_smfUnique (u : Ue) (qs : List Request) (h : SmfUnique u) : SmfUnique (run u qs) := by
  induction qs generalizing u with
  | nil => exact h
  | cons q qs ih => exact ih _ (step_smfUnique u q h)

end FiveGLean.TS29503.Uecm
