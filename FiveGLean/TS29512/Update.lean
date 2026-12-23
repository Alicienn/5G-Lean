/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.CreatePolicy
import FiveGLean.TS29512.UpdateNotify

/-!
# TS 29.512 clauses 4.2.4.2 to 4.2.4.5: the Update operation

The SMF reports met policy control request triggers; the PCF answers with the
updated policies or rejects the request.
-/

namespace FiveGLean.TS29512

/-- What the SMF knows when triggers are met. Fields are filled when applicable. -/
structure SmfChange where
  accessType : Option AccessType := none
  ratType : Option String := none
  ipv4Address : Option String := none
  ipv6Prefixes : List String := []
  relIpv4Address : Option String := none
  relIpv6Prefixes : List String := []
  ueMac : Option String := none
  relUeMac : Option String := none
  refQosIndication : Option Bool := none
  accNetChIds : List AccNetChId := []
  threeGppPsDataOffStatus : Option Bool := none
  ueTimeZone : Option String := none
  udmSessAmbr : Option Ambr := none
  dnAaaSessAmbr : Option Ambr := none
  sscMode : Option Nat := none
  ueReqDnn : Option String := none
  dnn : Option String := none
  ueReqPduSessionType : Option PduSessionType := none
  pduSessionType : Option PduSessionType := none
  hrSbo : Option Bool := none
  n3gDevInfos : List String := []
  ipDomain : Option String := none
  /-- URSP rule enforcement information given by the UE. -/
  urspEnfInfo : Option String := none
  /-- Whether the SSC mode and requested DNN and type were already provided. -/
  urspProvided : Bool := false

/-- The "SmPolicyUpdateContextData" data structure, common attributes. -/
structure SmPolicyUpdateContextData where
  repPolicyCtrlReqTriggers : List String := []
  accessType : Option AccessType := none
  ratType : Option String := none
  ipv4Address : Option String := none
  ipv6AddressPrefix : Option String := none
  addIpv6AddrPrefixes : Option String := none
  multiIpv6Prefixes : List String := []
  relIpv4Address : Option String := none
  relIpv6AddressPrefix : Option String := none
  addRelIpv6AddrPrefixes : Option String := none
  multiRelIpv6Prefixes : List String := []
  ueMac : Option String := none
  relUeMac : Option String := none
  refQosIndication : Option Bool := none
  accNetChIds : List AccNetChId := []
  threeGppPsDataOffStatus : Option Bool := none
  ueTimeZone : Option String := none
  subsSessAmbr : Option Ambr := none
  sscMode : Option Nat := none
  ueReqDnn : Option String := none
  ueReqPduSessionType : Option PduSessionType := none
  hrsboInd : Option Bool := none
  n3gDevInfos : List String := []
  ipDomain : Option String := none
  subsDefQos : Option DefaultQos := none
  vplmnQos : Option (Option Ambr × Option DefaultQos) := none
  vplmnQosNotApp : Bool := false
  urspEnfInfo : Option String := none
  /-- Trace data: `some none` is the Null value that deactivates the trace. -/
  traceReq : Option (Option String) := none
  uePolCont : Option String := none
  uePolFailReport : Option String := none
  deriving DecidableEq, Repr

/-- `traceReq` is sent when the trace is activated, modified or deactivated: the complete new
trace data, or Null. -/
@[req "REQ-29512-5.6.2.19-007" "REQ-29512-5.6.2.19-008" "REQ-29512-5.6.2.19-009"]
def traceReqFor (old new : Option String) : Option (Option String) :=
  if old == new then none else some new

theorem traceReqFor_deactivate (t : String) : traceReqFor (some t) none = some none := by
  simp [traceReqFor]

/-- The IPv6 prefix attributes: the first prefix, then one additional prefix
with "MultiIpv6AddrPrefix" or all the others with "UnlimitedMultiIpv6Prefix". -/
def splitPrefixes (f : Features) (l : List String) :
    Option String × Option String × List String :=
  if f.has "UnlimitedMultiIpv6Prefix" then (l.head?, none, l.drop 1)
  else if f.has "MultiIpv6AddrPrefix" then (l.head?, l[1]?, [])
  else (l.head?, none, [])

/-- Whether the URSP related attributes accompany the request: enforcement
information is reported with "URSPEnforcement" and they were not yet provided. -/
def urspDue (f : Features) (c : SmfChange) : Bool :=
  f.has "URSPEnforcement" && c.urspEnfInfo.isSome && !c.urspProvided

/-- Content of the Update request for the met triggers. -/
@[req "REQ-29512-4.2.4.2-001" "REQ-29512-4.2.4.2-002" "REQ-29512-4.2.4.2-003"]
def buildUpdate (f : Features) (triggers : List String) (c : SmfChange) :
    Option SmPolicyUpdateContextData :=
  if triggers.isEmpty then none
  else
    let add := splitPrefixes f c.ipv6Prefixes
    let rel := splitPrefixes f c.relIpv6Prefixes
    some
      { repPolicyCtrlReqTriggers := triggers
        accessType := c.accessType
        ratType := c.ratType
        ipv4Address := c.ipv4Address
        ipv6AddressPrefix := add.1
        addIpv6AddrPrefixes := add.2.1
        multiIpv6Prefixes := add.2.2
        relIpv4Address := c.relIpv4Address
        relIpv6AddressPrefix := rel.1
        addRelIpv6AddrPrefixes := rel.2.1
        multiRelIpv6Prefixes := rel.2.2
        ueMac := c.ueMac
        relUeMac := c.relUeMac
        refQosIndication := c.refQosIndication
        accNetChIds := c.accNetChIds
        threeGppPsDataOffStatus := if f.has "3GPP-PS-Data-Off" then c.threeGppPsDataOffStatus else none
        ueTimeZone := c.ueTimeZone
        subsSessAmbr :=
          if f.has "DN-Authorization" then c.dnAaaSessAmbr.or c.udmSessAmbr
          else c.udmSessAmbr
        urspEnfInfo := if f.has "URSPEnforcement" then c.urspEnfInfo else none
        sscMode := if urspDue f c then c.sscMode else none
        ueReqDnn := if urspDue f c && c.ueReqDnn != c.dnn then c.ueReqDnn else none
        ueReqPduSessionType :=
          if urspDue f c && c.ueReqPduSessionType != c.pduSessionType then c.ueReqPduSessionType
          else none
        hrsboInd := if f.has "HR-SBO" then c.hrSbo else none
        n3gDevInfos := if f.has "Non3gppDevice" then c.n3gDevInfos else []
        ipDomain := c.ipDomain }

/-- A sent request carries the met triggers. -/
theorem buildUpdate_triggers {f t c u} (h : buildUpdate f t c = some u) :
    u.repPolicyCtrlReqTriggers = t := by
  unfold buildUpdate at h
  split at h
  · simp at h
  · cases h; rfl

section
variable {f : Features} {t : List String} {c : SmfChange} {u : SmPolicyUpdateContextData}
  (h : buildUpdate f t c = some u)
include h

@[req "REQ-29512-4.2.4.2-004" "REQ-29512-4.2.4.2-005" "REQ-29512-4.2.4.2-006"
  "REQ-29512-4.2.4.2-009"]
theorem buildUpdate_access :
    u.accessType = c.accessType ∧ u.ratType = c.ratType ∧ u.ipv4Address = c.ipv4Address ∧
    u.relIpv4Address = c.relIpv4Address := by
  unfold buildUpdate at h
  split at h
  · simp at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29512-4.2.4.2-012" "REQ-29512-4.2.4.2-013" "REQ-29512-4.2.4.2-014"
  "REQ-29512-4.2.4.2-015"]
theorem buildUpdate_ue :
    u.ueMac = c.ueMac ∧ u.relUeMac = c.relUeMac ∧ u.refQosIndication = c.refQosIndication ∧
    u.accNetChIds = c.accNetChIds := by
  unfold buildUpdate at h
  split at h
  · simp at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29512-4.2.4.2-017" "REQ-29512-4.2.4.2-022"]
theorem buildUpdate_zone : u.ueTimeZone = c.ueTimeZone ∧ u.ipDomain = c.ipDomain := by
  unfold buildUpdate at h
  split at h
  · simp at h
  · cases h; exact ⟨rfl, rfl⟩

end

@[req "REQ-29512-4.2.4.2-007" "REQ-29512-4.2.4.2-008" "REQ-29512-4.2.4.2-010"
  "REQ-29512-4.2.4.2-011"]
theorem splitPrefixes_unlimited (f : Features) (l : List String)
    (h : f.has "UnlimitedMultiIpv6Prefix" = true) :
    splitPrefixes f l = (l.head?, none, l.drop 1) := by simp [splitPrefixes, h]

/-- The optional attributes that depend on a feature are absent without it. -/
@[req "REQ-29512-4.2.4.2-016" "REQ-29512-4.2.4.2-018" "REQ-29512-4.2.4.2-020"
  "REQ-29512-4.2.4.2-021"]
theorem buildUpdate_featureGated {t c u}
    (h : buildUpdate [] t c = some u) :
    u.threeGppPsDataOffStatus = none ∧ u.subsSessAmbr = c.udmSessAmbr ∧ u.hrsboInd = none ∧
    u.n3gDevInfos = [] := by
  unfold buildUpdate at h
  split at h
  · simp at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The URSP related attributes, when they differ from the selected values. -/
@[req "REQ-29512-4.2.4.2-019"]
theorem buildUpdate_ursp {f t c u} (h : buildUpdate f t c = some u)
    (hu : urspDue f c = true) (hd : c.ueReqDnn ≠ c.dnn) :
    u.sscMode = c.sscMode ∧ u.ueReqDnn = c.ueReqDnn := by
  unfold buildUpdate at h
  split at h
  · simp at h
  · cases h; simp [hu, hd]

/-! ## The answer of the PCF -/

/-- Errors of the Update operation. -/
inductive UpdateError where
  | errorInitialParameters | errorTriggerEvent | errorConflictingRequest
  | errorTrafficMappingInfoRejected | policyContextDenied | n3gDevIdUnavailable
  deriving DecidableEq, Repr

def UpdateError.status : UpdateError → Nat
  | .errorInitialParameters | .errorTriggerEvent => 400
  | _ => 403

def UpdateError.cause : UpdateError → String
  | .errorInitialParameters => "ERROR_INITIAL_PARAMETERS"
  | .errorTriggerEvent => "ERROR_TRIGGER_EVENT"
  | .errorConflictingRequest => "ERROR_CONFLICTING_REQUEST"
  | .errorTrafficMappingInfoRejected => "ERROR_TRAFFIC_MAPPING_INFO_REJECTED"
  | .policyContextDenied => "POLICY_CONTEXT_DENIED"
  | .n3gDevIdUnavailable => "N3G_DEV_ID_UNAVAILABLE"

/-- Response to the Update request. A rejection carries no policy decision. -/
inductive UpdateReply where
  | ok (decision : SmPolicyDecision)
  | rejected (error : UpdateError)
  | redirect (location : String)
  deriving DecidableEq, Repr

def UpdateReply.status : UpdateReply → Nat
  | .ok _ => 200
  | .rejected e => e.status
  | .redirect _ => 307

/-- The PCF rules that rejections and provisioning never share a message. -/
@[req "REQ-29512-4.2.4.2-034" "REQ-29512-4.2.4.17-040"]
def UpdateReply.decision : UpdateReply → Option SmPolicyDecision
  | .ok d => some d
  | _ => none

theorem UpdateReply.rejected_no_rules (e : UpdateError) :
    (UpdateReply.rejected e).decision = none := rfl

/-- Operator choices that the PCF may or must apply to an Update request. -/
structure UpdateChecks where
  /-- Information is missing to take a decision. -/
  incomplete : Bool := false
  /-- A reported trigger contradicts the previous information, such as a RAT
  change to the same RAT. -/
  incoherent : Bool := false
  /-- Packet filters covered by rules being provisioned. -/
  conflicting : Bool := false
  /-- Traffic mapping filters that the PCF does not accept. -/
  rejectedFilters : Bool := false

/-- A RAT type change report naming the previous RAT is incoherent. -/
@[req "REQ-29512-4.2.4.2-030"]
def incoherentRatReport (triggers : List String) (previous reported : Option String) : Bool :=
  triggers.contains "RAT_TY_CH" && previous == reported && reported.isSome

/-- Processing of an Update request: the errors first, otherwise 200 with the
updated policies. -/
@[req "REQ-29512-4.2.4.2-023" "REQ-29512-4.2.4.2-024" "REQ-29512-4.2.4.2-029"
  "REQ-29512-4.2.4.2-032"]
def pcfUpdate (checks : UpdateChecks) (decide : SmPolicyUpdateContextData → SmPolicyDecision)
    (u : SmPolicyUpdateContextData) : UpdateReply :=
  if checks.rejectedFilters then .rejected .errorTrafficMappingInfoRejected
  else if checks.conflicting then .rejected .errorConflictingRequest
  else if checks.incoherent then .rejected .errorTriggerEvent
  else if checks.incomplete then .rejected .errorInitialParameters
  else .ok (decide u)

/-- Redirection and other processing errors. -/
@[req "REQ-29512-4.2.4.2-027" "REQ-29512-4.2.4.2-028" "REQ-29512-4.2.4.2-031"]
def pcfUpdateEnvelope (f : Features) (redirectTo : Option String) (reply : UpdateReply) :
    UpdateReply :=
  match redirectTo, f.has "ES3XX" with
  | some uri, true => .redirect uri
  | _, _ => reply

/-- On a rejection the SMF rejects the PDU session modification it initiated. -/
@[req "REQ-29512-4.2.4.2-033" "REQ-29512-4.2.4.17-039"]
def smfRejectsModification : UpdateReply → Bool
  | .rejected e => e != .errorConflictingRequest
  | _ => false

/-- NWDAF instances of a new list may be selected. -/
@[req "REQ-29512-4.2.4.2-025"]
def reselectNwdaf (current new : List String) (select : Bool) : List String :=
  if select && !new.isEmpty then new else current

/-- With "HR-SBO" and received HR-SBO information, the PCF may give the VPLMN
specific offloading policy. -/
@[req "REQ-29512-4.2.4.2-026"]
def addUpdateOffload (f : Features) (received : Bool) (infos : List String)
    (dlAmbr : Option Nat) (d : SmPolicyDecision) : SmPolicyDecision :=
  if f.has "HR-SBO" && received then
    { d with vplmnOffloadInfos := infos, vplmnDlAmbr := dlAmbr }
  else d

/-! ## Revalidation (4.2.4.3) -/

/-- The SMF revalidation state. -/
structure SmfRevalidationState where
  disabled : Bool := false
  timer : Option Nat := none
  deriving DecidableEq, Repr

/-- The request sent before the revalidation time carries "RE_TIMEOUT", and the
timer stops once it is sent. -/
@[req "REQ-29512-4.2.4.3-001" "REQ-29512-4.2.4.3-002" "REQ-29512-4.2.4.3-003"]
def smfRevalidationRequest (now margin : Nat) (s : SmfRevalidationState) :
    SmfRevalidationState × Option SmPolicyUpdateContextData :=
  match s.timer with
  | some t =>
    if now < t ∧ t ≤ now + margin + 1 then
      ({ s with timer := none },
       some { repPolicyCtrlReqTriggers := ["RE_TIMEOUT"] })
    else (s, none)
  | none => (s, none)

/-- The PCF gives a new revalidation time, or disables revalidation by removing
the "RE_TIMEOUT" trigger. -/
@[req "REQ-29512-4.2.4.3-004" "REQ-29512-4.2.4.3-006"]
def pcfRevalidation (time : Option Nat) (disable : Bool) (d : SmPolicyDecision) :
    SmPolicyDecision :=
  if disable then
    { d with policyCtrlReqTriggers := d.policyCtrlReqTriggers.filter (· != "RE_TIMEOUT") }
  else { d with revalidationTime := time }

/-- The SMF starts the timer from a received time unless revalidation is
disabled, in which case it ignores any received value. -/
@[req "REQ-29512-4.2.4.3-005" "REQ-29512-4.2.4.3-007"]
def smfRevalidationResponse (removedTrigger : Bool) (d : SmPolicyDecision)
    (s : SmfRevalidationState) : SmfRevalidationState :=
  let disabled := removedTrigger || s.disabled && !d.policyCtrlReqTriggers.contains "RE_TIMEOUT"
  if disabled then { disabled := true, timer := none }
  else { disabled := false, timer := d.revalidationTime.or s.timer }

theorem smfRevalidationResponse_disabled {d s} :
    (smfRevalidationResponse true d s).timer = none := by
  simp [smfRevalidationResponse]

/-! ## Session-AMBR and default QoS (4.2.4.4, 4.2.4.5) -/

/-- Changes of the VPLMN constraints. -/
inductive VplmnChange where
  | newConstraints (ambr : Option Ambr) (qos : Option DefaultQos)
  | notApplicable
  deriving DecidableEq, Repr

/-- A Session-AMBR change is reported with "SE_AMBR_CH"; the DN-AAA value keeps
precedence over a change of the subscribed one. -/
@[req "REQ-29512-4.2.4.4-001" "REQ-29512-4.2.4.4-002"]
def sessAmbrReport (f : Features) (udm dnAaa : Option Ambr) : SmPolicyUpdateContextData :=
  { repPolicyCtrlReqTriggers := ["SE_AMBR_CH"]
    subsSessAmbr := if f.has "DN-Authorization" then dnAaa.or udm else udm }

/-- Report of a change of the VPLMN constraints, or of their end. -/
@[req "REQ-29512-4.2.4.4-003" "REQ-29512-4.2.4.4-004" "REQ-29512-4.2.4.5-002"
  "REQ-29512-4.2.4.5-003"]
def vplmnReport (f : Features) (c : VplmnChange) : Option SmPolicyUpdateContextData :=
  if !f.has "VPLMN-QoS-Control" then none
  else match c with
    | .newConstraints a q =>
      some { repPolicyCtrlReqTriggers := ["VPLMN_QOS_CH"], vplmnQos := some (a, q) }
    | .notApplicable =>
      some { repPolicyCtrlReqTriggers := ["VPLMN_QOS_CH"], vplmnQosNotApp := true }

/-- A change of subscribed default QoS is reported with "DEF_QOS_CH". -/
@[req "REQ-29512-4.2.4.5-001"]
def defQosReport (q : DefaultQos) : SmPolicyUpdateContextData :=
  { repPolicyCtrlReqTriggers := ["DEF_QOS_CH"], subsDefQos := some q }

/-- The PCF authorizes within the VPLMN constraint and provisions the result. A
new constraint re-authorizes the last subscribed values ("known"), and its end
lifts the constraint. -/
@[req "REQ-29512-4.2.4.4-005" "REQ-29512-4.2.4.5-004"]
def updateSessionQos (p : SessionPolicy) (f : Features)
    (vplmn : Option (Option Ambr × Option DefaultQos))
    (known : Option Ambr × Option DefaultQos)
    (u : SmPolicyUpdateContextData) : SmPolicyDecision :=
  let limit := if u.vplmnQosNotApp then none else u.vplmnQos.or vplmn
  let changed := u.vplmnQos.isSome || u.vplmnQosNotApp
  let ambr := u.subsSessAmbr.or (if changed then known.1 else none)
  let defQos := u.subsDefQos.or (if changed then known.2 else none)
  { sessAmbr := ambr.map (authorizeSessAmbr p (limit.bind (·.1)))
    authDefQos := defQos.map (authorizeDefQos p f (limit.bind (·.2))) }

/-- The SMF enforces the authorized values towards access network, UE and UPF;
the authorized default QoS may replace the subscribed one. -/
@[req "REQ-29512-4.2.4.4-006" "REQ-29512-4.2.4.5-005" "REQ-29512-4.2.4.5-006"]
def smfEnforceUpdate (subscribed : Option DefaultQos) (d : SmPolicyDecision) :
    List (EnforcementTarget × Ambr) × (Option DefaultQos × List (EnforcementTarget × DefaultQos)) :=
  (smfEnforceAmbr d, smfEnforceDefQos subscribed d)

end FiveGLean.TS29512
