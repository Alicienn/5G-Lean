/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 6.1.1.3 and 6.1.1.5: policy decisions from analytics and URSP awareness

The analytics the PCF subscribes to, with the targets and filters each subscription may
carry, and the policy actions a finding leads to. The event names are those of the NWDAF
services of TS 29.520 (`FiveGLean.TS29520`).
-/

namespace FiveGLean.TS23503.Analytics

open FiveGLean.Spec

/-- The analytics the PCF uses for policy decisions. -/
inductive Id where
  | loadLevel | serviceExperience | networkPerformance | abnormalBehaviour | ueMobility
  | ueCommunication | userDataCongestion | dispersion | wlanPerformance | smCongestion
  | dnPerformance | redundantTransmission | qosPolicyAssist | pduSessionTraffic
  deriving DecidableEq, Repr

/-- The event name of an analytics at the NWDAF. -/
def Id.wire : Id → String
  | .loadLevel => "SLICE_LOAD_LEVEL"
  | .serviceExperience => "SERVICE_EXPERIENCE"
  | .networkPerformance => "NETWORK_PERFORMANCE"
  | .abnormalBehaviour => "ABNORMAL_BEHAVIOUR"
  | .ueMobility => "UE_MOBILITY"
  | .ueCommunication => "UE_COMMUNICATION"
  | .userDataCongestion => "USER_DATA_CONGESTION"
  | .dispersion => "DISPERSION"
  | .wlanPerformance => "WLAN_PERFORMANCE"
  | .smCongestion => "SM_CONGESTION"
  | .dnPerformance => "DN_PERFORMANCE"
  | .redundantTransmission => "RED_TRANS_EXP"
  | .qosPolicyAssist => "QOS_POLICY_ASSIST"
  | .pduSessionTraffic => "PDU_SESSION_TRAFFIC"

/-- Distinct analytics have distinct names. -/
theorem Id.wire_injective : ∀ a b : Id, a.wire = b.wire → a = b := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [Id.wire] at h)

/-- Who the analytics is about. -/
inductive Target where
  | supi | internalGroup | anyUe
  deriving DecidableEq, Repr

/-- The filter fields of a subscription. -/
inductive Filter where
  | snssai | dnn | areaOfInterest | applicationId | ratType | frequency | pduSessionType
  | sscMode | accessType | loadThreshold | experienceThreshold | exceptionIds | threshold
  | maxApplications | taList | cells | topHeavyUsers | ssid | bssid | qosParameterSets
  | requestedQoe | analyticsSubsets
  deriving DecidableEq, Repr

/-- The shape of a subscription: the targets it may name, the filters it must carry and the
ones it may carry, and whether the confidence or the validity of the answer is provided. -/
structure Shape where
  id : Id
  targets : List Target
  required : List Filter := []
  optional : List Filter := []
  confidence : Bool := false
  validity : Bool := false
  deriving Repr

/-- Whether a subscription conforms to a shape. -/
def Shape.accepts (s : Shape) (t : Target) (fs : List Filter) : Bool :=
  s.targets.contains t && s.required.all fs.contains &&
    fs.all fun f => s.required.contains f || s.optional.contains f

/-- Load level of a network slice: S-NSSAI and a load level threshold, the PCF being told
when it is reached. -/
@[req "REQ-23503-6.1.1.3-005" "REQ-23503-6.1.1.3-006"]
def loadLevel : Shape :=
  { id := .loadLevel, targets := [.anyUe], required := [.snssai, .loadThreshold] }

/-- Service experience of applications, with spatial and time validity and confidence. -/
@[req "REQ-23503-6.1.1.3-007" "REQ-23503-6.1.1.3-008"]
def serviceExperience : Shape :=
  { id := .serviceExperience, targets := [.supi, .internalGroup, .anyUe],
    required := [.applicationId, .experienceThreshold],
    optional := [.ratType, .frequency, .snssai, .dnn, .pduSessionType, .sscMode, .accessType],
    confidence := true, validity := true }

/-- Network performance of a group in an area of interest, with its confidence. -/
@[req "REQ-23503-6.1.1.3-009" "REQ-23503-6.1.1.3-010"]
def networkPerformance : Shape :=
  { id := .networkPerformance, targets := [.internalGroup], required := [.areaOfInterest],
    confidence := true }

/-- Abnormal behaviour, by expected analytics type or exception identifiers. -/
@[req "REQ-23503-6.1.1.3-011"]
def abnormalBehaviour : Shape :=
  { id := .abnormalBehaviour, targets := [.supi, .internalGroup, .anyUe],
    required := [.exceptionIds], optional := [.threshold] }

/-- UE mobility, optionally restricted to areas of interest. -/
@[req "REQ-23503-6.1.1.3-012"]
def ueMobility : Shape :=
  { id := .ueMobility, targets := [.supi, .internalGroup], optional := [.areaOfInterest] }

/-- UE communication, optionally for applications, with its confidence. -/
@[req "REQ-23503-6.1.1.3-013" "REQ-23503-6.1.1.3-014"]
def ueCommunication : Shape :=
  { id := .ueCommunication, targets := [.supi, .internalGroup], optional := [.applicationId],
    confidence := true }

/-- User data congestion for a UE with the applications contributing most. -/
@[req "REQ-23503-6.1.1.3-015"]
def userDataCongestion : Shape :=
  { id := .userDataCongestion, targets := [.supi],
    optional := [.areaOfInterest, .threshold, .maxApplications] }

/-- Which quantity a dispersion analysis is about. -/
inductive DispersionType where
  | dataVolume | transactions
  deriving DecidableEq, Repr

/-- Data or transaction dispersion. -/
@[req "REQ-23503-6.1.1.3-016" "REQ-23503-6.1.1.3-017"]
def dispersion : Shape :=
  { id := .dispersion, targets := [.supi, .internalGroup, .anyUe],
    optional := [.taList, .areaOfInterest, .cells, .snssai, .topHeavyUsers] }

/-- From the data volume dispersion of a slice over a duration, for any UE, the average data
rate of the slice. -/
@[req "REQ-23503-6.1.1.3-018"]
def averageSliceRate (volumeBytes durationSeconds : Nat) : Nat :=
  8 * volumeBytes / durationSeconds

theorem averageSliceRate_le (v d : Nat) : averageSliceRate v d * d ≤ 8 * v := by
  unfold averageSliceRate
  exact Nat.div_mul_le_self ..

/-- WLAN performance in an area, or of SSIDs or BSSIDs, with its confidence. -/
@[req "REQ-23503-6.1.1.3-019" "REQ-23503-6.1.1.3-020"]
def wlanPerformance : Shape :=
  { id := .wlanPerformance, targets := [.supi, .internalGroup, .anyUe],
    optional := [.areaOfInterest, .ssid, .bssid], confidence := true }

/-- Session management congestion control experience of a UE. -/
@[req "REQ-23503-6.1.1.3-021"]
def smCongestion : Shape :=
  { id := .smCongestion, targets := [.supi], optional := [.dnn, .snssai] }

/-- DN performance, optionally for applications, with its confidence. -/
@[req "REQ-23503-6.1.1.3-022" "REQ-23503-6.1.1.3-023"]
def dnPerformance : Shape :=
  { id := .dnPerformance, targets := [.supi, .internalGroup, .anyUe],
    optional := [.applicationId], confidence := true }

/-- Redundant transmission experience. -/
@[req "REQ-23503-6.1.1.3-024"]
def redundantTransmission : Shape :=
  { id := .redundantTransmission, targets := [.supi, .internalGroup, .anyUe],
    optional := [.areaOfInterest, .dnn, .snssai] }

/-- QoS and policy assistance, for QoS parameter sets of an application or SDF template. -/
@[req "REQ-23503-6.1.1.3-025"]
def qosPolicyAssist : Shape :=
  { id := .qosPolicyAssist, targets := [.supi, .internalGroup, .anyUe],
    required := [.qosParameterSets, .applicationId],
    optional := [.requestedQoe, .dnn, .areaOfInterest, .snssai, .ratType, .frequency,
      .analyticsSubsets] }

/-- PDU session traffic analytics, to check traffic against the provisioned URSP rules. -/
@[req "REQ-23503-6.1.1.5.3-001"]
def pduSessionTraffic : Shape :=
  { id := .pduSessionTraffic, targets := [.supi] }

/-- All shapes. -/
def shapes : List Shape :=
  [loadLevel, serviceExperience, networkPerformance, abnormalBehaviour, ueMobility,
    ueCommunication, userDataCongestion, dispersion, wlanPerformance, smCongestion,
    dnPerformance, redundantTransmission, qosPolicyAssist, pduSessionTraffic]

/-- Every analytics has exactly one shape. -/
theorem shapes_ids : shapes.map (·.id) =
    [.loadLevel, .serviceExperience, .networkPerformance, .abnormalBehaviour, .ueMobility,
     .ueCommunication, .userDataCongestion, .dispersion, .wlanPerformance, .smCongestion,
     .dnPerformance, .redundantTransmission, .qosPolicyAssist, .pduSessionTraffic] := rfl

#guard serviceExperience.accepts .anyUe [.applicationId, .experienceThreshold, .dnn]
#guard !serviceExperience.accepts .anyUe [.dnn]
#guard !networkPerformance.accepts .supi [.areaOfInterest]

/-! ## Reaching the NWDAF -/

/-- The NWDAF instances reported by the AMF or SMF with the analytics they consume. -/
structure NwdafInfo where
  instanceId : String
  analytics : List Id
  deriving DecidableEq, Repr

/-- The PCF subscribes at a reported instance serving the analytics, else discovers one; the
request goes directly or through the DCCF, with the same analytics information. -/
@[req "REQ-23503-6.1.1.3-001" "REQ-23503-6.1.1.3-002" "REQ-23503-6.1.1.3-003"
  "REQ-23503-6.1.1.3-004"]
def chooseNwdaf (reported : List NwdafInfo) (discovered : Option String) (a : Id)
    (dccf : Bool) : Option (String × Bool) :=
  (((reported.find? fun n => n.analytics.contains a).map (·.instanceId)).or discovered).map
    (·, dccf)

theorem chooseNwdaf_reported {reported d a dccf n} (h : chooseNwdaf reported none a dccf = some n)
    (_hd : d = (none : Option String)) : ∃ x ∈ reported, x.instanceId = n.1 ∧ a ∈ x.analytics := by
  unfold chooseNwdaf at h
  cases hf : reported.find? (fun x => x.analytics.contains a) with
  | none =>
    rw [hf] at h
    simp at h
  | some x =>
    simp only [hf, Option.map_some, Option.or_none, Option.some.injEq] at h
    subst h
    exact ⟨x, List.mem_of_find?_eq_some hf, rfl, by simpa using List.find?_some hf⟩

/-- What can make the PCF consider subscribing to analytics. -/
@[req "REQ-23503-6.1.1.3-026" "REQ-23503-6.1.1.3-027" "REQ-23503-6.1.1.3-028"
  "REQ-23503-6.1.1.3-029"]
inductive Trigger where
  | afNefRequest | amAssociation | ueAssociation | smAssociation
  | subscriptionChange | analyticsReceived | bdtRequest | pdtqRequest
  deriving DecidableEq, Repr

/-- The triggers listed for subscribing. -/
@[req "REQ-23503-6.1.1.3-030" "REQ-23503-6.1.1.3-031" "REQ-23503-6.1.1.3-032"]
def listedTriggers : List Trigger :=
  [.afNefRequest, .amAssociation, .ueAssociation, .smAssociation, .subscriptionChange,
    .analyticsReceived]

/-- The PCF checks its operator policy when a trigger happens, and subscribes to what the
policy asks for; the policy is implementation dependent. -/
@[req "REQ-23503-6.1.1.3-033" "REQ-23503-6.1.1.3-034" "REQ-23503-6.1.1.3-038"]
def onTrigger (policy : Trigger → List Id) (t : Trigger) : List (Id × Trigger) :=
  (policy t).map (·, t)

theorem onTrigger_nothing (t : Trigger) : onTrigger (fun _ => []) t = [] := rfl

/-- The analytics that a background data transfer request, and a planned data transfer with
QoS request, call for: the latter has to. -/
@[req "REQ-23503-6.1.1.3-035" "REQ-23503-6.1.1.3-036"]
def transferAnalytics : Trigger → List Id
  | .bdtRequest => [.networkPerformance]
  | .pdtqRequest => [.networkPerformance, .dnPerformance]
  | _ => []

theorem pdtq_requires_analytics : transferAnalytics .pdtqRequest ≠ [] := by decide

/-- The analytics a policy may need after an association event or a subscription change. -/
@[req "REQ-23503-6.1.1.3-037"]
def associationAnalytics : List Id :=
  [.abnormalBehaviour, .ueMobility, .ueCommunication, .smCongestion, .dnPerformance,
    .userDataCongestion]

/-- The policy domains that use analytics. -/
@[req "REQ-23503-6.1.1.3-039" "REQ-23503-6.1.1.3-055"]
inductive Domain where
  | sessionManagement | nonSessionManagement | networkSlice
  deriving DecidableEq, Repr

/-- Roaming: the H-PCF may use the analytics of the V-NWDAF, service experience or load
level of the VPLMN, to update the slice selection policy. -/
@[req "REQ-23503-6.1.1.3-040" "REQ-23503-6.1.1.3-041" "REQ-23503-6.1.1.3-042"]
def vplmnAnalytics : List Id := [.serviceExperience, .loadLevel]

/-- With load level congestion information at the AM policy association the PCF may ask for
the load of the allowed slices and check whether the RFSP index has to change. -/
@[req "REQ-23503-6.1.1.3-043" "REQ-23503-6.1.1.3-044"]
def rfspAfterLoad (current alternative : Nat) (loadHigh policyAllows : Bool) : Nat :=
  if loadHigh && policyAllows then alternative else current

theorem rfspAfterLoad_unchanged (c a : Nat) (p : Bool) : rfspAfterLoad c a false p = c := rfl

/-! ## What a finding leads to -/

/-- A policy action the PCF may take on a finding. -/
inductive Action where
  | updateAuthorizedQos (app : String)
  | negotiateBdt | negotiatePdtq
  | serviceAreaRestriction
  | terminatePduSession | gateFlow | police
  | storeRestrictedStatus | removeRestrictedStatus
  | updateWlansp | smPolicyModification
  | setRfspIndex
  | ursp (rule : String)
  | sliceUnavailable | sliceAvailable
  | amPolicyModification | requestAnalytics (a : Id)
  | adjustUrspFields
  deriving DecidableEq, Repr

/-- The exceptions of abnormal behaviour analytics used for policy. -/
inductive Exception_ where
  | unexpectedLocation | ddos | tooFrequentAccess | wrongDestination | largeRateFlows
  deriving DecidableEq, Repr

/-- Actions on abnormal behaviour: area restrictions, termination, gating and policing. -/
@[req "REQ-23503-6.1.1.3-049"]
def onException : Exception_ → Action
  | .unexpectedLocation => .serviceAreaRestriction
  | .ddos | .tooFrequentAccess => .terminatePduSession
  | .wrongDestination => .gateFlow
  | .largeRateFlows => .police

/-- The data sets of the UDR in which a restricted status may be stored. -/
inductive PolicyDataSubset where
  | ueContext | accessAndMobility | pduSession
  deriving DecidableEq, Repr

/-- The PCF may store a restricted status of a subscriber when the operator policy asks for
it, and remove it again when, for example, the UE has left the restricted area. -/
@[req "REQ-23503-6.1.1.3-050" "REQ-23503-6.1.1.3-051"]
def setRestricted (stored : List PolicyDataSubset) (s : PolicyDataSubset) (restricted : Bool) :
    List PolicyDataSubset :=
  let rest := stored.filter (· != s)
  if restricted then s :: rest else rest

theorem setRestricted_removes (l : List PolicyDataSubset) (s : PolicyDataSubset) :
    s ∉ setRestricted l s false := by
  simp [setRestricted]

theorem setRestricted_stores (l : List PolicyDataSubset) (s : PolicyDataSubset) :
    s ∈ setRestricted l s true := by
  simp [setRestricted]

/-- Service experience of an application can change its 5QI, authorized QoS. -/
@[req "REQ-23503-6.1.1.3-045"]
def onServiceExperience (app : String) (slaMet : Bool) : List Action :=
  if slaMet then [] else [.updateAuthorizedQos app]

/-- Network performance and DN performance feed the data transfer policies negotiated with
the application service provider. -/
@[req "REQ-23503-6.1.1.3-046" "REQ-23503-6.1.1.3-047"]
def onTransferAnalytics (a : Id) : Option Action :=
  match a with
  | .networkPerformance => some .negotiateBdt
  | .dnPerformance => some .negotiatePdtq
  | _ => none

/-- UE mobility may adjust the service area restriction. -/
@[req "REQ-23503-6.1.1.3-048"]
def onMobility (predictedAreas allowed : List Nat) : List Nat :=
  allowed ++ predictedAreas.filter (!allowed.contains ·)

theorem onMobility_keeps (p a : List Nat) : ∀ x ∈ a, x ∈ onMobility p a := by
  intro x hx
  exact List.mem_append_left _ hx

/-- WLAN performance may update the WLAN selection policy. -/
@[req "REQ-23503-6.1.1.3-052"]
def onWlanPerformance : List Action := [.updateWlansp]

/-- User data congestion: policy updates in the SMF for the sessions of the applications
contributing most, and further dispersion analytics of the heavy users. -/
@[req "REQ-23503-6.1.1.3-053" "REQ-23503-6.1.1.3-070"]
def onCongestion (apps : List String) : List Action :=
  .smPolicyModification :: .requestAnalytics .dispersion :: apps.map (fun _ => .police)

/-- Service experience for an application on any RAT type may determine the RFSP index for
running it. -/
@[req "REQ-23503-6.1.1.3-054"]
def rfspForApplication (table : List (String × Nat)) (app : String) (current : Nat) : Nat :=
  (table.lookup app).getD current

/-- Load level of slices: priority to the least loaded one for an application, and an
S-NSSAI marked unavailable with an alternative above a threshold, available again below. -/
@[req "REQ-23503-6.1.1.3-056"]
def leastLoaded (slices : List (String × Nat)) : Option String :=
  (slices.foldl (fun best s => match best with
    | none => some s
    | some b => if s.2 < b.2 then some s else some b) none).map (·.1)

/-- The availability of an S-NSSAI as the PCF tells the AMF. -/
structure SliceStatus where
  available : Bool
  alternative : Option String := none
  deriving DecidableEq, Repr

/-- The load level thresholds: at or above the high one the slice is unavailable and the
alternative is used, below the low one it is available again. -/
@[req "REQ-23503-6.1.1.3-057" "REQ-23503-6.1.1.3-058"]
def sliceStatus (load high low : Nat) (alternative : String) (cur : SliceStatus) : SliceStatus :=
  if high ≤ load then { available := false, alternative := some alternative }
  else if load < low then { available := true }
  else cur

theorem sliceStatus_unavailable {l h lo a c} (x : h ≤ l) :
    (sliceStatus l h lo a c).available = false := by
  simp [sliceStatus, x]

theorem sliceStatus_recovers {l h lo a c} (x : l < lo) (y : lo ≤ h) :
    sliceStatus l h lo a c = { available := true } := by
  unfold sliceStatus
  rw [ite_eq_right (Nat.not_le.2 (Nat.lt_of_lt_of_le x y)), ite_eq_left x]

#guard leastLoaded [("a", 70), ("b", 20), ("c", 50)] == some "b"

/-- The URSP components a finding can change. -/
inductive UrspComponent where
  | networkSliceSelection | dnnSelection | nonSeamlessOffload | redundantSession
  | pduSessionType | sscMode | accessType | precedence
  deriving DecidableEq, Repr

/-- Which URSP components analytics may lead the PCF to update. -/
@[req "REQ-23503-6.1.1.3-059" "REQ-23503-6.1.1.3-060" "REQ-23503-6.1.1.3-061"]
def urspFromAnalytics : Id → List UrspComponent
  | .ueCommunication => [.dnnSelection, .nonSeamlessOffload]
  | .dispersion => [.networkSliceSelection]
  | .smCongestion => [.networkSliceSelection, .dnnSelection]
  | .networkPerformance => [.nonSeamlessOffload]
  | .userDataCongestion => [.nonSeamlessOffload]
  | .dnPerformance => [.dnnSelection]
  | .redundantTransmission => [.redundantSession, .networkSliceSelection, .dnnSelection]
  | .serviceExperience =>
    [.networkSliceSelection, .dnnSelection, .pduSessionType, .sscMode, .accessType,
      .precedence]
  | _ => []

/-- Network performance, congestion and DN performance lead to the offload or DNN
components; redundant transmission experience to redundant PDU sessions. -/
@[req "REQ-23503-6.1.1.3-062" "REQ-23503-6.1.1.3-063" "REQ-23503-6.1.1.3-064"
  "REQ-23503-6.1.1.3-065"]
theorem offload_and_dnn_updates :
    .nonSeamlessOffload ∈ urspFromAnalytics .networkPerformance ∧
      .nonSeamlessOffload ∈ urspFromAnalytics .userDataCongestion ∧
      .dnnSelection ∈ urspFromAnalytics .dnPerformance ∧
      .redundantSession ∈ urspFromAnalytics .redundantTransmission := by
  decide

/-- Service experience may select the components of a route and their precedence. -/
@[req "REQ-23503-6.1.1.3-066"]
theorem service_experience_covers_route_selection :
    ∀ c ∈ [UrspComponent.networkSliceSelection, .dnnSelection, .pduSessionType, .sscMode,
        .accessType, .precedence], c ∈ urspFromAnalytics .serviceExperience := by
  decide

/-- QoS and policy assistance is an input to the QoS parameters applied to an application,
chosen according to operator policy. -/
@[req "REQ-23503-6.1.1.3-067" "REQ-23503-6.1.1.3-068"]
def qosFromAssistance (policyPick : List Nat → Option Nat) (current : Nat) (options : List Nat) :
    Nat :=
  (policyPick options).getD current

/-- Analytics of the applications in use may make the PCF request their service
experience, and the WLAN performance of the area of their spatial validity. -/
@[req "REQ-23503-6.1.1.3-069" "REQ-23503-6.1.1.3-075"]
def followUps (appsInUse : List String) (area : Option Nat) : List (Action × String) :=
  appsInUse.map (fun a => (.requestAnalytics .serviceExperience, a)) ++
    (match area with
    | some _ => appsInUse.map (fun a => (.requestAnalytics .wlanPerformance, a))
    | none => [])

theorem followUps_no_area (l : List String) :
    ∀ x ∈ followUps l none, x.1 = .requestAnalytics .serviceExperience := by
  intro x hx
  simp only [followUps, List.append_nil, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- When the application's service level is not met with the current QoS, the PCF asks for
QoS and policy assistance to find new parameters. -/
@[req "REQ-23503-6.1.1.3-076"]
def assistanceNeeded (observedOk : Bool) : Option Id :=
  if observedOk then none else some .qosPolicyAssist

/-- Mitigations of congestion at an area for the heavy users. -/
@[req "REQ-23503-6.1.1.3-071" "REQ-23503-6.1.1.3-072" "REQ-23503-6.1.1.3-073"]
def congestionMitigation (heavyUsers : List Nat) : List (Nat × Action) :=
  heavyUsers.flatMap fun u => [(u, .amPolicyModification), (u, .smPolicyModification)]

theorem congestionMitigation_each (l : List Nat) (u : Nat) (h : u ∈ l) :
    (u, Action.amPolicyModification) ∈ congestionMitigation l ∧
      (u, Action.smPolicyModification) ∈ congestionMitigation l := by
  constructor <;> exact List.mem_flatMap.2 ⟨u, h, by simp⟩

/-- At UE policy association establishment or modification, the PCF selects the values of the
URSP rules from the analytics, which it may subscribe to on subscription changes too. -/
@[req "REQ-23503-6.1.1.3-074" "REQ-23503-6.1.1.3-077"]
def ueAssociationAnalytics : List Id :=
  [.loadLevel, .serviceExperience, .networkPerformance, .abnormalBehaviour, .ueMobility,
    .ueCommunication, .userDataCongestion, .dispersion, .smCongestion, .dnPerformance,
    .wlanPerformance]

/-! ## Awareness of URSP rule enforcement (6.1.1.5) -/

/-- The two ways the PCF learns how the UE enforces URSP rules. -/
@[req "REQ-23503-6.1.1.5.1-001" "REQ-23503-6.1.1.5.1-002" "REQ-23503-6.1.1.5.1-003"]
inductive Awareness where
  | withUeAssistance (connectionCapabilities : List String)
  | withoutUeAssistance (applicationId : String)
  deriving DecidableEq, Repr

/-- The information the PCF for the UE gets about rule enforcement: connection capabilities,
PDU session parameters and detected applications, all optional. -/
structure Enforcement where
  capabilities : List String := []
  sessionParams : Option (String × String) := none
  detectedApp : Option String := none
  deriving DecidableEq, Repr

/-- The PCF for the UE may adjust the rules when the information shows they are not up to
date. -/
@[req "REQ-23503-6.1.1.5.1-004" "REQ-23503-6.1.1.5.2-003"]
def adjustRules (upToDate : Bool) (e : Enforcement) : List Action :=
  if upToDate then []
  else (e.detectedApp.toList ++ e.capabilities).map Action.ursp

theorem adjustRules_upToDate (e : Enforcement) : adjustRules true e = [] := rfl

/-- The PCF for the PDU session may generate PCC rules from the traffic descriptor of the
reported connection capabilities. -/
@[req "REQ-23503-6.1.1.5.1-005"]
def pccRulesForCapabilities (descriptorOf : String → Option Nat) (caps : List String) :
    List Nat :=
  caps.filterMap descriptorOf

/-- With UE assistance the report reaches the PCF for the PDU session, which may interact with
the PCF for the UE. -/
@[req "REQ-23503-6.1.1.5.2-001" "REQ-23503-6.1.1.5.2-002"]
def relayToUePcf (pcfForUe : Option Nat) (report : List String) : Option (Nat × List String) :=
  pcfForUe.map (·, report)

/-- The NWDAF reports traffic that no URSP rule expects; the PCF for the UE adjusts the
rules of the related application. -/
@[req "REQ-23503-6.1.1.5.3-002"]
def onUnexpectedTraffic (expected : List String) (app : String) : Option Action :=
  if expected.contains app then none else some (.ursp app)

end FiveGLean.TS23503.Analytics
