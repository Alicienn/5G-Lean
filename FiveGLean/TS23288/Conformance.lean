/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Roaming
import FiveGLean.TS23288.Transfer
import FiveGLean.TS23288.Adrf
import FiveGLean.TS29520.Api
import FiveGLean.TS29513.FlowsAnalytics

/-!
# Stage 2 against stage 3: TS 23.288 and TS 29.520

The names that the Nnwdaf APIs (TS 29.520) give to the analytics of TS 23.288, the features
that negotiate them and the errors the services return are checked here, together with the
names that the PCF behaviour of TS 29.513 uses.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec FiveGLean.TS29518.Api

/-- The `NwdafEvent` values of an analytics type (TS 29.520, Table 5.1.6.3.4-1). Slice load
has a variant that also reports network slice instances. -/
def AnalyticsId.events : AnalyticsId → List String
  | .sliceLoadLevel => ["SLICE_LOAD_LEVEL", "NSI_LOAD_LEVEL"]
  | .serviceExperience => ["SERVICE_EXPERIENCE"]
  | .nfLoad => ["NF_LOAD"]
  | .networkPerformance => ["NETWORK_PERFORMANCE"]
  | .ueMobility => ["UE_MOBILITY"]
  | .ueCommunication => ["UE_COMMUNICATION"]
  | .abnormalBehaviour => ["ABNORMAL_BEHAVIOUR"]
  | .userDataCongestion => ["USER_DATA_CONGESTION"]
  | .qosSustainability => ["QOS_SUSTAINABILITY"]
  | .dispersion => ["DISPERSION"]
  | .wlanPerformance => ["WLAN_PERFORMANCE"]
  | .smCongestion => ["SM_CONGESTION"]
  | .redundantTransmission => ["RED_TRANS_EXP"]
  | .dnPerformance => ["DN_PERFORMANCE"]
  | .pfdDetermination => ["PFD_DETERMINATION"]
  | .locationAccuracy => ["LOC_ACCURACY"]
  | .e2eDataVolumeTime => ["E2E_DATA_VOL_TRANS_TIME"]
  | .relativeProximity => ["RELATIVE_PROXIMITY"]
  | .pduSessionTraffic => ["PDU_SESSION_TRAFFIC"]
  | .movementBehaviour => ["MOVEMENT_BEHAVIOUR"]
  | .signallingStorm => ["SIGNALLING_STORM"]
  | .qosPolicyAssistance => ["QOS_POLICY_ASSIST"]

/-- The `NwdafEvent` enumeration of TS 29.520. -/
def nwdafEventValues : List String :=
  ["NF_LOAD", "QOS_SUSTAINABILITY", "SLICE_LOAD_LEVEL", "SERVICE_EXPERIENCE", "UE_MOBILITY",
    "UE_COMMUNICATION", "ABNORMAL_BEHAVIOUR", "USER_DATA_CONGESTION", "NETWORK_PERFORMANCE",
    "NSI_LOAD_LEVEL", "DISPERSION", "RED_TRANS_EXP", "WLAN_PERFORMANCE", "DN_PERFORMANCE",
    "E2E_DATA_VOL_TRANS_TIME", "SM_CONGESTION", "PFD_DETERMINATION", "PDU_SESSION_TRAFFIC",
    "MOVEMENT_BEHAVIOUR", "LOC_ACCURACY", "RELATIVE_PROXIMITY", "SIGNALLING_STORM",
    "QOS_POLICY_ASSIST"]

/-- Every event of the API belongs to one analytics of stage 2, and conversely: the two
sets of names coincide. -/
theorem events_cover :
    (∀ e ∈ nwdafEventValues, ∃ a ∈ AnalyticsId.all, e ∈ a.events) ∧
      (∀ a ∈ AnalyticsId.all, ∀ e ∈ a.events, e ∈ nwdafEventValues) := by
  decide

/-- No event names two analytics. -/
theorem events_injective (a b : AnalyticsId) (e : String) (ha : e ∈ a.events)
    (hb : e ∈ b.events) : a = b := by
  have h : ∀ a ∈ AnalyticsId.all, ∀ b ∈ AnalyticsId.all, ∀ e ∈ a.events,
      e ∈ b.events → a = b := by decide
  exact h a a.mem_all b b.mem_all e ha hb

/-- The `supportedFeatures` name that negotiates an analytics type; slice load level needs
none. -/
def AnalyticsId.feature : AnalyticsId → Option String
  | .sliceLoadLevel => none
  | .serviceExperience => some "ServiceExperience"
  | .nfLoad => some "NfLoad"
  | .networkPerformance => some "NetworkPerformance"
  | .ueMobility => some "UeMobility"
  | .ueCommunication => some "UeCommunication"
  | .abnormalBehaviour => some "AbnormalBehaviour"
  | .userDataCongestion => some "UserDataCongestion"
  | .qosSustainability => some "QoSSustainability"
  | .dispersion => some "Dispersion"
  | .wlanPerformance => some "WlanPerformance"
  | .smCongestion => some "SMCCE"
  | .redundantTransmission => some "RedundantTransmissionExp"
  | .dnPerformance => some "DnPerformance"
  | .pfdDetermination => some "PfdDetermination"
  | .locationAccuracy => some "LocAccuracy"
  | .e2eDataVolumeTime => some "E2eDataVolTransTime"
  | .relativeProximity => some "RelativeProximity"
  | .pduSessionTraffic => some "PduSesTraffic"
  | .movementBehaviour => some "MovementBehaviour"
  | .signallingStorm => some "SignallingStorm"
  | .qosPolicyAssistance => some "QoSPolicyAssist"

/-- The feature names of an API. -/
def featureNames (d : ApiDef) : List String := d.features.map (·.2.1)

/-- Every analytics is negotiable on `Nnwdaf_AnalyticsInfo` except PFD determination, which
clause 6.16 offers by subscription only. -/
theorem analyticsInfo_features :
    ∀ a ∈ AnalyticsId.all, a ≠ .pfdDetermination →
      ∀ f ∈ a.feature, f ∈ featureNames TS29520.Api.analyticsInfo := by
  decide

theorem analyticsInfo_lacks_pfd :
    "PfdDetermination" ∉ featureNames TS29520.Api.analyticsInfo := by
  decide

/-- On `Nnwdaf_EventsSubscription` every analytics is negotiable except SM congestion: the
event `SM_CONGESTION` requires feature `SMCCE`, which the feature table of that API does not
define (see AMB-2952001). -/
theorem eventsSubscription_features :
    ∀ a ∈ AnalyticsId.all, a ≠ .smCongestion →
      ∀ f ∈ a.feature, f ∈ featureNames TS29520.Api.eventsSubscription := by
  decide

-- see AMB-2952001
theorem eventsSubscription_lacks_smcce :
    "SMCCE" ∉ featureNames TS29520.Api.eventsSubscription := by
  decide

/-- The analytics that the PCF uses (TS 29.513) name events of these analytics. -/
theorem pcf_events_known (p : TS29513.Flows.Analytics) :
    ∃ a ∈ AnalyticsId.all, p.event ∈ a.events := by
  cases p <;> decide

/-- A request about roaming UEs that no RE-NWDAF can take is rejected with a cause that
`Nnwdaf_EventsSubscription` and `Nnwdaf_AnalyticsInfo` both define, as `403`. -/
theorem roaming_rejection_cause (v : String) :
    ∃ c, handleRoamingRequest none v = .reject c ∧
      TS29520.Api.errorStatus TS29520.Api.eventsSubscription c = some 403 ∧
      TS29520.Api.errorStatus TS29520.Api.analyticsInfo c = some 403 := by
  refine ⟨"NO_ROAMING_SUPPORT", rfl, ?_, ?_⟩ <;> decide

/-- A period that straddles the present is rejected by the API with
`BOTH_STAT_PRED_NOT_ALLOWED`, a `400`: stage 2 knows only statistics and predictions. -/
theorem straddling_period_error :
    TS29520.Api.errorStatus TS29520.Api.eventsSubscription "BOTH_STAT_PRED_NOT_ALLOWED" =
      some 400 ∧
    TS29520.Api.errorStatus TS29520.Api.analyticsInfo "BOTH_STAT_PRED_NOT_ALLOWED" = some 400 := by
  decide

end FiveGLean.TS23288
