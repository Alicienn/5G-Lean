/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.503 clauses 6.1.8 and 6.4.8: optional features of the Nudm APIs

The supported features of the SDM and EE services, their negotiation (clause 6.6
of TS 29.500) and what each negotiated feature lets the UDM and its consumers
send.
-/

namespace FiveGLean.TS29503.Features

open FiveGLean.Spec

/-- The features of the `Nudm_SDM` API (Table 6.1.8-1). -/
inductive Sdm where
  | sharedData | immediateReport | patchReport | nssaa | cagFeature | sharedDataTreatment
  | sorTransparentSupport | nsac | sharedSmSubsData | ena | nssrg | upuTransparentSupport
  | limitedSubscriptions | snpnId | ueConSmfDataSubFilter | tempSliceSupport
  | expectedBehaviourMap | sharedDataExt | snpnIdExt | odbExemptedDnn
  | multiSupiToGpsiTranslation | cagValidityPeriods | subDataMigration | ecratu
  | pcpDeiVid
  deriving DecidableEq, Repr

/-- The common features of both sides are those that are used. -/
@[req "REQ-29503-6.1.8-001" "REQ-29503-6.4.8-001"]
def negotiate (consumer udm : List Sdm) : List Sdm := consumer.filter (udm.contains ·)

theorem negotiate_common (c u : List Sdm) (f : Sdm) :
    f ∈ negotiate c u ↔ f ∈ c ∧ f ∈ u := by
  simp [negotiate]

/-! ## What a response may carry -/

/-- A part of a response that a feature controls. -/
inductive Part where
  | sharedDataIds
  | nssaaSnssais
  | cagList
  | sharedDataTreatments
  | sorTransparentContainer
  | nsacData
  | extendedSmSubsData
  | upuTransparentContainer
  | networkSliceValidity
  | additionalSharedDnnConfigIds
  | additionalSharedSnssaiIds
  deriving DecidableEq, Repr

def Part.feature : Part → Sdm
  | .sharedDataIds => .sharedData
  | .nssaaSnssais => .nssaa
  | .cagList => .cagFeature
  | .sharedDataTreatments => .sharedDataTreatment
  | .sorTransparentContainer => .sorTransparentSupport
  | .nsacData => .nsac
  | .extendedSmSubsData => .sharedSmSubsData
  | .upuTransparentContainer => .upuTransparentSupport
  | .networkSliceValidity => .tempSliceSupport
  | .additionalSharedDnnConfigIds => .sharedDataExt
  | .additionalSharedSnssaiIds => .sharedDataExt

/-- A part is sent only when its feature is negotiated. -/
@[req "REQ-29503-6.1.8-002" "REQ-29503-6.1.8-005" "REQ-29503-6.1.8-006" "REQ-29503-6.1.8-007"]
def mayInclude (negotiated : List Sdm) (p : Part) : Bool := negotiated.contains p.feature

@[req "REQ-29503-6.1.8-009" "REQ-29503-6.1.8-010" "REQ-29503-6.1.8-011" "REQ-29503-6.1.8-012"]
theorem not_included (n : List Sdm) (p : Part) (h : p.feature ∉ n) : mayInclude n p = false := by
  simp [mayInclude, h]

@[req "REQ-29503-6.1.8-016" "REQ-29503-6.1.8-017" "REQ-29503-6.1.8-023" "REQ-29503-6.1.8-024"]
theorem included_when_negotiated (c u : List Sdm) (p : Part) (hc : p.feature ∈ c)
    (hu : p.feature ∈ u) : mayInclude (negotiate c u) p = true := by
  simp [mayInclude, negotiate_common, hc, hu]

@[req "REQ-29503-6.1.8-026"]
theorem snssai_ids_need_ext (n : List Sdm) (h : Sdm.sharedDataExt ∉ n) :
    mayInclude n .additionalSharedSnssaiIds = false := by
  simp [mayInclude, Part.feature, h]

/-- How shared data reach a consumer without the feature. -/
inductive Fallback where
  | individualOnly
  | sendAsIndividual
  deriving DecidableEq, Repr

/-- Without the feature the UDM, by operator policy, either serves only the
individual data or sends the shared data as individual data. -/
@[req "REQ-29503-6.1.8-003" "REQ-29503-6.1.8-008" "REQ-29503-6.1.8-025" "REQ-29503-6.1.8-027"]
def fallback (policySendsShared : Bool) : Fallback :=
  if policySendsShared then .sendAsIndividual else .individualOnly

/-! ## Behaviour of the UDM with a feature -/

/-- `ImmediateReport`: the subscribe response carries the resources. -/
@[req "REQ-29503-6.1.8-004"]
def subscribeBody (negotiated : List Sdm) (resources : List String) : Option (List String) :=
  if negotiated.contains .immediateReport then some resources else none

/-- `ENA` applies the NF change filter and `UeConSmfDataSubFilter` the
filter of the SMF context. -/
@[req "REQ-29503-6.1.8-013" "REQ-29503-6.1.8-022"]
def filtersApplied (negotiated : List Sdm) : List String :=
  (if negotiated.contains .ena then ["nfChangeFilter"] else []) ++
    (if negotiated.contains .ueConSmfDataSubFilter then ["ueConSmfDataSubFilter"] else [])

/-- A consumer with `Nssrg` handles the groups; otherwise the UDM may select
compatible subscribed S-NSSAIs and send no group information. -/
@[req "REQ-29503-6.1.8-014" "REQ-29503-6.1.8-015"]
def nssrgIncluded (negotiated : List Sdm) : Bool := negotiated.contains .nssrg

/-- With `LimitedSubscriptions` there is one subscription per UE for the
individual data and one for the shared data. -/
@[req "REQ-29503-6.1.8-018" "REQ-29503-6.1.8-019"]
def subscriptionsOk (negotiated : List Sdm) (individual shared : Nat) : Bool :=
  !negotiated.contains .limitedSubscriptions || (decide (individual ≤ 1) && decide (shared ≤ 1))

/-- A consumer should not send an SNPN identifier to a UDM without the feature,
and should treat as invalid a response that does not confirm it. -/
@[req "REQ-29503-6.1.8-020" "REQ-29503-6.1.8-028"]
def mayQuerySnpn (knownUnsupported : Bool) : Bool := !knownUnsupported

@[req "REQ-29503-6.1.8-021" "REQ-29503-6.1.8-029"]
def responseValid (sentSnpnId udmIndicatesFeature : Bool) : Bool :=
  !sentSnpnId || udmIndicatesFeature

/-- A UDM with the feature accepts a list of SUPIs to translate. -/
@[req "REQ-29503-6.1.8-030"]
def supiListAccepted (negotiated : List Sdm) : Bool :=
  negotiated.contains .multiSupiToGpsiTranslation

@[req "REQ-29503-6.1.8-031" "REQ-29503-6.1.8-032"]
def migrationAttributes (negotiated : List Sdm) : List String :=
  (if negotiated.contains .subDataMigration then
    ["rediscoveryInd", "noResynchronizationRequired"] else []) ++
  (if negotiated.contains .ecratu then ["splmnRatUsageControl"] else [])

/-- Without the feature the AMF may restrict RATs by local policy. -/
@[req "REQ-29503-6.1.8-033"]
def amfAppliesLocalRatPolicy (negotiated : List Sdm) : Bool := !negotiated.contains .ecratu

/-! ## Features of the `Nudm_EE` API (clause 6.4.8) -/

inductive Ee where
  | eneNa
  | groupMemberRemoval
  | immediateReporting
  | eventMuting
  | subscriberDataMigration
  deriving DecidableEq, Repr

/-- What the UDM does for a feature of an EE consumer. -/
@[req "REQ-29503-6.4.8-002" "REQ-29503-6.4.8-003" "REQ-29503-6.4.8-004" "REQ-29503-6.4.8-005"]
def Ee.capability : Ee → List String
  | .eneNa => ["network data analytics enhancement"]
  | .groupMemberRemoval =>
    ["remove group members", "add group members", "monitoring revocation notification"]
  | .immediateReporting => ["immediate event reports of other NFs"]
  | .eventMuting => ["muting exception instructions"]
  | .subscriberDataMigration => ["rediscoveryInd", "noResynchronizationRequired"]

@[req "REQ-29503-6.4.8-006" "REQ-29503-6.4.8-007" "REQ-29503-6.4.8-008"]
def capabilities (negotiated : List Ee) : List String := negotiated.flatMap Ee.capability

theorem capabilities_nil : capabilities [] = [] := rfl

end FiveGLean.TS29503.Features
