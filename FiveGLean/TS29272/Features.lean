/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.EquipmentCheck

/-!
# TS 29.272 clause 7.3.10: the features of S6a/S6d

The two feature lists of Supported-Features (tables 7.3.10/1 and 7.3.10/2) and the rule that
goes with each: data or a command element gated by a feature is never sent to a node that did
not advertise it.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-- A feature of Feature-List-ID 1 or 2. -/
inductive S6Feature where
  | odbAllApn | odbHplmnApn | odbVplmnApn | odbAllOg | odbAllInternationalOg | odbInternationalOgNotHome | odbInterzonalOg | odbInterzonalOgNotHome
  | odbInterzonalAndInternationalNotHome | regSub | trace | lcsPrivExcep | lcsUniversal | lcsCallSessionRelated
  | lcsCallSessionUnrelated | lcsPlmnOperator | lcsServiceType | lcsAllMolrSs | lcsBasicSelfLocation | lcsAutonomousSelfLocation
  | lcsTransferToThirdParty | smMoPp | barringOutgoing | baoc | boic | boicExHc
  | ueReachability | tAdsRetrieval | stateLocationRetrieval | partialPurge | localTimeZone | additionalMsisdn
  | smsInMme | smsInSgsn | diaLcsPrivExcep | diaLcsUniversal | diaLcsCallSessionRelated | diaLcsCallSessionUnrelated
  | diaLcsPlmnOperator | diaLcsServiceType | diaLcsAllMolrSs | diaLcsBasicSelfLocation | diaLcsAutonomousSelfLocation | diaLcsTransferToThirdParty
  | gddInSgsn | optimizedLcsProc | sgsnCamel | prose | pcscfRestoration | resetIds
  | communicationPattern | monitoringEvent | dedicatedCoreNetworks | nonIpPdnApns | nonIpPdpApns | removalOfMsisdn
  | emergencyContinuity | v2x | externalIdentifier | nrSecondaryRat | unlicensedSecondaryRat | ethernetPdnApns
  | extendedReferenceIds | satelliteSf
  deriving DecidableEq, Repr

/-- The feature list (Feature-List-ID) and bit of each feature. -/
def S6Feature.position : S6Feature → Nat × Nat
  | .odbAllApn => (1, 0) | .odbHplmnApn => (1, 1) | .odbVplmnApn => (1, 2) | .odbAllOg => (1, 3)
  | .odbAllInternationalOg => (1, 4) | .odbInternationalOgNotHome => (1, 5) | .odbInterzonalOg => (1, 6) | .odbInterzonalOgNotHome => (1, 7)
  | .odbInterzonalAndInternationalNotHome => (1, 8) | .regSub => (1, 9) | .trace => (1, 10) | .lcsPrivExcep => (1, 11)
  | .lcsUniversal => (1, 12) | .lcsCallSessionRelated => (1, 13) | .lcsCallSessionUnrelated => (1, 14) | .lcsPlmnOperator => (1, 15)
  | .lcsServiceType => (1, 16) | .lcsAllMolrSs => (1, 17) | .lcsBasicSelfLocation => (1, 18) | .lcsAutonomousSelfLocation => (1, 19)
  | .lcsTransferToThirdParty => (1, 20) | .smMoPp => (1, 21) | .barringOutgoing => (1, 22) | .baoc => (1, 23)
  | .boic => (1, 24) | .boicExHc => (1, 25) | .ueReachability => (1, 26) | .tAdsRetrieval => (1, 27)
  | .stateLocationRetrieval => (1, 28) | .partialPurge => (1, 29) | .localTimeZone => (1, 30) | .additionalMsisdn => (1, 31)
  | .smsInMme => (2, 0) | .smsInSgsn => (2, 1) | .diaLcsPrivExcep => (2, 2) | .diaLcsUniversal => (2, 3)
  | .diaLcsCallSessionRelated => (2, 4) | .diaLcsCallSessionUnrelated => (2, 5) | .diaLcsPlmnOperator => (2, 6) | .diaLcsServiceType => (2, 7)
  | .diaLcsAllMolrSs => (2, 8) | .diaLcsBasicSelfLocation => (2, 9) | .diaLcsAutonomousSelfLocation => (2, 10) | .diaLcsTransferToThirdParty => (2, 11)
  | .gddInSgsn => (2, 12) | .optimizedLcsProc => (2, 13) | .sgsnCamel => (2, 14) | .prose => (2, 15)
  | .pcscfRestoration => (2, 16) | .resetIds => (2, 17) | .communicationPattern => (2, 18) | .monitoringEvent => (2, 19)
  | .dedicatedCoreNetworks => (2, 20) | .nonIpPdnApns => (2, 21) | .nonIpPdpApns => (2, 22) | .removalOfMsisdn => (2, 23)
  | .emergencyContinuity => (2, 24) | .v2x => (2, 25) | .externalIdentifier => (2, 26) | .nrSecondaryRat => (2, 27)
  | .unlicensedSecondaryRat => (2, 28) | .ethernetPdnApns => (2, 29) | .extendedReferenceIds => (2, 30) | .satelliteSf => (2, 31)

theorem S6Feature.position_injective (a b : S6Feature) (h : a.position = b.position) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The features a message indicates. -/
abbrev FeatureSet := List S6Feature

/-- An item of subscription data or a command element gated by feature `f` may be used in a
message only if `f` was indicated. -/
def gate {α : Type} (indicated : FeatureSet) (f : S6Feature) (x : Option α) : Option α :=
  if f ∈ indicated then x else none

/-- Features not indicated in a message are never used to build it. -/
@[req "REQ-29272-7.3.10.1-127"]
theorem gate_unsupported {α : Type} (s : FeatureSet) (f : S6Feature) (x : Option α)
    (h : f ∉ s) : gate s f x = none := by simp [gate, h]

theorem gate_supported {α : Type} (s : FeatureSet) (f : S6Feature) (x : Option α)
    (h : f ∈ s) : gate s f x = x := by simp [gate, h]

/-- The application of the table: the S6a/S6d meaning of the bits. -/
@[req "REQ-29272-7.3.10.1-001"]
def featureTables : Nat → Nat := fun listId => if listId == 1 || listId == 2 then 32 else 0

/-- What the HSS remembers about a node that did not confirm a feature in an IDA or DSA: it may
stop sending updates of that kind. -/
def rememberUnsupported (unsupported : FeatureSet) (f : S6Feature) : FeatureSet :=
  if f ∈ unsupported then unsupported else f :: unsupported

theorem rememberUnsupported_mem (u : FeatureSet) (f : S6Feature) : f ∈ rememberUnsupported u f := by
  unfold rememberUnsupported
  split
  · assumption
  · simp

/-- The data to put in ULA or IDR, gated by the feature and by the HSS's memory. -/
def sendGated {α : Type} (indicated unsupported : FeatureSet) (f : S6Feature) (x : Option α) :
    Option α := if f ∈ unsupported then none else gate indicated f x

theorem sendGated_after_refusal {α : Type} (s u : FeatureSet) (f : S6Feature) (x : Option α) :
    sendGated s (rememberUnsupported u f) f x = none := by
  simp [sendGated, rememberUnsupported_mem]

/-! ## Operator determined barring (bits 0 to 8) -/

/-- How the HSS reacts when the node lacks an ODB feature: the category is not sent, the update
may be refused as roaming not allowed (with the ODB type in Error-Diagnostic), and after an IDA
without the feature it may bar roaming and send a CLR. -/
structure OdbReaction where
  sendCategory : Bool
  mayRejectUpdate : Bool
  mayBarAndCancel : Bool
  deriving DecidableEq, Repr

/-- The reaction for a category, from what the node indicated. -/
def odbReaction (indicated : FeatureSet) (f : S6Feature) : OdbReaction :=
  if f ∈ indicated then ⟨true, false, false⟩ else ⟨false, true, true⟩

theorem odbReaction_unsupported (s : FeatureSet) (f : S6Feature) (h : f ∉ s) :
    (odbReaction s f).sendCategory = false := by simp [odbReaction, h]

/-- odbAllApn: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-002" "REQ-29272-7.3.10.1-003" "REQ-29272-7.3.10.1-004"]
def reactionOdbAllApn (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbAllApn

/-- odbHplmnApn: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-005" "REQ-29272-7.3.10.1-006" "REQ-29272-7.3.10.1-007"]
def reactionOdbHplmnApn (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbHplmnApn

/-- odbVplmnApn: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-008" "REQ-29272-7.3.10.1-009" "REQ-29272-7.3.10.1-010"]
def reactionOdbVplmnApn (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbVplmnApn

/-- odbAllOg: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-011" "REQ-29272-7.3.10.1-012" "REQ-29272-7.3.10.1-013"]
def reactionOdbAllOg (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbAllOg

/-- odbAllInternationalOg: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-014" "REQ-29272-7.3.10.1-015" "REQ-29272-7.3.10.1-016"]
def reactionOdbAllInternationalOg (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbAllInternationalOg

/-- odbInternationalOgNotHome: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-017" "REQ-29272-7.3.10.1-018" "REQ-29272-7.3.10.1-019"]
def reactionOdbInternationalOgNotHome (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbInternationalOgNotHome

/-- odbInterzonalOg: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-020" "REQ-29272-7.3.10.1-021" "REQ-29272-7.3.10.1-022"]
def reactionOdbInterzonalOg (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbInterzonalOg

/-- odbInterzonalOgNotHome: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-023" "REQ-29272-7.3.10.1-024" "REQ-29272-7.3.10.1-025"]
def reactionOdbInterzonalOgNotHome (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbInterzonalOgNotHome

/-- odbInterzonalAndInternationalNotHome: not sent, or the update refused, or roaming barred after the IDA. -/
@[req "REQ-29272-7.3.10.1-026" "REQ-29272-7.3.10.1-027" "REQ-29272-7.3.10.1-028"]
def reactionOdbInterzonalAndInternationalNotHome (indicated : FeatureSet) : OdbReaction := odbReaction indicated .odbInterzonalAndInternationalNotHome

/-- Regional subscription zone codes are not sent without RegSub; after an IDA without it the
HSS may bar roaming and send a CLR. -/
@[req "REQ-29272-7.3.10.1-029" "REQ-29272-7.3.10.1-030" "REQ-29272-7.3.10.1-031"]
def reactionRegSub (indicated : FeatureSet) : OdbReaction := odbReaction indicated .regSub

/-- Trace data need the Trace feature in the ULR; after an IDA or a DSA without it the HSS may
remember and send no more. -/
@[req "REQ-29272-7.3.10.1-032" "REQ-29272-7.3.10.1-033" "REQ-29272-7.3.10.1-034"]
def traceData {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .trace x

/-- LCS information of lcsPrivExcep: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-035" "REQ-29272-7.3.10.1-036"]
def dataLcsPrivExcep {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsPrivExcep x

/-- LCS information of lcsUniversal: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-037" "REQ-29272-7.3.10.1-038"]
def dataLcsUniversal {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsUniversal x

/-- LCS information of lcsCallSessionRelated: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-039" "REQ-29272-7.3.10.1-040"]
def dataLcsCallSessionRelated {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsCallSessionRelated x

/-- LCS information of lcsCallSessionUnrelated: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-041" "REQ-29272-7.3.10.1-042"]
def dataLcsCallSessionUnrelated {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsCallSessionUnrelated x

/-- LCS information of lcsPlmnOperator: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-043" "REQ-29272-7.3.10.1-044"]
def dataLcsPlmnOperator {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsPlmnOperator x

/-- LCS information of lcsServiceType: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-045" "REQ-29272-7.3.10.1-046"]
def dataLcsServiceType {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsServiceType x

/-- LCS information of lcsAllMolrSs: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-047" "REQ-29272-7.3.10.1-048"]
def dataLcsAllMolrSs {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsAllMolrSs x

/-- LCS information of lcsBasicSelfLocation: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-049" "REQ-29272-7.3.10.1-050"]
def dataLcsBasicSelfLocation {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsBasicSelfLocation x

/-- LCS information of lcsAutonomousSelfLocation: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-051" "REQ-29272-7.3.10.1-052"]
def dataLcsAutonomousSelfLocation {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsAutonomousSelfLocation x

/-- LCS information of lcsTransferToThirdParty: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-053" "REQ-29272-7.3.10.1-054"]
def dataLcsTransferToThirdParty {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .lcsTransferToThirdParty x

/-- SMS information of smMoPp: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-055" "REQ-29272-7.3.10.1-056"]
def dataSmMoPp {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .smMoPp x

/-- SMS information of barringOutgoing: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-057" "REQ-29272-7.3.10.1-058"]
def dataBarringOutgoing {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .barringOutgoing x

/-- SMS information of baoc: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-059" "REQ-29272-7.3.10.1-060"]
def dataBaoc {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .baoc x

/-- SMS information of boic: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-061" "REQ-29272-7.3.10.1-062"]
def dataBoic {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .boic x

/-- SMS information of boicExHc: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-063" "REQ-29272-7.3.10.1-064"]
def dataBoicExHc {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .boicExHc x

/-- The IDR-Flags bits the HSS may set, from the features of the ULR: reachability, T-ADS
retrieval and local time zone requests only if supported. -/
@[req "REQ-29272-7.3.10.1-065"]
def idrReachabilityAllowed (indicated : FeatureSet) : Bool := .ueReachability ∈ indicated

/-- T-ADS data requests need the feature. -/
@[req "REQ-29272-7.3.10.1-066"]
def idrTAdsAllowed (indicated : FeatureSet) : Bool := .tAdsRetrieval ∈ indicated

/-- State and location requests need the feature. -/
@[req "REQ-29272-7.3.10.1-067"]
def idrStateLocationAllowed (indicated : FeatureSet) : Bool := .stateLocationRetrieval ∈ indicated

/-- Without Partial Purge support in the ULA the node does not name the purging part. -/
@[req "REQ-29272-7.3.10.1-068"]
def purIndicationAllowed (hssIndicated : FeatureSet) : Bool := .partialPurge ∈ hssIndicated

/-- Local time zone requests need the feature. -/
@[req "REQ-29272-7.3.10.1-069"]
def idrTimeZoneAllowed (indicated : FeatureSet) : Bool := .localTimeZone ∈ indicated

/-- A-MSISDN: without the feature no A-MSISDN AVP in IDR and no "A-MSISDN Withdrawal" in DSR
(the MSISDN is chosen by operator policy); after an IDA without it, no further updates. -/
@[req "REQ-29272-7.3.10.1-070" "REQ-29272-7.3.10.1-071"]
def aMsisdnUpdateAllowed (indicated unsupported : FeatureSet) : Bool :=
  .additionalMsisdn ∈ indicated && !(.additionalMsisdn ∈ unsupported)

/-- "SMS in MME": no related information in ULA without it, no more updates after an IDA
without it; an HSS without it ignores registration requests. -/
@[req "REQ-29272-7.3.10.1-072" "REQ-29272-7.3.10.1-073" "REQ-29272-7.3.10.1-074"]
def smsInMmeData {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .smsInMme x

/-- "SMS in SGSN Allowed" is not indicated to an SGSN that lacks the feature. -/
@[req "REQ-29272-7.3.10.1-075"]
def smsInSgsnAllowedIndicated (indicated : FeatureSet) (allowed : Bool) : Bool :=
  allowed && .smsInSgsn ∈ indicated

/-- Diameter LCS information of diaLcsPrivExcep: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-076" "REQ-29272-7.3.10.1-077"]
def dataDiaLcsPrivExcep {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsPrivExcep x

/-- Diameter LCS information of diaLcsUniversal: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-078" "REQ-29272-7.3.10.1-079"]
def dataDiaLcsUniversal {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsUniversal x

/-- Diameter LCS information of diaLcsCallSessionRelated: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-080" "REQ-29272-7.3.10.1-081"]
def dataDiaLcsCallSessionRelated {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsCallSessionRelated x

/-- Diameter LCS information of diaLcsCallSessionUnrelated: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-082" "REQ-29272-7.3.10.1-083"]
def dataDiaLcsCallSessionUnrelated {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsCallSessionUnrelated x

/-- Diameter LCS information of diaLcsPlmnOperator: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-084" "REQ-29272-7.3.10.1-085"]
def dataDiaLcsPlmnOperator {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsPlmnOperator x

/-- Diameter LCS information of diaLcsServiceType: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-086" "REQ-29272-7.3.10.1-087"]
def dataDiaLcsServiceType {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsServiceType x

/-- Diameter LCS information of diaLcsAllMolrSs: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-088" "REQ-29272-7.3.10.1-089"]
def dataDiaLcsAllMolrSs {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsAllMolrSs x

/-- Diameter LCS information of diaLcsBasicSelfLocation: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-090" "REQ-29272-7.3.10.1-091"]
def dataDiaLcsBasicSelfLocation {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsBasicSelfLocation x

/-- Diameter LCS information of diaLcsAutonomousSelfLocation: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-092" "REQ-29272-7.3.10.1-093"]
def dataDiaLcsAutonomousSelfLocation {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsAutonomousSelfLocation x

/-- Diameter LCS information of diaLcsTransferToThirdParty: not sent without the feature, and no further updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-094" "REQ-29272-7.3.10.1-095"]
def dataDiaLcsTransferToThirdParty {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .diaLcsTransferToThirdParty x

/-- ProSe subscription data need the feature of the MME or combined node. -/
@[req "REQ-29272-7.3.10.1-096" "REQ-29272-7.3.10.1-097"]
def proseData {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .prose x

/-- P-CSCF restoration is only requested from a node that indicated it. -/
@[req "REQ-29272-7.3.10.1-098"]
def pcscfRestorationAllowed (indicated : FeatureSet) : Bool := .pcscfRestoration ∈ indicated

/-- Reset-ID AVPs in RSR only for a node that indicated the feature; no further Reset-ID
updates after an IDA without it. -/
@[req "REQ-29272-7.3.10.1-099" "REQ-29272-7.3.10.1-100"]
def resetIdData (indicated unsupported : FeatureSet) (ids : List String) : List String :=
  if .resetIds ∈ indicated && !(.resetIds ∈ unsupported) then ids else []

theorem resetIdData_unsupported (s u : FeatureSet) (l : List String) (h : S6Feature.resetIds ∉ s) :
    resetIdData s u l = [] := by simp [resetIdData, h]

/-- Communication pattern parameter sets need the feature. -/
@[req "REQ-29272-7.3.10.1-101" "REQ-29272-7.3.10.1-102"]
def communicationPatternData {α : Type} (indicated unsupported : FeatureSet) (x : Option α) :
    Option α := sendGated indicated unsupported .communicationPattern x

/-- Monitoring configurations need the feature. -/
@[req "REQ-29272-7.3.10.1-103" "REQ-29272-7.3.10.1-104"]
def monitoringData {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .monitoringEvent x

/-- Dedicated core network data (UE Usage Type) need the feature, in ULA and in later IDR or
DSR; after an IDA without it, no more updates. -/
@[req "REQ-29272-7.3.10.1-105" "REQ-29272-7.3.10.1-106"]
def dcnData {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .dedicatedCoreNetworks x

/-- APN configurations of a PDN type the node does not support are not sent, neither in ULA nor
by IDR. -/
def apnsFor (indicated : FeatureSet) (apns : List ApnConfig) : List ApnConfig :=
  apns.filter fun a => match a.category with
    | .nonIp => S6Feature.nonIpPdnApns ∈ indicated
    | .ethernet => S6Feature.ethernetPdnApns ∈ indicated
    | .ip => true

/-- Non-IP APNs need the feature. -/
@[req "REQ-29272-7.3.10.1-107" "REQ-29272-7.3.10.1-108"]
theorem apnsFor_nonIp (s : FeatureSet) (l : List ApnConfig) (h : S6Feature.nonIpPdnApns ∉ s) :
    ∀ a ∈ apnsFor s l, a.category ≠ .nonIp := by
  intro a ha e
  simp [apnsFor, List.mem_filter, e, h] at ha

/-- PDP contexts with a Non-IP PDP type need the feature of list 2. -/
@[req "REQ-29272-7.3.10.1-109" "REQ-29272-7.3.10.1-110"]
def pdpsFor (indicated : FeatureSet) (pdps : List PdpContext) : List PdpContext :=
  pdps.filter fun p => p.pdpType != .nonIp || S6Feature.nonIpPdpApns ∈ indicated

/-- "MSISDN Withdrawal" is not sent to a node without "Removal of MSISDN". -/
@[req "REQ-29272-7.3.10.1-111"]
def msisdnWithdrawalAllowed (indicated : FeatureSet) : Bool := .removalOfMsisdn ∈ indicated

/-- Emergency Service Continuity: without it in a ULR the HSS sends no Emergency-Info; without it
in a ULA the MME sends no PDN GW update; an HSS with it on S6a also has it on SWx. -/
@[req "REQ-29272-7.3.10.1-112" "REQ-29272-7.3.10.1-113" "REQ-29272-7.3.10.1-114"]
def emergencyInfoAllowed (nodeIndicated hssIndicated : FeatureSet) : Bool × Bool :=
  (.emergencyContinuity ∈ nodeIndicated, .emergencyContinuity ∈ hssIndicated)

/-- V2X data need the feature. -/
@[req "REQ-29272-7.3.10.1-115" "REQ-29272-7.3.10.1-116"]
def v2xData {α : Type} (indicated unsupported : FeatureSet) (x : Option α) : Option α :=
  sendGated indicated unsupported .v2x x

/-- Without "External-Identifier": no identifiers in ULA, no monitoring configurations for UEs
of a group without MSISDN, no "External-Identifier-Withdrawal" in DSR. -/
@[req "REQ-29272-7.3.10.1-117" "REQ-29272-7.3.10.1-118" "REQ-29272-7.3.10.1-119"]
def externalIdentifierAllowed (indicated : FeatureSet) : Bool × Bool × Bool :=
  let ok := S6Feature.externalIdentifier ∈ indicated
  (ok, ok, ok)

/-- NR as secondary RAT: without it the HSS sends no related data; if the HSS lacks it the MME
ignores the "NR as Secondary RAT Not Allowed" restriction bit. -/
@[req "REQ-29272-7.3.10.1-120" "REQ-29272-7.3.10.1-121"]
def nrSecondaryRestrictionSeen (hss : FeatureSet) (mask : Nat) : Bool :=
  decide (S6Feature.nrSecondaryRat ∈ hss) && restricts mask .nrSecondary

theorem nrSecondary_ignored (h : FeatureSet) (m : Nat) (x : S6Feature.nrSecondaryRat ∉ h) :
    nrSecondaryRestrictionSeen h m = false := by simp [nrSecondaryRestrictionSeen, x]

/-- The same for unlicensed spectrum (LAA, LWA/LWIP, NR-U) as secondary RAT. -/
@[req "REQ-29272-7.3.10.1-122" "REQ-29272-7.3.10.1-123"]
def unlicensedRestrictionSeen (hss : FeatureSet) (mask : Nat) : Bool :=
  decide (S6Feature.unlicensedSecondaryRat ∈ hss) && restricts mask .unlicensedSecondary

/-- Ethernet APNs need the feature. -/
@[req "REQ-29272-7.3.10.1-124" "REQ-29272-7.3.10.1-125"]
theorem apnsFor_ethernet (s : FeatureSet) (l : List ApnConfig) (h : S6Feature.ethernetPdnApns ∉ s) :
    ∀ a ∈ apnsFor s l, a.category ≠ .ethernet := by
  intro a ha e
  simp [apnsFor, List.mem_filter, e, h] at ha

/-- Long SCEF Reference IDs need "Extended Reference IDs". -/
@[req "REQ-29272-7.3.10.1-126"]
def longReferenceAllowed (indicated : FeatureSet) : Bool := .extendedReferenceIds ∈ indicated

end FiveGLean.TS29272
