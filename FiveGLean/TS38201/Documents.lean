/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.201 clause 5: the physical layer specifications

The 38.200 series and the topics each document specifies, encoded as data so that the
partition of topics between the documents can be checked.
-/

namespace FiveGLean.TS38201

/-- The physical layer documents listed by clause 5.1, with TS 38.201 itself. -/
inductive Doc | d201 | d202 | d211 | d212 | d213 | d214 | d215 | d37213
  deriving DecidableEq, Repr

/-- The general document and the seven other documents. -/
@[req "REQ-38201-5.1-001"]
def Doc.all : List Doc := [.d201, .d202, .d211, .d212, .d213, .d214, .d215, .d37213]

theorem seven_other_documents : (Doc.all.filter (· != .d201)).length = 7 := by decide

/-- Topics named by the scopes of clauses 5.2 to 5.9. -/
inductive Topic
  -- 38.201
  | contents | whereToFind
  -- 38.202
  | services | ueModel | parallelTransmission | measurementsProvided
  -- 38.211
  | channelDefinitions | frameStructure | modulationMapping | ofdmGeneration | upconversion
  | layerMappingPrecoding | sharedChannels | referenceSignals | prach | syncSignals
  | wakeUpSignals
  -- 38.212
  | codingSchemes | rateMatching | uplinkData | downlinkData | sidelinkData
  -- 38.213
  | synchronization | uplinkPowerControl | randomAccess | uciReporting | controlReception
  -- 38.214
  | dataPowerControl | pdschProcedures | puschProcedures | psschProcedures
  -- 38.215
  | measurementControl | measurementCapabilities
  -- 37.213
  | dlChannelAccess | ulChannelAccess | slChannelAccess
  deriving DecidableEq, Repr

@[req "REQ-38201-5.2-001" "REQ-38201-5.2-002" "REQ-38201-5.2-003"]
def topics201 : List Topic := [.contents, .whereToFind]

@[req "REQ-38201-5.3-001" "REQ-38201-5.3-002" "REQ-38201-5.3-003" "REQ-38201-5.3-004"]
def topics202 : List Topic := [.services, .ueModel, .parallelTransmission, .measurementsProvided]

@[req "REQ-38201-5.3-005"]
theorem measurements_in_202 : Topic.measurementsProvided ∈ topics202 := by decide

@[req "REQ-38201-5.4-001" "REQ-38201-5.4-002" "REQ-38201-5.4-003" "REQ-38201-5.4-004"]
def topics211Head : List Topic := [.channelDefinitions, .frameStructure, .modulationMapping]

@[req "REQ-38201-5.4-005" "REQ-38201-5.4-006" "REQ-38201-5.4-007" "REQ-38201-5.4-008"]
def topics211Mid : List Topic :=
  [.ofdmGeneration, .upconversion, .layerMappingPrecoding, .sharedChannels]

@[req "REQ-38201-5.4-009" "REQ-38201-5.4-010" "REQ-38201-5.4-011" "REQ-38201-5.4-012"]
def topics211Tail : List Topic := [.referenceSignals, .prach, .syncSignals, .wakeUpSignals]

@[req "REQ-38201-5.5-001" "REQ-38201-5.5-002" "REQ-38201-5.5-003"]
def topics212Coding : List Topic := [.codingSchemes, .rateMatching]

@[req "REQ-38201-5.5-004" "REQ-38201-5.5-005" "REQ-38201-5.5-006"]
def topics212Data : List Topic := [.uplinkData, .downlinkData, .sidelinkData]

@[req "REQ-38201-5.6-001" "REQ-38201-5.6-002" "REQ-38201-5.6-003" "REQ-38201-5.6-004"]
def topics213Head : List Topic := [.synchronization, .uplinkPowerControl, .randomAccess]

@[req "REQ-38201-5.6-005" "REQ-38201-5.6-006"]
def topics213Tail : List Topic := [.uciReporting, .controlReception]

@[req "REQ-38201-5.7-001" "REQ-38201-5.7-002" "REQ-38201-5.7-003" "REQ-38201-5.7-004"]
def topics214 : List Topic := [.dataPowerControl, .pdschProcedures, .puschProcedures]

@[req "REQ-38201-5.7-005"]
def topics214Sidelink : List Topic := [.psschProcedures]

@[req "REQ-38201-5.8-001" "REQ-38201-5.8-002" "REQ-38201-5.8-003"]
def topics215 : List Topic := [.measurementControl, .measurementCapabilities]

@[req "REQ-38201-5.9-001" "REQ-38201-5.9-002" "REQ-38201-5.9-003" "REQ-38201-5.9-004"]
def topics37213 : List Topic := [.dlChannelAccess, .ulChannelAccess, .slChannelAccess]

/-- The topics of each document. -/
def Doc.topics : Doc → List Topic
  | .d201 => topics201
  | .d202 => topics202
  | .d211 => topics211Head ++ topics211Mid ++ topics211Tail
  | .d212 => topics212Coding ++ topics212Data
  | .d213 => topics213Head ++ topics213Tail
  | .d214 => topics214 ++ topics214Sidelink
  | .d215 => topics215
  | .d37213 => topics37213

/-- No topic is assigned to two documents. -/
theorem topics_disjoint : (Doc.all.flatMap Doc.topics).Nodup := by decide

/-- Every topic has a home document. -/
theorem topic_has_document (t : Topic) : ∃ d : Doc, t ∈ d.topics := by
  cases t <;>
    first
    | exact ⟨Doc.d201, by decide⟩ | exact ⟨Doc.d202, by decide⟩ | exact ⟨Doc.d211, by decide⟩
    | exact ⟨Doc.d212, by decide⟩ | exact ⟨Doc.d213, by decide⟩ | exact ⟨Doc.d214, by decide⟩
    | exact ⟨Doc.d215, by decide⟩ | exact ⟨Doc.d37213, by decide⟩

/-! ## The Ambient IoT document (5.10) -/

inductive AiotTopic | structures | channelGeneration | procedures
  deriving DecidableEq, Repr

@[req "REQ-38201-5.10-001" "REQ-38201-5.10-002" "REQ-38201-5.10-003" "REQ-38201-5.10-004"]
def aiotTopics : List AiotTopic := [.structures, .channelGeneration, .procedures]

end FiveGLean.TS38201
