/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38201.General
import FiveGLean.TS38212.Bch

/-!
# TS 38.202 clauses 4, 5 and 7: services and model of the physical layer

The physical layer carries transport blocks of transport channels for MAC. The model of
each transport channel is the list of processing steps that higher layers can see or
configure (Figures 5.x-1).
-/

namespace FiveGLean.TS38202

open TS38201

/-- NR transport channels. -/
inductive TransportChannel | ulSch | rach | dlSch | bch | pch | slSch | slBch
  deriving DecidableEq, Repr

/-- Unit of data exchanged between MAC and the physical layer. -/
@[req "REQ-38202-4.1-001" "REQ-38202-4.1-002" "REQ-38202-4.1-003"]
structure TransportBlock where
  channel : TransportChannel
  data : List Bool
  deriving DecidableEq, Repr

/-- The physical channel that carries each transport channel (clause 5 and the tables of
clause 6). The PCH is carried on the PDSCH. -/
@[req "REQ-38202-5.2.3-002" "REQ-38202-5.1.1-001" "REQ-38202-5.2.1-001" "REQ-38202-5.3.1-001"]
def physicalChannel : TransportChannel → PhyChannel
  | .ulSch => .pusch
  | .rach => .prach
  | .dlSch => .pdsch
  | .bch => .pbch
  | .pch => .pdsch
  | .slSch => .pssch
  | .slBch => .psbch

/-- Direction of a transport channel. -/
def TransportChannel.direction : TransportChannel → Direction
  | .ulSch | .rach => .uplink
  | .dlSch | .bch | .pch => .downlink
  | .slSch | .slBch => .sidelink

/-- A transport channel is carried on a physical channel of its own direction. -/
theorem physicalChannel_direction (t : TransportChannel) :
    physicalChannel t ∈ channelsOf t.direction := by cases t <;> decide

/-- Only the DL-SCH and the PCH share a physical channel. -/
theorem physicalChannel_shared (a b : TransportChannel) (h : physicalChannel a = physicalChannel b)
    (hne : a ≠ b) : physicalChannel a = .pdsch := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl hne | cases h

/-! ## Functions of the physical layer (4.2) -/

/-- Functions needed for the data transport service. -/
inductive Function
  | errorDetection | fec | harqSoftCombining | rateMatching | channelMapping | powerWeighting
  | modulation | synchronisation | measurements | mimo | rf
  deriving DecidableEq, Repr

@[req "REQ-38202-4.2-001" "REQ-38202-4.2-002" "REQ-38202-4.2-003" "REQ-38202-4.2-004"]
def functionsHead : List Function := [.errorDetection, .fec, .harqSoftCombining]

@[req "REQ-38202-4.2-005" "REQ-38202-4.2-006" "REQ-38202-4.2-007" "REQ-38202-4.2-008"]
def functionsMid : List Function :=
  [.rateMatching, .channelMapping, .powerWeighting, .modulation]

@[req "REQ-38202-4.2-009" "REQ-38202-4.2-010" "REQ-38202-4.2-011" "REQ-38202-4.2-012"]
def functionsTail : List Function := [.synchronisation, .measurements, .mimo, .rf]

def functions : List Function := functionsHead ++ functionsMid ++ functionsTail

theorem functions_complete (f : Function) : f ∈ functions := by cases f <;> decide

/-! ## Physical layer model (5) -/

/-- What the model captures. -/
inductive ModelAspect | dataStructure | configuration | indications
  deriving DecidableEq, Repr

@[req "REQ-38202-5-001" "REQ-38202-5-002" "REQ-38202-5-003" "REQ-38202-5-004"]
def modelAspects : List ModelAspect := [.dataStructure, .configuration, .indications]

@[req "REQ-38202-5-005" "REQ-38202-4.2-013"]
theorem indications_modelled : ModelAspect.indications ∈ modelAspects := by decide

/-- Processing steps of the models. -/
inductive Step
  | higherLayerData | crc | fecRateMatching | dataModulation | resourceMapping | multiAntenna
  | l1ControlHarq
  deriving DecidableEq, Repr

/-- The six steps common to every modelled transport channel. -/
def commonSteps : List Step :=
  [.higherLayerData, .crc, .fecRateMatching, .dataModulation, .resourceMapping, .multiAntenna]

/-- Steps of each model. RACH is not a processing chain (see `PrachFormat`). -/
def steps : TransportChannel → List Step
  | .ulSch | .dlSch | .slSch => commonSteps ++ [.l1ControlHarq]
  | .bch | .pch | .slBch => commonSteps
  | .rach => []

@[req "REQ-38202-5.1.1-003" "REQ-38202-5.1.1-004" "REQ-38202-5.1.1-005" "REQ-38202-5.1.1-006"]
theorem ulSch_head : steps .ulSch =
    [.higherLayerData, .crc, .fecRateMatching, .dataModulation, .resourceMapping, .multiAntenna,
      .l1ControlHarq] := rfl

@[req "REQ-38202-5.1.1-007" "REQ-38202-5.1.1-008" "REQ-38202-5.1.1-009"]
theorem ulSch_tail : [Step.resourceMapping, .multiAntenna, .l1ControlHarq] ⊆ steps .ulSch := by
  decide

@[req "REQ-38202-5.2.1-003" "REQ-38202-5.2.1-004" "REQ-38202-5.2.1-005" "REQ-38202-5.2.1-006"]
theorem dlSch_steps : steps .dlSch = steps .ulSch := rfl

@[req "REQ-38202-5.2.1-007" "REQ-38202-5.2.1-008" "REQ-38202-5.2.1-009"]
theorem dlSch_tail : [Step.resourceMapping, .multiAntenna, .l1ControlHarq] ⊆ steps .dlSch := by
  decide

@[req "REQ-38202-5.3.1-003" "REQ-38202-5.3.1-004" "REQ-38202-5.3.1-005" "REQ-38202-5.3.1-006"]
theorem slSch_steps : steps .slSch = steps .ulSch := rfl

@[req "REQ-38202-5.3.1-007" "REQ-38202-5.3.1-008" "REQ-38202-5.3.1-009"]
theorem slSch_tail : [Step.resourceMapping, .multiAntenna, .l1ControlHarq] ⊆ steps .slSch := by
  decide

@[req "REQ-38202-5.2.2-004" "REQ-38202-5.2.2-005" "REQ-38202-5.2.2-006" "REQ-38202-5.2.2-007"]
theorem bch_steps : steps .bch = commonSteps := rfl

@[req "REQ-38202-5.2.2-008" "REQ-38202-5.2.2-009" "REQ-38202-5.2.2-003"]
theorem bch_tail : [Step.resourceMapping, .multiAntenna] ⊆ steps .bch := by decide

@[req "REQ-38202-5.2.3-004" "REQ-38202-5.2.3-005" "REQ-38202-5.2.3-006" "REQ-38202-5.2.3-007"]
theorem pch_steps : steps .pch = commonSteps := rfl

@[req "REQ-38202-5.2.3-008" "REQ-38202-5.2.3-009" "REQ-38202-5.2.3-001"]
theorem pch_tail : [Step.resourceMapping, .multiAntenna] ⊆ steps .pch := by decide

@[req "REQ-38202-5.3.2-004" "REQ-38202-5.3.2-005" "REQ-38202-5.3.2-006" "REQ-38202-5.3.2-007"]
theorem slBch_steps : steps .slBch = commonSteps := rfl

@[req "REQ-38202-5.3.2-008" "REQ-38202-5.3.2-009" "REQ-38202-5.3.2-003"]
theorem slBch_tail : [Step.resourceMapping, .multiAntenna] ⊆ steps .slBch := by decide

/-- L1 control and HARQ signalling support exactly the shared channels. -/
theorem harq_only_shared (t : TransportChannel) :
    Step.l1ControlHarq ∈ steps t ↔ t = .ulSch ∨ t = .dlSch ∨ t = .slSch := by
  cases t <;> decide

/-! ## Fixed transport formats and the random access preamble -/

/-- A PRACH preamble: cyclic prefix, preamble, then a guard time with no transmission.
Durations are in any common time unit. -/
@[req "REQ-38202-5.1.2-001"]
structure PrachFormat where
  cyclicPrefix : Nat
  preamble : Nat
  guard : Nat
  deriving DecidableEq, Repr

/-- Time during which the preamble format transmits. -/
def PrachFormat.transmitted (f : PrachFormat) : Nat := f.cyclicPrefix + f.preamble

def PrachFormat.total (f : PrachFormat) : Nat := f.transmitted + f.guard

/-- Transport formats that higher layers cannot choose. -/
@[req "REQ-38202-5.2.2-001" "REQ-38202-5.3.2-001"]
def fixedFormat : TransportChannel → Bool
  | .bch | .slBch => true
  | _ => false

/-- BCH transport time interval in milliseconds: one transport block every 80 ms. -/
@[req "REQ-38202-5.2.2-002"]
def bchTtiMs : Nat := 80

/-- BCH transport block index of a system frame number (frames of 10 ms). -/
def bchBlockIndex (sfn : Nat) : Nat := sfn / (bchTtiMs / 10)

/-- The six most significant bits of the 10-bit SFN, carried inside the BCH transport
block (the MIB), do not change within a BCH transmission interval; the four least
significant bits are added by the physical layer (TS 38.212 clause 7.1.1). -/
theorem mib_sfn_stable (a b : Nat) (h : bchBlockIndex a = bchBlockIndex b) : a / 16 = b / 16 := by
  unfold bchBlockIndex bchTtiMs at h
  omega

/-- One SL-BCH transport block in every slot in which the UE transmits SL-BCH, and none
otherwise. -/
@[req "REQ-38202-5.3.2-002"]
def slBchBlocks (configured transmitting : Bool) : Nat :=
  if configured && transmitting then 1 else 0

/-! ## Measurements (7) -/

/-- The list and definitions of the UE measurements are those of TS 38.215
(`FiveGLean.TS38215`). -/
@[req "REQ-38202-7.1-001"]
def measurementSpec : String := "38.215"

end FiveGLean.TS38202
