/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.201 clauses 4 and 5: general description of the NR physical layer

The general description is a structural document: protocol architecture, multiple access,
physical channels and modulation schemes, coding, procedures, measurements, Ambient IoT and
the list of physical layer specifications. The statements are encoded here as data; the
agreement of that data with the detailed models of TS 38.211, 38.212 and 38.214 is proved
in `FiveGLean.TS38201.Links`.
-/

namespace FiveGLean.TS38201

/-! ## Relation to other layers (4.1) -/

/-- Layers and sublayers around the physical layer (Figure 1). -/
inductive Layer | phy | mac | rlc | rrc
  deriving DecidableEq, Repr

/-- The two kinds of radio interface described. -/
inductive Interface
  /-- UE - gNB, gNB - gNB, IAB DU - MT/UE, gNB - NCR-MT, UE - UE. -/
  | nr
  /-- Ambient IoT device - reader. -/
  | ambientIoT
  deriving DecidableEq, Repr

/-- End points joined by the NR radio interface. -/
inductive NrLink | ueGnb | gnbGnb | iabDuToMtUe | gnbNcrMt | ueUe
  deriving DecidableEq, Repr

@[req "REQ-38201-4.1.1-001"]
def NrLink.all : List NrLink := [.ueGnb, .gnbGnb, .iabDuToMtUe, .gnbNcrMt, .ueUe]

/-- Sublayers that the physical layer interfaces (its service access points). There is no
RRC layer between an Ambient IoT device and its reader. -/
@[req "REQ-38201-4.1.1-007" "REQ-38201-4.1.1A-002" "REQ-38201-4.1.1A-001"]
def phyInterfaces : Interface → List Layer
  | .nr => [.mac, .rrc]
  | .ambientIoT => [.mac]

/-- Ambient IoT transport channels (reader to device, device to reader). -/
inductive AiotTransport | r2d | d2r
  deriving DecidableEq, Repr

@[req "REQ-38201-4.1.1A-003"]
def AiotTransport.all : List AiotTransport := [.r2d, .d2r]

/-- Services offered by a layer: the physical layer offers transport channels to MAC, MAC
offers logical channels to RLC. -/
inductive ChannelKind | transport | logical
  deriving DecidableEq, Repr

/-- What the kind of a channel is characterised by. -/
inductive Characterisation | howTransferred | typeOfInformation
  deriving DecidableEq, Repr

@[req "REQ-38201-4.1.1-009" "REQ-38201-4.1.1-011" "REQ-38201-4.1.2-001" "REQ-38201-4.1.2-002"]
def offeredBy : ChannelKind → Layer × Layer
  | .transport => (.phy, .mac)
  | .logical => (.mac, .rlc)

@[req "REQ-38201-4.1.1-010" "REQ-38201-4.1.1-012"]
def characterisedBy : ChannelKind → Characterisation
  | .transport => .howTransferred
  | .logical => .typeOfInformation

/-- MAC is the only layer that receives transport channels from the physical layer. -/
theorem transport_to_mac : (offeredBy .transport) = (.phy, .mac) ∧
    Layer.mac ∈ phyInterfaces .nr ∧ Layer.mac ∈ phyInterfaces .ambientIoT := by decide

/-! ## Multiple access and duplex (4.2.1) -/

inductive Direction | downlink | uplink | sidelink
  deriving DecidableEq, Repr

/-- OFDM with cyclic prefix, and DFT-spread OFDM with cyclic prefix. -/
inductive Waveform | cpOfdm | dftSOfdm
  deriving DecidableEq, Repr

/-- Waveforms stated for the downlink and the uplink. -/
@[req "REQ-38201-4.2.1-001" "REQ-38201-4.2.1-002"]
def waveforms : Direction → List Waveform
  | .uplink => [.cpOfdm, .dftSOfdm]
  | _ => [.cpOfdm]

/-- DFT-s-OFDM is an uplink addition. -/
theorem dft_uplink_only (d : Direction) : .dftSOfdm ∈ waveforms d ↔ d = .uplink := by
  cases d <;> decide

/-- Paired spectrum uses FDD, unpaired spectrum uses TDD. -/
inductive Spectrum | paired | unpaired
  deriving DecidableEq, Repr

inductive Duplex | fdd | tdd
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.1-003"]
def duplexFor : Spectrum → Duplex
  | .paired => .fdd
  | .unpaired => .tdd

/-- Subcarriers per resource block. -/
@[req "REQ-38201-4.2.1-004" "REQ-38201-4.2.1-005"]
def subcarriersPerRb : Nat := 12

/-! ## Physical channels, signals and modulation (4.2.2) -/

inductive PhyChannel
  | pdsch | pdcch | pbch
  | prach | pusch | pucch
  | psbch | pscch | psfch | pssch
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.2-001" "REQ-38201-4.2.2-002" "REQ-38201-4.2.2-003" "REQ-38201-4.2.2-004"]
def downlinkChannels : List PhyChannel := [.pdsch, .pdcch, .pbch]

@[req "REQ-38201-4.2.2-005" "REQ-38201-4.2.2-006" "REQ-38201-4.2.2-007" "REQ-38201-4.2.2-008"]
def uplinkChannels : List PhyChannel := [.prach, .pusch, .pucch]

@[req "REQ-38201-4.2.2-009" "REQ-38201-4.2.2-010" "REQ-38201-4.2.2-011"]
def sidelinkChannels : List PhyChannel := [.psbch, .pscch, .psfch, .pssch]

@[req "REQ-38201-4.2.2-012" "REQ-38201-4.2.2-013"]
def channelsOf : Direction → List PhyChannel
  | .downlink => downlinkChannels
  | .uplink => uplinkChannels
  | .sidelink => sidelinkChannels

/-- Every channel belongs to exactly one direction. -/
theorem channel_one_direction (c : PhyChannel) :
    ([Direction.downlink, .uplink, .sidelink].filter fun d => (channelsOf d).contains c).length = 1 := by
  cases c <;> rfl

/-- Physical signals (as opposed to channels). -/
inductive Signal | reference | pss | sss | wakeUp | lowPowerSync
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.2-014"]
def Signal.all : List Signal := [.reference, .pss, .sss, .wakeUp, .lowPowerSync]

/-- Modulation schemes named by TS 38.201. -/
inductive Modulation | piHalfBpsk | qpsk | qam16 | qam64 | qam256 | qam1024
  deriving DecidableEq, Repr

/-- Bits per modulation symbol. -/
def Modulation.bits : Modulation → Nat
  | .piHalfBpsk => 1 | .qpsk => 2 | .qam16 => 4 | .qam64 => 6 | .qam256 => 8 | .qam1024 => 10

@[req "REQ-38201-4.2.2-015" "REQ-38201-4.2.2-016"]
def downlinkModulations : List Modulation := [.qpsk, .qam16, .qam64, .qam256, .qam1024]

@[req "REQ-38201-4.2.2-017"]
def uplinkModulations : Waveform → List Modulation
  | .cpOfdm => [.qpsk, .qam16, .qam64, .qam256]
  | .dftSOfdm => [.piHalfBpsk, .qpsk, .qam16, .qam64, .qam256]

/-- π/2-BPSK is the only scheme that transform precoding adds in the uplink. -/
theorem piHalf_only_dft : uplinkModulations .dftSOfdm = .piHalfBpsk :: uplinkModulations .cpOfdm := rfl

/-! ## Channel coding (4.2.3) -/

/-- Channel coding schemes of NR. -/
inductive Coding | ldpc | polar
  deriving DecidableEq, Repr

/-- What is coded. -/
inductive CodedData | transportBlock | pbch | control
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.3-001" "REQ-38201-4.2.3-004"]
def codingOf : CodedData → Coding
  | .transportBlock => .ldpc
  | .pbch => .polar
  | .control => .polar

/-- Rate matching operations. -/
inductive RateMatchingOp | puncturing | shortening | repetition
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.3-005"]
def RateMatchingOp.all : List RateMatchingOp := [.puncturing, .shortening, .repetition]

/-! ## Procedures and measurements (4.2.4, 4.2.5) -/

inductive Procedure
  | cellSearch | powerControl | uplinkSyncTiming | randomAccess | harq | beamCsi | sidelink
  | channelAccess
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.4-001" "REQ-38201-4.2.4-002" "REQ-38201-4.2.4-003" "REQ-38201-4.2.4-004"]
def procedures : List Procedure :=
  [.cellSearch, .powerControl, .uplinkSyncTiming, .randomAccess, .harq, .beamCsi, .sidelink,
    .channelAccess]

@[req "REQ-38201-4.2.4-005" "REQ-38201-4.2.4-006" "REQ-38201-4.2.4-007" "REQ-38201-4.2.4-008"]
theorem procedures_middle :
    [Procedure.uplinkSyncTiming, .randomAccess, .harq, .beamCsi] ⊆ procedures := by decide

@[req "REQ-38201-4.2.4-009" "REQ-38201-4.2.4-010"]
theorem procedures_last : [Procedure.sidelink, .channelAccess] ⊆ procedures := by decide

/-- Who measures radio characteristics. -/
inductive Measurer | ue | network
  deriving DecidableEq, Repr

inductive MeasurementPurpose
  | intraFreqHandover | interFreqHandover | interRatHandover | timing | rrm
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.5-001"]
def measurers : List Measurer := [.ue, .network]

@[req "REQ-38201-4.2.5-002"]
def measurementPurposes : List MeasurementPurpose :=
  [.intraFreqHandover, .interFreqHandover, .interRatHandover, .timing, .rrm]

/-- Radio access technologies towards which inter-RAT handover measurements are defined. -/
inductive Rat | eutra
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.5-003"]
def interRatTargets : List Rat := [.eutra]

/-! ## Ambient IoT (4.2.6) -/

inductive AiotChannel | prdch | pdrch
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.6-001" "REQ-38201-4.2.6-002" "REQ-38201-4.2.6-003" "REQ-38201-4.2.6-004"]
def aiotChannel : AiotTransport → AiotChannel
  | .r2d => .prdch
  | .d2r => .pdrch

inductive AiotSignal | rTas | r2dPostamble | d2rAmble
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.6-005"]
def AiotSignal.all : List AiotSignal := [.rTas, .r2dPostamble, .d2rAmble]

/-- Modulations of Ambient IoT: line coding with OOK downstream, OOK or BPSK upstream. -/
inductive AiotModulation | lineCodedOok | ook | bpsk
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.6-006" "REQ-38201-4.2.6-007" "REQ-38201-4.2.6-008"]
def aiotModulations : AiotTransport → List AiotModulation
  | .r2d => [.lineCodedOok]
  | .d2r => [.ook, .bpsk]

/-- Channel coding of D2R; no channel code is stated for R2D. -/
inductive AiotCoding | tailBitingConvolutional
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.6-009"]
def aiotCoding : AiotTransport → Option AiotCoding
  | .r2d => none
  | .d2r => some .tailBitingConvolutional

inductive AiotProcedure | pdrchAndAmbleTx | rTasRx | prdchRx | r2dMonitoring
  deriving DecidableEq, Repr

@[req "REQ-38201-4.2.6-010" "REQ-38201-4.2.6-011" "REQ-38201-4.2.6-012" "REQ-38201-4.2.6-013"]
def aiotProcedures : List AiotProcedure := [.pdrchAndAmbleTx, .rTasRx, .prdchRx, .r2dMonitoring]

@[req "REQ-38201-4.2.6-014"]
theorem aiot_monitoring : AiotProcedure.r2dMonitoring ∈ aiotProcedures := by decide

end FiveGLean.TS38201
