/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38306.Bandwidth

/-!
# Mandatory values, defaults and value constraints

Sentences of clause 4.2 that fix a value the UE has to support, a value to assume when a field is
absent, or a relation between the values of two fields.
-/

namespace FiveGLean.TS38306

/-! ## ROHC and uplink data compression (clause 4.2.4) -/

/-- ROHC profile 0x0000, the uncompressed profile. -/
def rohcUncompressed : Nat := 0x0000

/-- The profiles an IMS voice capable UE has to indicate. -/
def imsRohcProfiles : List Nat := [0x0000, 0x0001, 0x0002]

/-- A UE that supports a ROHC profile, downlink and uplink or uplink only, supports the
uncompressed one. -/
@[req "REQ-38306-4.2.4-004" "REQ-38306-4.2.4-009"]
def RohcProfilesOk (profiles uplinkOnly : List Nat) : Prop :=
  (profiles ≠ [] → rohcUncompressed ∈ profiles) ∧
  (uplinkOnly ≠ [] → rohcUncompressed ∈ profiles ++ uplinkOnly)

/-- An IMS voice capable UE indicates the profiles 0x0000, 0x0001 and 0x0002. -/
@[req "REQ-38306-4.2.4-005"]
def ImsRohcOk (profiles : List Nat) : Prop := ∀ p ∈ imsRohcProfiles, p ∈ profiles

/-- The IMS voice profiles include the uncompressed one. -/
theorem ImsRohcOk.rohcProfilesOk {profiles : List Nat} (h : ImsRohcOk profiles) :
    RohcProfilesOk profiles [] :=
  ⟨fun _ => h _ (by simp [imsRohcProfiles, rohcUncompressed]), fun h' => absurd rfl h'⟩

/-- Compression buffer in bytes per UDC DRB. -/
@[req "REQ-38306-4.2.4-008"]
def udcBufferBytesPerDrb : Nat := 2048

/-- UDC DRBs a UE that supports uplink data compression can handle. -/
@[req "REQ-38306-4.2.4-008"]
def udcMaxDrbs : Nat := 2

/-! ## Defaults and minima of clauses 4.2.7 and 4.2.9 -/

/-- Antenna ports per CSI-RS resource a UE supports for type I single panel codebooks with one
active resource, whatever `supportedCSI-RS-ResourceList` says. -/
@[req "REQ-38306-4.2.7.2-078" "REQ-38306-4.2.7.2-079" "REQ-38306-4.2.7.2-080"]
def minTxPortsSinglePanel (fr : FR) (widebandReport : Bool) : Nat :=
  match fr with
  | .fr1 => if widebandReport then 8 else 4
  | .fr2 => 2

/-- At least one triplet of `supportedCSI-RS-ResourceListAlt` has this many ports or more. -/
@[req "REQ-38306-4.2.7.2-082" "REQ-38306-4.2.7.2-083"]
def AltResourceListOk (fr : FR) (portsPerResource : List Nat) : Prop :=
  ∃ p ∈ portsPerResource, (match fr with | .fr1 => 8 | .fr2 => 2) ≤ p

instance (fr : FR) (l : List Nat) : Decidable (AltResourceListOk fr l) := by
  unfold AltResourceListOk
  exact inferInstance

/-- UL duty cycle limit in percent when neither the field nor its MPE variant is signalled: 50%
for power class 2 and 25% for power class 1.5. -/
@[req "REQ-38306-4.2.7.2-254" "REQ-38306-4.2.7.2-255"]
def defaultDutyCyclePercent (powerClass15 : Bool) : Nat := if powerClass15 then 25 else 50

/-- NR uplink share in percent for an EUTRA TDD uplink-downlink configuration when the field is
absent. -/
@[req "REQ-38306-4.2.7.9-009" "REQ-38306-4.2.7.9-010"]
def defaultNrUplinkPercent : Nat := 30

/-- Additional processing time in milliseconds when the field is absent. -/
@[req "REQ-38306-4.2.7.2-320"]
def defaultAdditionalProcessingTimeMs : Nat := 5

/-- The modulation order assumed for a band where none is signalled: 64QAM. -/
@[req "REQ-38306-4.2.7.6-022" "REQ-38306-4.2.7.8-024"]
def defaultModulationOrder (signalled : Option Nat) : Nat := signalled.getD 6

/-- The network may use a higher order than the per serving cell field if the UE supports that
order in the band. -/
@[req "REQ-38306-4.2.7.6-021" "REQ-38306-4.2.7.8-023"]
def modulationAllowed (perCell perBand used : Nat) : Bool := used ≤ perCell || used ≤ perBand

/-! ## Frequency separation (clause 4.2.7.5) -/

/-- The sum of the two separations is at most 2400 MHz and, when the DL only one is set, more
than 1400 MHz. -/
@[req "REQ-38306-4.2.7.5-013" "REQ-38306-4.2.7.5-014"]
def FreqSeparationOk (separation : Nat) (dlOnly : Option Nat) : Prop :=
  ∀ x ∈ dlOnly, 1400 < separation + x ∧ separation + x ≤ 2400

instance (s : Nat) (d : Option Nat) : Decidable (FreqSeparationOk s d) := by
  unfold FreqSeparationOk
  exact inferInstance

/-- The value of the field without suffix when the `-v1620` field has the value `v`: the largest
allowed value below `v`. -/
@[req "REQ-38306-4.2.7.5-011" "REQ-38306-4.2.7.7-006"]
def nearestSmaller (allowed : List Nat) (v : Nat) : Option Nat := (allowed.filter (· < v)).max?

/-- The nearest smaller value is an allowed one and below `v`. -/
theorem nearestSmaller_mem {allowed : List Nat} {v x : Nat}
    (h : nearestSmaller allowed v = some x) : x ∈ allowed ∧ x < v := by
  have := List.max?_mem h
  rw [List.mem_filter] at this
  exact ⟨this.1, by simpa using this.2⟩

/-! ## Channel bandwidths (clauses 4.2.7.2, 4.2.7.6 and 4.2.7.8) -/

/-- The channel bandwidths in MHz that are mandatory for a sub-carrier spacing in FR2. -/
@[req "REQ-38306-4.2.7.2-042" "REQ-38306-4.2.7.2-044" "REQ-38306-4.2.7.2-046"]
def mandatoryBwFr2 (scsKhz : Nat) : List Nat :=
  if scsKhz = 120 then [100, 400] else if scsKhz = 480 ∨ scsKhz = 960 then [400] else []

/-- The bits of the mandatory bandwidths are set. -/
@[req "REQ-38306-4.2.7.2-056" "REQ-38306-4.2.7.2-058" "REQ-38306-4.2.7.2-060"]
def MandatoryBwOk (scsKhz : Nat) (indicated : List Nat) : Prop :=
  ∀ bw ∈ mandatoryBwFr2 scsKhz, bw ∈ indicated

/-- The 200 MHz bit of `channelBWs` is set, except for NTN bands. -/
@[req "REQ-38306-4.2.7.2-034" "REQ-38306-4.2.7.2-048"]
def Bw200Ok (ntnBand : Bool) (indicated : List Nat) : Prop := ntnBand = false → 200 ∈ indicated

/-- The widest channel a (e)RedCap UE can use: 20 MHz in FR1, 100 MHz in FR2. -/
@[req "REQ-38306-4.2.7.6-018" "REQ-38306-4.2.7.8-020"]
def redCapMaxBwMhz (fr : FR) : Nat :=
  match fr with
  | .fr1 => 20
  | .fr2 => 100

/-- The maximum bandwidth a (e)RedCap UE indicates in a band: the largest channel bandwidth of the
band within the (e)RedCap limit. -/
@[req "REQ-38306-4.2.7.2-036" "REQ-38306-4.2.7.2-050"]
def redCapBandwidth (fr : FR) (bandChannels : List Nat) : Option Nat :=
  (bandChannels.filter (· ≤ redCapMaxBwMhz fr)).max?

/-- A (e)RedCap bandwidth is a channel bandwidth of the band within the limit. -/
theorem redCapBandwidth_spec {fr : FR} {chans : List Nat} {x : Nat}
    (h : redCapBandwidth fr chans = some x) : x ∈ chans ∧ x ≤ redCapMaxBwMhz fr := by
  have := List.max?_mem h
  rw [List.mem_filter] at this
  exact ⟨this.1, by simpa using this.2⟩

/-- BCS4 and BCS5 are not both set for a band combination. -/
@[req "REQ-38306-4.2.7.1-027"]
def BcsOk (bcs4 bcs5 : Bool) : Prop := (bcs4 && bcs5) = false

/-! ## HARQ processes and RE mapping -/

/-- Supporting 32 HARQ processes at 480/960 kHz implies 32 at 120 kHz in FR2-2, for DL and UL
alike. -/
@[req "REQ-38306-4.2.7.2-602" "REQ-38306-4.2.7.2-604"]
def Harq32Ok (at480or960 at120 : Bool) : Prop := at480or960 = true → at120 = true

/-- The smallest `pdsch-RE-MappingFR1` or `FR2` values: symbol and slot numbers of patterns. -/
@[req "REQ-38306-4.2.7.10-036" "REQ-38306-4.2.7.10-038"]
def minRePatterns (fr : FR) : Nat × Nat :=
  match fr with
  | .fr1 => (10, 16)
  | .fr2 => (6, 16)

/-- What the network assumes about the RE mapping fields: the indicated values, or the required
minima when the UE did not include them. -/
@[req "REQ-38306-4.2.7.10-037" "REQ-38306-4.2.7.10-039"]
def assumedRePatterns (fr : FR) (indicated : Option (Nat × Nat)) : Nat × Nat :=
  indicated.getD (minRePatterns fr)

/-- The gap pattern bits of clause 4.2.9 that have to be set: 2, 3 and 11 for every UE; 13, 14,
17, 18 and 19 for a UE with an FR2 band that is NR standalone capable, or (NG)EN-DC capable with
`independentGapConfig`. -/
@[req "REQ-38306-4.2.9-065" "REQ-38306-4.2.9-067"]
def mandatoryGapPatterns (fr2Band standalone enDcIndependentGap : Bool) : List Nat :=
  [2, 3, 11] ++
    (if fr2Band && (standalone || enDcIndependentGap) then [13, 14, 17, 18, 19] else [])

/-- The value of a capability that has to cover the number of NGSO satellites within one SMTC. -/
@[req "REQ-38306-4.2.7.2-246"]
def CoversSatellites (value satellitesPerSmtc : Nat) : Prop := satellitesPerSmtc ≤ value

/-- "both" for one band excludes `referenceBand` and `scellWithoutSSB` for the other bands. -/
@[req "REQ-38306-4.2.7.5-052"]
def SsbIndicationOk (values : List String) : Prop :=
  "both" ∈ values → "referenceBand" ∉ values ∧ "scellWithoutSSB" ∉ values

/-! ## Coherent codebook subsets -/

/-- The coherence levels of a codebook subset. -/
inductive Coherence where
  | nonCoherent
  | partialCoherent
  | fullCoherent
  deriving DecidableEq, Repr

/-- The subsets that have to be supported along with a level: full coherence includes partial and
non coherence, partial coherence includes non coherence. -/
@[req "REQ-38306-4.2.7.2-392" "REQ-38306-4.2.7.2-393"]
def Coherence.implied : Coherence → List Coherence
  | .nonCoherent => [.nonCoherent]
  | .partialCoherent => [.partialCoherent, .nonCoherent]
  | .fullCoherent => [.fullCoherent, .partialCoherent, .nonCoherent]

/-- A set of supported subsets contains everything its members imply. -/
def CoherenceClosed (s : List Coherence) : Prop := ∀ c ∈ s, ∀ d ∈ c.implied, d ∈ s

/-- With full coherence, non coherence is supported (as in the UL full power fields). -/
@[req "REQ-38306-4.2.7.1-039" "REQ-38306-4.2.7.1-040" "REQ-38306-4.2.7.1-041"]
theorem nonCoherent_of_full {s : List Coherence} (h : CoherenceClosed s)
    (hf : .fullCoherent ∈ s) : .nonCoherent ∈ s :=
  h _ hf _ (by simp [Coherence.implied])

/-- Closing a set of subsets under implication gives a closed set. -/
theorem coherenceClosed_flatMap (s : List Coherence) :
    CoherenceClosed (s.flatMap Coherence.implied) := by
  intro c hc d hd
  obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp hc
  refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
  cases a <;> cases c <;> cases d <;> simp_all [Coherence.implied]

#guard minTxPortsSinglePanel .fr1 false == 4 && minTxPortsSinglePanel .fr1 true == 8
#guard decide (FreqSeparationOk 1200 (some 400))
#guard decide (¬ FreqSeparationOk 1000 (some 400))
#guard decide (¬ FreqSeparationOk 2000 (some 600))
#guard nearestSmaller [800, 1200, 1400] 1300 == some 1200
#guard redCapBandwidth .fr1 [5, 10, 15, 20, 40, 100] == some 20

end FiveGLean.TS38306
