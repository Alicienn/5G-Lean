/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Data.Bands
import FiveGLean.TS38104.Obue

/-!
# TS 38.104 clause 4: general requirements

Base station architecture, regional requirements, multi-band operation and the co-location
reference antenna. Regional requirements that another clause states are linked where that clause is
formalized.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## Architecture (clause 4.3) -/

/-- Transceiver units pairing a transmitter unit with a receiver unit. -/
@[req "REQ-38104-4.3.2-001" "REQ-38104-4.3.3-001"]
def CombinedUnits (txUnits rxUnits : List Nat) (transceivers : List (Nat × Nat)) : Prop :=
  ∀ p ∈ transceivers, p.1 ∈ txUnits ∧ p.2 ∈ rxUnits

/-- Combining units is optional: an architecture with no transceiver unit is allowed. -/
theorem combinedUnits_nil (txUnits rxUnits : List Nat) : CombinedUnits txUnits rxUnits [] := by
  intro p hp
  cases hp

/-! ## Regional requirements (clause 4.5) -/

/-- How a requirement can depend on the region. -/
inductive RegionalKind where
  /-- An optional requirement. -/
  | optional
  /-- Mandatory where local or regional regulation sets it. -/
  | mandatoryByRegulation
  deriving DecidableEq, Repr

/-- A regional requirement binds in the regions that have it: an optional one when it is applied, a
regulatory one always. -/
@[req "REQ-38104-4.5-001"]
def RegionalOk (kind : RegionalKind) (inRegion applied : Bool) (ok : Prop) : Prop :=
  inRegion = true → (kind = .optional → applied = true) → ok

/-- The clauses of table 4.5-1, the requirements that may apply differently in different regions;
each row lists its clause numbers. -/
@[req "REQ-38104-4.5-002"]
def regionalClauses : List (List (List Nat)) :=
  [[[5, 2]], [[6, 2, 1], [9, 3, 1]], [[6, 2, 4], [9, 3, 4]], [[6, 6, 2], [9, 7, 2]],
    [[6, 6, 3, 3]], [[6, 6, 4, 2], [9, 7, 4, 2]], [[6, 6, 4, 2, 5, 1], [9, 7, 4, 2, 1, 2]],
    [[6, 6, 4, 2, 5, 2], [9, 7, 4, 2, 1, 1]], [[6, 6, 4, 3]], [[6, 6, 5, 2, 1], [9, 7, 5, 2]],
    [[6, 6, 5, 2, 3], [9, 7, 5, 3, 3]], [[6, 6, 5, 3]],
    [[6, 7, 2, 1, 1], [6, 7, 3, 1, 1], [9, 8, 2]], [[6, 7, 2, 2], [6, 7, 3, 3]],
    [[6, 7, 2, 2], [6, 7, 3, 3], [9, 8, 3]], [[6, 7, 2, 2], [6, 7, 3, 3], [9, 8, 3]], [[7, 6, 3]],
    [[7, 6, 4], [10, 7, 2], [10, 7, 3]]]

/-- The regional clauses are those of the RF requirement clauses 5, 6, 7, 9 and 10. -/
theorem regionalClauses_in_rf_clauses :
    ∀ row ∈ regionalClauses, ∀ c ∈ row, c.head? ∈ [some 5, some 6, some 7, some 9, some 10] := by
  decide +kernel

/-- The operating bands of a region: those the region applies, among all NR bands. -/
@[req "REQ-38104-4.5-003"]
def regionalBands (inRegion : Nat → Bool) : List OpBand :=
  (fr1Bands ++ fr2Bands).filter fun b => inRegion b.num

theorem regionalBands_sublist (inRegion : Nat → Bool) :
    (regionalBands inRegion).Sublist (fr1Bands ++ fr2Bands) := by
  unfold regionalBands
  exact List.filter_sublist

/-- Shared spectrum channel access: regional spurious emission limits apply where the BS is deployed
where they hold, under the declared conditions. -/
@[req "REQ-38104-4.5-016"]
def RegionalSharedSpuriousOk (deployedWhereApplicable declaredConditions : Bool) (ok : Prop) :
    Prop :=
  RegionalEmissionOk deployedWhereApplicable declaredConditions ok

/-! ## Multi-band operation (clause 4.8) -/

/-- A connector or RIB with the bands it supports; `multiBand` states that it processes carriers of
different bands in common active RF components at the same time. -/
structure BandPort where
  /-- Number of the connector or RIB. -/
  id : Nat
  /-- Supported operating bands. -/
  bands : List Nat
  /-- Multi-band rather than single-band. -/
  multiBand : Bool
  deriving DecidableEq, Repr

/-- A multi-band port supports at least two bands; a single-band one may support several. -/
def BandPort.WellFormed (p : BandPort) : Prop := p.multiBand = true → 2 ≤ p.bands.length

/-- Frequencies (kHz) excluded from the unwanted emission requirements of a single-band connector of
a multi-band capable BS: the RF Bandwidth of another supported band transmitted in common active RF
components to the same area. -/
@[req "REQ-38104-4.8-001"]
def MultiBandExcluded (singleBandConfigured sameArea : Bool) (otherRfBandwidths : List (Nat × Nat))
    (f : Nat) : Prop :=
  singleBandConfigured = false ∧ sameArea = true ∧ ∃ r ∈ otherRfBandwidths, r.1 ≤ f ∧ f ≤ r.2

/-- A BS configured for single-band operation gets no exclusion. -/
@[req "REQ-38104-4.8-002"]
theorem multiBandExcluded_single (sameArea : Bool) (other : List (Nat × Nat)) (f : Nat) :
    ¬MultiBandExcluded true sameArea other f := by
  rintro ⟨h, -⟩
  cases h

/-- All ports are single-band ports. -/
def AllSingleBand (ports : List BandPort) : Prop := ∀ p ∈ ports, p.multiBand = false

/-- All ports are multi-band ports. -/
def AllMultiBand (ports : List BandPort) : Prop := ∀ p ∈ ports, p.multiBand = true

/-- Single-band and multi-band sets are combined. -/
def MixedBand (ports : List BandPort) : Prop :=
  (∃ p ∈ ports, p.multiBand = false) ∧ ∃ p ∈ ports, p.multiBand = true

/-- A BS type 1-H supports operation in several bands (the ports cover two bands at least) with
single-band TAB connectors, multi-band ones, or both. -/
@[req "REQ-38104-4.8-003"]
def MultiBandCapable (ports : List BandPort) : Prop :=
  ∃ p ∈ ports, ∃ q ∈ ports, ∃ a ∈ p.bands, ∃ b ∈ q.bands, a ≠ b

/-- Single-band TAB connectors: either different sets support different bands, each connector one
band, or some connectors support more than one band. -/
@[req "REQ-38104-4.8-004" "REQ-38104-4.8-005" "REQ-38104-4.8-006"]
theorem single_band_cases (ports : List BandPort) (_h : AllSingleBand ports) :
    (∀ p ∈ ports, p.bands.length ≤ 1) ∨ ∃ p ∈ ports, 1 < p.bands.length := by
  by_cases h : ∀ p ∈ ports, p.bands.length ≤ 1
  · exact Or.inl h
  · push Not at h
    exact Or.inr h

/-- The implementations of TAB connectors and of RIBs: all single-band, all multi-band, or mixed
sets. -/
@[req "REQ-38104-4.8-007" "REQ-38104-4.8-008"]
theorem band_implementations (ports : List BandPort) :
    AllSingleBand ports ∨ AllMultiBand ports ∨ MixedBand ports := by
  by_cases hs : AllSingleBand ports
  · exact Or.inl hs
  by_cases hm : AllMultiBand ports
  · exact Or.inr (Or.inl hm)
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · unfold AllMultiBand at hm
    push Not at hm
    obtain ⟨p, hp, h⟩ := hm
    exact ⟨p, hp, by simpa using h⟩
  · unfold AllSingleBand at hs
    push Not at hs
    obtain ⟨p, hp, h⟩ := hs
    exact ⟨p, hp, by simpa using h⟩

/-- A BS type 1-O supports multiple bands with single-band RIBs, multi-band RIBs or a
combination of them. -/
@[req "REQ-38104-4.8-009" "REQ-38104-4.8-010" "REQ-38104-4.8-011" "REQ-38104-4.8-012"]
def RibImplementation (ribs : List BandPort) : Prop :=
  (∀ r ∈ ribs, r.WellFormed) ∧ MultiBandCapable ribs ∧
    (AllSingleBand ribs ∨ AllMultiBand ribs ∨ MixedBand ribs)

/-- Every set of well formed RIBs covering two bands is one of the implementations. -/
theorem ribImplementation_of_capable (ribs : List BandPort) (hw : ∀ r ∈ ribs, r.WellFormed)
    (hc : MultiBandCapable ribs) : RibImplementation ribs :=
  ⟨hw, hc, band_implementations ribs⟩

/-! ## OTA co-location (clause 4.9) -/

/-- The geometry of an antenna. -/
structure Antenna where
  /-- Number of columns. -/
  columns : Nat
  /-- Passive antenna. -/
  passive : Bool
  /-- Vertical radiating dimension in mm. -/
  heightMm : Nat
  /-- Frequency range in kHz. -/
  freqRange : Nat × Nat
  /-- Polarization identifier. -/
  polarization : Nat
  /-- Horizontal half-power beamwidth in degrees. -/
  beamwidthDeg : Nat
  deriving DecidableEq, Repr

/-- The co-location reference antenna of a BS antenna: a single passive column with the same
vertical radiating dimension, frequency range and polarization, and a 65 degree horizontal
half-power beamwidth. -/
@[req "REQ-38104-4.9-001"]
def IsReferenceAntenna (bs ref : Antenna) : Prop :=
  ref.columns = 1 ∧ ref.passive = true ∧ ref.heightMm = bs.heightMm ∧ ref.freqRange = bs.freqRange ∧
    ref.polarization = bs.polarization ∧ ref.beamwidthDeg = 65

/-- The placement of the reference antenna next to the BS. -/
structure CoLocationPlacement where
  /-- Edge-to-edge separation in mm. -/
  separationMm : Nat
  /-- Both lie in a common plane perpendicular to the mechanical bore-sight. -/
  samePlane : Bool
  /-- Offset between the vertical radiating regions in mm. -/
  verticalOffsetMm : Nat
  deriving DecidableEq, Repr

/-- The set-up of a co-location requirement: 0.1 m edge to edge, in a common plane and with the
vertical radiating regions aligned. -/
@[req "REQ-38104-4.9-002" "REQ-38104-4.9-003" "REQ-38104-4.9-004"]
def CoLocationPlacement.Ok (p : CoLocationPlacement) : Prop :=
  p.separationMm = 100 ∧ p.samePlane = true ∧ p.verticalOffsetMm = 0

/-- The set-up is determined: exactly one placement satisfies it. -/
theorem coLocationPlacement_unique (p q : CoLocationPlacement) (hp : p.Ok) (hq : q.Ok) : p = q := by
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp only [CoLocationPlacement.Ok] at hp hq
  simp only [CoLocationPlacement.mk.injEq]
  exact ⟨hp.1.trans hq.1.symm, hp.2.1.trans hq.2.1.symm, hp.2.2.trans hq.2.2.symm⟩

end FiveGLean.TS38104
