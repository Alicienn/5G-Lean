/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.EmissionModes
import FiveGLean.TS38101.Concurrency

/-!
# TS 38.101-1 clause 6.5E: emissions of NR V2X sidelink

Frequencies and offsets are in kHz, levels in tenths of dBm. The levels of
`NS_33` are printed in square brackets (tentative) and in EIRP.
-/

namespace FiveGLean.TS38101

/-! ## Occupied bandwidth (clause 6.5E.1) -/

/-- The single carrier clause that a non-concurrent V2X transmission reuses. -/
inductive SlEmission
  | occupiedBandwidth
  | generalSpurious
  | coexistence
  deriving DecidableEq, Repr, Inhabited

/-- Non-concurrent V2X in a band of Table 5.2E.1-1 reuses the Uu clauses. -/
@[req "REQ-38101-1-6.5E.1.1-001" "REQ-38101-1-6.5E.3.1-001" "REQ-38101-1-6.5E.3.2-001"]
def slNonConcurrentEmissionClause : SlEmission → String
  | .occupiedBandwidth => "6.5.1"
  | .generalSpurious => "6.5.3.1"
  | .coexistence => "6.5.3.2"

/-- With two transmit antenna connectors the occupied bandwidth of each of them
is within the channel bandwidth. -/
@[req "REQ-38101-1-6.5E.1.1-002"]
def slOccupiedPerConnectorMet (channelBins : Nat) (connectors : List (List Nat)) : Bool :=
  eachConnectorMet (occupiedBandwidthMet channelBins) connectors

/-- Sidelink CA: the occupied bandwidth is below the aggregated channel
bandwidth. -/
@[req "REQ-38101-1-6.5E.1.1A-001"]
def slCaOccupiedMet (aggregatedBins : Nat) (power : List Nat) : Bool :=
  occupiedCaMet aggregatedBins power

/-! ## Spectrum emission masks (clauses 6.5E.2.2 and 6.5E.2.3) -/

/-- The general mask of Table 6.5.2.2-1 applies to V2X sidelink. -/
@[req "REQ-38101-1-6.5E.2.2.1-001"]
def slGeneralMaskMet (bw offsetKHz : Nat) (power : Db) : Bool :=
  generalMaskMet bw offsetKHz power

/-- Sidelink intra-band contiguous CA of bandwidth class B uses the NR CA mask of
clause 6.5A.2.2.1 on the aggregated bandwidth (kHz). -/
@[req "REQ-38101-1-6.5E.2.2.1A-001"]
def slCaContiguousMaskMet (bwKHz offsetKHz : Nat) (power : Db) : Bool :=
  caGeneralMaskMet bwKHz offsetKHz power

/-- Non-contiguous sidelink CA uses the composite mask of clause 6.5A.2.2.2: the
mask of the sub-blocks that covers the frequency and allows the higher level,
and none inside another sub-block. -/
@[req "REQ-38101-1-6.5E.2.2.1A-002"]
def slCaNonContiguousMaskLimit (insideOtherSubBlock : Bool) (limits : List Db) : Option Db :=
  combinedMaskLimit insideOtherSubBlock limits

/-- Table 6.5E.2.3.1-1 (`NS_33`, 10 MHz): a level `power` respects the mask at
`offsetKHz`. The limit is `-13 - 12Δ` dBm up to 0.5 MHz, then
`-19 - 16/9 (Δ - 0.5)` up to 5 MHz, then `-27 - 2 (Δ - 5)` up to 10 MHz. -/
def ns33Allows (offsetKHz : Nat) (power : Db) : Bool :=
  if offsetKHz < 500 then decide (power * 1000 ≤ -130000 - 120 * (offsetKHz : Int))
  else if offsetKHz < 5000 then
    decide (power * 9000 ≤ -1710000 - 160 * ((offsetKHz : Int) - 500))
  else if offsetKHz < 10000 then
    decide (power * 1000 ≤ -270000 - 20 * ((offsetKHz : Int) - 5000))
  else true

/-- The `NS_33` mask is continuous at 0.5 and 5 MHz: the three expressions give
-19 dBm and -27 dBm there. -/
theorem ns33_continuous :
    (-130000 - 120 * (500 : Int)) * 9000 = (-1710000 - 160 * ((500 : Int) - 500)) * 1000 ∧
    (-1710000 - 160 * ((5000 : Int) - 500)) * 1000 =
      (-270000 - 20 * ((5000 : Int) - 5000)) * 9000 := by
  decide

/-- `NS_33` additional spectrum emission mask. -/
@[req "REQ-38101-1-6.5E.2.3.1-001" "REQ-38101-1-6.5E.2.3.1-002"]
def ns33MaskMet (signalled : Bool) (offsetKHz : Nat) (power : Db) : Bool :=
  !signalled || ns33Allows offsetKHz power

/-- Table 6.5E.2.3.2-1 (`NS_52`, 40 MHz at 5885 MHz), measured in 100 kHz. -/
def ns52Mask : List MaskSegment :=
  [⟨0, 2000, -320, 100000⟩, ⟨2000, 10000, -360, 100000⟩, ⟨10000, 20000, -380, 100000⟩,
    ⟨20000, 40000, -430, 100000⟩, ⟨40000, 100000, -500, 100000⟩]

/-- The `NS_52` mask is contiguous and gets stricter away from the channel. -/
theorem ns52Mask_shape :
    contiguousFrom 0 ns52Mask = true ∧ (ns52Mask.map (·.limit)).Pairwise (· > ·) := by
  decide

/-- `NS_52` additional spectrum emission mask. -/
@[req "REQ-38101-1-6.5E.2.3.2-001" "REQ-38101-1-6.5E.2.3.2-002"]
def ns52MaskMet (signalled : Bool) (offsetKHz : Nat) (power : Db) : Bool :=
  !signalled || maskMet ns52Mask offsetKHz power

/-- Public safety terminals in band n14 use the `NS_06` mask of Table
6.5.2.3.4-1. -/
@[req "REQ-38101-1-6.5E.2.3.3-001" "REQ-38101-1-6.5E.2.3.3-002"]
def psNs06MaskMet (bw offsetKHz : Nat) (power : Db) : Bool :=
  nsMaskMet .ns06 bw 0 offsetKHz power

/-! ## Adjacent channel leakage (clause 6.5E.2.4.1A) -/

/-- Sidelink CA, contiguous and non-contiguous, uses the NR CA ACLR of clause
6.5A.2.4.1. -/
@[req "REQ-38101-1-6.5E.2.4.1A-001" "REQ-38101-1-6.5E.2.4.1A-002"]
def slCaAclrMet (pc : PowerClass) (assigned adjacent : Db) : Bool :=
  caNrAclrMet pc assigned adjacent

/-! ## Spurious emissions (clause 6.5E.3) -/

/-- Measurement integration of the shared spectrum sidelink clauses. -/
@[req "REQ-38101-1-6.5E.2F.1-001" "REQ-38101-1-6.5E.2F.1-002" "REQ-38101-1-6.5E.3F.0-001"
  "REQ-38101-1-6.5E.3F.0-002"]
def slSharedIntegrated : Linear → Nat → Nat → List Db → Option Nat := integrate

/-- Sidelink CA uses the general spurious requirements of clause 6.5A.3.1 on the
aggregated bandwidth. -/
@[req "REQ-38101-1-6.5E.3.1A-001"]
def slCaGeneralSpuriousClause : String := "6.5A.3.1"

/-- With two transmit antenna connectors the single carrier coexistence limits
apply to each connector. -/
@[req "REQ-38101-1-6.5E.3.2-002"]
def slCoexistencePerConnectorMet {α : Type} (check : α → Bool) (connectors : List α) : Bool :=
  eachConnectorMet check connectors

/-- Sidelink CA in n47 takes the protected bands of Table 6.5.3.2-1, for
contiguous and non-contiguous CA. -/
@[req "REQ-38101-1-6.5E.3.2A-001" "REQ-38101-1-6.5E.3.2A-002"]
def slCaProtectedBandTable : String := "6.5.3.2-1 (n47)"

/-- Inter-band concurrent V2X: both bands must require a protection. -/
@[req "REQ-38101-1-6.5E.3.3-001"]
def slConcurrentProtection (uu sl : List ProtectedRequirement) : List ProtectedRequirement :=
  protectedIntersection uu sl

/-- Table 6.5E.3.4.2-1: `NS_33` protects 5835-5855 MHz and 5925-5945 MHz at
-30 dBm/MHz EIRP. -/
def ns33Spurious : NsSpurious :=
  ⟨["NS_33", "SLCA_NC_NS_33"],
    [{ lo := 5925000, hi := some 5945000, limit := -300, mbwHz := 1000000 },
     { lo := 5835000, hi := some 5855000, limit := -300, mbwHz := 1000000 }]⟩

/-- A condition of Table 6.5E.3.4.2-2 for protecting CEN DSRC: the largest
transmit power (dBm EIRP) and the limit per MHz in 5795-5815 MHz. -/
structure CenCondition where
  maxPower : Db
  limit : Db
  deriving DecidableEq, Repr, Inhabited

/-- Table 6.5E.3.4.2-2 (and 6.5E.3.4A.2-2). -/
def cenConditions : List CenCondition := [⟨100, -650⟩, ⟨100, -450⟩]

/-- The terminal fulfils one of the conditions. -/
def cenConditionsMet (txPower emissionPerMHz : Db) : Bool :=
  cenConditions.any fun c => decide (txPower ≤ c.maxPower) && decide (emissionPerMHz ≤ c.limit)

/-- Both conditions allow the same power, so the first one never adds anything to
the second. See AMB-3810111. -/
theorem cenCondition_one_redundant (p e : Db) :
    cenConditionsMet p e = (decide (p ≤ 100) && decide (e ≤ -450)) := by
  simp only [cenConditionsMet, cenConditions, List.any_cons, List.any_nil, Bool.or_false]
  by_cases hp : p ≤ 100 <;> by_cases he : e ≤ -650 <;> by_cases he' : e ≤ -450 <;>
    simp [hp, he, he'] <;> omega

/-- Requirement of `NS_33` and `SLCA_NC_NS_33` in the protection zone of CEN or
HDR DSRC devices. -/
@[req "REQ-38101-1-6.5E.3.4.2-001" "REQ-38101-1-6.5E.3.4A.2-001"]
def ns33CenProtectionMet (inZone : Bool) (txPower emissionPerMHz : Db) : Bool :=
  !inZone || cenConditionsMet txPower emissionPerMHz

/-- Shared spectrum sidelink applies the additional spurious requirements that
the network signals. -/
@[req "REQ-38101-1-6.5E.3F.3.0-001"]
def slSharedAdditionalSpuriousMet (signalled : Option NsSpurious) (bw fKHz harmonicKHz : Nat)
    (power : Db) : Bool :=
  match signalled with
  | some t => t.met bw fKHz harmonicKHz power
  | none => true

/-! ## Transmit intermodulation (clause 6.5E.4.1A) -/

/-- Sidelink CA uses the NR CA transmit intermodulation on the aggregated
bandwidth. -/
@[req "REQ-38101-1-6.5E.4.1A-001"]
def slCaIntermodMet (carriers : List (Nat × Db × Db)) : Bool := caIntermodMet carriers

end FiveGLean.TS38101
