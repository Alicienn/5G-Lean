/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38104.ChannelRaster
import FiveGLean.TS38104.Data.Bandwidth
import FiveGLean.TS38104.Data.Nrb

/-!
# TS 38.104 clauses 5.3 and 5.4.1: bandwidths, guardbands and channel spacing

Widths are in Hz when they can be half a kilohertz, else in kHz. Table 5.3.2 gives the
transmission bandwidth configuration `N_RB`, table 5.3.3 the minimum guardband; the theorem
`guard_formula` checks that the two tables agree on every cell.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-- The `N_RB` table of a frequency range (tables 5.3.2-1 to 5.3.2-3). -/
def nrbTable : FreqRange → List BwValue
  | .fr1 => nrbFr1
  | .fr21 => nrbFr21
  | .fr22 => nrbFr22

/-- The minimum guardband table (Hz) of a frequency range (tables 5.3.3-1 to 5.3.3-2a). -/
def guardTable : FreqRange → List BwValue
  | .fr1 => guardFr1
  | .fr21 => guardFr21
  | .fr22 => guardFr22

/-- `N_RB` for a subcarrier spacing (kHz) and a BS channel bandwidth (MHz). -/
def nRB (fr : FreqRange) (scsKHz bwMHz : Nat) : Option Nat := lookup (nrbTable fr) scsKHz bwMHz

/-- The minimum guardband in Hz. -/
def minGuardHz (fr : FreqRange) (scsKHz bwMHz : Nat) : Option Nat :=
  lookup (guardTable fr) scsKHz bwMHz

/-- The frequency ranges. -/
def allRanges : List FreqRange := [.fr1, .fr21, .fr22]

/-- The guardband left by `n` resource blocks centred in a channel is
`(BW - 12 n SCS) / 2 - SCS / 2`. Stated without subtraction: twice the guard plus the occupied
width plus one subcarrier is the channel bandwidth. Every cell of tables 5.3.3 is the guardband
left by the `N_RB` of the matching cell of tables 5.3.2. -/
theorem guard_formula :
    ∀ fr ∈ allRanges, ∀ c ∈ guardTable fr, ∃ n ∈ (nRB fr c.scsKHz c.bwMHz).toList,
      2 * c.value + n * 12 * c.scsKHz * 1000 + c.scsKHz * 1000 = c.bwMHz * 1000000 := by
  decide +kernel

/-- Conversely every `N_RB` cell has a minimum guardband cell. -/
theorem nrb_has_guard :
    ∀ fr ∈ allRanges, ∀ c ∈ nrbTable fr, (minGuardHz fr c.scsKHz c.bwMHz).isSome := by
  decide +kernel

/-- A number `n` of resource blocks centred in the channel leaves at least `g` Hz on each side. -/
def GuardMet (g scsKHz bwMHz n : Nat) : Prop :=
  2 * g + n * 12 * scsKHz * 1000 + scsKHz * 1000 ≤ bwMHz * 1000000

instance (g scsKHz bwMHz n : Nat) : Decidable (GuardMet g scsKHz bwMHz n) := by
  unfold GuardMet; infer_instance

/-- The number of resource blocks configured in a BS channel bandwidth keeps the minimum
guardband. -/
@[req "REQ-38104-5.3.3-001"]
def GuardbandEnsured (fr : FreqRange) (scsKHz bwMHz n : Nat) : Prop :=
  ∃ g ∈ (minGuardHz fr scsKHz bwMHz).toList, GuardMet g scsKHz bwMHz n

/-- For a tabulated guardband, the number of resource blocks keeps it exactly when it is at most
`N_RB`. -/
theorem guardMet_iff_le {g scsKHz bwMHz n m : Nat} (hs : 0 < scsKHz)
    (h : 2 * g + m * 12 * scsKHz * 1000 + scsKHz * 1000 = bwMHz * 1000000) :
    GuardMet g scsKHz bwMHz n ↔ n ≤ m := by
  unfold GuardMet
  constructor
  · intro hn
    apply Nat.le_of_not_lt
    intro hlt
    have : (m + 1) * 12 * scsKHz * 1000 ≤ n * 12 * scsKHz * 1000 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt))
    simp only [Nat.add_mul, Nat.one_mul] at this
    omega
  · intro hn
    have : n * 12 * scsKHz * 1000 ≤ m * 12 * scsKHz * 1000 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn))
    omega

/-! ## Multiple numerologies in one symbol (clause 5.3.3) -/

/-- The guardband applied next to the numerology `scsKHz` when several numerologies are
multiplexed in the same symbol: in FR1 above 50 MHz, 15 kHz takes the 30 kHz guardband. -/
@[req "REQ-38104-5.3.3-002"]
def adjacentGuardFr1 (scsKHz bwMHz : Nat) (multiplexed : Bool) : Option Nat :=
  if multiplexed ∧ bwMHz > 50 ∧ scsKHz = 15 then minGuardHz .fr1 30 bwMHz
  else minGuardHz .fr1 scsKHz bwMHz

/-- In FR2 above 200 MHz, 60 kHz takes the 120 kHz guardband. -/
@[req "REQ-38104-5.3.3-003"]
def adjacentGuardFr2 (fr : FreqRange) (scsKHz bwMHz : Nat) (multiplexed : Bool) : Option Nat :=
  if multiplexed ∧ bwMHz > 200 ∧ scsKHz = 60 then minGuardHz fr 120 bwMHz
  else minGuardHz fr scsKHz bwMHz

/-- The FR1 rule is what gives 15 kHz a guardband above 50 MHz: the table has none. -/
theorem adjacentGuard15_defined :
    ∀ bw ∈ [60, 70, 80, 90, 100],
      minGuardHz .fr1 15 bw = none ∧ (adjacentGuardFr1 15 bw true).isSome := by decide +kernel

/-! ## Resource blocks of the UEs (clauses 5.3.1 and 5.3.4) -/

/-- A run of resource blocks `[start, start + len)`. -/
structure RbRange where
  /-- First resource block. -/
  start : Nat
  /-- Number of resource blocks. -/
  len : Nat
  deriving DecidableEq, Repr

/-- A run of resource blocks lies in the transmission bandwidth configuration of `nRB` blocks of
the carrier. -/
def RbRange.Within (r : RbRange) (nRB : Nat) : Prop := 0 < r.len ∧ r.start + r.len ≤ nRB

instance (r : RbRange) (n : Nat) : Decidable (r.Within n) := by unfold RbRange.Within; infer_instance

/-- The configurations of UE channel bandwidths served by one carrier: the UE bandwidths may
differ from each other and from the BS one, within the same spectrum. -/
@[req "REQ-38104-5.3.1-001"]
def UeBandwidthsSupported (bsNRB : Nat) (ue : List RbRange) : Prop := ∀ r ∈ ue, r.Within bsNRB

/-- A BS transmits to and receives from every UE bandwidth part not larger than the carrier, at any
position of it. `serves` says which bandwidth parts a BS can serve. -/
@[req "REQ-38104-5.3.1-002"]
def ServesEveryBwp (serves : RbRange → Bool) (nRB : Nat) : Prop :=
  ∀ r : RbRange, r.Within nRB → serves r = true

/-- A BS serving every bandwidth part serves every set of UE bandwidths it supports. -/
theorem servesEveryBwp_serves {serves : RbRange → Bool} {n : Nat} (h : ServesEveryBwp serves n)
    (ue : List RbRange) (hu : UeBandwidthsSupported n ue) : ∀ r ∈ ue, serves r = true :=
  fun r hr => h r (hu r hr)

/-- Every `carrierBandwidth` configured to a UE (TS 38.331) falls within the BS transmission
bandwidth configuration of the numerology, for each numerology. -/
@[req "REQ-38104-5.3.4-001"]
def UeCarriersAligned (bsNRB : Nat → Option Nat) (ue : List (Nat × RbRange)) : Prop :=
  ∀ x ∈ ue, ∃ n ∈ (bsNRB x.1).toList, x.2.Within n

/-! ## Supported bandwidths (clause 5.3.5) -/

/-- The `N_RB` configuration of every BS channel bandwidth within the BS capability is supported.
`capability` lists the channel bandwidths of the BS, `supports` the configurations it
implements. -/
@[req "REQ-38104-5.3.5-001"]
def CapabilityConfigsSupported (fr : FreqRange) (scsKHz : Nat) (capability : List Nat)
    (supports : Nat → Bool) : Prop :=
  ∀ bw ∈ capability, ∀ n ∈ (nRB fr scsKHz bw).toList, supports n = true

/-- Every BS channel bandwidth of the FR1 and FR2-1 band tables has an `N_RB` value. -/
theorem band_bandwidths_have_nrb :
    (∀ e ∈ bsBandwidthsFr1, ∀ bw ∈ e.bws, (nRB .fr1 e.scsKHz bw).isSome) ∧
    (∀ e ∈ bsBandwidthsFr2, ∀ bw ∈ e.bws, (nRB .fr21 e.scsKHz bw).isSome) ∧
    ∀ e ∈ bsBandwidthsN263, ∀ bw ∈ e.bws, (nRB .fr22 e.scsKHz bw).isSome := by decide +kernel

/-- Every band of the bandwidth tables is an operating band of the right frequency range. -/
theorem bandwidth_bands_defined :
    (∀ e ∈ bsBandwidthsFr1, ∃ b ∈ fr1Bands, b.num = e.band) ∧
    ∀ e ∈ bsBandwidthsFr2 ++ bsBandwidthsN263, ∃ b ∈ fr2Bands, b.num = e.band := by
  decide +kernel

/-! ## LP-WUS (clause 5.3.2) -/

/-- The LP-WUS occupies 11 resource blocks, which fit in every channel where it is defined. -/
theorem lpWus_fits :
    (∀ c ∈ nrbLpWusFr1, c.value = 11 ∧ ∃ n ∈ (nRB .fr1 c.scsKHz c.bwMHz).toList, c.value ≤ n) ∧
    ∀ c ∈ nrbLpWusFr21, c.value = 11 ∧ ∃ n ∈ (nRB .fr21 c.scsKHz c.bwMHz).toList, c.value ≤ n := by
  decide +kernel

/-! ## SBFD transmission bandwidth configuration (clause 5.3.2) -/

/-- The SBFD pattern of a slot: uplink subband at one edge (DU or UD) or in the middle (DUD). -/
inductive SbfdPattern where
  | du | ud | dud
  deriving DecidableEq, Repr

/-- The subbands of an SBFD symbol: the uplink subband, the downlink subbands (`dl2` only for
DUD) and the guardbands between them, in resource blocks. -/
structure SbfdConfig where
  /-- Subband pattern. -/
  pattern : SbfdPattern
  /-- `N_RB,SBFD,UL`. -/
  ul : Nat
  /-- `N_RB,SBFD,DL` or `N_RB,SBFD,DL,1`. -/
  dl1 : Nat
  /-- `N_RB,SBFD,DL,2`, zero for DU and UD. -/
  dl2 : Nat
  /-- Guardbands between the subbands, in resource blocks. -/
  guards : List Nat
  deriving DecidableEq, Repr

/-- The values of `N_RB` of the table for BS channel bandwidths of at least 10 MHz. -/
def sbfdUlValues (fr : FreqRange) (scsKHz : Nat) : List Nat :=
  ((nrbTable fr).filter fun c => c.scsKHz = scsKHz ∧ 10 ≤ c.bwMHz).map (·.value)

/-- The SBFD uplink subband takes a value of the `N_RB` table for a bandwidth of at least
10 MHz. -/
@[req "REQ-38104-5.3.2-001"]
def SbfdConfig.UlValid (fr : FreqRange) (scsKHz : Nat) (c : SbfdConfig) : Prop :=
  c.ul ∈ sbfdUlValues fr scsKHz

/-- The downlink subbands and the guardbands are configured by the BS: there are exactly as many
downlink subbands as the pattern says, and all of them fit with the uplink subband in the
carrier. -/
@[req "REQ-38104-5.3.2-002"]
def SbfdConfig.Fits (nRB : Nat) (c : SbfdConfig) : Prop :=
  0 < c.dl1 ∧ (0 < c.dl2 ↔ c.pattern = .dud) ∧ c.ul + c.dl1 + c.dl2 + c.guards.sum ≤ nRB

/-- In DUD the two downlink subbands have the same size or differ by one resource block. -/
@[req "REQ-38104-5.3.2-003"]
def SbfdConfig.DudBalanced (c : SbfdConfig) : Prop :=
  c.pattern = .dud → c.dl1 ≤ c.dl2 + 1 ∧ c.dl2 ≤ c.dl1 + 1

instance (c : SbfdConfig) : Decidable c.DudBalanced := by
  unfold SbfdConfig.DudBalanced; infer_instance

/-- A complete SBFD configuration. -/
def SbfdConfig.Valid (fr : FreqRange) (scsKHz nRB : Nat) (c : SbfdConfig) : Prop :=
  c.UlValid fr scsKHz ∧ c.Fits nRB ∧ c.DudBalanced

/-- A balanced DUD configuration exists for every carrier with at least two free resource
blocks: split them evenly. -/
theorem balanced_split (free : Nat) (h : 2 ≤ free) :
    (⟨.dud, 0, free / 2 + free % 2, free / 2, []⟩ : SbfdConfig).DudBalanced ∧
    (⟨.dud, 0, free / 2 + free % 2, free / 2, []⟩ : SbfdConfig).Fits free := by
  refine ⟨fun _ => ?_, ?_⟩
  · dsimp only; omega
  · refine ⟨by dsimp only; omega, ⟨fun _ => rfl, fun _ => by dsimp only; omega⟩, ?_⟩
    dsimp only
    simp only [List.sum_nil]
    omega

/-! ## Channel spacing of carrier aggregation (clause 5.4.1) -/

/-- In intra-band contiguous aggregation the spacing between adjacent component carriers is a
multiple of the least common multiple of the channel raster and the subcarrier spacing. -/
@[req "REQ-38104-5.4.1.2-001"]
def ContiguousSpacingValid (rasterKHz scsKHz spacingKHz : Nat) : Prop :=
  Nat.lcm rasterKHz scsKHz ∣ spacingKHz

instance (r s x : Nat) : Decidable (ContiguousSpacingValid r s x) := by
  unfold ContiguousSpacingValid; infer_instance

/-- Nominal channel spacing (kHz) of two contiguously aggregated carriers on a 100 kHz raster:
`floor((BW1 + BW2 - 2 |GB1 - GB2|) / 0.6 MHz) * 0.3 MHz`. Bandwidths in kHz, guardbands in Hz. -/
def nominalCaSpacing100 (bw1 bw2 gb1Hz gb2Hz : Nat) : Nat :=
  let diff := (gb1Hz - gb2Hz) + (gb2Hz - gb1Hz)
  (((bw1 + bw2) * 1000 - 2 * diff) / 600000) * 300

/-- Nominal spacing (kHz) on a 15 kHz (`base = 15`, `n = μ0`) or 60 kHz (`base = 60`,
`n = μ0 - 2`) raster: `floor((BW1 + BW2 - 2 |GB1 - GB2|) / (base 2^(n+1))) base 2^n`. -/
def nominalCaSpacingScs (base n bw1 bw2 gb1Hz gb2Hz : Nat) : Nat :=
  let diff := (gb1Hz - gb2Hz) + (gb2Hz - gb1Hz)
  (((bw1 + bw2) * 1000 - 2 * diff) / (base * 2 ^ (n + 1) * 1000)) * (base * 2 ^ n)

/-- Nominal spacing (kHz) in band n263: `ceil((BW1 + BW2) / 100.8) * 50.4 MHz`. -/
def nominalSpacingN263 (bw1MHz bw2MHz : Nat) : Nat :=
  (((bw1MHz + bw2MHz) * 10 + 1007) / 1008) * 50400

/-- In intra-band non-contiguous aggregation, carriers of different sub-blocks are spaced more
than the nominal channel spacing. -/
@[req "REQ-38104-5.4.1.2-002"]
def NonContiguousSpacingValid (nominalKHz spacingKHz : Nat) : Prop := nominalKHz < spacingKHz

/-- Equal carriers on a 100 kHz raster: the nominal spacing is one bandwidth, rounded down to
300 kHz. -/
theorem nominalCaSpacing100_equal (bw gb : Nat) :
    nominalCaSpacing100 bw bw gb gb = (2 * bw / 600) * 300 := by
  simp only [nominalCaSpacing100, Nat.sub_self, Nat.mul_zero, Nat.sub_zero,
    ← Nat.two_mul]
  omega

end FiveGLean.TS38104
