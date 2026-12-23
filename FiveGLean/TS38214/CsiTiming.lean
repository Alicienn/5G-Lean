/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Csi

/-!
# TS 38.214 clauses 5.2.1.5 and 5.2.2.5: CSI timing

* Valid downlink slot and the CSI reference resource `n_CQI_ref` of periodic,
  semi-persistent and aperiodic reports (clause 5.2.2.5).
* Omission of a report when no valid slot exists or when the CSI-RS / CSI-IM occasions required
  before the reference resource were not received (also within DRX Active Time).
* Delay between the PUCCH carrying the HARQ-ACK of an activation command and the first slot to
  which a semi-persistent report or CSI-RS applies (clause 5.2.1.5.2).
* Aperiodic CSI-RS: allowed triggering offsets and the slot of the CSI-RS (clause 5.2.1.5.1).
* Validation of the DCI that activates or releases semi-persistent CSI on PUSCH
  (Tables 5.2.1.5.2-1 and 5.2.1.5.2-2).

The equations of `n_CQI_ref` and of the slots are missing from the converted text (AMB-3801).
They are written as in the published specification; the `ca-SlotOffset` correction terms are
modelled for the aperiodic CSI-RS slot only (AMB-3810).
-/

namespace FiveGLean.TS38214

/-! ### Valid downlink slot -/

/-- The kind of a symbol in the slot format of the cell. -/
inductive SlotSymbol where
  | dl | ul | flexible
  deriving DecidableEq, Repr

/-- A slot is a valid downlink slot if it comprises at least one higher layer configured downlink
or flexible symbol and does not fall within a configured measurement gap of the UE. -/
@[req "REQ-38214-5.2.2.5-012" "REQ-38214-5.2.2.5-013" "REQ-38214-5.2.2.5-014"]
def validDlSlot (symbols : List SlotSymbol) (inMeasurementGap : Bool) : Bool :=
  symbols.any (fun s => s != .ul) && !inMeasurementGap

/-- A slot with only uplink symbols is never a valid downlink slot. -/
theorem validDlSlot_allUl (n : Nat) (g : Bool) :
    validDlSlot (List.replicate n .ul) g = false := by
  simp [validDlSlot]

/-- A slot inside a measurement gap is not valid. -/
theorem validDlSlot_gap (symbols : List SlotSymbol) :
    validDlSlot symbols true = false := by simp [validDlSlot]

/-! ### CSI reference resource -/

/-- Slot `n` of the downlink numerology aligned with the uplink slot `n'` of the report:
`n = ⌊n' · 2^{μ_DL} / 2^{μ_UL}⌋` (without `ca-SlotOffset` terms). -/
def alignDlSlot (nUl muDl muUl : Nat) : Nat := nUl * 2 ^ muDl / 2 ^ muUl

/-- Search for the smallest `k ≥ lo`, `k ≤ n`, such that slot `n - k` is a valid downlink slot. -/
def nCqiRefAux (valid : Nat → Bool) (n : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k => if k ≤ n then (if valid (n - k) then some k else nCqiRefAux valid n fuel (k + 1)) else none

/-- `n_CQI_ref`: the smallest value `≥ lo` such that slot `n − n_CQI_ref` is a valid downlink slot
(`valid` tells whether a slot index is a valid downlink slot). `none` if there is no such
value: the CSI report is then omitted. -/
def nCqiRef (valid : Nat → Bool) (n lo : Nat) : Option Nat :=
  nCqiRefAux valid n (n + 1) lo

theorem nCqiRefAux_sound (valid : Nat → Bool) (n : Nat) :
    ∀ fuel k r, nCqiRefAux valid n fuel k = some r →
      k ≤ r ∧ r ≤ n ∧ valid (n - r) = true ∧ ∀ j, k ≤ j → j < r → valid (n - j) = false := by
  intro fuel
  induction fuel with
  | zero => intro k r h; simp [nCqiRefAux] at h
  | succ fuel ih =>
    intro k r h
    unfold nCqiRefAux at h
    by_cases hk : k ≤ n
    · by_cases hv : valid (n - k) = true
      · simp [hk, hv] at h
        subst h
        exact ⟨Nat.le_refl _, hk, hv, fun j h1 h2 => by omega⟩
      · simp [hk, hv] at h
        obtain ⟨a, b, c, d⟩ := ih (k + 1) r h
        refine ⟨by omega, b, c, fun j h1 h2 => ?_⟩
        by_cases hj : j = k
        · subst hj; simpa using hv
        · exact d j (by omega) h2
    · simp [hk] at h

/-- `n_CQI_ref` is at least the lower bound, the slot it designates is valid, and no smaller value
works. -/
theorem nCqiRef_spec (valid : Nat → Bool) (n lo r : Nat) (h : nCqiRef valid n lo = some r) :
    lo ≤ r ∧ r ≤ n ∧ valid (n - r) = true ∧ ∀ j, lo ≤ j → j < r → valid (n - j) = false :=
  nCqiRefAux_sound valid n (n + 1) lo r h

/-- If there is no result, no value in `lo..n` designates a valid downlink slot. -/
theorem nCqiRef_none (valid : Nat → Bool) (n lo : Nat) (h : nCqiRef valid n lo = none)
    (j : Nat) (h1 : lo ≤ j) (h2 : j ≤ n) : valid (n - j) = false := by
  have key : ∀ fuel k, nCqiRefAux valid n fuel k = none → n + 1 ≤ k + fuel →
      ∀ j, k ≤ j → j ≤ n → valid (n - j) = false := by
    intro fuel
    induction fuel with
    | zero => intro k _ h2 j h3 h4; omega
    | succ fuel ih =>
      intro k hk h2 j h3 h4
      unfold nCqiRefAux at hk
      by_cases hkn : k ≤ n
      · by_cases hv : valid (n - k) = true
        · simp [hkn, hv] at hk
        · simp [hkn, hv] at hk
          by_cases hj : j = k
          · subst hj; simpa using hv
          · exact ih (k + 1) hk (by omega) j (by omega) h4
      · omega
  exact key (n + 1) lo h (by omega) j h1 h2

/-- The smallest allowed `n_CQI_ref` for periodic and semi-persistent reports with a single
CSI-RS/SSB resource (`4 · 2^μ`) or with several (`5 · 2^μ`); a UE capability can replace the
bound for `typeI-SinglePanel-r19` (`capMin`). -/
def periodicRefMin (muDl : Nat) (singleResource : Bool) (capMin : Option Nat := none) : Nat :=
  match capMin with
  | some m => m
  | none => (if singleResource then 4 else 5) * 2 ^ muDl

/-- With more than one resource the lower bound exceeds that of a single resource. -/
theorem periodicRefMin_single_lt_multi (muDl : Nat) :
    periodicRefMin muDl true < periodicRefMin muDl false := by
  have : 0 < 2 ^ muDl := Nat.two_pow_pos _
  simp [periodicRefMin]; omega

/-- Lower bound of `n_CQI_ref` for aperiodic reports: `⌊Z' / N_symb^slot⌋` slots, with `Z'` the
delay requirement of clause 5.4 in symbols; 0 when the DCI indicates a report in the same slot as
the request (the reference resource is then in that slot). -/
def aperiodicRefMin (zPrime nSymbSlot : Nat) (sameSlotAsRequest : Bool) : Nat :=
  if sameSlotAsRequest then 0 else zPrime / nSymbSlot

/-- For modeB UE-initiated reports `n_CQI_ref` is the smallest value `≥ ⌊Z'/N_symb^slot⌋`. -/
def modeBRefMin (zPrime nSymbSlot : Nat) : Nat := zPrime / nSymbSlot

/-- The downlink slot of the CSI reference resource of a report in uplink slot `n'` (or in an OCC
group starting there): `n - n_CSI_ref - K_offset · 2^{μ_DL} / 2^{μ_Koffset}`, where `n` adds to
the aligned slot `⌊n' · 2^{μ_DL} / 2^{μ_UL}⌋` the term
`⌊(N_offset,UL / 2^{μ_offset,UL} - N_offset,DL / 2^{μ_offset,DL}) · 2^{μ_DL}⌋` of the
`ca-SlotOffset` of the two cells, and `μ_Koffset` is 0 in FR1 and FR2-NTN. -/
@[req "REQ-38214-5.2.2.5-003" "REQ-38214-5.2.2.5-004"]
def csiReferenceSlot (nUl muDl muUl : Nat) (caUl : Int) (muOffUl : Nat) (caDl : Int)
    (muOffDl nCsiRef kOffset muKOffset : Nat) (fr1OrFr2Ntn : Bool) : Int :=
  (alignDlSlot nUl muDl muUl : Int) +
    (caUl * 2 ^ muOffDl - caDl * 2 ^ muOffUl) * 2 ^ muDl / 2 ^ (muOffUl + muOffDl) -
    nCsiRef - (kOffset * 2 ^ muDl / 2 ^ (if fr1OrFr2Ntn then 0 else muKOffset) : Nat)

/-- `n_CSI_ref` of periodic and semi-persistent reports: the smallest value that designates a
valid downlink slot and is at least `4 · 2^{μ_DL}` with a single CSI-RS/SSB resource,
`5 · 2^{μ_DL}` with several, or `10 · 2^{μ_DL}` with `typeI-SinglePanel-r19`, 128 ports and
capability 2. -/
@[req "REQ-38214-5.2.2.5-006" "REQ-38214-5.2.2.5-007" "REQ-38214-5.2.2.5-008"]
def nCsiRefPeriodic (valid : Nat → Bool) (n muDl : Nat) (singleResource r19Capability2With128 : Bool) :
    Option Nat :=
  nCqiRef valid n
    (if r19Capability2With128 then 10 * 2 ^ muDl else periodicRefMin muDl singleResource)

/-- `n_CSI_ref` of aperiodic reports and of UE-initiated ones. When the DCI asks for the report in
the slot of the CSI request (`sameSlotRequest` is that downlink slot; not in mode B), `n_CSI_ref`
is such that the reference resource is in that slot: `base - request`, where `base` is the slot
given by `csiReferenceSlot` before `n_CSI_ref` is subtracted. Otherwise, and in mode B, it is the
smallest value of at least `⌊Z' / N_symb^slot⌋` such that slot `n - n_CSI_ref` is a valid downlink
slot. -/
@[req "REQ-38214-5.2.2.5-009" "REQ-38214-5.2.2.5-010"]
def nCsiRefAperiodic (valid : Nat → Bool) (n zPrime nSymbSlot : Nat) (modeB : Bool)
    (sameSlotRequest : Option Nat) (base : Int) : Option Int :=
  match modeB, sameSlotRequest with
  | false, some request => if valid request then some (base - request) else none
  | _, _ => (nCqiRef valid n (zPrime / nSymbSlot)).map Int.ofNat

/-- With the report in the slot of the request, the reference resource is in that slot. -/
theorem nCsiRefAperiodic_sameSlot (valid : Nat → Bool) (n zPrime nSymbSlot request : Nat)
    (base : Int) (h : valid request = true) :
    (nCsiRefAperiodic valid n zPrime nSymbSlot false (some request) base).map (base - ·) =
      some (request : Int) := by
  simp [nCsiRefAperiodic, h]
  omega

/-! ### Omission of reports -/

/-- If there is no valid downlink slot for the CSI reference resource, CSI reporting is omitted
for the serving cell in the uplink slot. -/
@[req "REQ-38214-5.2.2.5-015"]
def reportOmittedNoValidSlot (valid : Nat → Bool) (n lo : Nat) : Bool :=
  (nCqiRef valid n lo).isNone

/-- Occasions received before the CSI reference resource. -/
structure CsiOccasions where
  /-- at least one NZP CSI-RS / SSB occasion for channel measurement -/
  channel : Bool
  /-- at least one CSI-RS and/or CSI-IM occasion for interference measurement -/
  interference : Bool
  /-- the channel occasion is in DRX Active Time -/
  channelInActive : Bool
  /-- the interference occasion is in DRX Active Time -/
  interferenceInActive : Bool

/-- After (re)configuration, activation, BWP change or SP activation the UE reports a CSI report
only after receiving at least one channel and one interference occasion no later than the CSI
reference resource, and drops it otherwise (the ssb-Index-RSRP/SINR(-Index) quantities are exempt,
`ssbIndexQuantity`); when DRX is configured both occasions must be in DRX
Active Time. -/
@[req "REQ-38214-5.2.2.5-016" "REQ-38214-5.2.2.5-032"]
def reportAllowed (ssbIndexQuantity : Bool) (o : CsiOccasions) (drxConfigured : Bool) : Bool :=
  ssbIndexQuantity || (o.channel && o.interference && (!drxConfigured || (o.channelInActive && o.interferenceInActive)))

/-- A report is never allowed without a channel measurement occasion. -/
theorem reportAllowed_needs_channel (o : CsiOccasions) (d : Bool) (h : o.channel = false) :
    reportAllowed false o d = false := by simp [reportAllowed, h]

/-! ### Application time of semi-persistent activation -/

/-- Slots per subframe for subcarrier spacing configuration `μ` (normal cyclic prefix). -/
def slotsPerSubframe (mu : Nat) : Nat := 2 ^ mu

/-- A semi-persistent report setting or CSI-RS resource set is applied from the first slot after
`n + 3 · N_slot^{subframe,μ} (+ K-Mac slots)`, where `n` is the slot of the PUCCH with the
HARQ-ACK of the PDSCH carrying the activation or deactivation command. -/
@[req "REQ-38214-5.2.1.5.2-007" "REQ-38214-5.2.4-005"]
def spApplyFromSlot (n mu : Nat) (kMac : Nat := 0) : Nat :=
  n + 3 * slotsPerSubframe mu + kMac + 1

/-- The activation or deactivation of semi-persistent resource sets applies from the first slot
after `n + 3 · N_slot^{subframe,μ} + (2^μ / 2^{μ_Kmac}) · k_mac`, with `k_mac` zero without
`K-Mac`. -/
@[req "REQ-38214-5.2.1.5.2-009" "REQ-38214-5.2.1.5.2-013"]
def spResourceApplyFromSlot (n mu muKmac : Nat) (kMac : Option Nat) : Nat :=
  n + 3 * slotsPerSubframe mu + 2 ^ mu * kMac.getD 0 / 2 ^ muKmac + 1

/-- Activation never takes effect before the slot after the HARQ-ACK slot. -/
theorem spApplyFromSlot_gt (n mu kMac : Nat) : n < spApplyFromSlot n mu kMac := by
  unfold spApplyFromSlot; omega

/-- A larger subcarrier spacing means more slots of delay. -/
theorem spApplyFromSlot_mono (n kMac : Nat) {a b : Nat} (h : a ≤ b) :
    spApplyFromSlot n a kMac ≤ spApplyFromSlot n b kMac := by
  have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  simp [spApplyFromSlot, slotsPerSubframe]; omega

/-! ### Aperiodic CSI-RS triggering offset -/

/-- The value sets of the CSI-RS triggering offset `X` (in slots). -/
inductive OffsetSet where
  /-- `{0, 1, …, 16, 24}`. -/
  | short
  /-- `{0, 4, 8, …, 60, 64, 96}`. -/
  | shortScaled
  /-- `{0, 1, …, 31}`. -/
  | long
  /-- `{0, 4, 8, …, 124}`. -/
  | longScaled
  deriving DecidableEq, Repr

/-- Membership of an offset in a value set. -/
def OffsetSet.allows : OffsetSet → Nat → Bool
  | .short, x => x ≤ 16 || x == 24
  | .shortScaled, x => (x ≤ 64 && x % 4 == 0) || x == 96
  | .long, x => x ≤ 31
  | .longScaled, x => x ≤ 124 && x % 4 == 0

/-- The value set of the triggering offset: the extended sets only when the PDCCH numerology is
smaller than the CSI-RS one; the sets in steps of four
slots for `μ_CSIRS` 5 and 6. -/
def OffsetSet.of (muPdcch muCsirs : Nat) : OffsetSet :=
  if muPdcch < muCsirs then (if muCsirs = 5 ∨ muCsirs = 6 then .longScaled else .long)
  else if muCsirs = 5 ∨ muCsirs = 6 then .shortScaled else .short

/-- The CSI-RS triggering offset `x` has one of the values for the numerologies of the PDCCH and
the CSI-RS. -/
@[req "REQ-38214-5.2.1.5.1-057" "REQ-38214-5.2.1.5.1-113"]
def triggeringOffsetValid (muPdcch muCsirs x : Nat) : Bool :=
  (OffsetSet.of muPdcch muCsirs).allows x

#guard (OffsetSet.of 1 3).allows 31
#guard !(OffsetSet.of 3 1).allows 31
#guard (OffsetSet.of 3 5).allows 124
#guard !(OffsetSet.of 6 5).allows 124

/-- The extended sets contain the corresponding basic sets. -/
theorem OffsetSet.short_sub_long (x : Nat) : OffsetSet.short.allows x = true → OffsetSet.long.allows x = true := by
  simp only [OffsetSet.allows, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem OffsetSet.scaled_sub (x : Nat) :
    OffsetSet.shortScaled.allows x = true → OffsetSet.longScaled.allows x = true := by
  simp only [OffsetSet.allows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

/-- `N_slot,offset^CA` and `μ_offset` of the `ca-SlotOffset` configured for a cell. -/
structure CaSlotOffset where
  nSlot : Int
  mu : Nat
  deriving DecidableEq, Repr

/-- `⌊(N_PDCCH / 2^μ_PDCCH − N_CSIRS / 2^μ_CSIRS offset) · 2^μ_CSIRS⌋`, zero when neither the
triggering nor the triggered cell has `ca-SlotOffset`. -/
def caSlotTerm (muCsirs : Nat) : Option CaSlotOffset → Option CaSlotOffset → Int
  | none, none => 0
  | pdcch, csiRs =>
    let p := pdcch.getD ⟨0, 0⟩
    let c := csiRs.getD ⟨0, 0⟩
    (p.nSlot * 2 ^ c.mu - c.nSlot * 2 ^ p.mu) * 2 ^ muCsirs / 2 ^ (p.mu + c.mu)

/-- The slot `K_s` in which the aperiodic CSI-RS is transmitted:
`⌊n · 2^{μ_CSIRS} / 2^{μ_PDCCH}⌋ + X` plus the `ca-SlotOffset` term, with `n` the slot of the
triggering DCI and `X` the triggering offset. -/
@[req "REQ-38214-5.2.1.5.1-062" "REQ-38214-5.2.1.5.1-114"]
def aperiodicCsiRsSlot (n muCsirs muPdcch x : Nat)
    (pdcchCell csiRsCell : Option CaSlotOffset) : Int :=
  ((n * 2 ^ muCsirs / 2 ^ muPdcch + x : Nat) : Int) + caSlotTerm muCsirs pdcchCell csiRsCell

/-- With equal numerologies and no `ca-SlotOffset` the slot is the DCI slot plus the offset. -/
theorem aperiodicCsiRsSlot_same (n mu x : Nat) :
    aperiodicCsiRsSlot n mu mu x none none = ((n + x : Nat) : Int) := by
  have : 0 < 2 ^ mu := Nat.two_pow_pos _
  simp [aperiodicCsiRsSlot, caSlotTerm, Nat.mul_div_cancel _ this]

/-- The aperiodic triggering offset of every configured CSI-IM is that of the associated NZP
CSI-RS for channel measurement: `(NZP offset, CSI-IM offset)` pairs. -/
@[req "REQ-38214-5.2.1.5.1-059"]
def csiImOffsetsFollow (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun p => p.2 == p.1

/-! ### Validation of the DCI for semi-persistent CSI on PUSCH -/

/-- Resource allocation type configured for the PUSCH of DCI format 0_1 or 0_2. -/
inductive RaConfig where
  | type0Only
  | type1Only
  | dynamic01
  | type2
  deriving DecidableEq, Repr

/-- The fields of DCI format 0_1 or 0_2 checked in the validation. Absent optional fields are
`none`. Bit lists are most significant bit first. -/
structure SpCsiDci where
  /-- CRC scrambled with the `sp-CSI-RNTI` -/
  crcSpCsiRnti : Bool
  harqProcess : Option (List Bool)
  redundancyVersion : Option (List Bool)
  mcs : List Bool
  resourceBlockAssignment : List Bool
  deriving DecidableEq, Repr

/-- All bits are `b` (vacuously true for an absent field). -/
def allBits (b : Bool) (f : Option (List Bool)) : Bool :=
  match f with
  | none => true
  | some l => l.all (· == b)

/-- Table 5.2.1.5.2-1: validation of an activation: HARQ process number and redundancy version
(if present) set to all '0's, and the CRC scrambled with `sp-CSI-RNTI`. -/
@[req "REQ-38214-5.2.1.5.2-015" "REQ-38214-5.2.1.5.2-016" "REQ-38214-5.2.1.5.2-024" "REQ-38214-5.2.1.5.2-027"]
def spCsiActivationValid (d : SpCsiDci) : Bool :=
  d.crcSpCsiRnti && allBits false d.harqProcess && allBits false d.redundancyVersion

/-- The required value of the resource block assignment field in a release DCI: all '0's for
type 0 only, all '1's for type 1 only, all '0's or all '1's by the MSB for dynamic switching, and
for type 2 all '1's if `μ = 0` and all '0's if `μ = 1`. -/
def raFieldRequiredBit (ra : RaConfig) (field : List Bool) (mu : Nat) : Option Bool :=
  match ra with
  | .type0Only => some false
  | .type1Only => some true
  | .dynamic01 => (field.head?).map (fun msb => msb)
  | .type2 => if mu = 0 then some true else if mu = 1 then some false else none

/-- Table 5.2.1.5.2-2, resource block assignment of a release: all '0's for resource allocation
type 0 only, all '1's for type 1 only, by the MSB when dynamically switching between type 0 and 1
(all '0's if the MSB is '0', else all '1's), and for type 2 all '1's if `μ = 0` and all '0's if
`μ = 1`. -/
@[req "REQ-38214-5.2.1.5.2-036" "REQ-38214-5.2.1.5.2-037" "REQ-38214-5.2.1.5.2-038"
  "REQ-38214-5.2.1.5.2-039"]
def spCsiReleaseRaValid (ra : RaConfig) (mu : Nat) (d : SpCsiDci) : Bool :=
  match raFieldRequiredBit ra d.resourceBlockAssignment mu with
  | some b => d.resourceBlockAssignment.all (· == b)
  | none => false

/-- Table 5.2.1.5.2-2: validation of a release: HARQ process number (if present) all '0's, MCS
all '1's, resource block assignment per the resource allocation type, redundancy version (if
present) all '0's. -/
@[req "REQ-38214-5.2.1.5.2-016" "REQ-38214-5.2.1.5.2-032" "REQ-38214-5.2.1.5.2-034"
  "REQ-38214-5.2.1.5.2-042"]
def spCsiReleaseValid (ra : RaConfig) (mu : Nat) (d : SpCsiDci) : Bool :=
  d.crcSpCsiRnti && allBits false d.harqProcess && d.mcs.all (· == true) &&
    spCsiReleaseRaValid ra mu d &&
    allBits false d.redundancyVersion

/-- What the UE does with a DCI format 0_1 or 0_2 checked for semi-persistent CSI. -/
inductive SpCsiOutcome where
  /-- Valid activation of the reports of the indicated trigger state. -/
  | activate (reports : List Nat)
  /-- Valid release of the reports of the indicated trigger state. -/
  | release (reports : List Nat)
  /-- Validation not achieved: treated as detected with a non-matching CRC. -/
  | nonMatchingCrc
  deriving DecidableEq, Repr

/-- A validated DCI activates or deactivates the reporting settings indicated by its CSI request
field (the release conditions include the activation ones and are checked first); otherwise it
is treated as detected with a non-matching CRC. -/
@[req "REQ-38214-5.2.1.5.2-018" "REQ-38214-5.2.1.5.2-019"]
def spCsiOutcome (ra : RaConfig) (mu : Nat) (indicated : List Nat) (d : SpCsiDci) : SpCsiOutcome :=
  if spCsiReleaseValid ra mu d then .release indicated
  else if spCsiActivationValid d then .activate indicated
  else .nonMatchingCrc

/-- A DCI without the `sp-CSI-RNTI` is never a valid activation or release (it is considered to
have a non-matching CRC). -/
theorem spCsi_requires_rnti (ra : RaConfig) (mu : Nat) (d : SpCsiDci) (h : d.crcSpCsiRnti = false) :
    spCsiActivationValid d = false ∧ spCsiReleaseValid ra mu d = false := by
  simp [spCsiActivationValid, spCsiReleaseValid, h]

/-- An activation and a release are distinguished by the MCS field: a valid release has an all-ones
MCS field, so an activation that is also a valid release must have an all-ones MCS as well; the
two tables differ only in the checked fields. -/
theorem spCsiRelease_implies_mcs (ra : RaConfig) (mu : Nat) (d : SpCsiDci)
    (h : spCsiReleaseValid ra mu d = true) : d.mcs.all (· == true) = true := by
  simp only [spCsiReleaseValid, Bool.and_eq_true] at h
  exact h.1.1.2

end FiveGLean.TS38214
