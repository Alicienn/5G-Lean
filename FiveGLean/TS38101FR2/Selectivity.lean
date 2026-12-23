/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.CaReceiver

/-!
# TS 38.101-2 clauses 7.5, 7.6, 7.9 and 7.5M: selectivity, blocking and
receiver spurious emissions

The receiver must keep working next to stronger signals: an adjacent channel
(ACS), a blocker further away in the band, or, for the low power wake-up signal,
the neighbouring subcarriers. Test levels are stated relative to the reference
sensitivity. The test parameters are consistent: both ACS test cases exercise
the same ratio of interferer to wanted signal, and the minimum gap conditions
of non-contiguous carrier aggregation are exactly what leaves room for the
interferer between two carriers.
-/

namespace FiveGLean.TS38101FR2

/-! ## Adjacent channel selectivity (7.5) -/

/-- Adjacent channel selectivity by band and channel bandwidth in MHz
(Table 7.5-1). -/
def acsDb (b : Band) (bw : Bandwidth) : Option Db :=
  match b with
  | .n257 | .n258 | .n261 => if bw.mhz ≤ 400 then some 230 else none
  | .n259 | .n260 | .n262 => if bw.mhz ≤ 400 then some 220 else none
  | .n263 =>
    match bw with
    | .b100 | .b400 => some 210
    | .b800 | .b1600 | .b2000 => some 200
    | .b50 | .b200 => none

/-- Case 1 interferer level relative to REFSENS (Table 7.5-2). -/
def acsCase1Interferer (b : Band) (bw : Bandwidth) : Option Db :=
  (acsDb b bw).map fun _ =>
    match b with
    | .n257 | .n258 | .n261 => 355
    | .n259 | .n260 | .n262 => 345
    | .n263 => if bw.mhz ≤ 400 then 335 else 325

/-- Case 2 wanted signal level in dBm (Table 7.5-3); the interferer is at
−25 dBm. -/
def acsCase2Wanted (b : Band) (bw : Bandwidth) : Option Db :=
  (acsDb b bw).map fun _ =>
    match b with
    | .n257 | .n258 | .n261 => -465
    | .n259 | .n260 | .n262 => -455
    | .n263 => if bw.mhz ≤ 400 then -445 else -435

/-- The wanted signal of case 1 is 14 dB above REFSENS. -/
def acsCase1Wanted : Db := 140

/-- Both test cases exercise the same interferer to wanted ratio, 1.5 dB below
the required ACS. -/
theorem acs_case_ratio (b : Band) (bw : Bandwidth) (a : Int) (h : acsDb b bw = some a) :
    ∃ i w, acsCase1Interferer b bw = some i ∧ acsCase2Wanted b bw = some w ∧
      i - acsCase1Wanted = a - 15 ∧ -250 - w = a - 15 := by
  cases b <;> cases bw <;> simp [acsDb, Bandwidth.mhz] at h <;>
    simp [acsCase1Interferer, acsCase2Wanted, acsCase1Wanted, acsDb, Bandwidth.mhz] <;> omega

/-- The interferer offset in kHz, adjusted to `(ceil(|F| / SCS) + 0.5) * SCS`. -/
def interfererOffset (f scs : Nat) : Nat := (f + scs - 1) / scs * scs + scs / 2

/-- The adjusted offset is at least the nominal one plus half a subcarrier and
less than one and a half subcarriers above it. -/
theorem interfererOffset_bounds (f scs : Nat) (h : 0 < scs) :
    f + scs / 2 ≤ interfererOffset f scs ∧ interfererOffset f scs < f + scs + scs / 2 := by
  unfold interfererOffset
  have h1 := Nat.div_add_mod (f + scs - 1) scs
  have h2 := Nat.mod_lt (f + scs - 1) h
  rw [Nat.mul_comm] at h1
  omega

/-- The requirement: the selectivity reaches the table value for every tested
adjacent interferer up to −25 dBm. -/
@[req "REQ-38101-2-7.5-001"]
def acsFulfilled (selectivity : Db → Db) (b : Band) (bw : Bandwidth)
    (interfererLevels : List Db) : Bool :=
  (acsDb b bw).any fun a =>
    (interfererLevels.filter (· ≤ -250)).all fun i => decide (a ≤ selectivity i)

/-- The two test cases that stand for the ratio: the throughput at the case 1
levels and at the case 2 levels reaches 95 % of the maximum. -/
@[req "REQ-38101-2-7.5-002"]
def acsTestsMet (throughput : Db → Db → Nat) (max : Nat) (refSensDb : Db) (b : Band)
    (bw : Bandwidth) : Bool :=
  match acsCase1Interferer b bw, acsCase2Wanted b bw with
  | some i, some w =>
    throughputOk (throughput (refSensDb + acsCase1Wanted) (refSensDb + i)) max &&
      throughputOk (throughput w (-250)) max
  | _, _ => false

/-! ## Carrier aggregation -/

/-- Selectivity of intra-band contiguous carrier aggregation by aggregated
bandwidth in MHz (Table 7.5A.1-1). -/
def acsCaDb (b : Band) (bwCa : Nat) : Db :=
  match b with
  | .n257 | .n258 | .n261 => 230
  | .n259 | .n260 | .n262 => 220
  | .n263 => if bwCa ≤ 400 then 210 else 200

/-- Setup of a contiguous CA test: the secondary carriers sit at the nominal
channel spacing from the primary one, the carriers have aligned spectral
densities and all are active. -/
@[req "REQ-38101-2-7.5A.1-001" "REQ-38101-2-7.5A.1-002" "REQ-38101-2-7.6A.2.1-001"
  "REQ-38101-2-7.6A.2.1-002"]
def contiguousSetupOk (nominal : Nat) (spacings : List Nat) (cs : List DlCarrier) : Bool :=
  spacings.all (· == nominal) && caInputSetupOk cs

/-- Contiguous CA selectivity: for an interferer on either side, at any level up to
−25 dBm, the selectivity of the table is reached. -/
@[req "REQ-38101-2-7.5A.1-003"]
def caAcsFulfilled (selectivity : Bool → Db → Db) (b : Band) (bwCa : Nat)
    (interfererLevels : List Db) : Bool :=
  [true, false].all fun above =>
    (interfererLevels.filter (· ≤ -250)).all fun i =>
      decide (acsCaDb b bwCa ≤ selectivity above i)

/-- Each carrier keeps 95 % of its maximum throughput in the presence of the
interferer. -/
@[req "REQ-38101-2-7.5A.1-004" "REQ-38101-2-7.6A.2.1-004"]
def caInterfererMet (perCarrier : List (Nat × Nat)) : Bool :=
  perCarrier.all fun c => throughputOk c.1 c.2

/-- A component carrier, centre frequency and bandwidth in kHz. -/
structure Cc where
  centre : Nat
  bandwidth : Nat
  deriving DecidableEq, Repr

/-- Minimum gap of the in-gap selectivity test (kHz):
`∆f_ACS ≥ BW1/2 + BW2/2 + max(BW1, BW2)`. -/
def acsGapOk (a c : Cc) : Bool :=
  decide (a.bandwidth + c.bandwidth + 2 * max a.bandwidth c.bandwidth ≤
    2 * (c.centre - a.centre))

/-- Minimum gap of the in-gap blocking test:
`∆f_IBB ≥ 0.5 (BW1 + BW2) + 2 max(BW1, BW2)`. -/
def ibbGapOk (a c : Cc) : Bool :=
  decide (a.bandwidth + c.bandwidth + 4 * max a.bandwidth c.bandwidth ≤
    2 * (c.centre - a.centre))

/-- With carriers in ascending order, the interferer of the lower carrier, centred
one channel bandwidth above it, ends before the upper carrier starts: the gap
condition makes room for it. -/
theorem acsGap_fits (a c : Cc) (ho : a.centre ≤ c.centre) (h : acsGapOk a c = true) :
    2 * (a.centre + a.bandwidth) + a.bandwidth ≤ 2 * c.centre - c.bandwidth := by
  unfold acsGapOk at h
  rw [decide_eq_true_eq] at h
  omega

/-- Likewise the blocker at offset twice the channel bandwidth. -/
theorem ibbGap_fits (a c : Cc) (ho : a.centre ≤ c.centre) (h : ibbGapOk a c = true) :
    2 * (a.centre + 2 * a.bandwidth) + a.bandwidth ≤ 2 * c.centre - c.bandwidth := by
  unfold ibbGapOk at h
  rw [decide_eq_true_eq] at h
  omega

/-- The pairs of adjacent carriers (in ascending frequency) to which the in-gap
requirement applies. -/
@[req "REQ-38101-2-7.5A.2-002" "REQ-38101-2-7.5A.2-003" "REQ-38101-2-7.6A.2.2-002"
  "REQ-38101-2-7.6A.2.2-004"]
def inGapPairs (gap : Cc → Cc → Bool) (carriers : List Cc) : List (Cc × Cc) :=
  (carriers.zip carriers.tail).filter fun p => gap p.1 p.2

/-- A pair is tested in gap exactly when it is adjacent and meets the minimum gap. -/
theorem mem_inGapPairs (gap : Cc → Cc → Bool) (carriers : List Cc) (p : Cc × Cc) :
    p ∈ inGapPairs gap carriers ↔
      p ∈ carriers.zip carriers.tail ∧ gap p.1 p.2 = true := by
  simp [inGapPairs, List.mem_filter]

/-- Non-contiguous CA: the carriers out of gap meet the single carrier
requirement. -/
@[req "REQ-38101-2-7.5A.2-001" "REQ-38101-2-7.6A.2.2-001" "REQ-38101-2-7.6A.2.2-003"]
def nonContiguousOutOfGapMet (perCarrierMet : List Bool) : Bool := perCarrierMet.all id

/-- Test state of a non-contiguous or inter-band selectivity test. -/
structure InterfererTest where
  activeInterferers : Nat
  carriers : List DlCarrier
  deriving Repr

/-- One active interferer, all downlink carriers active with aligned spectral
densities. -/
@[req "REQ-38101-2-7.5A.2-004" "REQ-38101-2-7.6A.2.2-005"]
def interfererTestOk (t : InterfererTest) : Bool :=
  decide (t.activeInterferers = 1) && caInputSetupOk t.carriers

/-- Inter-band aggregation: each carrier meets the single carrier requirement while
all downlink carriers are active. -/
@[req "REQ-38101-2-7.5A.3-001" "REQ-38101-2-7.6A.2.3-001"]
def interBandSelectivityMet (carriers : List DlCarrier) (perCarrierMet : List Bool) : Bool :=
  carriers.all (·.active) && perCarrierMet.all id

/-- Combined intra- and inter-band: each band meets the intra-band requirements
while all downlink carriers are active. -/
@[req "REQ-38101-2-7.5A.3-002" "REQ-38101-2-7.6A.2.3-002"]
def combinedSelectivityMet (bands : List (List DlCarrier × List Bool)) : Bool :=
  (bands.all fun p => p.1.all (·.active)) && bands.all fun p => p.2.all id

/-! ## Blocking (7.6) -/

/-- Blocking applies at every interferer frequency except those of a spurious
response. -/
@[req "REQ-38101-2-7.6.1-001"]
def blockingApplies (spuriousResponses : List Nat) (f : Nat) : Bool :=
  !spuriousResponses.contains f

/-- Where an in-band blocker may sit (kHz): centre `fi` at least twice the channel
bandwidth from the wanted carrier centre `fc`, with its own bandwidth (equal to
the channel bandwidth) inside the downlink band (Table 7.6.2-1). -/
def blockerPosition (b : Band) (bw : Bandwidth) (fc fi : Nat) : Bool :=
  decide (b.low + bw.mhz * 500 ≤ fc ∧ fc + bw.mhz * 500 ≤ b.high ∧
    b.low + bw.mhz * 500 ≤ fi ∧ fi + bw.mhz * 500 ≤ b.high ∧
    (fc + 2 * (bw.mhz * 1000) ≤ fi ∨ fi + 2 * (bw.mhz * 1000) ≤ fc))

set_option maxRecDepth 10000 in
/-- In band n261 (850 MHz wide) no in-band blocker position exists for a 400 MHz
channel. -/
theorem no_blocker_n261_400 (fc fi : Nat) : blockerPosition .n261 .b400 fc fi = false := by
  unfold blockerPosition
  apply decide_eq_false
  simp only [Band.low, Band.high, Bandwidth.mhz]
  omega

/-- A position exists for a 400 MHz channel in band n257 (3 GHz wide). -/
theorem blocker_n257_400 : blockerPosition .n257 .b400 26700000 27500000 = true := by
  simp [blockerPosition, Band.low, Band.high, Bandwidth.mhz]

/-- The blocking test of a single carrier: 95 % of the maximum throughput with the
blocker at any position it may take, unless it is a spurious response. -/
@[req "REQ-38101-2-7.6.2-001"]
def blockingMet (throughput : Nat → Nat) (max : Nat) (b : Band) (bw : Bandwidth)
    (fc : Nat) (spurious interfererCentres : List Nat) : Bool :=
  (interfererCentres.filter fun f => blockerPosition b bw fc f && blockingApplies spurious f).all
    fun f => throughputOk (throughput f) max

/-- Interferer level of contiguous CA blocking relative to the aggregated wanted
power (Table 7.6A.2.1-1). -/
def caBlockerRel : Band → Db
  | .n257 | .n258 | .n261 => 215
  | .n259 | .n260 | .n262 => 205
  | .n263 => 195

/-- Contiguous CA blocking: the interferer power never exceeds −25 dBm, and the
selectivity holds there. -/
@[req "REQ-38101-2-7.6A.2.1-003"]
def caBlockingLevel (b : Band) (aggregated : Db) : Option Db :=
  if aggregated + caBlockerRel b ≤ -250 then some (aggregated + caBlockerRel b) else none

/-- A blocker level that is produced never exceeds −25 dBm. -/
theorem caBlockingLevel_le (b : Band) (agg l : Int) (h : caBlockingLevel b agg = some l) :
    l ≤ -250 := by
  unfold caBlockingLevel at h
  split at h
  · cases h
    assumption
  · cases h

/-! ## Receiver spurious emissions (7.9) -/

/-- Limit and measurement bandwidth (kHz) of receiver spurious emissions at a
frequency in kHz (Table 7.9-1). -/
def rxSpuriousLimit (b : Band) (f : Nat) : Option (Db × Nat) :=
  if 30000 ≤ f ∧ f < 1000000 then some (if b = .n263 then -360 else -570, 100)
  else if 1000000 ≤ f ∧ f ≤ 2 * b.high then
    some (if b = .n263 then -300 else -470, 1000)
  else none

/-- A limit applies from 30 MHz up to the second harmonic of the upper band edge. -/
theorem rxSpuriousLimit_covers (b : Band) (f : Nat) (h1 : 30000 ≤ f)
    (h2 : f ≤ 2 * b.high) : (rxSpuriousLimit b f).isSome = true := by
  unfold rxSpuriousLimit
  by_cases h : f < 1000000
  · rw [ite_eq_left ⟨h1, h⟩]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, h2⟩]
    rfl

/-- No measured narrow band emission exceeds the limit at its frequency; the
levels are total radiated power. -/
@[req "REQ-38101-2-7.9-001"]
def rxSpuriousMet (b : Band) (emissions : List (Nat × Db)) : Bool :=
  emissions.all fun e => (rxSpuriousLimit b e.1).all fun l => decide (e.2 ≤ l.1)

/-! ## Low power wake-up signal (7.1M, 7.5M) -/

/-- Misdetection of the wake-up signal does not exceed 1 %. -/
@[req "REQ-38101-2-7.1M-001"]
def mdrOk (missed total : Nat) : Bool := decide (0 < total ∧ 100 * missed ≤ total)

/-- Rounds a level in tenths up to the next half decibel. -/
def roundUpHalfDb (v : Db) : Db := (v + 4) / 5 * 5

/-- ACS for the wake-up signal (Table 7.5M.2-1): `21 − X + Z` for n257, n258 and
n261, `20 − X + Z` for n259, n260 and n262, rounded up to 0.5 dB. `x` is the
value of Table 7.3M.2-1 and `z = 10 log10(N_RB / N_RB,LP-WUS)`, in tenths. -/
def acsLpwus (b : Band) (x z : Db) : Option Db :=
  match b with
  | .n257 | .n258 | .n261 => some (roundUpHalfDb (210 - x + z))
  | .n259 | .n260 | .n262 => some (roundUpHalfDb (200 - x + z))
  | .n263 => none

/-- One ACS test point of the wake-up signal: wanted and interferer levels. -/
structure LpAcsCase where
  wanted : Db
  interferer : Db
  deriving DecidableEq, Repr

/-- The two cases of Tables 7.5M.2-2 and 7.5M.2-3; the wanted level of case 2 is
its maximum. -/
def lpAcsCases (refSensLp acs : Db) : List LpAcsCase :=
  [⟨refSensLp + 140, refSensLp + acs + 160⟩, ⟨-250 - acs - 20, -250⟩]

/-- Both cases exercise the ratio `ACS + 2 dB`. -/
theorem lpAcs_case_ratio (r acs : Int) :
    ∀ c ∈ lpAcsCases r acs, c.interferer - c.wanted = acs + 20 := by
  intro c hc
  simp only [lpAcsCases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp only <;> omega

/-- The wake-up signal ACS requirement, verified with each test case against the
misdetection criterion. -/
@[req "REQ-38101-2-7.5M.2-001" "REQ-38101-2-7.5M.2-002"]
def lpAcsMet (missed : LpAcsCase → Nat) (total : Nat) (refSensLp acs : Db) : Bool :=
  (lpAcsCases refSensLp acs).all fun c => mdrOk (missed c) total

/-- Parameters of the adjacent subcarrier selectivity test (Table 7.5M.3-1). -/
structure AscsSetup where
  wantedDb : Db
  refSensLp : Db
  powerBoostDb : Db
  nrbsFilled : Bool
  deriving Repr

/-- The wake-up signal at its reference sensitivity, without power boost, among
fully populated downlink resource blocks, still meets the misdetection
criterion. -/
@[req "REQ-38101-2-7.5M.3-001"]
def ascsMet (s : AscsSetup) (missed total : Nat) : Bool :=
  decide (s.wantedDb = s.refSensLp) && decide (s.powerBoostDb = 0) && s.nrbsFilled &&
    mdrOk missed total

end FiveGLean.TS38101FR2
