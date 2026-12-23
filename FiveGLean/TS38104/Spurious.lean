/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Obue

/-!
# TS 38.104 clauses 6.6.5 and 6.7: spurious emissions and transmitter intermodulation

Frequencies are in kHz, limits in tenths of dBm (`ddB`) in the measurement bandwidth of the row.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## Spurious domain (clause 6.6.5.1) -/

/-- The upper end of the spurious domain, in kHz, from the upper edge of the downlink band:
12.75 GHz, the 5th harmonic above 2.55 GHz (tables 6.6.5.2.1-1 and -2, note 3), 26 GHz above
5.2 GHz (note 5). -/
def spuriousUpperKHz (dlHighKHz : Nat) : Nat :=
  if dlHighKHz ≤ 2550000 then 12750000
  else if dlHighKHz ≤ 5200000 then 5 * dlHighKHz else 26000000

/-- The thresholds of the notes are those of the 5th harmonic: the upper end grows with the band
and stays between 12.75 and 26 GHz. -/
theorem spuriousUpper_bounds (a b : Nat) (h : a ≤ b) :
    spuriousUpperKHz a ≤ spuriousUpperKHz b ∧ 12750000 ≤ spuriousUpperKHz a ∧
      spuriousUpperKHz a ≤ 26000000 := by
  unfold spuriousUpperKHz
  repeat' split
  all_goals omega

/-- The frequency `f` is in the range from `Δf_OBUE` below to `Δf_OBUE` above a supported downlink
operating band, where the operating band unwanted emission limits apply. -/
def InObueRange (dlBands : List (Nat × Nat)) (deltaKHz f : Nat) : Prop :=
  ∃ b ∈ dlBands, b.1 - deltaKHz ≤ f ∧ f ≤ b.2 + deltaKHz

instance (bs : List (Nat × Nat)) (d f : Nat) : Decidable (InObueRange bs d f) := by
  unfold InObueRange; infer_instance

/-- The transmitter spurious limits apply from 9 kHz to the upper end, outside the range of the
operating band unwanted emissions. -/
@[req "REQ-38104-6.6.5.1-001"]
def InSpuriousDomain (dlBands : List (Nat × Nat)) (deltaKHz upperKHz f : Nat) : Prop :=
  9 ≤ f ∧ f ≤ upperKHz ∧ ¬InObueRange dlBands deltaKHz f

/-- Between 9 kHz and the upper end every frequency falls under exactly one of the two. -/
theorem spurious_xor_obue (bs : List (Nat × Nat)) (d u f : Nat) (h : 9 ≤ f ∧ f ≤ u) :
    InSpuriousDomain bs d u f ↔ ¬InObueRange bs d f := by
  unfold InSpuriousDomain; exact ⟨fun x => x.2.2, fun x => ⟨h.1, h.2, x⟩⟩

/-- The spurious emission requirements apply for single and multi-carrier transmitters, also with
NB-IoT or LP-WUS. -/
@[req "REQ-38104-6.6.5.1-002" "REQ-38104-6.6.5.1-003" "REQ-38104-6.6.5.1-004"]
def SpuriousInEveryConfig (supported : List TxConfig) (ok : TxConfig → Prop) : Prop :=
  InEveryConfig supported ok

/-! ## General limits (clause 6.6.5.2.1) -/

/-- The general spurious basic limit in `ddB` at a frequency in kHz. -/
@[req "REQ-38104-6.6.5.2.1-001"]
def spuriousGeneralDdBm (cat : Category) (fKHz : Nat) : Int :=
  match cat with
  | .a => -130
  | .b => if fKHz < 1000000 then -360 else -300

/-- The measurement bandwidth of the general limits in kHz. -/
def spuriousMbwKHz (fKHz : Nat) : Nat :=
  if fKHz < 150 then 1 else if fKHz < 30000 then 10 else if fKHz < 1000000 then 100 else 1000

/-- Category B is at least as strict as Category A at every frequency. -/
theorem spuriousB_le_A (f : Nat) : spuriousGeneralDdBm .b f ≤ spuriousGeneralDdBm .a f := by
  unfold spuriousGeneralDdBm; dsimp only; split <;> omega

/-! ## Protection of the BS receiver (clause 6.6.5.2.2) -/

/-- Basic limit in the uplink band of an FDD BS, in `ddB` per 100 kHz (table 6.6.5.2.2-1); 1 dB
higher for band n104. -/
def rxProtectionDdBm (cls : BsClass) (band : Nat) : Int :=
  (match cls with | .wideArea => -960 | .mediumRange => -910 | .localArea => -880) +
    (if band = 104 then 10 else 0)

/-- The receivers of an FDD BS are protected from the emissions of the transmitter. -/
@[req "REQ-38104-6.6.5.2.2-001"]
def RxProtectionOk (duplex : Duplex) (cls : BsClass) (band : Nat) (ul : Nat × Nat)
    (psd : Nat → Int) : Prop :=
  duplex = .fdd → ∀ f, ul.1 ≤ f ∧ f ≤ ul.2 → psd f ≤ rxProtectionDdBm cls band

/-! ## Additional requirements (clause 6.6.5.2.3) -/

/-- An optional or regional protection of other systems binds where it is applied. -/
@[req "REQ-38104-6.6.5.2.3-001" "REQ-38104-6.6.5.2.3-002" "REQ-38104-4.5-017"]
def AdditionalSpuriousOk (applied : Bool) (ok : Prop) : Prop := applied = true → ok

/-- A limit over a frequency range: the measurement bandwidth and the level. -/
structure SpurRow where
  /-- Lower end of the range in kHz. -/
  lo : Nat
  /-- Upper end of the range in kHz. -/
  hi : Nat
  /-- Basic limit in `ddB`. -/
  level : Int
  /-- Measurement bandwidth in kHz. -/
  mbw : Nat
  deriving DecidableEq, Repr

/-- The emissions respect every row of a table. -/
def SpurRowsOk (rows : List SpurRow) (psd : SpurRow → Nat → Int) : Prop :=
  ∀ r ∈ rows, ∀ f, r.lo ≤ f ∧ f ≤ r.hi → psd r f ≤ r.level

/-- Co-existence with GSM, CDMA, DCS and PCS systems (table 6.6.5.2.3-1); the first of each pair is
the downlink of the other system. -/
@[req "REQ-38104-6.6.5.2.3-003"]
def coexistenceRows : List SpurRow :=
  [⟨869000, 894000, -570, 100⟩, ⟨824000, 849000, -610, 100⟩, ⟨921000, 960000, -570, 100⟩,
    ⟨876000, 915000, -610, 100⟩, ⟨1805000, 1880000, -470, 100⟩, ⟨1710000, 1785000, -610, 100⟩,
    ⟨1930000, 1990000, -470, 100⟩, ⟨1850000, 1910000, -610, 100⟩]

/-- Co-existence with a UTRA, E-UTRA or NR system: -52 dBm per MHz in its downlink band, -49 dBm
per MHz in its uplink band. -/
def coexistenceNrDdBm (uplinkOfOther : Bool) : Int := if uplinkOfOther then -490 else -520

/-- The mobile receive side of the other system (the even rows) is never protected less than its
base station receive side. -/
theorem coexistence_pairs :
    ∀ p ∈ (coexistenceRows.zip coexistenceRows.tail).zipIdx, p.2 % 2 = 0 → p.1.2.level ≤ p.1.1.level := by
  decide

/-- Protection of PHS (table 6.6.5.2.3-2). -/
@[req "REQ-38104-6.6.5.2.3-004"]
def phsRows : List SpurRow := [⟨1884500, 1915700, -410, 300⟩]

/-- Bands n50 and n75 within 1432-1452 MHz, n51 and n76: -42 dBm in the 27 MHz around 1413.5 MHz
(table 6.6.5.2.3-4). -/
@[req "REQ-38104-6.6.5.2.3-005"]
def n50LowRows : List SpurRow := [⟨1400000, 1427000, -420, 27000⟩]

/-- Bands n50, n74 and n75 near 1518 MHz: the declared limits `P_EM,n50/n75,a` and `b` apply to
filters centred in the two ranges of table 6.6.5.2.3-5. -/
@[req "REQ-38104-6.6.5.2.3-006" "REQ-38104-6.6.5.2.3-007"]
def N50DeclaredOk (pa pb : Int) (measured : Nat → Int) : Prop :=
  (∀ f, 1518500 ≤ f ∧ f ≤ 1519500 → measured f ≤ pa) ∧
    (∀ f, 1520500 ≤ f ∧ f ≤ 1558500 → measured f ≤ pb)

/-- 700 MHz public safety protection for bands n13 and n14 (table 6.6.5.2.3-6). -/
@[req "REQ-38104-6.6.5.2.3-008" "REQ-38104-6.6.5.2.3-009"]
def publicSafety700Rows (band : Nat) : List SpurRow :=
  if band = 13 then [⟨763000, 775000, -460, 6⟩, ⟨793000, 805000, -460, 6⟩]
  else if band = 14 then [⟨769000, 775000, -460, 6⟩, ⟨799000, 805000, -460, 6⟩] else []

/-- Band n30 (table 6.6.5.2.3-7). -/
@[req "REQ-38104-6.6.5.2.3-010" "REQ-38104-6.6.5.2.3-011"]
def n30Rows : List SpurRow :=
  [⟨2200000, 2345000, -450, 1000⟩, ⟨2362500, 2365000, -250, 1000⟩, ⟨2365000, 2367500, -400, 1000⟩,
    ⟨2367500, 2370000, -420, 1000⟩, ⟨2370000, 2395000, -450, 1000⟩]

/-- Band n48 (table 6.6.5.2.3-8); the first row applies from 10 MHz beyond the channel edge. -/
@[req "REQ-38104-6.6.5.2.3-012" "REQ-38104-6.6.5.2.3-013"]
def n48Rows : List SpurRow :=
  [⟨3530000, 3720000, -250, 1000⟩, ⟨3100000, 3530000, -400, 1000⟩,
    ⟨3720000, 4200000, -400, 1000⟩]

/-- 800 MHz public safety protection for band n26, beyond 37.5 kHz from the channel edge
(table 6.6.5.2.3-9). -/
@[req "REQ-38104-6.6.5.2.3-014" "REQ-38104-6.6.5.2.3-015"]
def n26Rows : List SpurRow := [⟨851000, 859000, -130, 100⟩]

/-- Bands n41 and n90 in Japan, for carriers within 2545-2645 MHz (table 6.6.5.2.3-10). -/
@[req "REQ-38104-6.6.5.2.3-016" "REQ-38104-6.6.5.2.3-017"]
def japanN41Rows : List SpurRow := [⟨2505000, 2535000, -420, 1000⟩]

/-- Band n77 operating in 3.45-3.55 GHz (table 6.6.5.2.3-11), by filter centre frequency. -/
@[req "REQ-38104-6.6.5.2.3-018" "REQ-38104-6.6.5.2.3-019"]
def n77Rows : List SpurRow :=
  [⟨3430500, 3439500, -250, 1000⟩, ⟨3560500, 3569500, -250, 1000⟩, ⟨9, 3429500, -400, 1000⟩,
    ⟨3570500, 26000000, -400, 1000⟩]

/-- Band n101 in CEPT countries (table 6.6.5.2.3-12). -/
@[req "REQ-38104-6.6.5.2.3-020" "REQ-38104-6.6.5.2.3-021"]
def n101Rows : List SpurRow := [⟨1920000, 1980000, -570, 5000⟩]

/-- Band n100 in CEPT countries (table 6.6.5.2.3-13). -/
@[req "REQ-38104-6.6.5.2.3-022" "REQ-38104-6.6.5.2.3-023"]
def n100Rows : List SpurRow := [⟨880000, 915000, -620, 5000⟩]

/-- Band n54 may apply declared emission levels between 1541 and 1650 MHz (table 6.6.5.2.3-14), in
the form of the levels of band n24. -/
@[req "REQ-38104-6.6.5.2.3-024" "REQ-38104-6.6.5.2.3-025"]
def N54Ok (applied : Bool) (x : N24Declared) (broadband narrow : Nat → Int) : Prop :=
  applied = true → ∀ freq l, x.levels freq = some l → broadband freq ≤ l.1 ∧ narrow freq ≤ l.2

/-- The ranges protected by the n101 and n100 limits are the uplink bands of n1 and n8. -/
theorem cept_rows_protect_uplinks :
    (∀ b ∈ fr1Bands, b.num = 1 → b.ul = n101Rows.head?.map fun r => (r.lo, r.hi)) ∧
      (∀ b ∈ fr1Bands, b.num = 8 → b.ul = n100Rows.head?.map fun r => (r.lo, r.hi)) := by
  decide +kernel

/-! ## Co-location with other base stations (clause 6.6.5.2.4) -/

/-- The co-located uplink bands of table 6.6.5.2.4-1. -/
inductive ColocatedUl where
  /-- GSM850 or CDMA850 (824-849 MHz) and GSM900 (876-915 MHz). -/
  | gsm850or900
  /-- DCS1800 and PCS1900. -/
  | dcsPcs
  /-- Bands 49, 51/n51, n91 and n93. -/
  | localOnly
  /-- Bands 46/n46 and 53/n53. -/
  | unlicensed46n53
  /-- Bands n100 and n101. -/
  | n100n101
  /-- Bands n96 and n102. -/
  | n96n102
  /-- Band n104. -/
  | n104
  /-- Any other operating band. -/
  | other
  deriving DecidableEq, Repr

/-- Basic limit in `ddB` per 100 kHz towards a co-located BS, `none` where not applicable. -/
@[req "REQ-38104-6.6.5.2.4-001"]
def colocationDdBm : ColocatedUl → BsClass → Option Int
  | .gsm850or900, .wideArea | .dcsPcs, .wideArea => some (-980)
  | .gsm850or900, .mediumRange | .dcsPcs, .mediumRange => some (-910)
  | .gsm850or900, .localArea => some (-700)
  | .dcsPcs, .localArea => some (-800)
  | .localOnly, .localArea => some (-880)
  | .localOnly, _ => none
  | .unlicensed46n53, .wideArea => none
  | .unlicensed46n53, .mediumRange => some (-910)
  | .unlicensed46n53, .localArea => some (-880)
  | .n100n101, .wideArea => some (-960)
  | .n100n101, _ => none
  | .n96n102, .wideArea => none
  | .n96n102, .mediumRange => some (-900)
  | .n96n102, .localArea => some (-870)
  | .n104, .wideArea => some (-950)
  | .n104, .mediumRange => some (-900)
  | .n104, .localArea => some (-870)
  | .other, .wideArea => some (-960)
  | .other, .mediumRange => some (-910)
  | .other, .localArea => some (-880)

/-- A multi-band connector meets the co-location limits of every supported operating band. -/
@[req "REQ-38104-6.6.5.2.4-002"]
def ColocationMultiBandOk (supported : List Nat) (ok : Nat → Prop) : Prop := ∀ b ∈ supported, ok b

/-- A smaller BS class is never asked a stricter limit towards a co-located BS. -/
theorem colocation_wa_strictest (c : ColocatedUl) (cls : BsClass) (w l : Int)
    (hw : colocationDdBm c .wideArea = some w) (hl : colocationDdBm c cls = some l) : w ≤ l := by
  cases c <;> cases cls <;> simp [colocationDdBm] at hw hl <;> omega

/-! ## Minimum requirements (clauses 6.6.5.3 and 6.6.5.4) -/

/-- BS type 1-C: below the basic limit at each antenna connector. -/
@[req "REQ-38104-6.6.5.3-001"]
def SpuriousOk1C (limit : Nat) (powers : List Nat) : Prop := ∀ p ∈ powers, p ≤ limit

/-- In Japan, for bands n41 and n90, the limit applies to the sum over all antenna connectors. -/
@[req "REQ-38104-6.6.5.3-002" "REQ-38104-4.5-018"]
def SpuriousJapan1C (band limit : Nat) (powers : List Nat) : Prop :=
  band ∈ [41, 90] → GroupSumWithin 1 limit powers

/-- BS type 1-H: for every TX min cell group the summed power stays within the basic limit `+ X`,
or each connector within it scaled by `X - 10 log10 n`, unless regional regulation says
otherwise. -/
@[req "REQ-38104-6.6.5.4-001" "REQ-38104-6.6.5.4-002" "REQ-38104-6.6.5.4-003"]
def SpuriousOk1H (regionalRule : Option (List (List Nat) → Prop)) (x limit : Nat)
    (groups : List (List Nat)) : Prop :=
  match regionalRule with
  | some r => r groups
  | none => ∀ g ∈ groups, GroupSumWithin x limit g ∨ EachScaledWithin x limit g

/-! ## Transmitter intermodulation (clause 6.7) -/

/-- The requirement applies during the transmitter ON period and the transient period. -/
@[req "REQ-38104-6.7.1-001"]
def TxImdWhen (on transient : Nat → Bool) (ok : Nat → Prop) : Prop :=
  ∀ t, on t = true ∨ transient t = true → ok t

/-- Lower edge of the interfering signal number `n` (1, 2 or 3) above the upper edge `up`: its
centre is at `up + BW (n - 1/2)`. -/
def interfererLoKHz (up bw n : Nat) : Nat := up + bw * (n - 1)

/-- Centre of the interfering signal above the upper edge. -/
def interfererCentreKHz (up bw n : Nat) : Nat := up + bw * (2 * n - 1) / 2

/-- The three interfering positions of a side tile `3 BW` next to the edge, without overlap. -/
theorem interferer_tiling (up bw n : Nat) (hn : 1 ≤ n) (hbw : 2 ∣ bw) :
    interfererCentreKHz up bw n = interfererLoKHz up bw n + bw / 2 ∧
      interfererLoKHz up bw n + bw = interfererLoKHz up bw (n + 1) := by
  obtain ⟨k, rfl⟩ := hbw
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 2 * k * (2 * (m + 1) - 1) = 2 * (2 * k * m + k) := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
  unfold interfererCentreKHz interfererLoKHz
  rw [h1]
  simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
  omega

/-- The offsets of the additional requirements in Japan follow the same rule: ±5, 15, 25 MHz for a
10 MHz interferer, ±2.5, 7.5, 12.5 MHz for 5 MHz, ±20, 60, 100 MHz for 40 MHz. -/
theorem japan_offsets :
    [1, 2, 3].map (interfererCentreKHz 0 10000) = [5000, 15000, 25000] ∧
      [1, 2, 3].map (interfererCentreKHz 0 5000) = [2500, 7500, 12500] ∧
      [1, 2, 3].map (interfererCentreKHz 0 40000) = [20000, 60000, 100000] := by
  decide

/-- The interfering signal level: the rated total output power minus 30 dB, per TAB connector for
BS type 1-H. -/
def interfererLevelDdBm (ratedDdBm : Int) : Int := ratedDdBm - 300

/-- In an Inter RF Bandwidth gap narrower than `3 BW` (`BW` the smallest channel bandwidth of the
band) only the positions where the interfering signal is entirely inside the gap count. -/
@[req "REQ-38104-6.7.2.1-002" "REQ-38104-6.7.3.1-003"]
def GapPositions (gap bw : Nat) : List Nat :=
  [1, 2, 3].filter fun n => 3 * bw ≤ gap ∨ n * bw ≤ gap

/-- In a gap of at least `3 BW` all three positions count, and none in a gap below `BW`. -/
theorem gapPositions_cases (gap bw : Nat) :
    (3 * bw ≤ gap → GapPositions gap bw = [1, 2, 3]) ∧
      (gap < bw → GapPositions gap bw = []) := by
  constructor
  · intro h
    simp [GapPositions, h]
  · intro h
    have h1 : ¬1 * bw ≤ gap := by omega
    have h2 : ¬2 * bw ≤ gap := by omega
    have h3 : ¬3 * bw ≤ gap := by omega
    simp [GapPositions, h2, h3, Nat.not_le.mpr h]

/-- A multi-band connector is tested relative to the RF Bandwidth edges of each operating band. -/
@[req "REQ-38104-6.7.2.1-001" "REQ-38104-6.7.3.1-002"]
def PerBandEdges (edges : List (Nat × Nat)) (ok : Nat × Nat → Prop) : Prop := ∀ e ∈ edges, ok e

/-- With the NR interfering signal of the tables, the unwanted emission limits of clauses 6.6.3 to
6.6.5 are still met at every position, also with LP-WUS. -/
@[req "REQ-38104-6.7.2.1-003" "REQ-38104-6.7.2.1-004" "REQ-38104-6.7.3.1-001"]
def TxImdOk {Position : Type} (positions : List Position) (aclrOk obueOk spurOk : Position → Prop) :
    Prop :=
  ∀ p ∈ positions, aclrOk p ∧ obueOk p ∧ spurOk p

/-- Intra-system interferer of BS type 1-H: a co-channel NR signal of the same bandwidth and SCS,
at the declared level; only the limits of clauses 6.6.3 and 6.6.4 apply. -/
@[req "REQ-38104-6.7.3.2-001"]
def TxImdIntraOk (aclrOk obueOk : Prop) : Prop := aclrOk ∧ obueOk

/-- The additional requirements of Japan for bands n41 and n90: for BS type 1-C the sum of the
intermodulation over all antenna connectors meets the limits. -/
@[req "REQ-38104-6.7.2.2-001" "REQ-38104-6.7.3.3-001" "REQ-38104-4.5-019"]
def TxImdJapanN41 (band : Nat) (ok : Prop) : Prop := band ∈ [41, 90] → ok

/-- The additional requirement of Japan for bands n26 and n28, when the narrowest supported channel
is at least 5 MHz. -/
@[req "REQ-38104-6.7.2.2-002" "REQ-38104-6.7.3.3-002" "REQ-38104-4.5-021"]
def TxImdJapanN26 (band narrowestMHz : Nat) (ok : Prop) : Prop :=
  band ∈ [26, 28] ∧ 5 ≤ narrowestMHz → ok

/-- The additional requirement of Japan for band n79. -/
@[req "REQ-38104-6.7.2.2-003" "REQ-38104-6.7.3.3-003" "REQ-38104-4.5-020"]
def TxImdJapanN79 (band : Nat) (ok : Prop) : Prop := band = 79 → ok

end FiveGLean.TS38104
