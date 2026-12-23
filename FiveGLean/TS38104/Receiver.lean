/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Spurious
import FiveGLean.TS38104.Data.Receiver
import FiveGLean.TS38104.Tx

/-!
# TS 38.104 clause 7: conducted receiver requirements

Levels in tenths of dBm, frequencies and offsets in kHz unless a name says otherwise. A throughput
function gives the measured throughput of the reference measurement channel.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## General (clause 7.1) -/

/-- A receiver configuration under which the receiver requirements are verified. -/
structure RxConfig where
  /-- The transmitter setting. -/
  txSetting : Nat
  /-- The transmitter units are ON. -/
  txOn : Bool
  /-- NB-IoT operation in NR in-band. -/
  nbIot : Bool
  deriving DecidableEq, Repr

/-- The receiver requirements hold for any transmitter setting, with the transmitter ON for FDD
operation, also with NB-IoT in-band. -/
@[req "REQ-38104-7.1-001" "REQ-38104-7.1-002" "REQ-38104-7.1-003"]
def RxInEveryConfig (duplex : Duplex) (supported : List RxConfig) (ok : RxConfig → Prop) : Prop :=
  ∀ c ∈ supported, (duplex = .fdd → c.txOn = true) → ok c

/-- The throughput criterion: at least 95 % of the maximum throughput. -/
def Meets95 (maxThroughput throughput : Nat) : Prop := ThroughputAtLeast 95 maxThroughput throughput

instance (m t : Nat) : Decidable (Meets95 m t) := by unfold Meets95; infer_instance

/-! ## Reference sensitivity (clause 7.2) -/

/-- All reference sensitivity tables. -/
def rxSensRows : List SensRow :=
  rxSensWaGeneral ++ rxSensWaN104 ++ rxSensMrGeneral ++ rxSensMrN46 ++ rxSensMrN96n102 ++
    rxSensMrN104 ++ rxSensLaGeneral ++ rxSensLaN46 ++ rxSensLaN96n102 ++ rxSensLaN104

/-- `P_REFSENS` is a power at which the throughput requirement is met, and below which it is not
required. -/
@[req "REQ-38104-7.2.1-001"]
def RefSensitivity (meetsAt : Int → Prop) (refSens : Int) : Prop :=
  meetsAt refSens ∧ ∀ p, p < refSens → ¬meetsAt p

/-- At the sensitivity level of the table of the class and band group the throughput is at least
95 %: general bands, n46, n96 and n102, and n104. -/
@[req "REQ-38104-7.2.2-001" "REQ-38104-7.2.2-002" "REQ-38104-7.2.2-003" "REQ-38104-7.2.2-004"]
def SensitivityOk (cls : BsClass) (variant : RxVariant) (maxTp tp : SensRow → Nat) : Prop :=
  ∀ r ∈ rxSensRows, r.cls = cls → r.variant = variant → Meets95 (maxTp r) (tp r)

/-- The rows of two classes that differ only in the class. -/
def SensRow.SameCase (a b : SensRow) : Prop :=
  a.variant = b.variant ∧ a.bwMHz = b.bwMHz ∧ a.scsKHz = b.scsKHz ∧ a.frc = b.frc

instance (a b : SensRow) : Decidable (a.SameCase b) := by unfold SensRow.SameCase; infer_instance

/-- The tables are consistent: a Medium Range BS is 5 dB above a Wide Area one, a Local Area BS 3 dB
above a Medium Range one, for every bandwidth, subcarrier spacing and band group. -/
theorem sensitivity_class_offsets :
    ∀ a ∈ rxSensRows, ∀ b ∈ rxSensRows, a.SameCase b →
      (a.cls = .wideArea → b.cls = .mediumRange → b.level = a.level + 50) ∧
        (a.cls = .mediumRange → b.cls = .localArea → b.level = a.level + 30) := by
  decide +kernel

/-- Bands n96 and n102 are 1 dB above band n46. -/
theorem sensitivity_n96_n46 :
    ∀ a ∈ rxSensRows, ∀ b ∈ rxSensRows, a.variant = .n46 → b.variant = .n96n102 → a.cls = b.cls →
      a.bwMHz = b.bwMHz → a.scsKHz = b.scsKHz → a.frc = b.frc → b.level = a.level + 10 := by
  decide +kernel

/-! ## Dynamic range (clause 7.3) -/

/-- All dynamic range tables. -/
def rxDynRows : List WantedRow :=
  rxDynWaGeneral ++ rxDynWaN104 ++ rxDynMrGeneral ++ rxDynMrN46 ++ rxDynMrN96n102 ++ rxDynMrN104 ++
    rxDynLaGeneral ++ rxDynLaN46 ++ rxDynLaN96n102 ++ rxDynLaN104

/-- With the interfering signal of the table, the wanted signal of the table is received with at
least 95 % throughput, for the general bands, n46, n96 and n102, and n104. -/
@[req "REQ-38104-7.3.2-001" "REQ-38104-7.3.2-002" "REQ-38104-7.3.2-003" "REQ-38104-7.3.2-004"]
def DynamicRangeOk (cls : BsClass) (variant : RxVariant) (maxTp tp : WantedRow → Nat) : Prop :=
  ∀ r ∈ rxDynRows, r.cls = cls → r.variant = variant → Meets95 (maxTp r) (tp r)

/-- The throughput requirement is stated for a specified reference measurement channel: every row
of the dynamic range tables names one. -/
@[req "REQ-38104-7.3.1-001"]
def DynamicRangeChannel (row : WantedRow) (maxTp tp : Nat) : Prop := row.frc ≠ 0 ∧ Meets95 maxTp tp

theorem dynamicRange_has_channel : ∀ r ∈ rxDynRows, r.frc ≠ 0 := by decide +kernel

/-- Rows of two classes that differ only in the class. -/
def WantedRow.SameCase (a b : WantedRow) : Prop :=
  a.variant = b.variant ∧ a.bwMHz = b.bwMHz ∧ a.scsKHz = b.scsKHz ∧ a.frc = b.frc

instance (a b : WantedRow) : Decidable (a.SameCase b) := by unfold WantedRow.SameCase; infer_instance

/-- The levels of the classes differ by 5 dB and 3 dB, wanted and interfering alike. -/
theorem dynamicRange_class_offsets :
    ∀ a ∈ rxDynRows, ∀ b ∈ rxDynRows, a.SameCase b →
      (a.cls = .wideArea → b.cls = .mediumRange →
        b.wanted = a.wanted + 50 ∧ b.interferer = a.interferer + 50) ∧
      (a.cls = .mediumRange → b.cls = .localArea →
        b.wanted = a.wanted + 30 ∧ b.interferer = a.interferer + 30) := by
  decide +kernel

/-- Wanted signal of the NB-IoT in-band dynamic range (tables 7.3.2-1a, -2a and -3a). -/
def nbIotDynWanted : BsClass → Int
  | .wideArea => -997
  | .mediumRange => -947
  | .localArea => -917

/-- NB-IoT in-band: the throughput of the NB-IoT reference channel is at least 95 % with the wanted
level of the class. -/
@[req "REQ-38104-7.3.2-005"]
def NbIotDynamicRangeOk (cls : BsClass) (tpAt : Int → Nat) (maxTp : Nat) : Prop :=
  Meets95 maxTp (tpAt (nbIotDynWanted cls))

/-! ## Adjacent channel selectivity (clause 7.4.1) -/

/-- The wanted signal of the ACS requirement above `P_REFSENS`, in `ddB`. -/
def acsWantedAboveSensDdB (bwMHz : Nat) : Int := if bwMHz = 3 then 80 else 60

/-- The mean power of the ACS interfering signal in `ddBm`; band n104 is 3 dB lower (table
7.4.1.2-1b), bands n46, n96 and n102 have no Wide Area value. -/
def acsInterfererDdBm (cls : BsClass) (variant : RxVariant) : Option Int :=
  let v : Int := match cls with | .wideArea => -520 | .mediumRange => -470 | .localArea => -440
  match variant with
  | .general => some v
  | .n104 => some (v - 30)
  | .n46 | .n96n102 => if cls = .wideArea then none else some v

/-- Adjacent channel selectivity: with the interferer of the class in the adjacent channel, at least
95 % throughput. -/
@[req "REQ-38104-7.4.1.2-001"]
def AcsOk (refSens : Int) (bwMHz : Nat) (interferer : Int) (tpAt : Int → Int → Nat) (maxTp : Nat) :
    Prop :=
  Meets95 maxTp (tpAt (refSens + acsWantedAboveSensDdB bwMHz) interferer)

/-- A row of an interfering signal table: the bandwidths, the centre offset from the RF Bandwidth
edge in hundreds of Hz, the interferer bandwidth and its number of resource blocks at 15 kHz. -/
structure AcsInterferer where
  /-- BS channel bandwidth of the received carrier in MHz. -/
  bwMHz : Nat
  /-- Offset of the interferer centre from the edge, in units of 100 Hz. -/
  offset : Nat
  /-- Interferer channel bandwidth in MHz. -/
  interfererMHz : Nat
  /-- Number of resource blocks of the interferer. -/
  nRB : Nat
  deriving DecidableEq, Repr

/-- Tables 7.4.1.2-2 and 7.4.1.2-2a (the latter, for bands n46, n96 and n102, uses the 20 MHz
interferer for every bandwidth). -/
def acsInterferers (shared : Bool) : List AcsInterferer :=
  if shared then
    [⟨10, 94675, 20, 100⟩, ⟨20, 94625, 20, 100⟩, ⟨40, 94675, 20, 100⟩, ⟨60, 94725, 20, 100⟩,
      ⟨80, 94625, 20, 100⟩]
  else
    [⟨3, 15075, 3, 15⟩, ⟨5, 25025, 5, 25⟩, ⟨7, 25075, 5, 25⟩, ⟨10, 25075, 5, 25⟩,
      ⟨15, 25125, 5, 25⟩, ⟨20, 25025, 5, 25⟩, ⟨25, 94675, 20, 100⟩, ⟨30, 94725, 20, 100⟩,
      ⟨35, 94625, 20, 100⟩, ⟨40, 94675, 20, 100⟩, ⟨45, 94725, 20, 100⟩, ⟨50, 94625, 20, 100⟩,
      ⟨60, 94725, 20, 100⟩, ⟨70, 94675, 20, 100⟩, ⟨80, 94625, 20, 100⟩, ⟨90, 94725, 20, 100⟩,
      ⟨100, 94675, 20, 100⟩]

/-- The resource blocks of every ACS interferer lie outside the edge: the centre offset exceeds half
of its transmission bandwidth (180 kHz per block). -/
theorem acs_interferer_outside (shared : Bool) :
    ∀ r ∈ acsInterferers shared, r.nRB * 180 * 10 / 2 < r.offset := by
  revert shared; decide

/-- The ACS requirement also applies in a sub-block gap or an Inter RF Bandwidth gap at least as
wide as the interferer. -/
@[req "REQ-38104-7.4.1.2-002" "REQ-38104-7.4.1.2-003"]
def AcsInGap (gapKHz interfererMHz : Nat) (ok : Prop) : Prop := 1000 * interfererMHz ≤ gapKHz → ok

/-! ## In-band blocking (clause 7.4.2) -/

/-- Mean power of the general blocking interferer in `ddBm` (table 7.4.2.2-1). -/
def blockingInterfererDdBm : BsClass → Int
  | .wideArea => -430
  | .mediumRange => -380
  | .localArea => -350

/-- The offset `x` of the wanted signal above `P_REFSENS`, in `ddB`: 6 dB, or 1.4 dB for a
multi-band BS and an interferer in the blocking range of another, non adjacent band. -/
def blockingXDdB (multiBand interfererNearWantedBand : Bool) : Int :=
  if multiBand ∧ ¬interfererNearWantedBand then 14 else 60

/-- Minimum offset of the interferer centre from the edge in kHz. -/
def blockingMinOffsetKHz (bwMHz : Nat) : Nat :=
  if bwMHz = 3 then 4500 else if bwMHz ≤ 20 then 7500 else 30000

/-- The throughput is at least 95 % with the wanted and blocking signals of the class. -/
@[req "REQ-38104-7.4.2.2-001"]
def BlockingOk (cls : BsClass) (refSens x : Int) (tpAt : Int → Int → Nat) (maxTp : Nat) : Prop :=
  Meets95 maxTp (tpAt (refSens + x) (blockingInterfererDdBm cls))

/-- NB-IoT in-band: the general and narrowband blocking requirements also apply. -/
@[req "REQ-38104-7.4.2.2-002"]
def NbIotBlockingOk (generalBlocking narrowbandBlocking : Prop) : Prop :=
  generalBlocking ∧ narrowbandBlocking

/-- The narrowband blocking wanted level above `P_REFSENS` with NB-IoT: 11 dB at 3 MHz, 8 dB at
5 MHz, 6 dB otherwise. -/
def nbIotNarrowbandXDdB (bwMHz : Nat) : Int := if bwMHz = 3 then 110 else if bwMHz = 5 then 80 else 60

/-- `Δf_OOB` in kHz (tables 7.4.2.2-0, -0a, -0b), from the width of the uplink operating band. -/
def deltaFOobKHz (t : BsType) (band widthKHz : Nat) : Option Nat :=
  if band = 46 ∨ band = 102 then some 60000
  else if band = 96 then some 70000
  else if band = 104 then
    match t with | .h1 => some 100000 | .c1 => some 60000 | _ => none
  else
    match t with
    | .h1 => if widthKHz < 100000 then some 20000 else if widthKHz ≤ 900000 then some 60000 else none
    | .c1 => if widthKHz ≤ 200000 then some 20000 else if widthKHz ≤ 900000 then some 60000 else none
    | _ => none

/-- Every FR1 band with an uplink has a `Δf_OOB` for both conducted BS types. -/
theorem deltaFOob_defined :
    ∀ b ∈ fr1Bands, ∀ ul ∈ b.ul.toList,
      (deltaFOobKHz .c1 b.num (ul.2 - ul.1)).isSome ∧ (deltaFOobKHz .h1 b.num (ul.2 - ul.1)).isSome := by
  decide +kernel

/-- The in-band blocking range: from `Δf_OOB` below to `Δf_OOB` above the uplink band, without the
downlink band of an FDD operating band. -/
@[req "REQ-38104-7.4.2.2-003"]
def InBandBlockingRange (ul : Nat × Nat) (dl : Option (Nat × Nat)) (duplex : Duplex)
    (delta f : Nat) : Prop :=
  ul.1 - delta ≤ f ∧ f ≤ ul.2 + delta ∧ ¬(duplex = .fdd ∧ ∃ d ∈ dl.toList, d.1 ≤ f ∧ f ≤ d.2)

/-- The requirement also applies in an Inter RF Bandwidth gap of at least twice the minimum
interferer offset. -/
@[req "REQ-38104-7.4.2.2-004"]
def BlockingInGap (gapKHz bwMHz : Nat) (ok : Prop) : Prop :=
  2 * blockingMinOffsetKHz bwMHz ≤ gapKHz → ok

/-- Narrowband blocking also applies in a sub-block gap or Inter RF Bandwidth gap at least as wide
as the channel bandwidth of its interfering signal. -/
@[req "REQ-38104-7.4.2.2-005" "REQ-38104-7.4.2.2-006"]
def NarrowbandBlockingInGap (gapKHz interfererMHz : Nat) (ok : Prop) : Prop :=
  1000 * interfererMHz ≤ gapKHz → ok

/-- Additional narrowband blocking of band n100 in CEPT countries: a -39 dBm interferer for a Wide
Area BS, wanted signal 6 dB above `P_REFSENS` (tables 7.4.2.5-1 and -2). -/
@[req "REQ-38104-7.4.2.5-001" "REQ-38104-7.4.2.5-002"]
def N100BlockingOk (band : Nat) (refSens : Int) (tpAt : Int → Int → Nat) (maxTp : Nat) : Prop :=
  band = 100 → Meets95 maxTp (tpAt (refSens + 60) (-390))

/-! ## Out-of-band and co-location blocking (clause 7.5) -/

/-- The band has its own out-of-band blocking table. -/
def OwnOobTable (band : Nat) : Prop := SharedSpectrumBand band ∨ band = 104

instance (band : Nat) : Decidable (OwnOobTable band) := by unfold OwnOobTable; infer_instance

/-- General out-of-band blocking: a -15 dBm carrier wave, wanted signal 6 dB above `P_REFSENS`;
also with NB-IoT in-band. -/
@[req "REQ-38104-7.5.2-001" "REQ-38104-7.5.2-005"]
def OobBlockingOk (band : Nat) (refSens : Int) (tpAt : Int → Int → Nat) (maxTp : Nat) : Prop :=
  ¬OwnOobTable band → Meets95 maxTp (tpAt (refSens + 60) (-150))

/-- Distance from the uplink band, in kHz, within which the interferer of bands n46, n96, n102 and
n104 is at -35 dBm. -/
def oobNearKHz (band : Nat) : Nat := if band = 104 then 100000 else 500000

/-- Interferer level in `ddBm` of table 7.5.2-1a: -35 dBm from `Δf_OOB` to the near limit, -15 dBm
farther out. -/
def oobOwnInterfererDdBm (band : Nat) (ul : Nat × Nat) (f : Nat) : Int :=
  if ul.1 - oobNearKHz band ≤ f ∧ f ≤ ul.2 + oobNearKHz band then -350 else -150

/-- Out-of-band blocking of bands n46, n96, n102 and of band n104 for each BS type, with the levels
of table 7.5.2-1a. -/
@[req "REQ-38104-7.5.2-002" "REQ-38104-7.5.2-003" "REQ-38104-7.5.2-004"]
def OobOwnOk (band : Nat) (ul : Nat × Nat) (refSens : Int) (tpAt : Nat → Int → Int → Nat)
    (maxTp : Nat) : Prop :=
  OwnOobTable band → ∀ f, Meets95 maxTp (tpAt f (refSens + 60) (oobOwnInterfererDdBm band ul f))

/-- The out-of-band blocking range of an uplink band: 1 MHz to `Δf_OOB` below it and from `Δf_OOB`
above it to 12750 MHz, without the in-band blocking ranges of all supported bands. -/
@[req "REQ-38104-7.5.2-006"]
def OutOfBandRange (ul : Nat × Nat) (delta : Nat) (inBandRanges : List (Nat × Nat)) (f : Nat) :
    Prop :=
  1000 ≤ f ∧ f ≤ 12750000 ∧ (f < ul.1 - delta ∨ ul.2 + delta < f) ∧
    ¬∃ r ∈ inBandRanges, r.1 ≤ f ∧ f ≤ r.2

/-- From 1 MHz to 12750 MHz a frequency is in-band or out-of-band for a TDD band. -/
theorem blocking_ranges_cover (ul : Nat × Nat) (delta f : Nat) (hf : 1000 ≤ f ∧ f ≤ 12750000) :
    InBandBlockingRange ul none .tdd delta f ∨ OutOfBandRange ul delta [] f := by
  unfold InBandBlockingRange OutOfBandRange
  by_cases h : ul.1 - delta ≤ f ∧ f ≤ ul.2 + delta
  · exact Or.inl ⟨h.1, h.2, fun x => by simp at x⟩
  · exact Or.inr ⟨hf.1, hf.2, by omega, by simp⟩

/-- Interferer level of the co-location blocking requirement in `ddBm` (table 7.5.3-1); for Local
Area it depends on the co-located system. -/
def colocationBlockingDdBm (cls : BsClass) (coLocated : ColocatedUl) : Int :=
  match cls with
  | .wideArea => 160
  | .mediumRange => 80
  | .localArea =>
    match coLocated with
    | .gsm850or900 => -70
    | .dcsPcs => -40
    | _ => -60

/-- Co-location blocking may be applied; it asks 95 % throughput with the wanted signal 6 dB above
`P_REFSENS`. -/
@[req "REQ-38104-7.5.3-001" "REQ-38104-7.5.3-002"]
def ColocationBlockingOk (applied : Bool) (cls : BsClass) (coLocated : ColocatedUl) (refSens : Int)
    (tpAt : Int → Int → Nat) (maxTp : Nat) : Prop :=
  applied = true →
    Meets95 maxTp (tpAt (refSens + 60) (colocationBlockingDdBm cls coLocated))

/-- A Wide Area BS has to withstand the strongest co-located interferer. -/
theorem colocationBlocking_le_wideArea (cls : BsClass) (c : ColocatedUl) :
    colocationBlockingDdBm cls c ≤ colocationBlockingDdBm .wideArea c := by
  cases cls <;> cases c <;> decide

/-- Additional out-of-band blocking for RMR: in band n101 a -20 dBm 5 MHz LTE signal between
1807.5 and 1877.5 MHz, wanted signal 3 dB above `P_REFSENS` (table 7.5.5-1). -/
@[req "REQ-38104-7.5.5-001" "REQ-38104-7.5.5-002"]
def N101BlockingOk (band : Nat) (refSens : Int) (tpAt : Nat → Int → Int → Nat) (maxTp : Nat) : Prop :=
  band = 101 → ∀ f, 1807500 ≤ f ∧ f ≤ 1877500 → Meets95 maxTp (tpAt f (refSens + 30) (-200))

/-- The 5 MHz LTE interferer of the n101 requirement sweeps exactly the downlink band of n3. -/
theorem n101_interferer_is_n3_downlink :
    ∀ b ∈ fr1Bands, b.num = 3 → b.dl = some (1807500 - 2500, 1877500 + 2500) := by
  decide +kernel

/-! ## Receiver spurious emissions (clause 7.6) -/

/-- A TAB connector RX min cell group of an operating band. -/
structure RxGroups where
  /-- TAB connectors supporting reception, with their bands. -/
  connectors : List TabConnector
  /-- Declared RX min cell groups. -/
  groups : List CellGroup

/-- The manufacturer declares RX min cell groups and every TAB connector receiving in a band maps to
one of them. -/
@[req "REQ-38104-7.6.1-001" "REQ-38104-7.6.1-002"]
def RxGroups.Mapped (g : RxGroups) : Prop :=
  g.groups ≠ [] ∧ ∀ c ∈ g.connectors, ∀ b ∈ c.bands,
    (g.groups.filter fun x => x.band = b ∧ c.id ∈ x.members).length = 1

/-- Receiver spurious basic limit in `ddBm`: -57 dBm per 100 kHz below 1 GHz, -47 dBm per MHz above
(table 7.6.2-1). -/
def rxSpuriousDdBm (fKHz : Nat) : Int := if fKHz < 1000000 then -570 else -470

/-- The receiver limits are stricter than the Category B transmitter limits. -/
theorem rxSpurious_lt_tx (f : Nat) : rxSpuriousDdBm f < spuriousGeneralDdBm .b f := by
  unfold rxSpuriousDdBm spuriousGeneralDdBm; dsimp only; split <;> omega

/-- BS type 1-C: below the basic limit at each antenna connector. -/
@[req "REQ-38104-7.6.3-001"]
def RxSpuriousOk1C (limit : Nat) (powers : List Nat) : Prop := ∀ p ∈ powers, p ≤ limit

/-- In Japan, for bands n41 and n90, the sum over all antenna connectors is limited. -/
@[req "REQ-38104-7.6.3-002" "REQ-38104-4.5-022"]
def RxSpuriousJapan1C (band limit : Nat) (powers : List Nat) : Prop :=
  band ∈ [41, 90] → GroupSumWithin 1 limit powers

/-- The receiver spurious requirements apply to NR, with or without NB-IoT in-band. -/
@[req "REQ-38104-7.6.3-003"]
def RxSpuriousApplies (nbIot : Bool) (ok : Bool → Prop) : Prop := ok nbIot

/-- BS type 1-H: for every RX min cell group the summed power stays within the basic limit `+ X`,
or each connector within it scaled by `X - 10 log10 n`, unless regional regulation says
otherwise. -/
@[req "REQ-38104-7.6.4-001" "REQ-38104-7.6.4-002" "REQ-38104-7.6.4-003"]
def RxSpuriousOk1H (regionalRule : Option (List (List Nat) → Prop)) (x limit : Nat)
    (groups : List (List Nat)) : Prop :=
  match regionalRule with
  | some r => r groups
  | none => ∀ g ∈ groups, GroupSumWithin x limit g ∨ EachScaledWithin x limit g

/-! ## Receiver intermodulation (clause 7.7) -/

/-- Mean power of the two intermodulation interferers in `ddBm` (tables 7.7.2-1 and 7.7.2-3). -/
def imdInterfererDdBm : BsClass → Int
  | .wideArea => -520
  | .mediumRange => -470
  | .localArea => -440

/-- With the carrier wave and the modulated interferer of the class, at least 95 % throughput, also
with NB-IoT in-band. -/
@[req "REQ-38104-7.7.2-001" "REQ-38104-7.7.2-002"]
def RxImdOk (cls : BsClass) (refSens : Int) (tpAt : Int → Int → Int → Nat) (maxTp : Nat) : Prop :=
  Meets95 maxTp (tpAt (refSens + 60) (imdInterfererDdBm cls) (imdInterfererDdBm cls))

/-- Subcarrier spacing of the modulated interferer: the one of the wanted signal, except 30 kHz for
a 60 kHz wanted signal in at most 20 MHz. -/
@[req "REQ-38104-7.7.2-003"]
def imdInterfererScsKHz (wantedScs bwMHz : Nat) : Nat :=
  if wantedScs = 60 ∧ bwMHz ≤ 20 then 30 else wantedScs

/-- The offsets, in kHz from the edge, of the carrier wave and of the modulated interferer of
tables 7.7.2-2 (general), 7.7.2-2a (n46, n96, n102) and 7.7.2-4 (narrowband). -/
def imdOffsets : List (Nat × Nat) :=
  [(4500, 10500), (7500, 17500), (7450, 17500), (7465, 17500), (7430, 17500), (7395, 17500),
    (7570, 25000), (7500, 25000), (7450, 25000), (7490, 25000), (7440, 25000),
    (360, 960), (360, 1420), (400, 1240), (370, 1960), (380, 1960)]

/-- The third order intermodulation product `2 f_CW - f_mod` of every pair falls inside the RF
Bandwidth, on the other side of the edge from the interferers. -/
theorem imd_product_in_band : ∀ p ∈ imdOffsets, 2 * p.1 < p.2 := by decide

/-- Intermodulation also applies in a sub-block gap at least as wide as the interfering channel. -/
@[req "REQ-38104-7.7.2-004" "REQ-38104-7.7.2-006"]
def ImdInGap (gapKHz interfererMHz : Nat) (ok : Prop) : Prop := 1000 * interfererMHz ≤ gapKHz → ok

/-- For a multi-band connector it applies in an Inter RF Bandwidth gap at least twice as wide as the
interferer centre offset from the edge. -/
@[req "REQ-38104-7.7.2-005"]
def ImdInterRfGap (gapKHz offsetKHz : Nat) (ok : Prop) : Prop := 2 * offsetKHz ≤ gapKHz → ok

/-- Additional narrowband intermodulation of band n100 in CEPT countries: -39 dBm interferers for a
Wide Area BS. -/
@[req "REQ-38104-7.7.3-001" "REQ-38104-7.7.3-002"]
def N100ImdOk (band : Nat) (refSens : Int) (tpAt : Int → Int → Int → Nat) (maxTp : Nat) : Prop :=
  band = 100 → Meets95 maxTp (tpAt (refSens + 60) (-390) (-390))

/-! ## In-channel selectivity (clause 7.8) -/

/-- All in-channel selectivity tables. -/
def rxIcsRows : List WantedRow :=
  rxIcsWaGeneral ++ rxIcsWaN104 ++ rxIcsMrGeneral ++ rxIcsMrN46 ++ rxIcsMrN96n102 ++ rxIcsMrN104 ++
    rxIcsLaGeneral ++ rxIcsLaN46 ++ rxIcsLaN96n102 ++ rxIcsLaN104

/-- The interfering signal is an NR signal time aligned with the wanted one. -/
@[req "REQ-38104-7.8.1-002"]
def IcsInterferer (isNr : Bool) (timingOffset : Int) : Prop := isNr = true ∧ timingOffset = 0

/-- In-channel selectivity: at least 95 % throughput of the reference channel with the wanted and
interfering levels of the class and band group. -/
@[req "REQ-38104-7.8.1-001" "REQ-38104-7.8.2-001"]
def IcsOk (cls : BsClass) (variant : RxVariant) (maxTp tp : WantedRow → Nat) : Prop :=
  ∀ r ∈ rxIcsRows, r.cls = cls → r.variant = variant → Meets95 (maxTp r) (tp r)

/-- NB-IoT in-band: the throughput of the NB-IoT reference channel is at least 95 % with the wanted
level of the class. -/
@[req "REQ-38104-7.8.2-002"]
def NbIotIcsOk (tpAt : Int → Nat) (wanted : Int) (maxTp : Nat) : Prop := Meets95 maxTp (tpAt wanted)

/-- The levels of the classes differ by 5 dB and 3 dB. -/
theorem ics_class_offsets :
    ∀ a ∈ rxIcsRows, ∀ b ∈ rxIcsRows, a.SameCase b →
      (a.cls = .wideArea → b.cls = .mediumRange →
        b.wanted = a.wanted + 50 ∧ b.interferer = a.interferer + 50) ∧
      (a.cls = .mediumRange → b.cls = .localArea →
        b.wanted = a.wanted + 30 ∧ b.interferer = a.interferer + 30) := by
  decide +kernel

/-- The wanted signal is weaker than the interfering one in every row. -/
theorem ics_wanted_below_interferer : ∀ r ∈ rxIcsRows, r.wanted < r.interferer := by
  decide +kernel

end FiveGLean.TS38104
