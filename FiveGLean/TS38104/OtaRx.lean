/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Ota
import FiveGLean.TS38104.Data.OtaReceiver

/-!
# TS 38.104 clause 10: radiated receiver requirements

Levels in tenths of dBm, frequencies and offsets in kHz unless a name says otherwise. Directions of
arrival and polarizations are abstract identifiers. The terms `Δ_OTAREFSENS`, `Δ_minSENS` and
`Δ_FR2_REFSENS` depend on the declared beam and are applied to the table levels.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## General (clause 10.1) and direction offsets -/

/-- The requirement holds for every angle of arrival of the range of angles of arrival. -/
def OverRoAoA (roaoa : List Nat) (ok : Nat → Prop) : Prop := ∀ d ∈ roaoa, ok d

instance (roaoa : List Nat) (ok : Nat → Prop) [DecidablePred ok] : Decidable (OverRoAoA roaoa ok) :=
  inferInstanceAs (Decidable (∀ d ∈ roaoa, ok d))

/-- The radiated receiver requirements hold for any transmitter setting, with the transmitter ON for
FDD operation, over the whole RoAoA. -/
@[req "REQ-38104-10.1-001" "REQ-38104-10.1-002" "REQ-38104-10.1-003"]
def OtaRxInEveryConfig (duplex : Duplex) (supported : List RxConfig) (roaoa : List Nat)
    (ok : RxConfig → Nat → Prop) : Prop :=
  RxInEveryConfig duplex supported (fun c => OverRoAoA roaoa (ok c))

/-- `Δ_OTAREFSENS` in `ddB` from the beamwidth term `10 log10(BeW_θ * BeW_φ)`, also in `ddB`. -/
def deltaOtaRefsensDdB (referenceDirection : Bool) (beamwidthTermDdB : Int) : Int :=
  (if referenceDirection then 441 else 411) - beamwidthTermDdB

/-- `Δ_FR2_REFSENS` in `ddB`. -/
def deltaFr2RefsensDdB (referenceDirection : Bool) : Int := if referenceDirection then -30 else 0

/-- Both FR1 and FR2 offsets differ by 3 dB between the reference direction and the others; the FR1
one is subtracted from the level and the FR2 one added, so the reference direction has the lower,
more demanding level in both. -/
theorem referenceDirection_is_more_demanding (level beam : Int) :
    level - deltaOtaRefsensDdB true beam = level - deltaOtaRefsensDdB false beam - 30 ∧
      level + deltaFr2RefsensDdB true = level + deltaFr2RefsensDdB false - 30 := by
  simp only [deltaOtaRefsensDdB, deltaFr2RefsensDdB, ite_true, Bool.false_eq_true, ite_false]
  omega

/-! ## OTA sensitivity (clause 10.2) -/

/-- An OTA sensitivity direction declaration. -/
structure Osdd where
  /-- The BS can redirect the receiver target. -/
  redirectable : Bool
  /-- Declared minimum EIS levels as (BS channel bandwidth in MHz, level in `ddBm`). -/
  eis : List (Nat × Int)
  /-- The angles of arrival that the redirection settings can address. -/
  redirectionRange : List Nat
  /-- The declared sensitivity RoAoA. -/
  roaoas : List (List Nat)
  /-- The receiver target reference direction. -/
  referenceDirection : Option Nat

/-- A BS with target redirection declares the EIS levels, the redirection range, five sensitivity
RoAoA for the conformance directions and the reference direction. Without redirection the
declaration has one active RoAoA. -/
@[req "REQ-38104-10.2.1.1-001" "REQ-38104-10.2.1.1-002" "REQ-38104-10.2.1.1-003"
  "REQ-38104-10.2.1.1-004"]
def Osdd.WellFormed (o : Osdd) : Prop :=
  o.eis ≠ [] ∧ o.referenceDirection.isSome ∧
    if o.redirectable then o.redirectionRange ≠ [] ∧ o.roaoas.length = 5 else o.roaoas.length = 1

/-- The five conformance RoAoA and the reference direction of a redirectable declaration. -/
@[req "REQ-38104-10.2.1.1-005" "REQ-38104-10.2.1.1-006"]
theorem Osdd.redirectable_five (o : Osdd) (h : o.WellFormed) (hr : o.redirectable = true) :
    o.roaoas.length = 5 ∧ o.referenceDirection.isSome := by
  unfold Osdd.WellFormed at h
  rw [hr, ite_eq_left rfl] at h
  exact ⟨h.2.2.2, h.2.1⟩

/-- The declared level applies to every supported polarization. -/
@[req "REQ-38104-10.2.1.1-007"]
def OverPolarizations (supported : List Nat) (ok : Nat → Prop) : Prop := ∀ p ∈ supported, ok p

/-- At the declared minimum EIS level of each declared bandwidth the throughput criterion of clause
7.2 is met from every angle of arrival of the active sensitivity RoAoA. -/
@[req "REQ-38104-10.2.1.2-001"]
def OtaSensitivityOk (o : Osdd) (active : List Nat) (maxTp : Nat) (tpAt : Nat → Nat → Int → Nat) :
    Prop :=
  ∀ e ∈ o.eis, OverRoAoA active (fun d => Meets95 maxTp (tpAt d e.1 e.2))

/-! ## OTA reference sensitivity (clause 10.3) -/

/-- All OTA reference sensitivity tables of BS type 1-O, before `Δ_OTAREFSENS`. -/
def otaSensRows : List SensRow :=
  otaSensWaGeneral ++ otaSensWaN104 ++ otaSensMrGeneral ++ otaSensMrN104 ++ otaSensLaGeneral ++
    otaSensLaN104

/-- The radiated reference sensitivity tables carry the levels of the conducted ones (clause 7.2);
only `Δ_OTAREFSENS` is subtracted. -/
theorem otaSens_is_conducted : ∀ r ∈ otaSensRows, r ∈ rxSensRows := by decide +kernel

/-- `EIS_REFSENS` is a minimum power: the requirement is met at it and not asked below it, for each
polarization. -/
@[req "REQ-38104-10.3.1-001" "REQ-38104-10.3.1-002"]
def OtaRefSensitivity (polarizations : List Nat) (meetsAt : Nat → Int → Prop) (eisRefSens : Int) :
    Prop :=
  OverPolarizations polarizations (fun p => RefSensitivity (meetsAt p) eisRefSens)

/-- BS type 1-O: at `EIS_REFSENS` of the table row, from any direction of the OTA REFSENS RoAoA, at
least 95 % throughput. -/
@[req "REQ-38104-10.3.2-001"]
def OtaRefSensOk (cls : BsClass) (variant : RxVariant) (delta : Int) (roaoa : List Nat)
    (maxTp : SensRow → Nat) (tpAt : SensRow → Nat → Int → Nat) : Prop :=
  ∀ r ∈ otaSensRows, r.cls = cls → r.variant = variant →
    OverRoAoA roaoa (fun d => Meets95 (maxTp r) (tpAt r d (r.level - delta)))

/-- The range in which the vendor declares `EIS_REFSENS_50M`, in dBm. -/
def eisRefSens50MRange : BsClass → Int × Int
  | .wideArea => (-119, -96)
  | .mediumRange => (-114, -91)
  | .localArea => (-109, -86)

/-- The offset of an FR2 reference sensitivity level above `EIS_REFSENS_50M` in `ddB`
(table 10.3.3-1). -/
def fr2SensOffsetDdB (fr22 : Bool) (bwMHz scsKHz : Nat) : Option Int :=
  if fr22 then
    if scsKHz = 120 ∧ bwMHz ∈ [100, 400] then some 30
    else if scsKHz = 480 ∧ bwMHz ∈ [400, 800, 1600] then some 90
    else if scsKHz = 960 ∧ bwMHz ∈ [400, 800, 1600, 2000] then some 90
    else none
  else
    if scsKHz = 60 ∧ bwMHz ∈ [50, 100, 200] then some 0
    else if scsKHz = 120 ∧ bwMHz = 50 then some 0
    else if scsKHz = 120 ∧ bwMHz ∈ [100, 200, 400] then some 30
    else none

/-- BS type 2-O: at `EIS_REFSENS = EIS_REFSENS_50M + offset + Δ_FR2_REFSENS`, at least 95 %
throughput from any direction of the OTA REFSENS RoAoA, with a declared `EIS_REFSENS_50M` of the
class. -/
@[req "REQ-38104-10.3.3-001"]
def OtaRefSens2OOk (cls : BsClass) (fr22 referenceDirection : Bool) (bwMHz scsKHz : Nat)
    (declared50MDdBm : Int) (roaoa : List Nat) (maxTp : Nat) (tpAt : Nat → Int → Nat) : Prop :=
  10 * (eisRefSens50MRange cls).1 ≤ declared50MDdBm ∧
    declared50MDdBm ≤ 10 * (eisRefSens50MRange cls).2 ∧
    ∀ o, fr2SensOffsetDdB fr22 bwMHz scsKHz = some o →
      OverRoAoA roaoa (fun d =>
        Meets95 maxTp (tpAt d (declared50MDdBm + o + deltaFr2RefsensDdB referenceDirection)))

/-! ## OTA dynamic range (clause 10.4) -/

/-- All OTA dynamic range tables of BS type 1-O, before `Δ_OTAREFSENS`. -/
def otaDynRows : List WantedRow :=
  otaDynWaGeneral ++ otaDynWaN104 ++ otaDynMrGeneral ++ otaDynMrN104 ++ otaDynLaGeneral ++
    otaDynLaN104

/-- The radiated dynamic range levels are the conducted ones, except for the wanted signal of a
Local Area BS with 30 kHz subcarriers in 5, 10 and 15 MHz. -/
theorem otaDyn_is_conducted :
    ∀ r ∈ otaDynRows, r ∈ rxDynRows ∨
      (r.cls = .localArea ∧ r.scsKHz = 30 ∧ r.bwMHz ∈ [5, 10, 15]) := by
  decide +kernel

/-- There, the radiated table is 1 dB below the conducted one (ambiguity AMB-3810407). -/
theorem otaDyn_localArea_deviation :
    ∀ a ∈ otaDynRows, ∀ b ∈ rxDynRows, a.SameCase b → a.cls = .localArea → b.cls = .localArea →
      a.scsKHz = 30 → a.bwMHz ∈ [5, 10, 15] → a.wanted = b.wanted - 10 := by
  decide +kernel

/-- BS type 1-O: with wanted and interfering signal from the same direction of the OTA REFSENS
RoAoA, at least 95 % throughput with the levels of the table. -/
@[req "REQ-38104-10.4.1-001" "REQ-38104-10.4.2-001"]
def OtaDynamicRangeOk (cls : BsClass) (variant : RxVariant) (delta : Int) (roaoa : List Nat)
    (maxTp : WantedRow → Nat) (tpAt : WantedRow → Nat → Int → Int → Nat) : Prop :=
  ∀ r ∈ otaDynRows, r.cls = cls → r.variant = variant →
    OverRoAoA roaoa (fun d =>
      Meets95 (maxTp r) (tpAt r d (r.wanted - delta) (r.interferer - delta)))

/-! ## OTA adjacent channel selectivity (clause 10.5.1) -/

/-- BS type 1-O: the wanted signal 6 dB above `EIS_minSENS` and the interferer of the class minus
`Δ_minSENS` from the same direction of the minSENS RoAoA; at least 95 % throughput. -/
@[req "REQ-38104-10.5.1.2-001" "REQ-38104-10.5.1.2-002"]
def OtaAcs1OOk (cls : BsClass) (variant : RxVariant) (eisMinSens deltaMinSens : Int)
    (roaoa : List Nat) (maxTp : Nat) (tpAt : Nat → Int → Int → Nat) : Prop :=
  ∀ i, acsInterfererDdBm cls variant = some i →
    OverRoAoA roaoa (fun d => Meets95 maxTp (tpAt d (eisMinSens + 60) (i - deltaMinSens)))

/-- The radiated ACS interferer offsets are the conducted ones without the 3 MHz bandwidth. -/
theorem otaAcsOffsets1O_is_conducted :
    otaAcsOffsets1O.map (fun r => (r.bwMHz, r.offset)) =
      ((acsInterferers false).drop 1).map (fun r => (r.bwMHz, r.offset)) := by
  decide +kernel

/-- The ACS requirement also applies in a sub-block gap or an Inter RF Bandwidth gap at least as
wide as the interfering signal. -/
@[req "REQ-38104-10.5.1.2-003" "REQ-38104-10.5.1.2-004" "REQ-38104-10.5.1.3-003"]
def OtaAcsInGap (gapKHz interfererMHz : Nat) (ok : Prop) : Prop := AcsInGap gapKHz interfererMHz ok

/-- The ACS interferer level of BS type 2-O above `EIS_REFSENS_50M` in `ddB`: FR2-1 below and above
37 GHz, and FR2-2 (table 10.5.1.3-1). -/
def acs2OOffsetDdB : Fr2Range → Int
  | .low => 277
  | .mid => 267
  | .high => 287

/-- BS type 2-O: wanted signal 6 dB above `EIS_REFSENS`, interferer at the level of the frequency
range, same direction of the OTA REFSENS RoAoA; at least 95 % throughput. -/
@[req "REQ-38104-10.5.1.3-001" "REQ-38104-10.5.1.3-002"]
def OtaAcs2OOk (r : Fr2Range) (referenceDirection : Bool) (eisRefSens declared50M : Int)
    (roaoa : List Nat) (maxTp : Nat) (tpAt : Nat → Int → Int → Nat) : Prop :=
  OverRoAoA roaoa (fun d => Meets95 maxTp (tpAt d (eisRefSens + 60)
    (declared50M + acs2OOffsetDdB r + deltaFr2RefsensDdB referenceDirection)))

/-- The FR2 ACS interferers lie outside the edge: the offset (units of 10 kHz) exceeds half of the
64 resource blocks of 60 kHz in FR2-1 (120 kHz in FR2-2). -/
theorem acs2O_interferer_outside :
    (∀ r ∈ otaAcsOffsetsFr21, 64 * 12 * 60 / 2 < 10 * r.offset) ∧
      ∀ r ∈ otaAcsOffsetsFr22, 64 * 12 * 120 / 2 < 10 * r.offset := by
  decide +kernel

/-! ## OTA in-band blocking (clause 10.5.2) -/

/-- Where a wanted level is based on `EIS_REFSENS` the OTA REFSENS RoAoA applies, where it is based
on `EIS_minSENS` the minSENS RoAoA. -/
def RoAoAFor (fromRefSens : Bool) (refSens minSens : List Nat) : List Nat :=
  if fromRefSens then refSens else minSens

/-- Mean power of the narrowband blocking interferer in `ddBm` (table 10.5.2.2-2). -/
def nbBlockingDdBm : BsClass → Int
  | .wideArea => -490
  | .mediumRange => -440
  | .localArea => -410

/-- BS type 1-O general and narrowband blocking: the wanted signal `x` above the sensitivity level,
the interferer of the class minus the offset of the RoAoA, for each polarization; at least 95 %
throughput. -/
@[req "REQ-38104-10.5.2.2-001" "REQ-38104-10.5.2.2-002"]
def OtaBlocking1OOk (cls : BsClass) (fromRefSens : Bool) (sens delta x : Int)
    (refSensRoAoA minSensRoAoA polarizations : List Nat) (maxTp : Nat)
    (tpAt : Nat → Nat → Int → Int → Nat) : Prop :=
  OverPolarizations polarizations (fun p =>
    OverRoAoA (RoAoAFor fromRefSens refSensRoAoA minSensRoAoA) (fun d =>
      Meets95 maxTp (tpAt p d (sens + x) (blockingInterfererDdBm cls - delta)) ∧
        Meets95 maxTp (tpAt p d (sens + 60) (nbBlockingDdBm cls - delta))))

/-- `Δf_OOB` of BS type 1-O in kHz from the width of the uplink band (tables 10.5.2.2-0 and
10.5.2.2-0a). -/
def deltaFOob1OKHz (band widthKHz : Nat) : Option Nat :=
  if band = 104 then some 100000
  else if widthKHz < 100000 then some 20000
  else if widthKHz ≤ 900000 then some 60000
  else none

/-- `Δf_OOB` of BS type 1-O is that of the conducted BS type 1-H, outside the shared spectrum
bands that have values of their own. -/
theorem deltaFOob1O_eq_1H (band widthKHz : Nat) (h : band ≠ 46 ∧ band ≠ 96 ∧ band ≠ 102) :
    deltaFOob1OKHz band widthKHz = deltaFOobKHz .h1 band widthKHz := by
  unfold deltaFOob1OKHz deltaFOobKHz
  simp only [h.1, h.2.1, h.2.2, or_false, ite_false]

/-- The in-band blocking range of BS type 1-O excludes the downlink band of an FDD band. -/
@[req "REQ-38104-10.5.2.2-003"]
def OtaInBandRange1O (ul : Nat × Nat) (dl : Option (Nat × Nat)) (duplex : Duplex)
    (band f : Nat) : Prop :=
  ∀ delta, deltaFOob1OKHz band (ul.2 - ul.1) = some delta →
    InBandBlockingRange ul dl duplex delta f

/-- In an Inter RF Bandwidth gap, general blocking applies from twice the minimum offset of the
interferer and narrowband blocking from the minimum offset itself. -/
@[req "REQ-38104-10.5.2.2-004" "REQ-38104-10.5.2.2-005"]
def OtaBlockingInGap (gapKHz generalOffsetKHz nbOffsetKHz : Nat) (general narrowband : Prop) :
    Prop :=
  (2 * generalOffsetKHz ≤ gapKHz → general) ∧ (nbOffsetKHz ≤ gapKHz → narrowband)

/-- The interfering resource block of the narrowband blocking table stays within the interfering
signal channel: its offset is below 5 MHz for bandwidths to 20 MHz and below 20 MHz above. -/
theorem nbBlocking_offsets_bounded :
    ∀ r ∈ otaNbBlockingOffsets, ∀ m ∈ r.ms,
      r.baseKHz + m * 180 < if r.bwMHz ≤ 20 then 5000 else 20000 := by
  decide +kernel

/-- The general blocking interferer of BS type 2-O above `EIS_REFSENS_50M` in `ddB`, and its
minimum offset in kHz (table 10.5.2.3-1). -/
def blocking2OOffsetDdB (fr22 : Bool) : Int × Nat := if fr22 then (360, 150000) else (330, 75000)

/-- BS type 2-O: wanted signal 6 dB above `EIS_REFSENS` and the interferer of the frequency range
from the same direction of the OTA REFSENS RoAoA; at least 95 % throughput. -/
@[req "REQ-38104-10.5.2.3-001" "REQ-38104-10.5.2.3-002"]
def OtaBlocking2OOk (fr22 referenceDirection : Bool) (eisRefSens declared50M : Int)
    (roaoa : List Nat) (maxTp : Nat) (tpAt : Nat → Int → Int → Nat) : Prop :=
  OverRoAoA roaoa (fun d => Meets95 maxTp (tpAt d (eisRefSens + 60)
    (declared50M + (blocking2OOffsetDdB fr22).1 + deltaFr2RefsensDdB referenceDirection)))

/-- `Δf_OOB` of BS type 2-O in kHz (table 10.5.2.3-0). -/
def deltaFOob2OKHz (widthKHz : Nat) : Option Nat :=
  if widthKHz ≤ 4000000 then some 1500000
  else if widthKHz ≤ 14000000 then some 3500000
  else none

/-- Every FR2 operating band has a `Δf_OOB`. -/
theorem deltaFOob2O_defined :
    ∀ b ∈ fr2Bands, ∀ ul ∈ b.ul.toList, (deltaFOob2OKHz (ul.2 - ul.1)).isSome := by
  decide +kernel

/-- The in-band blocking range of BS type 2-O: `Δf_OOB` on both sides of the uplink band. -/
@[req "REQ-38104-10.5.2.3-003"]
def OtaInBandRange2O (ul : Nat × Nat) (f : Nat) : Prop :=
  ∀ delta, deltaFOob2OKHz (ul.2 - ul.1) = some delta → ul.1 - delta ≤ f ∧ f ≤ ul.2 + delta

/-! ## OTA out-of-band blocking (clause 10.6) -/

/-- RMS field strength of the out-of-band blocking carrier of BS type 1-O in mV/m. -/
def oobFieldStrength1OmVPerM : Nat := 360

/-- BS type 1-O: wanted signal 6 dB above `EIS_minSENS` on the reference channel of clause 10.3.2
and a 0.36 V/m carrier from the same direction of the minSENS RoAoA, polarization matched; at least
95 % throughput. -/
@[req "REQ-38104-10.6.2.1-001" "REQ-38104-10.6.2.1-002" "REQ-38104-10.6.2.1-003"
  "REQ-38104-10.6.2.1-004"]
def OtaOob1OOk (eisMinSens : Int) (roaoa polarizations : List Nat) (maxTp : Nat)
    (tpAt : Nat → Nat → Int → Nat → Nat) : Prop :=
  OverPolarizations polarizations (fun p => OverRoAoA roaoa (fun d =>
    Meets95 maxTp (tpAt p d (eisMinSens + 60) oobFieldStrength1OmVPerM)))

/-- The reference channel of the wanted signal is that of clause 10.3.2 for the bandwidth. -/
@[req "REQ-38104-10.6.2.1-005" "REQ-38104-10.6.2.2-004"]
def OobChannel (cls : BsClass) (variant : RxVariant) (bwMHz scsKHz frc : Nat) : Prop :=
  ∃ r ∈ otaSensRows, r.cls = cls ∧ r.variant = variant ∧ r.bwMHz = bwMHz ∧ r.scsKHz = scsKHz ∧
    r.frc = frc

/-- The out-of-band blocking range of BS type 1-O: 30 MHz to 12750 MHz, `Δf_OOB` away from the
uplink band and without the in-band blocking ranges of every supported band; the FDD downlink band
is included. -/
@[req "REQ-38104-10.6.2.1-006"]
def OtaOutOfBandRange1O (ul : Nat × Nat) (delta : Nat) (inBandRanges : List (Nat × Nat))
    (f : Nat) : Prop :=
  30000 ≤ f ∧ OutOfBandRange ul delta inBandRanges f

/-- Interferer power at the co-location reference antenna in `ddBm` (table 10.6.2.2-1). -/
def otaColocationDdBm : BsClass → Int
  | .wideArea => 460
  | .mediumRange => 380
  | .localArea => 240

/-- The radiated co-location level is the conducted one plus the 30 dB coupling of the reference
antenna. -/
theorem otaColocation_is_conducted_plus_30dB (cls : BsClass) :
    otaColocationDdBm cls = colocationBlockingDdBm cls .other + 300 := by
  cases cls <;> decide

/-- Co-location blocking, which may be applied: the carrier of the class in the downlink band of
the co-located system, wanted signal 6 dB above `EIS_minSENS`; not where the carrier falls in a
supported uplink band or its `Δf_OOB`. -/
@[req "REQ-38104-10.6.2.2-001" "REQ-38104-10.6.2.2-002" "REQ-38104-10.6.2.2-003"]
def OtaColocationOk (applied : Bool) (cls : BsClass) (eisMinSens : Int) (excluded : Nat → Prop)
    (colocatedDl : List Nat) (maxTp : Nat) (tpAt : Nat → Int → Int → Nat) : Prop :=
  applied = true → ∀ f ∈ colocatedDl, ¬excluded f →
    Meets95 maxTp (tpAt f (eisMinSens + 60) (otaColocationDdBm cls))

/-- Field strength of the out-of-band carrier of BS type 2-O in mV/m at `f` kHz: 0.36 V/m up to
12750 MHz, 0.1 V/m farther from the band, up to the second harmonic of the upper edge. -/
def oobFieldStrength2OmVPerM (fr22 : Bool) (ul : Nat × Nat) (f : Nat) : Option Nat :=
  let delta := if fr22 then 3500000 else 1500000
  if f < 30000 then none
  else if f ≤ 12750000 then some 360
  else if f ≤ ul.1 - delta then some 100
  else if ul.2 + delta ≤ f ∧ f ≤ 2 * ul.2 then some 100
  else none

/-- No out-of-band carrier is defined within the in-band blocking range of an FR2 band above
12750 MHz. -/
theorem oobFieldStrength2O_outside (fr22 : Bool) (ul : Nat × Nat) (f : Nat) (hf : 12750000 < f)
    (h : ul.1 - (if fr22 then 3500000 else 1500000) < f ∧
      f < ul.2 + (if fr22 then 3500000 else 1500000)) :
    oobFieldStrength2OmVPerM fr22 ul f = none := by
  unfold oobFieldStrength2OmVPerM
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- BS type 2-O: wanted signal 6 dB above `EIS_REFSENS` on the reference channel of clause 10.3.3
and the carrier of the frequency from the same direction of the OTA REFSENS RoAoA, polarization
matched. -/
@[req "REQ-38104-10.6.3.1-001" "REQ-38104-10.6.3.1-002" "REQ-38104-10.6.3.1-003"
  "REQ-38104-10.6.3.1-004"]
def OtaOob2OOk (fr22 : Bool) (ul : Nat × Nat) (eisRefSens : Int) (roaoa polarizations : List Nat)
    (maxTp : Nat) (tpAt : Nat → Nat → Int → Nat → Nat) : Prop :=
  OverPolarizations polarizations (fun p => OverRoAoA roaoa (fun d =>
    ∀ f e, oobFieldStrength2OmVPerM fr22 ul f = some e →
      Meets95 maxTp (tpAt p d (eisRefSens + 60) e)))

/-- The reference channel of the FR2 wanted signal is one for which clause 10.3.3 defines a
level. -/
@[req "REQ-38104-10.6.3.1-005"]
def OobChannel2O (fr22 : Bool) (bwMHz scsKHz : Nat) : Prop :=
  (fr2SensOffsetDdB fr22 bwMHz scsKHz).isSome

/-! ## OTA receiver spurious emissions (clause 10.7) -/

/-- Basic limit of BS type 1-O at `f` kHz in `ddBm` (table 10.7.2-1). -/
def otaRxSpuriousBasicDdBm (fKHz : Nat) : Int := if fKHz < 1000000 then -360 else -300

/-- The offset `X` above the basic limit for the power sum at the RIB: 9 dB. -/
def otaRxSpuriousXDdB : Int := 90

/-- BS type 1-O: for TDD, during the transmitter OFF period, the power sum at the RIB stays within
the basic limit plus 9 dB, unless regional regulation states otherwise. -/
@[req "REQ-38104-10.7.2-001" "REQ-38104-10.7.2-002"]
def OtaRxSpurious1OOk (duplex : Duplex) (txOff : Bool) (regionalRule : Option (Int → Prop))
    (fKHz : Nat) (powerSum : Int) : Prop :=
  duplex = .tdd → txOff = true →
    match regionalRule with
    | some r => r powerSum
    | none => powerSum ≤ otaRxSpuriousBasicDdBm fKHz + otaRxSpuriousXDdB

/-- BS type 2-O: the limit of table 10.7.3-1 applies during the transmitter OFF period only, to any
spurious emission; the table is the Category B transmitter table with the step frequencies of table
10.7.3-2. -/
@[req "REQ-38104-10.7.3-001" "REQ-38104-10.7.3-002"]
def OtaRxSpurious2OOk (txOff : Bool) (s : FStep) (fMHz : Nat) (power : Int) : Prop :=
  s ∈ rxFSteps → txOff = true → (fMHz < s.f3 ∨ s.f4 ≤ fMHz) → power ≤ spurious2OBDdBm s fMHz

/-- The step frequencies of the transmitter table are rows of the receiver one, which covers every
FR2 band. -/
theorem fSteps_subset_rxFSteps : ∀ s ∈ fSteps, s ∈ rxFSteps := by decide +kernel

/-- Each row of the step frequency table is increasing, and the excluded range between `F_step,3`
and `F_step,4` holds the operating band. -/
theorem rxFSteps_contain_band :
    ∀ s ∈ rxFSteps, s.f1 ≤ s.f2 ∧ s.f2 < s.f3 ∧ s.f4 < s.f5 ∧ s.f5 < s.f6 ∧
      ∀ b ∈ fr2Bands, b.num = s.band → ∀ ul ∈ b.ul.toList,
        1000 * s.f3 ≤ ul.1 ∧ ul.2 ≤ 1000 * s.f4 := by
  decide +kernel

/-- The additional protection of the Earth exploration satellite service of clause 9.7.5.3.3 may be
applied from 24.25 to 27.5 GHz. -/
@[req "REQ-38104-10.7.3-003"]
def OtaRxEessOk (applied strictRegime : Bool) (lowKHz highKHz : Nat) (psd200MHz : Int) : Prop :=
  applied = true → EessOk lowKHz highKHz strictRegime psd200MHz

/-! ## OTA receiver intermodulation (clause 10.8) -/

/-- BS type 1-O: wanted signal 6 dB above the sensitivity level, two interferers of the class minus
the offset of the RoAoA, from the same direction, for each polarization; at least 95 %
throughput. -/
@[req "REQ-38104-10.8.2-001" "REQ-38104-10.8.2-002"]
def OtaImd1OOk (cls : BsClass) (fromRefSens : Bool) (sens delta : Int)
    (refSensRoAoA minSensRoAoA polarizations : List Nat) (maxTp : Nat)
    (tpAt : Nat → Nat → Int → Int → Int → Nat) : Prop :=
  OverPolarizations polarizations (fun p =>
    OverRoAoA (RoAoAFor fromRefSens refSensRoAoA minSensRoAoA) (fun d =>
      Meets95 maxTp (tpAt p d (sens + 60) (imdInterfererDdBm cls - delta)
        (imdInterfererDdBm cls - delta))))

/-- The modulated interferer of BS type 1-O has the subcarrier spacing of the wanted signal,
except 30 kHz for a 60 kHz wanted signal in at most 20 MHz. -/
@[req "REQ-38104-10.8.2-003"]
def OtaImdScs (wantedScs bwMHz interfererScs : Nat) : Prop :=
  interfererScs = imdInterfererScsKHz wantedScs bwMHz

/-- Third order products of the radiated offsets, general and narrowband, fall inside the RF
Bandwidth: `2 f_CW < f_mod`. -/
theorem otaImd_product_in_band :
    ∀ r ∈ otaImdOffsets ++ otaNbImdOffsets, 2 * r.cwKHz < r.modKHz := by
  decide +kernel

/-- Narrowband intermodulation also applies in a sub-block gap or an Inter RF Bandwidth gap at
least as wide as the interfering signal, and general intermodulation in an Inter RF Bandwidth gap
at least twice the interferer offset. -/
@[req "REQ-38104-10.8.2-004" "REQ-38104-10.8.2-005" "REQ-38104-10.8.2-006"]
def OtaImdInGap (gapKHz interfererMHz offsetKHz : Nat) (general narrowband : Prop) : Prop :=
  ImdInterRfGap gapKHz offsetKHz general ∧ ImdInGap gapKHz interfererMHz narrowband

/-- The intermodulation interferer of BS type 2-O above `EIS_REFSENS_50M` in `ddB`
(table 10.8.3-1). -/
def imd2OOffsetDdB (fr22 : Bool) : Int := if fr22 then 280 else 250

/-- BS type 2-O: wanted signal 6 dB above `EIS_REFSENS` and two interferers of the frequency range
from the same direction of the OTA REFSENS RoAoA; at least 95 % throughput. -/
@[req "REQ-38104-10.8.3-001" "REQ-38104-10.8.3-002"]
def OtaImd2OOk (fr22 referenceDirection : Bool) (eisRefSens declared50M : Int) (roaoa : List Nat)
    (maxTp : Nat) (tpAt : Nat → Int → Int → Int → Nat) : Prop :=
  OverRoAoA roaoa (fun d =>
    let i := declared50M + imd2OOffsetDdB fr22 + deltaFr2RefsensDdB referenceDirection
    Meets95 maxTp (tpAt d (eisRefSens + 60) i i))

/-- The modulated interferer of BS type 2-O has the subcarrier spacing of the wanted signal, except
in FR2-2 with a 400, 800, 1600 or 2000 MHz channel. -/
@[req "REQ-38104-10.8.3-003"]
def OtaImd2OScs (fr22 : Bool) (bwMHz wantedScs interfererScs : Nat) : Prop :=
  ¬(fr22 = true ∧ bwMHz ∈ [400, 800, 1600, 2000]) → interfererScs = wantedScs

/-- Third order products of the FR2 offsets also fall inside the RF Bandwidth. -/
theorem otaImd2O_product_in_band :
    ∀ r ∈ otaImdOffsetsFr21 ++ otaImdOffsetsFr22, 2 * r.cwKHz < r.modKHz := by
  decide +kernel

/-! ## OTA in-channel selectivity (clause 10.9) -/

/-- All OTA in-channel selectivity tables of BS type 1-O, before `Δ_minSENS`. -/
def otaIcsRows : List WantedRow :=
  otaIcsWaGeneral ++ otaIcsWaN104 ++ otaIcsMrGeneral ++ otaIcsMrN104 ++ otaIcsLaGeneral ++
    otaIcsLaN104

/-- The radiated in-channel selectivity levels are the conducted ones. -/
theorem otaIcs_is_conducted : ∀ r ∈ otaIcsRows, r ∈ rxIcsRows := by decide +kernel

/-- The interfering signal of the in-channel selectivity requirement is an NR signal time aligned
with the wanted signal; the throughput requirement is met for a specified reference channel. -/
@[req "REQ-38104-10.9.1-001" "REQ-38104-10.9.1-002"]
def OtaIcsSetup (frc : Nat) (interfererIsNr : Bool) (timeOffset : Int) (maxTp tp : Nat) : Prop :=
  frc ≠ 0 ∧ interfererIsNr = true ∧ timeOffset = 0 ∧ Meets95 maxTp tp

/-- BS type 1-O: with wanted and interfering signal of the class and band table from the same
direction of the minSENS RoAoA, at least 95 % throughput. -/
@[req "REQ-38104-10.9.2-001" "REQ-38104-10.9.2-002" "REQ-38104-10.9.2-003"
  "REQ-38104-10.9.2-004"]
def OtaIcs1OOk (cls : BsClass) (variant : RxVariant) (deltaMinSens : Int) (roaoa : List Nat)
    (maxTp : WantedRow → Nat) (tpAt : WantedRow → Nat → Int → Int → Nat) : Prop :=
  ∀ r ∈ otaIcsRows, r.cls = cls → r.variant = variant →
    OverRoAoA roaoa (fun d =>
      Meets95 (maxTp r) (tpAt r d (r.wanted - deltaMinSens) (r.interferer - deltaMinSens)))

/-- A row of table 10.9.3-1: offsets above `EIS_REFSENS_50M` in `ddB`. -/
structure Ics2ORow where
  /-- FR2-2 rather than FR2-1. -/
  fr22 : Bool
  /-- BS channel bandwidth in MHz. -/
  bwMHz : Nat
  /-- Subcarrier spacing in kHz. -/
  scsKHz : Nat
  /-- Number of the reference measurement channel. -/
  frc : Nat
  /-- Wanted signal above `EIS_REFSENS_50M`. -/
  wanted : Int
  /-- Resource blocks of the interfering signal. -/
  interfererRB : Nat
  deriving DecidableEq, Repr

/-- Table 10.9.3-1; the interfering signal is 10 dB above the wanted one in every row. -/
def ics2ORows : List Ics2ORow :=
  [⟨false, 50, 60, 4, 0, 32⟩, ⟨false, 100, 60, 1, 30, 64⟩, ⟨false, 200, 60, 1, 30, 64⟩,
    ⟨false, 50, 120, 5, 0, 16⟩, ⟨false, 100, 120, 2, 30, 32⟩, ⟨false, 200, 120, 2, 30, 32⟩,
    ⟨false, 400, 120, 2, 30, 32⟩, ⟨true, 100, 120, 2, 30, 32⟩, ⟨true, 400, 120, 2, 30, 32⟩,
    ⟨true, 400, 480, 8, 90, 32⟩, ⟨true, 800, 480, 6, 120, 54⟩, ⟨true, 1600, 480, 6, 120, 54⟩,
    ⟨true, 400, 960, 9, 90, 16⟩, ⟨true, 800, 960, 7, 120, 27⟩, ⟨true, 1600, 960, 7, 120, 27⟩,
    ⟨true, 2000, 960, 7, 120, 27⟩]

/-- The interfering signal of BS type 2-O in-channel selectivity is 10 dB above the wanted
signal. -/
def ics2OInterfererAboveWantedDdB : Int := 100

/-- Every FR2 in-channel selectivity row has a reference sensitivity level of clause 10.3.3. -/
theorem ics2O_has_sensitivity :
    ∀ r ∈ ics2ORows, (fr2SensOffsetDdB r.fr22 r.bwMHz r.scsKHz).isSome := by
  decide +kernel

/-- The interfering resource blocks fit in half of the channel. -/
theorem ics2O_interferer_fits :
    ∀ r ∈ ics2ORows, 2 * (r.interfererRB * 12 * r.scsKHz) ≤ 1000 * r.bwMHz := by
  decide +kernel

/-- BS type 2-O: wanted and interfering signal of table 10.9.3-1 from the same direction of the OTA
REFSENS RoAoA; at least 95 % throughput. -/
@[req "REQ-38104-10.9.3-001" "REQ-38104-10.9.3-002"]
def OtaIcs2OOk (referenceDirection : Bool) (declared50M : Int) (roaoa : List Nat)
    (maxTp : Ics2ORow → Nat) (tpAt : Ics2ORow → Nat → Int → Int → Nat) : Prop :=
  ∀ r ∈ ics2ORows, OverRoAoA roaoa (fun d =>
    let wanted := declared50M + r.wanted + deltaFr2RefsensDdB referenceDirection
    Meets95 (maxTp r) (tpAt r d wanted (wanted + ics2OInterfererAboveWantedDdB)))

end FiveGLean.TS38104
