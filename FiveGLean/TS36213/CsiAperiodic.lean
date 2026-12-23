/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.CsiGeneral
import FiveGLean.TS36213.Combinatorial

/-!
# TS 36.213 clause 7.2.1: aperiodic CSI reporting on PUSCH

When an aperiodic report is sent, what each reporting mode carries and what the reported
precoding and quality indicators assume, the positions of UE-selected subbands and the BL/CE
narrowband report.
-/

namespace FiveGLean.TS36213.Csi

/-! ### Triggers and timing -/

/-- What can trigger an aperiodic report: an uplink DCI format or a random access response
grant. -/
inductive Trigger where
  | uplinkDci (format7_0 : Bool)
  | rarGrant (ulDelay : Bool)
deriving DecidableEq, Repr

/-- The subframe, slot or subslot of the report of a non-BL/CE UE: `n + k` for the offset `k`
of the uplink grant. -/
@[req "REQ-36213-7.2.1-001" "REQ-36213-7.2.1-002" "REQ-36213-7.2.1-003"]
def reportTime (n k : Nat) : Trigger → Nat
  | .uplinkDci _ => n + k
  | .rarGrant _ => n + k

/-- A BL/CE UE is triggered by the same two sources; the subframes follow the PUSCH of the
grant, given here. -/
@[req "REQ-36213-7.2.1-005" "REQ-36213-7.2.1-006" "REQ-36213-7.2.1-007"]
def blceReportTimes (puschSubframes : List Nat) (_t : Trigger) : List Nat := puschSubframes

/-- The offset `k` for a DCI format other than 7-0A and 7-0B on FDD: 3 with short processing
time in the UE-specific search space, else 4. -/
def fddOffset (shortProcessing ueSpecific : Bool) : Nat :=
  if shortProcessing && ueSpecific then 3 else 4

/-- With a UL delay field of 1 the report is postponed to the next available uplink subframe. -/
@[req "REQ-36213-7.2.1-012"]
def postponedSubframe (ulDelay : Bool) (isUl : Nat → Bool) (horizon first : Nat) : Option Nat :=
  if ulDelay then (List.range horizon).find? fun u => decide (first < u) && isUl u
  else some first

/-- A postponed report goes to an uplink subframe after the first one. -/
theorem postponedSubframe_spec (isUl : Nat → Bool) (h f u : Nat)
    (hu : postponedSubframe true isUl h f = some u) : f < u ∧ isUl u = true := by
  simp only [postponedSubframe, ite_true] at hu
  have := List.find?_some hu
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- A report triggered by format 7-0A or 7-0B follows the transmission mode configured for the
subframe where the trigger arrived. -/
@[req "REQ-36213-7.2.1-004"]
def modeForSlotTrigger (modeOf : Nat → Nat) (triggerSubframe : Nat) : Nat :=
  modeOf triggerSubframe

/-- With `csi-RS-ConfigNZP-ApList` the CSI-RS resource named by the CSI request value is
assumed present in the triggering subframe. -/
@[req "REQ-36213-7.2.1-008"]
def aperiodicCsiRsPresent (apList : List Nat) (csiRequest n subframe : Nat) : Option Nat :=
  if subframe = n then apList[csiRequest]? else none

/-! ### Number of CSI requests a UE updates -/

/-- With 7-0A/7-0B triggers, a UE updates a new request only while fewer than its supported
number `nx` of requests are unreported. -/
@[req "REQ-36213-7.2.1-009"]
def updatesRequest (unreported nx : Nat) : Bool := decide (unreported < nx)

/-- With several CSI processes and unreported processes, only the lowest-indexed requested
processes that still fit in the supported number `nx` are updated. -/
@[req "REQ-36213-7.2.1-010"]
def processesUpdated (requested : List Nat) (unreported nx : Nat) : List Nat :=
  requested.take (nx - unreported)

/-- The processes updated never exceed what is left of the supported number. -/
theorem processesUpdated_le (req : List Nat) (u nx : Nat) :
    u + (processesUpdated req u nx).length ≤ max u nx := by
  unfold processesUpdated
  rw [List.length_take]
  omega

/-- When several consistent values of the supported number exist, any one may be assumed. -/
@[req "REQ-36213-7.2.1-011"]
def acceptableProcessCounts (consistent : List Nat) (assumed : Nat) : Prop :=
  assumed ∈ consistent

/-- The subband size does not depend on whether precoding is used. -/
@[req "REQ-36213-7.2.1-013"]
def subbandSizeFor (sizeByBandwidth : Nat → Nat) (nRb : Nat) (_precoded : Bool) : Nat :=
  sizeByBandwidth nRb

/-- Without simultaneous PUSCH and PUCCH, an aperiodic report without transport block and a
positive SR in the same subframe: the SR and HARQ-ACK go on PUCCH. -/
@[req "REQ-36213-7.2.1-014"]
def srOnPucch (simultaneous noTransportBlock positiveSr : Bool) : Bool :=
  !simultaneous && noTransportBlock && positiveSr

/-- A BL/CE UE transmits no RI in any mode. -/
@[req "REQ-36213-7.2.1-015"]
def riTransmitted (blce riDue : Bool) : Bool := !blce && riDue

/-! ### eMIMO-Type with eMIMO-Type2 -/

/-- What is reported for `eMIMO-Type` when the PUSCH mode is configured for `eMIMO-Type2`. -/
structure FirstStageReport where
  cqi : Bool
  secondPmi : Bool
  riBits : Nat
  wideFirstPmi : Bool
  cri : Bool
deriving DecidableEq, Repr

/-- `eMIMO-Type` CLASS A: no CQI and no second PMI, a 1-bit RI only when more than two layers
are supported, and the wideband first PMI. CLASS B with several resources: only the CRI. -/
@[req "REQ-36213-7.2.1-016" "REQ-36213-7.2.1-017" "REQ-36213-7.2.1-018"
  "REQ-36213-7.2.1-019"]
def firstStageReport (classA : Bool) (maxLayers : Nat) : FirstStageReport :=
  if classA then
    { cqi := false, secondPmi := false, riBits := if 2 < maxLayers then 1 else 0,
      wideFirstPmi := true, cri := false }
  else { cqi := false, secondPmi := false, riBits := 0, wideFirstPmi := false, cri := true }

/-- Table 7.2.1-1L: the rank of the 1-bit RI field. -/
def riOfField (bit : Bool) : Nat := if bit then 3 else 1

/-- Neither form of `eMIMO-Type` reports CQI or a second PMI. -/
theorem firstStageReport_noCqi (a : Bool) (m : Nat) :
    (firstStageReport a m).cqi = false ∧ (firstStageReport a m).secondPmi = false := by
  cases a <;> simp [firstStageReport]

/-- With a RI-reference CSI process the RI reported is that of the reference process. -/
@[req "REQ-36213-7.2.1-020"]
def reportedRi (reference : Option Nat) (own : Nat) : Nat := reference.getD own

/-! ### Reporting modes -/

/-- Table 7.2.1-1: wideband, UE-selected subband and higher layer subband CQI, with no, single
or multiple PMI. -/
inductive AperiodicMode where
  | m1_0
  | m1_1
  | m1_2
  | m2_0
  | m2_2
  | m3_0
  | m3_1
  | m3_2
deriving DecidableEq, Repr

/-- What the precoder assumption of a quality value is. -/
inductive Precoding where
  /-- The transmission scheme of the mode, without a reported precoder. -/
  | none
  /-- One precoder selected over all subbands. -/
  | single
  /-- The precoder selected in each subband. -/
  | perSubband
  /-- The precoder selected jointly with the preferred subbands. -/
  | selected
deriving DecidableEq, Repr

/-- The items of an aperiodic report. -/
inductive Item where
  | cri
  | widebandCqi (precoding : Precoding)
  | subbandCqi (precoding : Precoding)
  | selectedSubbandsCqi (precoding : Precoding)
  | selectedPositions
  | pmiSingle
  | pmiPerSubband
  | pmiSelected
deriving DecidableEq, Repr

/-- The content of a report in a mode. `precoded` marks the CLASS B cases with more than one
antenna port in modes 1-0, 2-0 and 3-0, where a single precoder is assumed; `cri` whether a
CRI is reported. -/
def reportItems (m : AperiodicMode) (precoded cri : Bool) : List Item :=
  let c := if cri then [Item.cri] else []
  c ++ match m, precoded with
    | .m1_2, _ => [.widebandCqi .perSubband, .pmiPerSubband]
    | .m1_1, _ => [.widebandCqi .single, .pmiSingle]
    | .m1_0, true => [.widebandCqi .single]
    | .m1_0, false => [.widebandCqi .none]
    | .m3_0, true => [.subbandCqi .single, .widebandCqi .single]
    | .m3_0, false => [.widebandCqi .none, .subbandCqi .none]
    | .m3_1, _ => [.subbandCqi .single, .widebandCqi .single, .pmiSingle]
    | .m3_2, _ => [.widebandCqi .perSubband, .pmiPerSubband, .subbandCqi .perSubband]
    | .m2_0, true => [.selectedSubbandsCqi .single, .widebandCqi .single, .selectedPositions]
    | .m2_0, false => [.selectedSubbandsCqi .none, .widebandCqi .none, .selectedPositions]
    | .m2_2, _ => [.selectedSubbandsCqi .selected, .widebandCqi .single, .pmiSelected,
        .pmiSingle, .selectedPositions]

/-- Mode 1-2: a wideband CQI assuming the precoder selected in each subband, a PMI per subband
and, when due, the CRI. -/
@[req "REQ-36213-7.2.1-021" "REQ-36213-7.2.1-022" "REQ-36213-7.2.1-023"]
theorem reportItems_1_2 (p : Bool) : reportItems .m1_2 p true
    = [.cri, .widebandCqi .perSubband, .pmiPerSubband] := by
  cases p <;> rfl

/-- Mode 1-1: one precoder over the whole set of subbands and the wideband CQI assuming it. -/
@[req "REQ-36213-7.2.1-024" "REQ-36213-7.2.1-025" "REQ-36213-7.2.1-026"]
theorem reportItems_1_1 (p : Bool) : reportItems .m1_1 p true
    = [.cri, .widebandCqi .single, .pmiSingle] := by
  cases p <;> rfl

/-- Mode 1-0: a wideband CQI, assuming one precoder in the CLASS B multi-port case. -/
@[req "REQ-36213-7.2.1-027" "REQ-36213-7.2.1-028" "REQ-36213-7.2.1-029"
  "REQ-36213-7.2.1-030"]
theorem reportItems_1_0 : reportItems .m1_0 true true = [.cri, .widebandCqi .single] ∧
    reportItems .m1_0 false true = [.cri, .widebandCqi .none] := by
  exact ⟨rfl, rfl⟩

/-- Mode 3-0 in the CLASS B multi-port case: a CQI per subband and a wideband CQI assuming one
precoder. -/
@[req "REQ-36213-7.2.1-031" "REQ-36213-7.2.1-032" "REQ-36213-7.2.1-033"]
theorem reportItems_3_0_precoded :
    reportItems .m3_0 true true = [.cri, .subbandCqi .single, .widebandCqi .single] := rfl

/-- Mode 3-0 otherwise: the wideband CQI and a CQI per subband. -/
@[req "REQ-36213-7.2.1-034" "REQ-36213-7.2.1-035" "REQ-36213-7.2.1-036"]
theorem reportItems_3_0 :
    reportItems .m3_0 false true = [.cri, .widebandCqi .none, .subbandCqi .none] := rfl

/-- Mode 3-1: subband and wideband CQI assuming one selected precoder, and its PMI. -/
@[req "REQ-36213-7.2.1-037" "REQ-36213-7.2.1-038" "REQ-36213-7.2.1-039"
  "REQ-36213-7.2.1-040"]
theorem reportItems_3_1 (p : Bool) : reportItems .m3_1 p true
    = [.cri, .subbandCqi .single, .widebandCqi .single, .pmiSingle] := by
  cases p <;> rfl

/-- Mode 3-2: a precoder per subband, the wideband CQI assuming those, and a CQI per
subband. -/
@[req "REQ-36213-7.2.1-041" "REQ-36213-7.2.1-042" "REQ-36213-7.2.1-043"
  "REQ-36213-7.2.1-045"]
theorem reportItems_3_2 (p : Bool) : reportItems .m3_2 p true
    = [.cri, .widebandCqi .perSubband, .pmiPerSubband, .subbandCqi .perSubband] := by
  cases p <;> rfl

/-- Mode 2-0 in the CLASS B multi-port case: subbands selected jointly with one precoder, a
CQI over them and a wideband CQI. -/
@[req "REQ-36213-7.2.1-046" "REQ-36213-7.2.1-047" "REQ-36213-7.2.1-048"
  "REQ-36213-7.2.1-049"]
theorem reportItems_2_0_precoded : reportItems .m2_0 true true
    = [.cri, .selectedSubbandsCqi .single, .widebandCqi .single, .selectedPositions] := rfl

/-- Mode 2-0 otherwise: `M` preferred subbands, one CQI over them and the wideband CQI. -/
@[req "REQ-36213-7.2.1-050" "REQ-36213-7.2.1-051" "REQ-36213-7.2.1-052"
  "REQ-36213-7.2.1-053"]
theorem reportItems_2_0 : reportItems .m2_0 false true
    = [.cri, .selectedSubbandsCqi .none, .widebandCqi .none, .selectedPositions] := rfl

/-- Mode 2-2: the preferred subbands and a precoder for them selected jointly, a CQI over them,
a wideband CQI assuming one precoder for all subbands, and both precoders. -/
@[req "REQ-36213-7.2.1-054" "REQ-36213-7.2.1-055" "REQ-36213-7.2.1-056"
  "REQ-36213-7.2.1-057"]
theorem reportItems_2_2 (p : Bool) : reportItems .m2_2 p true
    = [.cri, .selectedSubbandsCqi .selected, .widebandCqi .single, .pmiSelected, .pmiSingle,
        .selectedPositions] := by
  cases p <;> rfl

/-! ### Precoding matrix indicators with several parts -/

/-- How the codebook of the configuration splits a precoder. -/
inductive Codebook where
  | single
  /-- A first and a second indicator: 8 ports, or 4 with the alternative codebook. -/
  | twoStage
  | classA
  | advanced
deriving DecidableEq, Repr

/-- The parts of a PMI report. -/
inductive PmiPart where
  | pmi
  | first
  | secondAll
  | secondPerSubband
  | secondSelected
  | relativePower
deriving DecidableEq, Repr

/-- The parts reported for the PMI of mode 3-2. -/
@[req "REQ-36213-7.2.1-044"]
def pmiParts3_2 : Codebook → List PmiPart
  | .single => [.pmi]
  | .twoStage => [.first, .secondPerSubband]
  | .classA => [.first, .secondPerSubband]
  | .advanced => [.first, .relativePower, .secondPerSubband]

/-- The parts reported for the PMIs of mode 2-2. -/
@[req "REQ-36213-7.2.1-058" "REQ-36213-7.2.1-059" "REQ-36213-7.2.1-060"
  "REQ-36213-7.2.1-061"]
def pmiParts2_2 : Codebook → List PmiPart
  | .single => [.pmi]
  | .twoStage => [.first, .secondAll, .secondSelected]
  | .classA => [.first, .secondAll, .secondSelected]
  | .advanced => [.first, .relativePower, .secondAll, .secondSelected]

/-- Only the advanced codebook reports a relative power indicator. -/
theorem relativePower_iff (c : Codebook) :
    (.relativePower ∈ pmiParts2_2 c ↔ c = .advanced) ∧
    (.relativePower ∈ pmiParts3_2 c ↔ c = .advanced) := by
  cases c <;> decide

/-! ### Positions of the selected subbands -/

/-- The position label `r` of the `M` selected subbands out of `N`, numbered from 1 in
increasing order. -/
@[req "REQ-36213-7.2.1-062"]
def positionLabel (n : Nat) (selected : List Nat) : Nat := combIndex n selected

/-- The label is below `C(N, M)`, and two selections of `M` subbands have different labels. -/
theorem positionLabel_unique (n : Nat) (s t : List Nat) (hs : ValidSelection 0 n s)
    (ht : ValidSelection 0 n t) (hl : s.length = t.length) :
    positionLabel n s < Nat.choose n s.length ∧
      (positionLabel n s = positionLabel n t → s = t) :=
  ⟨by simpa [positionLabel] using combIndex_lt n s 0 (Nat.zero_le _) hs,
    combIndex_injective n s t 0 (Nat.zero_le _) hs ht hl⟩

/-- Tables 7.2.1-2 and 7.2.1-4: the offset level range of a 2-bit differential value, as a
lower and an upper bound. -/
def subbandOffset (v : Fin 4) : Option Int × Option Int :=
  match v.val with
  | 0 => (some 0, some 0)
  | 1 => (some 1, some 1)
  | 2 => (some 2, none)
  | _ => (none, some (-1))

/-- The differential value of a subband CQI relative to the wideband CQI. -/
def encodeSubbandOffset (diff : Int) : Fin 4 :=
  if diff = 0 then 0 else if diff = 1 then 1 else if 2 ≤ diff then 2 else 3

/-- Every offset falls in the range of its encoded value. -/
theorem encodeSubbandOffset_sound (d : Int) :
    (subbandOffset (encodeSubbandOffset d)).1.all (· ≤ d) = true ∧
      (subbandOffset (encodeSubbandOffset d)).2.all (d ≤ ·) = true := by
  have lo : ∀ v : Fin 4, v.val = 3 → (subbandOffset v).1 = none := by
    intro v h; simp [subbandOffset, h]
  unfold encodeSubbandOffset
  split_ifs with h0 h1 h2
  · subst h0; decide
  · subst h1; decide
  · refine ⟨?_, rfl⟩
    simp [subbandOffset]
    omega
  · refine ⟨by simp [subbandOffset], ?_⟩
    simp [subbandOffset]
    omega

/-! ### BL/CE narrowband report (mode 2-0) -/

/-- The report of a BL/CE UE: a wideband CQI over the narrowbands of the reference resource,
and with MPDCCH frequency hopping the preferred narrowband among those monitored, its
differential CQI and its position; without hopping a differential value of 0 and a position. -/
structure NarrowbandReport where
  widebandCqi : Nat
  selectedCqi : Option Nat
  differential : Fin 4
  position : Nat

/-- Table 7.2.1-4 as a differential value: offset levels `≤1`, 2, 3 and `≥4`. -/
def encodeSelectedOffset (diff : Int) : Fin 4 :=
  if diff ≤ 1 then 0 else if diff = 2 then 1 else if diff = 3 then 2 else 3

/-- The BL/CE report for the CQI values of the monitored narrowbands, given as (narrowband,
CQI) pairs; `best` is the preferred one. -/
@[req "REQ-36213-7.2.1-063" "REQ-36213-7.2.1-064" "REQ-36213-7.2.1-065"
  "REQ-36213-7.2.1-066"]
def narrowbandReport (wideband : Nat) (hopping : Bool) (best : Nat × Nat)
    (position : Nat) : NarrowbandReport :=
  if hopping then
    { widebandCqi := wideband, selectedCqi := some best.2,
      differential := encodeSelectedOffset (Int.ofNat best.2 - Int.ofNat wideband),
      position := position }
  else
    { widebandCqi := wideband, selectedCqi := none, differential := 0, position := position }

/-- Without MPDCCH frequency hopping the differential value is 0. -/
@[req "REQ-36213-7.2.1-067"]
theorem narrowbandReport_noHopping (w p : Nat) (b : Nat × Nat) :
    (narrowbandReport w false b p).differential = 0 := rfl

end FiveGLean.TS36213.Csi
