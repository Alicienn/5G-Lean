/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.Uplink
import FiveGLean.TS37213.Downlink

/-!
# TS 37.213 clause 4.3: semi-static channel occupancy

Periodic channel occupancy in environments without other technologies: period and
idle durations, sensing, the initiator of the occupancy, and the decision of
whether a configured or scheduled UL transmission is sent, sent after sensing, or
dropped. All durations are in microseconds.
-/

namespace FiveGLean.TS37213

/-! ## Periods (4.3) -/

/-- `T_z = max(0.05 T_x, 100 µs)`, the idle duration at the end of a period. -/
@[req "REQ-37213-4.3-003" "REQ-37213-4.3-006"]
def idleUs (periodUs : Nat) : Nat := max (periodUs / 20) 100

/-- `T_y = 0.95 T_x`, the maximum occupancy time. -/
def maxCotUs (periodUs : Nat) : Nat := periodUs * 19 / 20

/-- The gNB occupancies start at `i * T_x` from an even radio frame, for
`i ∈ {0, …, 20/T_x - 1}` (periods in ms). -/
@[req "REQ-37213-4.3-002"]
def gnbPeriodStartsUs (periodMs : Nat) : List Nat :=
  (List.range (20 / periodMs)).map (· * periodMs * 1000)

/-- UE periods: `periodUE` with `offsetUE` symbols from the start of an even
radio frame, within the two frames. `symbolUs` is the symbol duration. -/
@[req "REQ-37213-4.3-004" "REQ-37213-4.3-005"]
def uePeriodStartsUs (periodMs offsetSymbols symbolUs : Nat) : List Nat :=
  ((List.range (20 / periodMs)).map (fun i => offsetSymbols * symbolUs + i * periodMs * 1000)).filter
    (· < 20000)

/-- The idle duration is inside the period and at least 100 µs. -/
theorem idle_ge_100 (p : Nat) : 100 ≤ idleUs p := Nat.le_max_right _ _

/-- A transmission inside a period that ends before the idle duration. -/
def endsBeforeIdle (periodStart periodUs : Nat) (t : Tx) : Bool :=
  decide (periodStart ≤ t.start) && decide (t.stop + idleUs periodUs ≤ periodStart + periodUs)

/-- Occupancy time of semi-static access: all gaps of the period count, without
the idle duration. -/
@[req "REQ-37213-4.3-007"]
def semiStaticCot (periodStart periodUs : Nat) (txs : List Tx) : Nat :=
  let ins := txs.filter (endsBeforeIdle periodStart periodUs)
  match ins.head?, ins.getLast? with
  | some a, some b => b.stop - a.start
  | _, _ => 0

/-- Sensing lasts at least 9 µs, or 16 µs where longer sensing is required; then
idle needs 5 µs in total with at least 4 µs in the last 9 µs. -/
@[req "REQ-37213-4.3-008"]
def semiStaticIdle (longSensing : Bool) (totalQuietUs lastPartQuietUs : Nat) : Bool :=
  if longSensing then type2bIdle totalQuietUs lastPartQuietUs else slotIdle totalQuietUs

/-- The environments of this clause: absence of other technologies guaranteed;
the threshold is adjusted as in clauses 4.1.5 and 4.2.3. -/
@[req "REQ-37213-4.3-001" "REQ-37213-4.3-009"]
def semiStaticThreshold (byGnb : Bool) (gnbMax ueMax : MilliDb) : MilliDb :=
  if byGnb then gnbMax else ueMax

/-- Which subclause applies: initiation by gNB only without the UE
configuration, else by gNB or UE. -/
@[req "REQ-37213-4.3.1-001" "REQ-37213-4.3.1-002"]
def ueMayInitiate (hasUeConfig : Bool) : Bool := hasUeConfig

/-! ## Occupancy initiated by the gNB (4.3.1.1 and 4.3.1.2.1) -/

/-- Who initiated the occupancy of a period. -/
inductive Initiator | gNB | ue
  deriving DecidableEq, Repr

/-- The gNB initiates a period by transmitting at its start right after an idle
sensing slot, ending before the idle duration; a busy channel forbids any
transmission in the period. -/
@[req "REQ-37213-4.3.1.1-001" "REQ-37213-4.3.1.1-002" "REQ-37213-4.3.1.1-003"
  "REQ-37213-4.3.1.2.1-001"]
def gnbInitiates (periodStart periodUs : Nat) (sensedIdle : Bool) (burst : Tx) : Bool :=
  sensedIdle && burst.start == periodStart && endsBeforeIdle periodStart periodUs burst

/-- A UE knows the gNB initiated a period from a detected DL burst or a DCI
indication. -/
@[req "REQ-37213-4.3.1.2.1-003"]
def ueDeterminesGnbCot (dlDetected dciIndication : Bool) : Bool := dlDetected || dciIndication

/-- Nothing is sent in the idle duration of a period. -/
@[req "REQ-37213-4.3.1.2.1-002" "REQ-37213-4.3.1.1-010" "REQ-37213-4.3.1.2.2-002"]
def respectsIdle (periodStart periodUs : Nat) (txs : List Tx) : Bool :=
  txs.all (fun t => decide (t.stop + idleUs periodUs ≤ periodStart + periodUs) ||
    decide (periodStart + periodUs ≤ t.start))

/-- DL after a gap of more than 16 µs needs an idle sensing slot; otherwise it
may be sent without sensing. -/
@[req "REQ-37213-4.3.1.1-004" "REQ-37213-4.3.1.1-005"]
def dlNeedsSensing (gapUs : Nat) : Bool := decide (16 < gapUs)

/-- UL after DL bursts: without sensing for a gap of at most 16 µs, else after an
idle slot within 25 µs before. -/
@[req "REQ-37213-4.3.1.1-006" "REQ-37213-4.3.1.1-007" "REQ-37213-4.3.1.1-008"]
def ulNeedsSensing (dlDetected : Bool) (gapUs : Nat) : Option Bool :=
  if dlDetected then some (decide (16 < gapUs)) else none

/-- The gNB may also indicate sensing or no sensing to the UE. -/
@[req "REQ-37213-4.3.1.1-009"]
def indicatedUlSensing (indicatesSensing : Bool) : Bool := indicatesSensing

/-- The sensing needed before a burst in a gNB initiated period: DL right after
UL with a gap of at most 16 µs, or DL after a gap of at most 16 µs, none. -/
inductive Sensing
  | none
  /-- An idle sensing slot immediately before. -/
  | immediately
  /-- An idle sensing slot within the 25 µs interval ending before. -/
  | within25
  deriving DecidableEq, Repr

/-- Sensing rules of a gNB initiated occupancy. -/
@[req "REQ-37213-4.3.1.2.1-006" "REQ-37213-4.3.1.2.1-007" "REQ-37213-4.3.1.2.1-008"
  "REQ-37213-4.3.1.2.1-009"]
def gnbCotSensing (ul : Bool) (gapUs : Nat) : Sensing :=
  if gapUs ≤ 16 then .none else if ul then .within25 else .immediately

/-- All bursts of a gNB initiated occupancy stay within the period. -/
@[req "REQ-37213-4.3.1.2.1-004" "REQ-37213-4.3.1.2.1-005"]
def gnbCotConfined (periodStart periodUs : Nat) (bursts' : List Tx) : Bool :=
  bursts'.all (endsBeforeIdle periodStart periodUs)

/-! ## Occupancy initiated by the UE (4.3.1.2.2) -/

/-- The UE initiates a period by transmitting at its start after an idle slot,
ending before the idle duration. -/
@[req "REQ-37213-4.3.1.2.2-001"]
def ueInitiates (periodStart periodUs : Nat) (sensedIdle : Bool) (burst : Tx) : Bool :=
  sensedIdle && burst.start == periodStart && endsBeforeIdle periodStart periodUs burst

/-- Sensing rules of a UE initiated occupancy. -/
@[req "REQ-37213-4.3.1.2.2-005" "REQ-37213-4.3.1.2.2-006" "REQ-37213-4.3.1.2.2-007"
  "REQ-37213-4.3.1.2.2-008"]
def ueCotSensing (dl : Bool) (gapUs : Nat) : Sensing :=
  if gapUs ≤ 16 then .none else if dl then .within25 else .immediately

/-- All bursts of a UE initiated occupancy stay within its period. -/
@[req "REQ-37213-4.3.1.2.2-003" "REQ-37213-4.3.1.2.2-004"]
def ueCotConfined (periodStart periodUs : Nat) (bursts' : List Tx) : Bool :=
  bursts'.all (endsBeforeIdle periodStart periodUs)

/-- DL in a UE initiated occupancy carries data or control for that UE; other
transmissions may be added only if no UE would associate them with a gNB
initiated occupancy. -/
@[req "REQ-37213-4.3.1.2.2-009" "REQ-37213-4.3.1.2.2-010"]
def dlInUeCotOk (forInitiator : Bool) (otherUes : Bool) (seenAsGnbCot : Bool) : Bool :=
  forInitiator && (!otherUes || !seenAsGnbCot)

/-- With `cg-COT-SharingList-r16` and a CG-RetransmissionTimer, each configured
grant PUSCH carries a row index chosen independently of the class of the row,
and the gNB may transmit from slot `n + O` for `D` slots. -/
@[req "REQ-37213-4.3.1.2.2-011" "REQ-37213-4.3.1.2.2-012" "REQ-37213-4.3.1.2.2-013"
  "REQ-37213-4.3.1.2.2-014"]
def semiStaticCgSlots (t : CotSharingTable) (row n : Nat) : Option (Nat × Nat) :=
  (cgSharedSlots t row n).map (fun x => (x.1, x.2.1))

/-! ## Association of configured UL (4.3.1.2.3) -/

/-- What the UE assumes about a configured UL transmission. -/
inductive Association
  | gnbCot
  /-- An occupancy the UE has initiated. -/
  | ueCot
  /-- An occupancy the UE is about to initiate. -/
  | ueToInitiate
  | drop
  deriving DecidableEq, Repr

/-- Position of a configured UL transmission relative to the periods. -/
structure ConfiguredUl where
  /-- It would start at the beginning of a UE period `T_u`. -/
  atUeStart : Bool
  /-- It would end before the idle duration of the UE period. -/
  endsBeforeUeIdle : Bool
  /-- It would lie in a gNB period `T_x` and end before its idle duration. -/
  inGnbPeriodBeforeIdle : Bool
  gnbInitiated : Bool
  ueInitiated : Bool
  deriving Repr

/-- The gNB occupancy is usable when the transmission fits in it and the UE has
determined it was initiated. -/
def ConfiguredUl.gnbUsable (c : ConfiguredUl) : Bool := c.inGnbPeriodBeforeIdle && c.gnbInitiated

/-- The association of a configured UL transmission. -/
@[req "REQ-37213-4.3.1.2.3-001" "REQ-37213-4.3.1.2.3-002" "REQ-37213-4.3.1.2.3-003"
  "REQ-37213-4.3.1.2.3-004"]
def associate (c : ConfiguredUl) : Association :=
  if c.atUeStart then
    if c.gnbUsable then .gnbCot
    else if c.endsBeforeUeIdle then .ueToInitiate else .drop
  else
    if c.ueInitiated then (if c.endsBeforeUeIdle then .ueCot else .drop)
    else if c.gnbUsable then .gnbCot else .drop

/-- At the start of a UE period but overlapping its idle duration: the gNB
occupancy or nothing. -/
@[req "REQ-37213-4.3.1.2.3-005" "REQ-37213-4.3.1.2.3-006" "REQ-37213-4.3.1.2.3-007"]
def associateAtStartOverlapping (c : ConfiguredUl) : Association :=
  if c.gnbUsable then .gnbCot else .drop

/-- After the start of a UE period and ending before its idle duration. -/
@[req "REQ-37213-4.3.1.2.3-008" "REQ-37213-4.3.1.2.3-009" "REQ-37213-4.3.1.2.3-010"]
def associateMidEndingEarly (c : ConfiguredUl) : Association :=
  if c.ueInitiated then .ueCot else if c.gnbUsable then .gnbCot else .drop

/-- After the start of a UE period and overlapping its idle duration. -/
@[req "REQ-37213-4.3.1.2.3-011" "REQ-37213-4.3.1.2.3-012" "REQ-37213-4.3.1.2.3-013"
  "REQ-37213-4.3.1.2.3-014"]
def associateMidOverlapping (c : ConfiguredUl) : Association :=
  if !c.ueInitiated && c.gnbUsable then .gnbCot else .drop

theorem associate_consistent_early (c : ConfiguredUl) (h1 : c.atUeStart = false)
    (h2 : c.endsBeforeUeIdle = true) : associate c = associateMidEndingEarly c := by
  simp [associate, associateMidEndingEarly, h1, h2]

/-- The UE drops a configured transmission only when neither occupancy is
usable. -/
@[req "REQ-37213-4.3.1.2.3-015"]
def dropsConfigured (c : ConfiguredUl) : Bool := associate c == .drop

theorem gnbUsable_mid_not_dropped (c : ConfiguredUl) (h : c.atUeStart = true)
    (hg : c.gnbUsable = true) : associate c = .gnbCot := by
  simp [associate, h, hg]

/-- PUSCH repetition type B: a configured transmission that does not overlap an
idle duration follows the rules above on each nominal repetition; otherwise the
rules below. -/
@[req "REQ-37213-4.3.1.2.3-016" "REQ-37213-4.3.1.2.3-017"]
def associateRepetition (overlapsIdle : Bool) (c : ConfiguredUl) : Association :=
  if !overlapsIdle then associate c
  else if c.atUeStart then (if c.gnbInitiated then .gnbCot else .ueToInitiate)
  else if c.ueInitiated then .ueCot else if c.gnbInitiated then .gnbCot else .drop

/-- A nominal repetition at the start of a UE period. -/
@[req "REQ-37213-4.3.1.2.3-018" "REQ-37213-4.3.1.2.3-019" "REQ-37213-4.3.1.2.3-020"]
def repetitionAtStart (gnbInitiated : Bool) : Association :=
  if gnbInitiated then .gnbCot else .ueToInitiate

/-- A nominal repetition after the start of a UE period. -/
@[req "REQ-37213-4.3.1.2.3-021" "REQ-37213-4.3.1.2.3-022" "REQ-37213-4.3.1.2.3-023"
  "REQ-37213-4.3.1.2.3-024"]
def repetitionMid (ueInitiated gnbInitiated : Bool) : Association :=
  if ueInitiated then .ueCot else if gnbInitiated then .gnbCot else .drop

/-- Neither initiated: dropped. -/
@[req "REQ-37213-4.3.1.2.3-025"]
def repetitionDropped (ueInitiated gnbInitiated : Bool) : Bool :=
  repetitionMid ueInitiated gnbInitiated == .drop

/-! ## Scheduled UL (4.3.1.2.4) -/

/-- The DCI or RAR indication of a scheduled UL transmission. -/
structure UlIndicationSemi where
  initiator : Initiator
  /-- Sense before transmitting (only meaningful for a gNB initiated COT). -/
  sense : Bool
  deriving Repr

/-- What the UE does with a scheduled UL transmission. -/
inductive SchedAction
  | send
  | sendIfIdle (window : Sensing)
  | drop
  deriving DecidableEq, Repr

/-- The DCI indicates the initiator and the channel access parameters, from
which sensing and CP extension follow. -/
@[req "REQ-37213-4.3.1.2.4-001" "REQ-37213-4.3.1.2.4-002"]
def schedParams (i : Initiator) (sense : Bool) : UlIndicationSemi := ⟨i, sense⟩

/-- Intra-period, gNB initiated without sensing: transmit (CP extension if
applicable). -/
@[req "REQ-37213-4.3.1.2.4.1-001" "REQ-37213-4.3.1.2.4.1-002"]
def intraNoSensing : SchedAction := .send

/-- Intra-period, gNB initiated with sensing: after a gap of at most 16 µs no
sensing, otherwise an idle slot within 25 µs, else drop. -/
@[req "REQ-37213-4.3.1.2.4.1-003" "REQ-37213-4.3.1.2.4.1-004" "REQ-37213-4.3.1.2.4.1-005"
  "REQ-37213-4.3.1.2.4.1-006"]
def intraGnbSensing (gapUs : Nat) : SchedAction :=
  if gapUs ≤ 16 then .send else .sendIfIdle .within25

/-- Intra-period, UE initiated, at the start of a UE period: sense immediately
before; drop if busy. -/
@[req "REQ-37213-4.3.1.2.4.1-007" "REQ-37213-4.3.1.2.4.1-008" "REQ-37213-4.3.1.2.4.1-009"]
def intraUeAtStart : SchedAction := .sendIfIdle .immediately

/-- Intra-period, UE initiated, after the start of a UE period. `gapUs = none`
means there is no previous transmission. -/
@[req "REQ-37213-4.3.1.2.4.1-010" "REQ-37213-4.3.1.2.4.1-011" "REQ-37213-4.3.1.2.4.1-012"
  "REQ-37213-4.3.1.2.4.1-013"]
def intraUeMid (ueInitiated : Bool) (gapUs : Option Nat) : SchedAction :=
  if !ueInitiated then .drop
  else match gapUs with
    | some g => if g ≤ 16 then .send else .sendIfIdle .immediately
    | none => .sendIfIdle .immediately

/-- The "otherwise" branch of the intra-period rules: sense after a gap over
16 µs. -/
@[req "REQ-37213-4.3.1.2.4.1-014"]
def intraUeAfterGap (g : Nat) : SchedAction := intraUeMid true (some (17 + g))

theorem intraUeAfterGap_senses (g : Nat) : intraUeAfterGap g = .sendIfIdle .immediately := by
  have : ¬ 17 + g ≤ 16 := by omega
  simp [intraUeAfterGap, intraUeMid, this]

/-- Cross-period, gNB initiated: the transmission must start after the start of
the period, end before its idle duration, and the gNB must have initiated it;
otherwise it is dropped. -/
@[req "REQ-37213-4.3.1.2.4.2-001" "REQ-37213-4.3.1.2.4.2-002" "REQ-37213-4.3.1.2.4.2-003"
  "REQ-37213-4.3.1.2.4.2-004"]
def crossNoSensing (afterStartBeforeIdle gnbInitiated : Bool) : SchedAction :=
  if afterStartBeforeIdle && gnbInitiated then .send else .drop

/-- Cross-period, gNB initiated with sensing. -/
@[req "REQ-37213-4.3.1.2.4.2-005" "REQ-37213-4.3.1.2.4.2-006" "REQ-37213-4.3.1.2.4.2-007"
  "REQ-37213-4.3.1.2.4.2-008"]
def crossGnbSensing (afterStartBeforeIdle gnbInitiated : Bool) (gapUs : Nat) : SchedAction :=
  if afterStartBeforeIdle && gnbInitiated then intraGnbSensing gapUs else .drop

/-- Cross-period, UE initiated, at the start of a UE period. -/
@[req "REQ-37213-4.3.1.2.4.2-009" "REQ-37213-4.3.1.2.4.2-010" "REQ-37213-4.3.1.2.4.2-011"]
def crossUeAtStart (endsBeforeIdle' : Bool) : SchedAction :=
  if endsBeforeIdle' then .sendIfIdle .immediately else .drop

/-- Cross-period, UE initiated, after the start of a UE period. -/
@[req "REQ-37213-4.3.1.2.4.2-012" "REQ-37213-4.3.1.2.4.2-013" "REQ-37213-4.3.1.2.4.2-014"
  "REQ-37213-4.3.1.2.4.2-015"]
def crossUeMid (endsBeforeIdle' ueInitiated : Bool) (gapUs : Nat) : SchedAction :=
  if endsBeforeIdle' && ueInitiated then
    (if gapUs ≤ 16 then .send else .sendIfIdle .immediately)
  else .drop

/-- Otherwise the transmission is dropped. -/
@[req "REQ-37213-4.3.1.2.4.2-016"]
def crossDrops (endsBeforeIdle' ueInitiated : Bool) (gapUs : Nat) : Bool :=
  crossUeMid endsBeforeIdle' ueInitiated gapUs == .drop

/-! ## Consecutive and multi channel UL (4.3.2, 4.3.3) -/

/-- The UE may assume one initiator for a whole UL burst. -/
@[req "REQ-37213-4.3.2-001" "REQ-37213-4.3.2-004" "REQ-37213-4.3.2-005"]
def burstInitiator (first : Initiator) (rest : Nat) : List Initiator :=
  first :: List.replicate rest first

/-- A DCI scheduling several UL transmissions applies the indicated initiator to
all of them. -/
@[req "REQ-37213-4.3.2-006"]
def dciInitiators (i : Initiator) (n : Nat) : List Initiator := List.replicate n i

/-- A nominal repetition of repetition type B that overlaps an idle duration of
the occupancy it belongs to: the idle symbols are invalid, and for a gNB
occupancy the actual repetition after the idle period is dropped. -/
structure RepetitionIdle where
  initiator : Initiator
  overlapsUeIdle : Bool
  overlapsGnbIdle : Bool
  deriving Repr

/-- The repetition is dropped entirely when the UE period is in its idle duration
and the gNB occupancy associated with it is too. -/
@[req "REQ-37213-4.3.2-007" "REQ-37213-4.3.2-008"]
def repetitionDroppedIdle (ueInitiated : Bool) (r : RepetitionIdle) : Bool :=
  ueInitiated && r.overlapsUeIdle && r.initiator == .gNB && r.overlapsGnbIdle

/-- Idle symbols of the associated occupancy are invalid symbols. -/
@[req "REQ-37213-4.3.2-009" "REQ-37213-4.3.2-010"]
def validSymbols (idleSymbols : List Nat) (symbols : List Nat) : List Nat :=
  symbols.filter (fun s => !idleSymbols.contains s)

/-- A UE initiated occupancy is not used during contention based random access. -/
@[req "REQ-37213-4.3.2-011"]
def ueCotAllowed (inCbra : Bool) : Bool := !inCbra

/-- Several channels that start together: each performs the semi-static
procedure; a UL transmission needs all the scheduled channels of the carrier,
a DL one likewise without intra-cell guard bands. -/
@[req "REQ-37213-4.3.3-001" "REQ-37213-4.3.3-002" "REQ-37213-4.3.3-003" "REQ-37213-4.3.3-004"]
def semiStaticCarrier (ok : List Bool) : Bool := ok.all id

/-- A nominal repetition is dropped if the channels are not associated with the
same occupancy and it overlaps an idle duration. -/
@[req "REQ-37213-4.3.3-005"]
def multiRepetitionDropped (assoc : List Association) (overlapsIdle : Bool) : Bool :=
  overlapsIdle && match assoc with
    | [] => false
    | a :: rest => !rest.all (· == a)

/-- DL on a carrier without intra-cell guard bands needs every channel. -/
@[req "REQ-37213-4.3.3-006"]
def semiStaticDlCarrier (guard : Bool) (ok : List Bool) : List Bool := carrierTransmittable guard ok

end FiveGLean.TS37213
