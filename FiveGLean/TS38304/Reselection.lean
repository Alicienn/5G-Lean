/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.304 clauses 5.2.4.2, 5.2.4.3, 5.2.4.5 and 5.2.4.6: cell reselection

* 5.2.4.2: measurement rules (decision functions, `SIntraSearch*` etc.).
* 5.2.4.3: mobility state detection and speed dependent scaling of `Qhyst`
  and `TreselectionRAT`.
* 5.2.4.5: reselection criteria towards higher and lower priority
  frequencies, and the choice among several candidates.
* 5.2.4.6: the ranking criterion R, the best ranked cell and
  `rangeToBestCell`.

Units: levels, offsets and thresholds are integers in one common dB unit;
durations are natural numbers of milliseconds (`Treselection` values are
parameters; speed scaling factors are percentages). Nothing implementation
dependent is fixed: thresholds, durations, the distance test, the choice
among measurements the UE "may" omit are all inputs.
-/

namespace FiveGLean.TS38304

open FiveGLean.Spec

/-! ## 5.2.4.2 Measurement rules -/

/-- Outcome of a measurement rule: the UE shall measure, or it is allowed to
omit (or choose not to perform) the measurements. -/
inductive MeasDecision where
  | mustMeasure
  | mayOmit
  deriving Repr, DecidableEq

/-- Location based measurement initiation for NTN (clause 5.2.4.2): whether
the UE supports and has the location information needed, for a
(quasi-)Earth-fixed cell (`distanceThresh` and `referenceLocation` broadcast)
or for an Earth-moving cell (`distanceThresh` and `movingReferenceLocation`
broadcast). `closer` states that the distance to the serving cell reference
location is shorter than `distanceThresh` (the distance computation is
implementation dependent and not modelled). -/
inductive NtnLocation where
  | unavailable
  | earthFixed (closer : Bool)
  | earthMoving (closer : Bool)
  deriving Repr, DecidableEq

/-- Serving cell condition for intra-frequency measurements:
`Srxlev > SIntraSearchP` and `Squal > SIntraSearchQ`. -/
def servingFulfilsIntra (srxlev squal sIntraSearchP sIntraSearchQ : Int) : Bool :=
  decide (srxlev > sIntraSearchP) && decide (squal > sIntraSearchQ)

/-- Serving cell condition for non-intra-frequency measurements:
`Srxlev > SnonIntraSearchP` and `Squal > SnonIntraSearchQ`. -/
def servingFulfilsNonIntra (srxlev squal sNonIntraSearchP sNonIntraSearchQ : Int) : Bool :=
  decide (srxlev > sNonIntraSearchP) && decide (squal > sNonIntraSearchQ)

/-- Intra-frequency measurement rule. If the serving cell fulfils the
thresholds: with location information the UE may omit the measurements when
closer than `distanceThresh` and shall measure otherwise; without location
information it may omit them. If the serving cell does not fulfil the
thresholds the UE shall measure. -/
@[req "REQ-38304-5.2.4.2-001" "REQ-38304-5.2.4.2-002" "REQ-38304-5.2.4.2-003"
  "REQ-38304-5.2.4.2-004" "REQ-38304-5.2.4.2-005" "REQ-38304-5.2.4.2-006"]
def intraFreqMeasurement (servingOk : Bool) (loc : NtnLocation) : MeasDecision :=
  if servingOk then
    match loc with
    | .earthFixed closer | .earthMoving closer =>
      if closer then .mayOmit else .mustMeasure
    | .unavailable => .mayOmit
  else .mustMeasure

/-- Rule for NR inter-frequency cells of equal or lower priority and for
inter-RAT cells of lower priority (same structure as the intra-frequency
rule, with "may choose not to" instead of "may not"). -/
@[req "REQ-38304-5.2.4.2-009" "REQ-38304-5.2.4.2-010" "REQ-38304-5.2.4.2-011"
  "REQ-38304-5.2.4.2-012" "REQ-38304-5.2.4.2-013" "REQ-38304-5.2.4.2-014"]
def lowerPrioMeasurement (servingOk : Bool) (loc : NtnLocation) : MeasDecision :=
  intraFreqMeasurement servingOk loc

/-- Frequencies with a reselection priority relation to the current
frequency. -/
inductive PrioRel where
  | higher
  | equal
  | lower
  deriving Repr, DecidableEq

/-- Measurement decision for a NR inter-frequency or inter-RAT frequency
indicated in system information, given the priority relation `rel` to the
current NR frequency, or `none` when the UE has no priority for the frequency.
The rules of `REQ-38304-5.2.4.2-007` apply only to frequencies for which the
UE has a priority; for a frequency without priority they impose no obligation
(`mayOmit` means only "not required by these rules"). Higher priority: always
measure (regardless of the remaining service time of the serving cell). Equal
or lower priority: the rule above. For an inter-RAT frequency `equal` does not
occur (equal priorities between RATs are not supported). -/
@[req "REQ-38304-5.2.4.2-007" "REQ-38304-5.2.4.2-008" "REQ-38304-5.2.4.2-021"]
def nonIntraMeasurement (rel : Option PrioRel) (servingOk : Bool) (loc : NtnLocation) :
    MeasDecision :=
  match rel with
  | none => .mayOmit
  | some .higher => .mustMeasure
  | some .equal | some .lower => lowerPrioMeasurement servingOk loc

/-- Time-based measurement initiation: when `t-Service` is present in SIB19
and the UE supports it, the UE shall measure intra-frequency, inter-frequency
and inter-RAT cells before `t-Service` regardless of the distance and of the
serving cell thresholds. `beforeTService` states that the current time is in
the period before `t-Service` where the UE (implementation dependent
instant) has started measuring. -/
@[req "REQ-38304-5.2.4.2-020"]
def timeBasedOverride (tServicePresent supportsTimeBased beforeTService : Bool)
    (d : MeasDecision) : MeasDecision :=
  if tServicePresent && supportsTimeBased && beforeTService then .mustMeasure else d

/-- Optional relaxations of clause 5.2.4.2 (all "may" rules), as configuration
flags: each states that the UE supports the feature and that the signalling
named in the clause is present, so the UE is permitted (not required) to use it. -/
structure RelaxConfig where
  /-- UE supports relaxed measurement and `relaxedMeasurement` is in SIB2. -/
  relaxedMeasurement : Bool := false
  /-- UE supports LP-WUS in RRC_IDLE and RRC_INACTIVE and
  `relaxedMeasurementForServingAndNeighboringCell` is in SIB2. -/
  lpWusRelaxed : Bool := false
  /-- UE supports LP-WUS in RRC_IDLE and RRC_INACTIVE and
  `offloadMeasurementForServingCell` is in SIB2. -/
  lpWusOffload : Bool := false
  /-- UE camps on an NTN cell, supports skipping TN measurement, has its
  location, `coverageAreaInfoList` and `tn-AreaIdList` are broadcast. -/
  tnSkipEnabled : Bool := false
  /-- The UE is not in the coverage of the TN frequency (via `tn-AreaIdList`). -/
  outsideTnCoverage : Bool := false
  deriving Repr

/-- What the UE may do beyond the base decision. Nothing here is forced:
each field is a permission. -/
structure MeasOptions where
  base : MeasDecision
  /-- May further relax the needed measurements (5.2.4.9). -/
  mayRelax : Bool := false
  /-- May perform relaxed serving and further relaxed neighbour measurements
  on the main radio (5.2.4.12.1). -/
  mayLpWusRelax : Bool := false
  /-- May offload serving cell measurements from the main to the low-power
  receiver (5.2.4.12.3). -/
  mayOffload : Bool := false
  /-- May skip the measurement of a TN frequency, regardless of its priority. -/
  mayOmitTn : Bool := false
  deriving Repr, DecidableEq

/-- Combines a base decision with the optional relaxations that the
configuration permits. -/
@[req "REQ-38304-5.2.4.2-015" "REQ-38304-5.2.4.2-016" "REQ-38304-5.2.4.2-017"
  "REQ-38304-5.2.4.2-018"]
def measOptions (base : MeasDecision) (cfg : RelaxConfig) : MeasOptions :=
  { base := base
    mayRelax := cfg.relaxedMeasurement
    mayLpWusRelax := cfg.lpWusRelaxed
    mayOffload := cfg.lpWusOffload
    mayOmitTn := cfg.tnSkipEnabled && cfg.outsideTnCoverage }

/-- The UE is allowed not to measure the frequency at all (not merely to relax
the measurement): the base decision allows omission, or a TN frequency may be
skipped. -/
def MeasOptions.mayOmitAll (o : MeasOptions) : Bool :=
  decide (o.base = .mayOmit) || o.mayOmitTn

/-- Without any relaxation configured, the base decision is all there is: a
`mustMeasure` base is not weakened. -/
theorem measOptions_default (base : MeasDecision) :
    measOptions base {} = { base := base } := rfl

theorem measOptions_must_default (base : MeasDecision) :
    (measOptions base {}).mayOmitAll = decide (base = .mayOmit) := by
  simp [MeasOptions.mayOmitAll, measOptions]

/-- Skipping a TN frequency is permitted only when the UE is outside its
coverage, whatever the priority of the frequency (the base decision, which
depends on the priority, is unchanged). -/
theorem measOptions_tn (base : MeasDecision) (cfg : RelaxConfig) :
    (measOptions base cfg).mayOmitTn = true → cfg.tnSkipEnabled = true ∧ cfg.outsideTnCoverage = true := by
  simp [measOptions]

/-- When the serving cell does not fulfil the thresholds the UE shall always
measure, whatever the location information. -/
theorem intraFreq_serving_not_ok (loc : NtnLocation) :
    intraFreqMeasurement false loc = .mustMeasure := by
  simp [intraFreqMeasurement]

theorem nonIntra_higher_always (ok : Bool) (loc : NtnLocation) :
    nonIntraMeasurement (some .higher) ok loc = .mustMeasure := rfl

/-- A frequency without a priority is not covered by the rules. -/
theorem nonIntra_noPriority (ok : Bool) (loc : NtnLocation) :
    nonIntraMeasurement none ok loc = .mayOmit := rfl

/-- The time-based override only ever strengthens the decision. -/
theorem timeBasedOverride_mustMeasure (a b c : Bool) (d : MeasDecision)
    (h : d = .mustMeasure) : timeBasedOverride a b c d = .mustMeasure := by
  subst h; simp [timeBasedOverride]

/-- A serving cell that is worse in `Srxlev` (lower value) than another one
that must trigger measurements cannot be in a better situation: if the
serving cell does not fulfil the thresholds for `srxlev`, it does not fulfil
them for a lower `srxlev`. -/
theorem servingFulfilsIntra_mono (a a' b c d : Int) (h : a ≤ a')
    (hs : servingFulfilsIntra a b c d = true) : servingFulfilsIntra a' b c d = true := by
  simp [servingFulfilsIntra] at *
  omega

/-! ## 5.2.4.3 Mobility states and scaling -/

/-- UE mobility state. -/
inductive MobilityState where
  | normal
  | medium
  | high
  deriving Repr, DecidableEq

/-- Criteria on the number `n` of cell reselections during `TCRmax`
(`nCRM` and `nCRH` are `NCR_M` and `NCR_H`): the state whose criteria hold.
Normal if `n < NCR_M`, medium if `NCR_M ≤ n ≤ NCR_H`, high if `n > NCR_H`.
(When `NCR_H < NCR_M` the high criterion is tested first, as in the state
transition rules.) -/
def detectedState (n nCRM nCRH : Nat) : MobilityState :=
  if nCRH < n then .high
  else if nCRM ≤ n then .medium
  else .normal

-- see AMB-0119
/-- State transition: high or medium as soon as their criteria are detected;
Normal only when neither criterion has been detected during `TCRmaxHyst`
(`quietMs` is the time elapsed since the last detection of medium or high
criteria, `tCRmaxHystMs` is `TCRmaxHyst`); otherwise the state is kept. -/
@[req "REQ-38304-5.2.4.3.0-002" "REQ-38304-5.2.4.3.0-003" "REQ-38304-5.2.4.3.0-004"
  "REQ-38304-5.2.4.3.0-005"]
def nextMobilityState (cur : MobilityState) (n nCRM nCRH quietMs tCRmaxHystMs : Nat) :
    MobilityState :=
  match detectedState n nCRM nCRH with
  | .high => .high
  | .medium => .medium
  | .normal => if tCRmaxHystMs ≤ quietMs then .normal else cur

/-- Scaling factors of a mobility state, as broadcast. `sfQhyst` is the dB
value added to `Qhyst`; `sfTresel` is a percentage multiplying the
`Treselection` value (for example 25, 50, 75 or 100). `none`: not broadcast. -/
structure SpeedScaling where
  sfMediumQhyst : Option Int := none
  sfHighQhyst : Option Int := none
  sfMediumTresel : Option Nat := none
  sfHighTresel : Option Nat := none
  deriving Repr

/-- Scaled `Qhyst`: adds the `sf-High` / `sf-Medium` value (if broadcast); no
scaling in Normal-mobility state. -/
@[req "REQ-38304-5.2.4.3.1-002" "REQ-38304-5.2.4.3.1-003" "REQ-38304-5.2.4.3.1-004"]
def scaleQhyst (st : MobilityState) (sf : SpeedScaling) (qhyst : Int) : Int :=
  match st with
  | .normal => qhyst
  | .medium => qhyst + sf.sfMediumQhyst.getD 0
  | .high => qhyst + sf.sfHighQhyst.getD 0

/-- Rounds a duration in milliseconds up to the nearest second. -/
def ceilSecond (ms : Nat) : Nat := (ms + 999) / 1000 * 1000

-- see AMB-0119
/-- Scaled `TreselectionRAT` in milliseconds: multiplies by the `sf-High` /
`sf-Medium` percentage (if broadcast) and rounds up to the nearest second
when a scaling is applied (the rounding is applied after the multiplication,
exactly: `ceil (t * pct / 100)` to whole seconds). -/
@[req "REQ-38304-5.2.4.3.1-002" "REQ-38304-5.2.4.3.1-003" "REQ-38304-5.2.4.3.1-004"
  "REQ-38304-5.2.4.3.1-005"]
def scaleTreselection (st : MobilityState) (sf : SpeedScaling) (tMs : Nat) : Nat :=
  let scaled (pct : Nat) : Nat := (tMs * pct + 99999) / 100000 * 1000
  match st with
  | .normal => tMs
  | .medium => match sf.sfMediumTresel with | some p => scaled p | none => tMs
  | .high => match sf.sfHighTresel with | some p => scaled p | none => tMs

/-- Without mobility state (Normal), nothing is scaled. -/
theorem scale_normal (sf : SpeedScaling) (q : Int) (t : Nat) :
    scaleQhyst .normal sf q = q ∧ scaleTreselection .normal sf t = t :=
  ⟨rfl, rfl⟩

theorem detectedState_high (n nCRM nCRH : Nat) (h : nCRH < n) :
    detectedState n nCRM nCRH = .high := by
  simp [detectedState, h]

/-- High or medium criteria always take effect immediately. -/
theorem nextMobilityState_high (cur : MobilityState) (n nCRM nCRH q t : Nat)
    (h : nCRH < n) : nextMobilityState cur n nCRM nCRH q t = .high := by
  simp [nextMobilityState, detectedState_high _ _ _ h]

/-- The scaled value of a time that is a whole number of seconds, with a
percentage of at most 100, never exceeds the original. -/
theorem ceilSecond_ge (ms : Nat) : ms ≤ ceilSecond ms := by
  unfold ceilSecond
  omega

/-! ## 5.2.4.6 Ranking -/

/-- `Qoffset` of the R criterion: for intra-frequency `Qoffsets,n` if valid
else 0; for inter-frequency `Qoffsets,n + Qoffsetfrequency` if valid, else
`Qoffsetfrequency`. -/
def qoffsetOf (intra : Bool) (qoffsetSN : Option Int) (qoffsetFreq : Int) : Int :=
  if intra then qoffsetSN.getD 0
  else qoffsetSN.getD 0 + qoffsetFreq

/-- `Rs = Qmeas,s + Qhyst - Qoffsettemp`. -/
def rankServing (qmeasS qhyst qoffsettemp : Int) : Int :=
  qmeasS + qhyst - qoffsettemp

/-- `Rn = Qmeas,n - Qoffset - Qoffsettemp`. -/
@[req "REQ-38304-5.2.4.6-002"]
def rankNeighbour (qmeasN qoffset qoffsettemp : Int) : Int :=
  qmeasN - qoffset - qoffsettemp

/-- A cell taking part in the ranking. `r` is its R value (from
`rankServing` or `rankNeighbour`, computed with averaged RSRP results),
`beams` the number of beams above `absThreshSS-BlocksConsolidation` (1 if the
threshold is not configured), and `sOk` whether it fulfils the cell selection
criterion S. -/
structure RCell where
  id : Nat
  r : Int
  beams : Nat := 1
  sOk : Bool := true
  /-- Carrier frequency of the cell (used by the exclusion rules of 5.2.4.4). -/
  freq : Nat := 0
  deriving Repr, DecidableEq

/-- Argument of the maximum of `f` over a list; the first element wins ties
(the clause does not say how ties are resolved). -/
def argmaxBy {α : Type} (f : α → Int) : List α → Option α
  | [] => none
  | x :: xs =>
    match argmaxBy f xs with
    | none => some x
    | some y => if f y ≤ f x then some x else some y

theorem argmaxBy_mem {α : Type} (f : α → Int) :
    ∀ (l : List α) (r : α), argmaxBy f l = some r → r ∈ l := by
  intro l
  induction l with
  | nil => simp [argmaxBy]
  | cons x xs ih =>
    intro r h
    simp only [argmaxBy] at h
    split at h
    · simp at h; simp [h]
    · rename_i y hy
      split at h
      · simp at h; simp [h]
      · simp at h; subst h; exact List.mem_cons_of_mem _ (ih _ hy)

theorem argmaxBy_none {α : Type} (f : α → Int) :
    ∀ (l : List α), argmaxBy f l = none → l = [] := by
  intro l
  cases l with
  | nil => intro _; rfl
  | cons x xs =>
    intro h
    simp only [argmaxBy] at h
    split at h
    · simp at h
    · split at h <;> simp at h

theorem argmaxBy_max {α : Type} (f : α → Int) :
    ∀ (l : List α) (r : α), argmaxBy f l = some r → ∀ z ∈ l, f z ≤ f r := by
  intro l
  induction l with
  | nil => simp [argmaxBy]
  | cons x xs ih =>
    intro r h z hz
    simp only [argmaxBy] at h
    split at h
    · rename_i hn
      simp at h; subst h
      have : xs = [] := argmaxBy_none f xs hn
      subst this; simp at hz; subst hz; exact Int.le_refl _
    · rename_i y hy
      have hy' := ih y hy
      split at h
      · rename_i hle
        simp at h; subst h
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Int.le_refl _
        · exact Int.le_trans (hy' z hz) hle
      · rename_i hlt
        simp at h; subst h
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact hy' z hz

theorem argmaxBy_isSome {α : Type} (f : α → Int) :
    ∀ (l : List α), l ≠ [] → (argmaxBy f l).isSome = true := by
  intro l hl
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    simp only [argmaxBy]
    split
    · rfl
    · split <;> rfl

/-- The ranking relation "`a` is ranked no higher than `b`" is a total
preorder. -/
def rankLe (a b : RCell) : Prop := a.r ≤ b.r

theorem rankLe_refl (a : RCell) : rankLe a a := Int.le_refl _
theorem rankLe_trans {a b c : RCell} (h1 : rankLe a b) (h2 : rankLe b c) : rankLe a c :=
  Int.le_trans h1 h2
theorem rankLe_total (a b : RCell) : rankLe a b ∨ rankLe b a := Int.le_total _ _

/-- Highest ranked cell among the cells fulfilling S. -/
@[req "REQ-38304-5.2.4.6-001"]
def highestRanked (cells : List RCell) : Option RCell :=
  argmaxBy (·.r) (cells.filter (·.sOk))

-- see AMB-0118
/-- Cell selected for reselection by ranking (before the timing
conditions): the highest ranked cell when `rangeToBestCell` is not
configured; with `rangeToBestCell = some w`, among the cells whose R value is
within `w` of the best R value, the one with the most beams above the
threshold, the highest ranked among those if there are several. -/
@[req "REQ-38304-5.2.4.5-006" "REQ-38304-5.2.4.6-003" "REQ-38304-5.2.4.6-005"
  "REQ-38304-5.2.4.6-006"]
def selectRanked (rangeToBestCell : Option Int) (cells : List RCell) : Option RCell :=
  match highestRanked cells with
  | none => none
  | some best =>
    match rangeToBestCell with
    | none => some best
    | some w =>
      let near := (cells.filter (·.sOk)).filter (fun c => best.r - c.r ≤ w)
      match argmaxBy (fun c => (c.beams : Int)) near with
      | none => some best
      | some c0 =>
        argmaxBy (·.r) (near.filter (fun c => c.beams == c0.beams))

-- see AMB-0118
/-- Timing conditions for reselecting to the selected cell `w`: it is not the
serving cell, it has been better than the serving cell for at least
`TreselectionRAT`, and more than 1 second has elapsed since the UE camped on
the serving cell. `betterForMs` is the duration for which `w` has been
better; both durations are in milliseconds. (We read "during a time
interval" as "for the whole interval", i.e. `Treselection ≤ betterForMs`.) -/
@[req "REQ-38304-5.2.4.6-008" "REQ-38304-5.2.4.6-009" "REQ-38304-5.2.4.6-010"]
def shallReselect (servingId : Nat) (w : RCell) (betterForMs tReselMs campedMs : Nat) :
    Bool :=
  w.id != servingId && decide (tReselMs ≤ betterForMs) && decide (1000 < campedMs)

theorem highestRanked_mem (cells : List RCell) (r : RCell)
    (h : highestRanked cells = some r) : r ∈ cells ∧ r.sOk = true := by
  unfold highestRanked at h
  have hm := argmaxBy_mem _ _ _ h
  simp [List.mem_filter] at hm
  exact hm

theorem highestRanked_max (cells : List RCell) (r : RCell)
    (h : highestRanked cells = some r) :
    ∀ c ∈ cells, c.sOk = true → c.r ≤ r.r := by
  intro c hc hs
  unfold highestRanked at h
  exact argmaxBy_max _ _ _ h c (by simp [List.mem_filter, hc, hs])

theorem highestRanked_isSome (cells : List RCell) (c : RCell) (hc : c ∈ cells)
    (hs : c.sOk = true) : (highestRanked cells).isSome = true := by
  unfold highestRanked
  apply argmaxBy_isSome
  intro h
  have : c ∈ cells.filter (·.sOk) := by simp [List.mem_filter, hc, hs]
  rw [h] at this; simp at this

/-- Without `rangeToBestCell` the selected cell is the highest ranked one: it is
in the candidate list, fulfils S and has a maximal R value. -/
theorem selectRanked_none (cells : List RCell) (r : RCell)
    (h : selectRanked none cells = some r) :
    r ∈ cells ∧ r.sOk = true ∧ ∀ c ∈ cells, c.sOk = true → c.r ≤ r.r := by
  unfold selectRanked at h
  split at h
  · simp at h
  · rename_i best hb
    simp at h; subst h
    exact ⟨(highestRanked_mem _ _ hb).1, (highestRanked_mem _ _ hb).2, highestRanked_max _ _ hb⟩

/-- With `rangeToBestCell`, the selected cell is in the candidate list, fulfils S
and is within the range of the best R value. -/
theorem selectRanked_some_mem (w : Int) (hw : 0 ≤ w) (cells : List RCell) (r : RCell)
    (h : selectRanked (some w) cells = some r) :
    r ∈ cells ∧ r.sOk = true ∧ ∃ best, highestRanked cells = some best ∧ best.r - r.r ≤ w := by
  unfold selectRanked at h
  split at h
  · simp at h
  · rename_i best hb
    simp only at h
    split at h
    · rename_i hn
      simp at h; subst h
      exact ⟨(highestRanked_mem _ _ hb).1, (highestRanked_mem _ _ hb).2, best, hb, by
        have := highestRanked_max _ _ hb best (highestRanked_mem _ _ hb).1 (highestRanked_mem _ _ hb).2
        omega⟩
    · rename_i c0 hc0
      have hm := argmaxBy_mem _ _ _ h
      simp only [List.mem_filter, beq_iff_eq, decide_eq_true_eq] at hm
      exact ⟨hm.1.1.1, hm.1.1.2, best, hb, hm.1.2⟩

/-- The selected cell (with `rangeToBestCell`) has the highest number of beams
among the cells within the range of the best cell. -/
theorem selectRanked_some_beams (w : Int) (hw0 : 0 ≤ w) (cells : List RCell) (r : RCell)
    (h : selectRanked (some w) cells = some r) (best : RCell)
    (hb : highestRanked cells = some best) :
    ∀ c ∈ cells, c.sOk = true → best.r - c.r ≤ w → c.beams ≤ r.beams := by
  intro c hc hs hw
  unfold selectRanked at h
  rw [hb] at h
  simp only at h
  split at h
  · rename_i hn
    -- `near` is empty, which cannot happen: `best` itself is near
    exfalso
    have hbm := highestRanked_mem _ _ hb
    have hnear : best ∈ (cells.filter (·.sOk)).filter (fun c => best.r - c.r ≤ w) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨⟨hbm.1, hbm.2⟩, ?_⟩
      have := highestRanked_max _ _ hb best hbm.1 hbm.2
      omega
    have := argmaxBy_none _ _ hn
    rw [this] at hnear; simp at hnear
  · rename_i c0 hc0
    have hmax := argmaxBy_max (fun c : RCell => (c.beams : Int)) _ _ hc0 c
      (by simp [List.mem_filter, hc, hs, hw])
    have hm := argmaxBy_mem _ _ _ h
    simp only [List.mem_filter, beq_iff_eq, decide_eq_true_eq] at hm
    have : r.beams = c0.beams := hm.2
    omega

/-- Any cell selected by `selectRanked` is a candidate that fulfils S. -/
theorem selectRanked_mem' (rtb : Option Int) (cells : List RCell) (r : RCell)
    (h : selectRanked rtb cells = some r) : r ∈ cells ∧ r.sOk = true := by
  cases rtb with
  | none => exact (fun x => ⟨x.1, x.2.1⟩) (selectRanked_none cells r h)
  | some w =>
    unfold selectRanked at h
    split at h
    · simp at h
    · rename_i best hb
      simp only at h
      split at h
      · simp at h; subst h
        exact highestRanked_mem _ _ hb
      · have hm := argmaxBy_mem _ _ _ h
        simp only [List.mem_filter, beq_iff_eq, decide_eq_true_eq] at hm
        exact ⟨hm.1.1.1, hm.1.1.2⟩

/-! ## 5.2.4.6 Fallback when the selected cell is not suitable (5.2.4.4) -/

/-- Maximum duration of an exclusion, in milliseconds: "for a maximum of 300
seconds" (clause 5.2.4.4, referenced by 5.2.4.6). -/
def maxExclusionMs : Nat := 300000

/-- A temporary exclusion of a cell, or of all cells of a frequency, from the
candidates for reselection, until `untilMs` (absolute time in ms). -/
structure Exclusion where
  freq : Nat
  /-- `some id`: only that cell; `none`: every cell of the frequency. -/
  cellId : Option Nat
  untilMs : Nat
  deriving Repr, DecidableEq

/-- The exclusion created when `w` is found not suitable at time `nowMs`.
`durMs` is the duration chosen by the UE, capped at `maxExclusionMs`. In
licensed spectrum the cell and the other cells on the same frequency are
excluded; with `sharedSpectrum` (shared spectrum channel access) only the cell
itself is, the UE continuing with the other cells of the frequency. -/
def exclusionFor (sharedSpectrum : Bool) (nowMs durMs : Nat) (w : RCell) : Exclusion :=
  { freq := w.freq
    cellId := if sharedSpectrum then some w.id else none
    untilMs := nowMs + min durMs maxExclusionMs }

/-- Whether `c` is excluded at time `nowMs`. -/
def isExcluded (nowMs : Nat) (ex : List Exclusion) (c : RCell) : Bool :=
  ex.any fun e =>
    decide (nowMs < e.untilMs) && e.freq == c.freq &&
      (match e.cellId with | none => true | some i => i == c.id)

/-- Reselection target by ranking with the fallback of 5.2.4.6 / 5.2.4.4: the
cell chosen by `selectRanked` among the non-excluded cells; if `suitable`
(the suitability test, implementation of 5.3.1 and TS 23.122, a parameter)
rejects it, it is excluded (with the other cells of its frequency in licensed
spectrum, for at most 300 s) and the selection is repeated. Returns the cell
and the exclusion list. The first argument is the fuel (the number of cells
suffices, each round excludes at least one cell). -/
@[req "REQ-38304-5.2.4.6-004" "REQ-38304-5.2.4.6-007"]
def selectSuitable (suitable : RCell → Bool) (rangeToBestCell : Option Int)
    (sharedSpectrum : Bool) (nowMs durMs : Nat) :
    Nat → List Exclusion → List RCell → Option RCell × List Exclusion
  | 0, ex, _ => (none, ex)
  | n + 1, ex, cells =>
    match selectRanked rangeToBestCell (cells.filter (fun c => !isExcluded nowMs ex c)) with
    | none => (none, ex)
    | some w =>
      if suitable w then (some w, ex)
      else selectSuitable suitable rangeToBestCell sharedSpectrum nowMs durMs n
        (exclusionFor sharedSpectrum nowMs durMs w :: ex) cells

/-- An exclusion never lasts longer than 300 s. -/
theorem exclusionFor_le (sh : Bool) (now dur : Nat) (w : RCell) :
    (exclusionFor sh now dur w).untilMs ≤ now + maxExclusionMs := by
  simp only [exclusionFor, maxExclusionMs]
  omega

/-- Whatever is returned by the fallback procedure is suitable, fulfils S and
is one of the candidates. -/
theorem selectSuitable_sound (suitable : RCell → Bool) (rtb : Option Int) (sh : Bool)
    (now dur : Nat) :
    ∀ (n : Nat) (ex : List Exclusion) (cells : List RCell) (w : RCell) (ex' : List Exclusion),
      selectSuitable suitable rtb sh now dur n ex cells = (some w, ex') →
      suitable w = true ∧ w ∈ cells ∧ w.sOk = true := by
  intro n
  induction n with
  | zero => intro ex cells w ex' h; simp [selectSuitable] at h
  | succ n ih =>
    intro ex cells w ex' h
    simp only [selectSuitable] at h
    split at h
    · simp at h
    · rename_i x hx
      split at h
      · rename_i hs
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have hm := selectRanked_mem' rtb _ _ hx
        exact ⟨hs, (List.mem_filter.mp hm.1).1, hm.2⟩
      · exact ih _ _ _ _ h

/-! ## 5.2.4.5 Priority based reselection -/

/-- Measured values of a cell: `Srxlev` and `Squal` (dB). -/
structure SQ where
  srxlev : Int
  squal : Int
  deriving Repr

-- see AMB-0118
/-- `holdMs` ≥ `Treselection`: the criterion has held during the whole
`TreselectionRAT`. -/
def heldFor (holdMs tReselMs : Nat) : Bool := decide (tReselMs ≤ holdMs)

/-- Reselection towards a cell on a higher priority NR or inter-RAT
frequency. `qMode` states that `threshServingLowQ` is broadcast. The cell must
fulfil `Squal > ThreshX,HighQ` (in `qMode`) or `Srxlev > ThreshX,HighP`
(otherwise) during `TreselectionRAT`, and more than 1 second must have
elapsed since the UE camped on the serving cell. -/
@[req "REQ-38304-5.2.4.5-001" "REQ-38304-5.2.4.5-002" "REQ-38304-5.2.4.5-003"
  "REQ-38304-5.2.4.5-004" "REQ-38304-5.2.4.5-005"]
def higherPrioCriterion (qMode : Bool) (cand : SQ) (threshXHighP threshXHighQ : Int)
    (holdMs tReselMs campedMs : Nat) : Bool :=
  decide (1000 < campedMs) && heldFor holdMs tReselMs &&
    (if qMode then decide (cand.squal > threshXHighQ)
     else decide (cand.srxlev > threshXHighP))

/-- Reselection towards a cell on a lower priority NR or inter-RAT frequency.
In `qMode` the serving cell must have `Squal < ThreshServing,LowQ` and the
cell `Squal > ThreshX,LowQ`; otherwise `Srxlev < ThreshServing,LowP` and
`Srxlev > ThreshX,LowP`; both during `TreselectionRAT`, and more than 1
second after camping. -/
@[req "REQ-38304-5.2.4.5-007" "REQ-38304-5.2.4.5-008" "REQ-38304-5.2.4.5-009"
  "REQ-38304-5.2.4.5-010" "REQ-38304-5.2.4.5-011"]
def lowerPrioCriterion (qMode : Bool) (serving cand : SQ)
    (threshServingLowP threshServingLowQ threshXLowP threshXLowQ : Int)
    (holdMs tReselMs campedMs : Nat) : Bool :=
  decide (1000 < campedMs) && heldFor holdMs tReselMs &&
    (if qMode then decide (serving.squal < threshServingLowQ) && decide (cand.squal > threshXLowQ)
     else decide (serving.srxlev < threshServingLowP) && decide (cand.srxlev > threshXLowP))

/-- A candidate cell of the priority based reselection: `prio` is the
absolute priority of its frequency (a larger number is a higher priority; a
sub-priority can be folded into it by the caller), `rank` is the R value for
NR cells (ranking of 5.2.4.6) or the RAT specific strength measure for another
RAT, and `ok` states that it meets the criteria above. -/
structure PrioCand where
  id : Nat
  prio : Nat
  rank : Int
  ok : Bool
  /-- The cell is on an NR frequency (ranked by 5.2.4.6, with `beams`);
  otherwise it is of another RAT (strongest cell by `rank`). -/
  nr : Bool := false
  /-- Number of beams above the threshold (NR cells, for `rangeToBestCell`). -/
  beams : Nat := 1
  deriving Repr, DecidableEq

/-- The NR ranking view of a candidate (it already meets the criteria,
hence fulfils S). -/
def PrioCand.toRCell (c : PrioCand) : RCell :=
  { id := c.id, r := c.rank, beams := c.beams, sOk := true }

-- see AMB-0118
/-- Among the candidates meeting the criteria, a cell on the highest priority
frequency wins. If that frequency is an NR frequency, the cell is the one
chosen by the ranking of 5.2.4.6 (`selectRanked`, including `rangeToBestCell`
and the beam count) among the NR cells of the highest priority; otherwise it
is the strongest cell (highest `rank`) of the other RAT. -/
@[req "REQ-38304-5.2.4.5-012" "REQ-38304-5.2.4.5-013"]
def selectByPriority (rangeToBestCell : Option Int) (cands : List PrioCand) :
    Option PrioCand :=
  match argmaxBy (fun c => (c.prio : Int)) (cands.filter (·.ok)) with
  | none => none
  | some top =>
    let onTop := (cands.filter (·.ok)).filter (fun c => c.prio == top.prio)
    if top.nr then
      match selectRanked rangeToBestCell ((onTop.filter (·.nr)).map PrioCand.toRCell) with
      | none => none
      | some w => (onTop.filter (·.nr)).find? (fun c => decide (c.toRCell = w))
    else argmaxBy (·.rank) onTop

theorem selectByPriority_spec (rtb : Option Int) (cands : List PrioCand) (r : PrioCand)
    (h : selectByPriority rtb cands = some r) :
    ∃ top, argmaxBy (fun c => (c.prio : Int)) (cands.filter (·.ok)) = some top ∧
      r ∈ cands ∧ r.ok = true ∧ r.prio = top.prio := by
  unfold selectByPriority at h
  split at h
  · simp at h
  · rename_i top ht
    refine ⟨top, ht, ?_⟩
    simp only at h
    split at h
    · split at h
      · simp at h
      · have hf := List.mem_of_find?_eq_some h
        simp only [List.mem_filter, beq_iff_eq] at hf
        exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2⟩
    · have hm := argmaxBy_mem _ _ _ h
      simp only [List.mem_filter, beq_iff_eq] at hm
      exact ⟨hm.1.1, hm.1.2, hm.2⟩

theorem selectByPriority_mem (rtb : Option Int) (cands : List PrioCand) (r : PrioCand)
    (h : selectByPriority rtb cands = some r) : r ∈ cands ∧ r.ok = true := by
  obtain ⟨_, _, h1, h2, _⟩ := selectByPriority_spec rtb cands r h
  exact ⟨h1, h2⟩

/-- Higher priority takes precedence: no candidate meeting the criteria has a
strictly higher priority than the selected one. -/
theorem selectByPriority_prio_max (rtb : Option Int) (cands : List PrioCand) (r : PrioCand)
    (h : selectByPriority rtb cands = some r) :
    ∀ c ∈ cands, c.ok = true → c.prio ≤ r.prio := by
  intro c hc hok
  obtain ⟨top, ht, _, _, hp⟩ := selectByPriority_spec rtb cands r h
  have h1 := argmaxBy_max (fun c : PrioCand => (c.prio : Int)) _ _ ht c
    (by simp [List.mem_filter, hc, hok])
  simp at h1
  omega

/-- Without `rangeToBestCell`, among the candidates of the selected kind (NR or
not) on the selected priority, the selected one has the highest rank. -/
theorem selectByPriority_rank_max (cands : List PrioCand) (r : PrioCand)
    (h : selectByPriority none cands = some r) :
    ∀ c ∈ cands, c.ok = true → c.prio = r.prio → c.nr = r.nr → c.rank ≤ r.rank := by
  intro c hc hok hp hn
  obtain ⟨top, ht, _, _, hpr⟩ := selectByPriority_spec none cands r h
  unfold selectByPriority at h
  rw [ht] at h
  simp only at h
  split at h
  · rename_i htn
    split at h
    · simp at h
    · rename_i w hw
      have hf := List.find?_some h
      have hmem := List.mem_of_find?_eq_some h
      simp only [decide_eq_true_eq] at hf
      simp only [List.mem_filter, beq_iff_eq] at hmem
      have hrn : r.nr = true := hmem.2
      have hcm : c.toRCell ∈ List.map PrioCand.toRCell (List.filter (fun x : PrioCand => x.nr)
          (List.filter (fun x : PrioCand => x.prio == top.prio)
            (List.filter (fun x : PrioCand => x.ok) cands))) := by
        simp only [List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨c, ⟨⟨⟨hc, hok⟩, by omega⟩, by rw [hn, hrn]⟩, rfl⟩
      have := (selectRanked_none _ _ hw).2.2 c.toRCell hcm rfl
      rw [← hf] at this
      simpa [PrioCand.toRCell] using this
  · exact argmaxBy_max _ _ _ h c (by simp [List.mem_filter, hc, hok]; omega)

/-! ## Examples (N4) -/

-- 5.2.4.2 intra-frequency: serving Srxlev = 30 > SIntraSearchP = 25 and
-- Squal = 12 > SIntraSearchQ = 10 hold.
#guard servingFulfilsIntra 30 12 25 10 = true
#guard servingFulfilsIntra 25 12 25 10 = false
#guard servingFulfilsIntra 30 10 25 10 = false
#guard intraFreqMeasurement true .unavailable = .mayOmit
#guard intraFreqMeasurement false .unavailable = .mustMeasure
#guard intraFreqMeasurement true (.earthFixed true) = .mayOmit
#guard intraFreqMeasurement true (.earthFixed false) = .mustMeasure
#guard intraFreqMeasurement true (.earthMoving true) = .mayOmit
#guard intraFreqMeasurement true (.earthMoving false) = .mustMeasure
#guard intraFreqMeasurement false (.earthFixed true) = .mustMeasure
#guard nonIntraMeasurement (some .higher) true (.earthFixed true) = .mustMeasure
#guard nonIntraMeasurement (some .lower) true .unavailable = .mayOmit
#guard nonIntraMeasurement (some .equal) false .unavailable = .mustMeasure
-- No priority for the frequency: no obligation, even when the serving cell is weak.
#guard nonIntraMeasurement none false .unavailable = .mayOmit
-- Optional relaxations: nothing is forced, defaults add no permission.
#guard measOptions .mustMeasure {} = { base := .mustMeasure }
#guard (measOptions .mustMeasure {}).mayOmitAll = false
#guard (measOptions .mustMeasure { relaxedMeasurement := true }).mayRelax = true
#guard (measOptions .mustMeasure { relaxedMeasurement := true }).mayOmitAll = false
#guard (measOptions .mustMeasure { lpWusRelaxed := true }).mayLpWusRelax = true
#guard (measOptions .mustMeasure { lpWusOffload := true }).mayOffload = true
-- TN skipping: needs enablement and being outside the TN coverage.
#guard (measOptions .mustMeasure { tnSkipEnabled := true, outsideTnCoverage := true }).mayOmitAll = true
#guard (measOptions .mustMeasure { tnSkipEnabled := true }).mayOmitAll = false
#guard (measOptions .mustMeasure { outsideTnCoverage := true }).mayOmitAll = false
#guard (measOptions .mayOmit {}).mayOmitAll = true
#guard timeBasedOverride true true true .mayOmit = .mustMeasure
#guard timeBasedOverride true false true .mayOmit = .mayOmit
#guard timeBasedOverride false true true .mayOmit = .mayOmit
#guard timeBasedOverride true true false .mayOmit = .mayOmit

-- 5.2.4.3 mobility state with NCR_M = 3, NCR_H = 6:
-- n = 2 normal; n = 3 and n = 6 medium; n = 7 high.
#guard detectedState 2 3 6 = .normal
#guard detectedState 3 3 6 = .medium
#guard detectedState 6 3 6 = .medium
#guard detectedState 7 3 6 = .high
-- Back to normal only after TCRmaxHyst (here 30000 ms) without detection.
#guard nextMobilityState .high 2 3 6 10000 30000 = .high
#guard nextMobilityState .high 2 3 6 30000 30000 = .normal
#guard nextMobilityState .high 4 3 6 0 30000 = .medium
#guard nextMobilityState .normal 7 3 6 0 30000 = .high
-- Scaling: Qhyst = 4 dB, sf-High = -2 dB, sf-Medium = -4 dB.
def exScale : SpeedScaling :=
  { sfMediumQhyst := some (-4), sfHighQhyst := some (-2),
    sfMediumTresel := some 50, sfHighTresel := some 25 }
#guard scaleQhyst .normal exScale 4 = 4
#guard scaleQhyst .medium exScale 4 = 0
#guard scaleQhyst .high exScale 4 = 2
#guard scaleQhyst .high {} 4 = 4
-- Treselection = 5 s: medium 50% = 2.5 s rounded up to 3 s; high 25% = 1.25 s
-- rounded up to 2 s; normal unchanged; not broadcast: unchanged.
#guard scaleTreselection .medium exScale 5000 = 3000
#guard scaleTreselection .high exScale 5000 = 2000
#guard scaleTreselection .normal exScale 5000 = 5000
#guard scaleTreselection .high {} 5000 = 5000
-- Exact multiples are not increased: 4 s * 50% = 2 s.
#guard scaleTreselection .medium exScale 4000 = 2000
#guard ceilSecond 1001 = 2000 ∧ ceilSecond 1000 = 1000 ∧ ceilSecond 0 = 0

-- 5.2.4.6 ranking. Serving: Qmeas,s = -95, Qhyst = 4, Qoffsettemp = 0 -> Rs = -91.
-- Neighbour intra-frequency with Qoffsets,n = 2, Qmeas,n = -90 -> Rn = -92.
-- Neighbour with Qoffsets,n invalid -> Qoffset = 0 -> Rn = -90 (better than Rs).
-- Inter-frequency with Qoffsets,n = 2 and Qoffsetfrequency = 3 -> Qoffset = 5.
#guard rankServing (-95) 4 0 = -91
#guard qoffsetOf true (some 2) 3 = 2
#guard qoffsetOf true none 3 = 0
#guard qoffsetOf false (some 2) 3 = 5
#guard qoffsetOf false none 3 = 3
#guard rankNeighbour (-90) (qoffsetOf true (some 2) 0) 0 = -92
#guard rankNeighbour (-90) (qoffsetOf true none 0) 0 = -90
-- Qoffsettemp = 3 on the neighbour: Rn = -90 - 0 - 3 = -93; on the serving
-- cell: Rs = -95 + 4 - 3 = -94.
#guard rankNeighbour (-90) 0 3 = -93
#guard rankServing (-95) 4 3 = -94

def c1 : RCell := { id := 1, r := -91, beams := 2 }          -- serving
def c2 : RCell := { id := 2, r := -88, beams := 1 }
def c3 : RCell := { id := 3, r := -90, beams := 4 }
def c4 : RCell := { id := 4, r := -80, beams := 9, sOk := false }   -- fails S
#guard highestRanked [c1, c2, c3, c4] = some c2
#guard highestRanked [c4] = none
#guard highestRanked [] = none
-- No rangeToBestCell: the highest ranked cell (c2; c4 does not fulfil S).
#guard selectRanked none [c1, c2, c3, c4] = some c2
-- rangeToBestCell = 2 dB: cells within 2 dB of -88 are c2 (0) and c3 (2):
-- c3 has more beams (4 > 1), so c3 wins.
#guard selectRanked (some 2) [c1, c2, c3, c4] = some c3
-- rangeToBestCell = 1 dB: only c2 is within range.
#guard selectRanked (some 1) [c1, c2, c3, c4] = some c2
-- rangeToBestCell = 4 dB: c1 (3 below), c2, c3 are in range; c3 has most beams.
#guard selectRanked (some 4) [c1, c2, c3, c4] = some c3
-- Equal beams: the highest ranked among them.
#guard selectRanked (some 4) [{ c1 with beams := 3 }, c2, { c3 with beams := 3 }]
  = some { c3 with beams := 3 }
-- Timing: serving is cell 1; c2 better for 2000 ms with Treselection = 1000 ms
-- and camped for 5000 ms: reselect; with campedMs = 1000 not (needs more than 1 s).
#guard shallReselect 1 c2 2000 1000 5000 = true
#guard shallReselect 1 c2 2000 1000 1000 = false
#guard shallReselect 1 c2 900 1000 5000 = false
#guard shallReselect 2 c2 2000 1000 5000 = false

-- 5.2.4.5 higher priority: ThreshX,HighP = 10, ThreshX,HighQ = 8.
#guard higherPrioCriterion false ⟨12, 0⟩ 10 8 2000 1000 5000 = true
#guard higherPrioCriterion false ⟨10, 0⟩ 10 8 2000 1000 5000 = false
#guard higherPrioCriterion false ⟨12, 0⟩ 10 8 500 1000 5000 = false
#guard higherPrioCriterion false ⟨12, 0⟩ 10 8 2000 1000 1000 = false
-- With threshServingLowQ broadcast the Q criterion is used instead of P.
#guard higherPrioCriterion true ⟨0, 9⟩ 10 8 2000 1000 5000 = true
#guard higherPrioCriterion true ⟨50, 8⟩ 10 8 2000 1000 5000 = false
-- Lower priority: ThreshServing,LowP = 5, ThreshX,LowP = 15, ThreshServing,LowQ = 3,
-- ThreshX,LowQ = 12.
#guard lowerPrioCriterion false ⟨4, 0⟩ ⟨16, 0⟩ 5 3 15 12 2000 1000 5000 = true
#guard lowerPrioCriterion false ⟨5, 0⟩ ⟨16, 0⟩ 5 3 15 12 2000 1000 5000 = false
#guard lowerPrioCriterion false ⟨4, 0⟩ ⟨15, 0⟩ 5 3 15 12 2000 1000 5000 = false
#guard lowerPrioCriterion true ⟨99, 2⟩ ⟨0, 13⟩ 5 3 15 12 2000 1000 5000 = true
#guard lowerPrioCriterion true ⟨0, 3⟩ ⟨0, 13⟩ 5 3 15 12 2000 1000 5000 = false

-- Priority selection: a higher priority cell wins over a better ranked lower one,
-- cells not meeting the criteria are ignored, ties on priority go to rank.
def p1 : PrioCand := { id := 1, prio := 5, rank := -80, ok := true }
def p2 : PrioCand := { id := 2, prio := 7, rank := -95, ok := true }
def p3 : PrioCand := { id := 3, prio := 7, rank := -90, ok := true }
def p4 : PrioCand := { id := 4, prio := 9, rank := -70, ok := false }
#guard selectByPriority none [p1, p2, p3, p4] = some p3
#guard selectByPriority none [p1, p4] = some p1
#guard selectByPriority none [p4] = none
#guard selectByPriority none [] = none
-- NR frequency of the highest priority: ranking of 5.2.4.6 with rangeToBestCell.
-- n1 (-90, 1 beam), n2 (-92, 5 beams), n3 (-100, 9 beams) on priority 7; n4 is lower priority.
def n1 : PrioCand := { id := 1, prio := 7, rank := -90, ok := true, nr := true, beams := 1 }
def n2 : PrioCand := { id := 2, prio := 7, rank := -92, ok := true, nr := true, beams := 5 }
def n3 : PrioCand := { id := 3, prio := 7, rank := -100, ok := true, nr := true, beams := 9 }
def n4 : PrioCand := { id := 4, prio := 3, rank := -60, ok := true, nr := true, beams := 20 }
-- Without rangeToBestCell: highest ranked.
#guard selectByPriority none [n3, n2, n1, n4] = some n1
-- rangeToBestCell = 3: n1 and n2 in range, n2 has more beams.
#guard selectByPriority (some 3) [n3, n2, n1, n4] = some n2
-- rangeToBestCell = 20: all three in range, n3 has most beams; lower priority n4 ignored.
#guard selectByPriority (some 20) [n3, n2, n1, n4] = some n3
-- Another RAT on the highest priority: strongest cell, the beam count is irrelevant.
#guard selectByPriority (some 20) [{ n3 with nr := false }, { n2 with nr := false, rank := -95 }]
  = some { n2 with nr := false, rank := -95 }

-- 5.2.4.6 fallback to 5.2.4.4. Cells: f1 = {a1, a2}, f2 = {b1}. a1 is the best ranked
-- but not suitable (e.g. wrong PLMN).
def a1 : RCell := { id := 11, r := -80, freq := 1 }
def a2 : RCell := { id := 12, r := -85, freq := 1 }
def b1 : RCell := { id := 21, r := -90, freq := 2 }
def suitNotA1 (c : RCell) : Bool := c.id != 11
def suitAll (_ : RCell) : Bool := true
def suitOnlyB (c : RCell) : Bool := c.freq == 2
-- The best cell is suitable: nothing is excluded.
#guard selectSuitable suitAll none false 0 300000 3 [] [a1, a2, b1] = (some a1, [])
-- a1 not suitable, licensed spectrum: its whole frequency is excluded, b1 is selected;
-- the exclusion lasts 300 s at most (requested 500 s).
#guard selectSuitable suitNotA1 none false 1000 500000 3 [] [a1, a2, b1]
  = (some b1, [{ freq := 1, cellId := none, untilMs := 301000 }])
-- Shared spectrum: only a1 is excluded, a2 is still a candidate.
#guard selectSuitable suitNotA1 none true 1000 60000 3 [] [a1, a2, b1]
  = (some a2, [{ freq := 1, cellId := some 11, untilMs := 61000 }])
-- Shared spectrum, a1 and a2 both unsuitable: falls through to b1 with two exclusions.
#guard (selectSuitable suitOnlyB none true 0 1000 3 [] [a1, a2, b1]).1 = some b1
-- Nothing suitable: no cell.
#guard (selectSuitable (fun _ => false) none false 0 1000 3 [] [a1, a2, b1]).1 = none
-- An exclusion expires.
#guard isExcluded 100 [{ freq := 1, cellId := none, untilMs := 200 }] a2 = true
#guard isExcluded 200 [{ freq := 1, cellId := none, untilMs := 200 }] a2 = false
#guard isExcluded 100 [{ freq := 1, cellId := none, untilMs := 200 }] b1 = false
-- Same fallback with rangeToBestCell: the cell chosen by beams (a2) is not suitable,
-- so its frequency is excluded and b1 is selected.
#guard (selectSuitable (fun c => c.id != 12) (some 10) false 0 1000 3 []
  [{ a1 with beams := 1 }, { a2 with beams := 4 }, b1]).1 = some b1

end FiveGLean.TS38304
