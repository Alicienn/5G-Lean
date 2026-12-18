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

/-- Measurement decision for a NR inter-frequency or inter-RAT frequency,
given its priority relation to the current NR frequency. Higher priority:
always measure (regardless of the remaining service time of the serving
cell). Equal or lower priority: the rule above. For an inter-RAT frequency
`equal` does not occur (equal priorities between RATs are not supported). -/
@[req "REQ-38304-5.2.4.2-008" "REQ-38304-5.2.4.2-021"]
def nonIntraMeasurement (rel : PrioRel) (servingOk : Bool) (loc : NtnLocation) :
    MeasDecision :=
  match rel with
  | .higher => .mustMeasure
  | .equal | .lower => lowerPrioMeasurement servingOk loc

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

/-- Rule for the frequencies indicated in system information for which the UE
has a priority; the instance at the `NR` level of
`REQ-38304-5.2.4.2-007` (the rules apply to the frequencies with a priority). -/
@[req "REQ-38304-5.2.4.2-007"]
def measurementApplies (hasPriority : Bool) : Bool := hasPriority

/-- When the serving cell does not fulfil the thresholds the UE shall always
measure, whatever the location information. -/
theorem intraFreq_serving_not_ok (loc : NtnLocation) :
    intraFreqMeasurement false loc = .mustMeasure := by
  simp [intraFreqMeasurement]

theorem nonIntra_higher_always (ok : Bool) (loc : NtnLocation) :
    nonIntraMeasurement .higher ok loc = .mustMeasure := rfl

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

-- see AMB-0012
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

-- see AMB-0012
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

-- see AMB-0011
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

-- see AMB-0011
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

/-! ## 5.2.4.5 Priority based reselection -/

/-- Measured values of a cell: `Srxlev` and `Squal` (dB). -/
structure SQ where
  srxlev : Int
  squal : Int
  deriving Repr

-- see AMB-0011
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
  deriving Repr, DecidableEq

-- see AMB-0011
/-- Among the candidates meeting the criteria, a cell on the highest priority
frequency wins; among those, the highest ranked (NR) or strongest (other
RAT) one, expressed uniformly by `rank`. -/
@[req "REQ-38304-5.2.4.5-012" "REQ-38304-5.2.4.5-013"]
def selectByPriority (cands : List PrioCand) : Option PrioCand :=
  match argmaxBy (fun c => (c.prio : Int)) (cands.filter (·.ok)) with
  | none => none
  | some top => argmaxBy (·.rank) ((cands.filter (·.ok)).filter (fun c => c.prio == top.prio))

theorem selectByPriority_mem (cands : List PrioCand) (r : PrioCand)
    (h : selectByPriority cands = some r) : r ∈ cands ∧ r.ok = true := by
  unfold selectByPriority at h
  split at h
  · simp at h
  · rename_i top ht
    have hm := argmaxBy_mem _ _ _ h
    simp only [List.mem_filter, beq_iff_eq] at hm
    exact ⟨hm.1.1, hm.1.2⟩

/-- Higher priority takes precedence: no candidate meeting the criteria has a
strictly higher priority than the selected one. -/
theorem selectByPriority_prio_max (cands : List PrioCand) (r : PrioCand)
    (h : selectByPriority cands = some r) :
    ∀ c ∈ cands, c.ok = true → c.prio ≤ r.prio := by
  intro c hc hok
  unfold selectByPriority at h
  split at h
  · simp at h
  · rename_i top ht
    have hm := argmaxBy_mem _ _ _ h
    simp only [List.mem_filter, beq_iff_eq] at hm
    have h1 := argmaxBy_max (fun c : PrioCand => (c.prio : Int)) _ _ ht c
      (by simp [List.mem_filter, hc, hok])
    have := hm.2
    simp at h1
    omega

/-- Among the candidates on the selected frequency priority, the selected one has
the highest rank. -/
theorem selectByPriority_rank_max (cands : List PrioCand) (r : PrioCand)
    (h : selectByPriority cands = some r) :
    ∀ c ∈ cands, c.ok = true → c.prio = r.prio → c.rank ≤ r.rank := by
  intro c hc hok hp
  unfold selectByPriority at h
  split at h
  · simp at h
  · rename_i top ht
    have hm := argmaxBy_mem _ _ _ h
    simp only [List.mem_filter, beq_iff_eq] at hm
    exact argmaxBy_max _ _ _ h c (by simp [List.mem_filter, hc, hok, hp, ← hm.2])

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
#guard nonIntraMeasurement .higher true (.earthFixed true) = .mustMeasure
#guard nonIntraMeasurement .lower true .unavailable = .mayOmit
#guard nonIntraMeasurement .equal false .unavailable = .mustMeasure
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
#guard selectByPriority [p1, p2, p3, p4] = some p3
#guard selectByPriority [p1, p4] = some p1
#guard selectByPriority [p4] = none
#guard selectByPriority [] = none

end FiveGLean.TS38304
