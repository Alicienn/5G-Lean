/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RandomAccess

/-!
# TS 38.321 clauses 5.1.1b to 5.1.1e, 5.1.2, 5.1.4, 5.1.5: resource sets, repetition, occasions

In plain words: a cell can offer several sets of Random Access resources,
each tagged with the features it serves (RedCap, slicing, small data, Msg1 or
Msg3 repetition). Before it sends a preamble the UE decides whether Msg3 and
Msg1 repetition apply (from the measured RSRP and the configured thresholds),
which sets are available to it, and which one to use; after repeated failures
it may switch to the other kind of PRACH occasions (first or second, for
sub-band full duplex) or to a set with more repetitions. It then chooses a
PRACH occasion allowed by the occasion mask and, for 2-step RA, the PUSCH
occasion of the MSGA payload. Finally it starts its response window or
contention resolution timer at the right moment (after all repetitions, plus
the round trip time on a non-terrestrial network).

Modelling choices:

* Everything is a pure decision over facts supplied by the environment
  (`RepFacts`, `SetSelFacts`, occasion lists); the state machine in
  `FiveGLean.TS38321.RaProcedure` calls these functions.
* A "set of Random Access resources" is `RaSet`; the values it overrides are
  in `RaConfig.setParams`.
* "Consecutive PRACH occasions" and "randomly with equal probability" are an
  index drawn by the environment, reduced modulo the number of candidates.
* The mapping of preambles to PUSCH occasions (clause 8.1A of TS 38.213) is an
  input table.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-! ## Msg3 and Msg1 repetition (clause 5.1.1b) -/

/-- Msg3 repetition applies when the BWP offers sets with and without
`msg3-Repetitions` and the RSRP is below `rsrp-ThresholdMsg3`, or only sets
with `msg3-Repetitions` (clause 5.1.1b). -/
@[req "REQ-38321-5.1.1-059" "REQ-38321-5.1.1-060"]
def msg3RepApplicable (f : RepFacts) : Bool :=
  (f.msg3Both && (match f.rsrpThresholdMsg3 with | some t => decide (f.rsrp < t) | none => false))
    || f.msg3Only

/-- The threshold list of the repetition numbers: `RepThr.get t X`. -/
def RepThr.get (t : RepThr) : Nat → Option Int
  | 2 => t.n2
  | 4 => t.n4
  | 8 => t.n8
  | _ => none

/-- Whether at least one threshold is configured. -/
def RepThr.anyConfigured (t : RepThr) : Bool := t.n2.isSome || t.n4.isSome || t.n8.isSome

/-- Which thresholds are in force for the selected RO type: with the second
PRACH occasions and `sbfd-RACH-SingleConfig` the SBFD threshold of the number,
else the plain one; with `sbfd-RACH-DualConfig` only the SBFD one; otherwise
the plain one (clause 5.1.1b). -/
def repThreshold (f : RepFacts) (ro : RoType) (x : Nat) : Option Int :=
  if ro == .second && f.sbfdSingle then (f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x)
  else if ro == .second && f.sbfdDual then f.sbfdThr.get x
  else f.rsrpThr.get x

/-- Whether some threshold is configured in the mode in force. -/
def repAnyThreshold (f : RepFacts) (ro : RoType) : Bool :=
  [8, 4, 2].any fun x => (repThreshold f ro x).isSome

/-- The repetition numbers whose threshold is configured and above the RSRP. -/
def repQualifying (f : RepFacts) (ro : RoType) : List Nat :=
  [8, 4, 2].filter fun x =>
    match repThreshold f ro x with
    | some t => decide (f.rsrp < t)
    | none => false

/-- The smallest element of a list (0 when empty). -/
def listMin (l : List Nat) : Nat := l.foldl min (l.headD 0)

/-- Mixed Msg1 repetition for 2nd-RO with `sbfd-RACH-SingleConfig`: uses SBFD thresholds when
configured, falling back to plain RSRP thresholds (clause 5.1.1b). -/
def msg1RepMixedSbfdSingle (f : RepFacts) : Msg1Rep :=
  let q := [8, 4, 2].filter fun x =>
    x ∈ f.bwpRepNumbers &&
    match (f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x) with
    | some t => decide (f.rsrp < t)
    | none => false
  { applicable := !q.isEmpty, numbers := q }

/-- Mixed Msg1 repetition for 2nd-RO with `sbfd-RACH-DualConfig`: uses SBFD thresholds only
(clause 5.1.1b). -/
def msg1RepMixedSbfdDual (f : RepFacts) : Msg1Rep :=
  let q := [8, 4, 2].filter fun x =>
    x ∈ f.bwpRepNumbers &&
    match f.sbfdThr.get x with
    | some t => decide (f.rsrp < t)
    | none => false
  { applicable := !q.isEmpty, numbers := q }

/-- Mixed Msg1 repetition when neither 2nd-RO SBFD mode applies: uses plain RSRP thresholds
(clause 5.1.1b). -/
def msg1RepMixedPlain (f : RepFacts) : Msg1Rep :=
  let q := [8, 4, 2].filter fun x =>
    x ∈ f.bwpRepNumbers &&
    match f.rsrpThr.get x with
    | some t => decide (f.rsrp < t)
    | none => false
  { applicable := !q.isEmpty, numbers := q }

/-- BWP with sets with and without `msg1-Repetitions` for the selected RO type:
for each number that has a set in the BWP and whose threshold is above the
RSRP, Msg1 repetition applies and its numbers include that number; when no
threshold exceeds the RSRP, Msg1 repetition is not applicable (clause 5.1.1b;
second PRACH occasions with `sbfd-RACH-SingleConfig`, with
`sbfd-RACH-DualConfig`, and the other cases). -/
def msg1RepMixed (f : RepFacts) (ro : RoType) : Msg1Rep :=
  if ro == .second && f.sbfdSingle then msg1RepMixedSbfdSingle f
  else if ro == .second && f.sbfdDual then msg1RepMixedSbfdDual f
  else msg1RepMixedPlain f

/-- Only-repetition BWP, 2nd-RO with `sbfd-RACH-SingleConfig` and at least one threshold
configured: selects qualifying numbers among 8, 4, 2, else the lowest configured (clause 5.1.1b). -/
def msg1RepOnlySbfdSingleThr (f : RepFacts) : List Nat :=
  let q := [8, 4, 2].filter fun x =>
    match (f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x) with
    | some t => decide (f.rsrp < t)
    | none => false
  if q.isEmpty then [listMin f.bwpRepNumbers] else q

/-- Only-repetition BWP, 2nd-RO with `sbfd-RACH-SingleConfig` (clause 5.1.1b). -/
def msg1RepOnlySbfdSingle (f : RepFacts) : Msg1Rep :=
  let any := [8, 4, 2].any fun x => ((f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x)).isSome
  { applicable := true, numbers := if any then msg1RepOnlySbfdSingleThr f else f.bwpRepNumbers.take 1 }

/-- Only-repetition BWP, 2nd-RO with `sbfd-RACH-DualConfig` and at least one SBFD threshold
configured: selects qualifying numbers among 8, 4, 2, else the lowest configured (clause 5.1.1b). -/
def msg1RepOnlySbfdDualThr (f : RepFacts) : List Nat :=
  let q := [8, 4, 2].filter fun x =>
    match f.sbfdThr.get x with
    | some t => decide (f.rsrp < t)
    | none => false
  if q.isEmpty then [listMin f.bwpRepNumbers] else q

/-- Only-repetition BWP, 2nd-RO with `sbfd-RACH-DualConfig` (clause 5.1.1b). -/
def msg1RepOnlySbfdDual (f : RepFacts) : Msg1Rep :=
  let any := [8, 4, 2].any fun x => (f.sbfdThr.get x).isSome
  { applicable := true, numbers := if any then msg1RepOnlySbfdDualThr f else f.bwpRepNumbers.take 1 }

/-- Only-repetition BWP, plain mode with at least one RSRP threshold configured: selects
qualifying numbers among 8, 4, 2, else the lowest configured (clause 5.1.1b). -/
def msg1RepOnlyPlainThr (f : RepFacts) : List Nat :=
  let q := [8, 4, 2].filter fun x =>
    match f.rsrpThr.get x with
    | some t => decide (f.rsrp < t)
    | none => false
  if q.isEmpty then [listMin f.bwpRepNumbers] else q

/-- Only-repetition BWP, plain mode (clause 5.1.1b). -/
def msg1RepOnlyPlain (f : RepFacts) : Msg1Rep :=
  let any := [8, 4, 2].any fun x => (f.rsrpThr.get x).isSome
  { applicable := true, numbers := if any then msg1RepOnlyPlainThr f else f.bwpRepNumbers.take 1 }

/-- BWP only with sets with `msg1-Repetitions`: Msg1 repetition is applicable;
when thresholds are configured the numbers include those whose threshold is
above the RSRP, else the lowest number configured for the BWP; without any
threshold, the number configured for the BWP (clause 5.1.1b). -/
def msg1RepOnly (f : RepFacts) (ro : RoType) : Msg1Rep :=
  if ro == .second && f.sbfdSingle then msg1RepOnlySbfdSingle f
  else if ro == .second && f.sbfdDual then msg1RepOnlySbfdDual f
  else msg1RepOnlyPlain f

/-- The Msg1 repetition decision of clause 5.1.1b: the number indicated in the
(Enhanced) LTM Cell Switch Command MAC CE (when non-zero), else the one in
`rach-ConfigDedicated`, else, without contention-free resources, the
threshold rules of `msg1RepMixed` or `msg1RepOnly`; otherwise not applicable. -/
@[req "REQ-38321-5.1.1-061" "REQ-38321-5.1.1-062"]
def msg1RepDecision (f : RepFacts) (ro : RoType) : Msg1Rep :=
  if f.ltmCeCfra && f.ltmCeRepNum != 0 then { applicable := true, numbers := [f.ltmCeRepNum] }
  else if f.cfraProvided && f.dedicatedRepNum.isSome then
    { applicable := true, numbers := f.dedicatedRepNum.toList }
  else if !f.cfraProvided && !f.ltmCeCfra && f.msg1Mixed then msg1RepMixed f ro
  -- No contention-free precondition here: the text of this branch has none.
  else if f.msg1Only then msg1RepOnly f ro
  else {}

/-- Applicable Msg1 repetition number for SI request: 8, 4, 2 (largest qualifying), or `none`
when criteria are not met (clause 5.1.1e). -/
@[req "REQ-38321-5.1.1-109" "REQ-38321-5.1.1-110" "REQ-38321-5.1.1-111" "REQ-38321-5.1.1-112"]
def siMsg1RepNum (f : RepFacts) : Option Nat :=
  let ok (cfg : Bool) (x : Nat) : Bool :=
    cfg && (match f.rsrpThr.get x with | some t => decide (f.rsrp < t) | none => false)
  if ok f.siRep8 8 then some 8
  else if ok f.siRep4 4 then some 4
  else if ok f.siRep2 2 then some 2
  else none

/-- Msg1 repetition for SI request (clause 5.1.1e): the largest number whose
`si-RequestResourcesRepetitionNumX` is configured and whose threshold is above
the RSRP; otherwise the criteria are not met. -/
def siMsg1Rep (f : RepFacts) : Msg1Rep :=
  match siMsg1RepNum f with
  | some n => { applicable := true, numbers := [n] }
  | none => {}

/-- With Msg1 repetition decided from thresholds the numbers are among 2, 4, 8
and a mixed decision is applicable exactly when some number qualifies. -/
theorem msg1RepMixed_applicable_iff (f : RepFacts) (ro : RoType) :
    (msg1RepMixed f ro).applicable = true ↔ (msg1RepMixed f ro).numbers ≠ [] := by
  unfold msg1RepMixed
  split
  · simp [msg1RepMixedSbfdSingle]
  · split
    · simp [msg1RepMixedSbfdDual]
    · simp [msg1RepMixedPlain]

/-- Msg1 repetition for SI request is never met without a configured number. -/
theorem siMsg1Rep_not_met (f : RepFacts) (h2 : f.siRep2 = false) (h4 : f.siRep4 = false)
    (h8 : f.siRep8 = false) : (siMsg1Rep f).applicable = false := by
  simp [siMsg1Rep, siMsg1RepNum, h2, h4, h8]

/-- An only-repetition BWP always has Msg1 repetition applicable. -/
theorem msg1RepOnly_applicable (f : RepFacts) (ro : RoType) : (msg1RepOnly f ro).applicable = true := by
  unfold msg1RepOnly msg1RepOnlySbfdSingle msg1RepOnlySbfdDual msg1RepOnlyPlain
  split <;> (try split) <;> rfl

/-! ## The repetition rules, stated on `msg1RepDecision`

The threshold functions above hold no mode condition of their own: the
theorems below state each rule under the conditions that select it. -/

private theorem isEmpty_false_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : l.isEmpty = false := by
  cases l
  · simp at h
  · rfl

/-- The BWP has sets with and without `msg1-Repetitions` and no contention-free
resources were provided: the mixed rules decide. -/
theorem msg1RepDecision_mixed (f : RepFacts) (ro : RoType) (hc : f.cfraProvided = false)
    (hl : f.ltmCeCfra = false) (hm : f.msg1Mixed = true) :
    msg1RepDecision f ro = msg1RepMixed f ro := by
  simp [msg1RepDecision, hc, hl, hm]

/-- The BWP has only sets with `msg1-Repetitions` and no number was indicated
for contention-free resources: the only-repetition rules decide. -/
theorem msg1RepDecision_only (f : RepFacts) (ro : RoType)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true) :
    msg1RepDecision f ro = msg1RepOnly f ro := by
  simp [msg1RepDecision, hn, hd, hm, ho]

/-- Mixed BWP, second PRACH occasions with `sbfd-RACH-SingleConfig`: a number with a set in the BWP and a threshold
above the RSRP makes Msg1 repetition applicable and is one of its numbers. -/
@[req "REQ-38321-5.1.1-063" "REQ-38321-5.1.1-064" "REQ-38321-5.1.1-065"]
theorem msg1Rep_mixed_sbfdSingle_includes (f : RepFacts) (x : Nat) (t : Int)
    (hc : f.cfraProvided = false) (hl : f.ltmCeCfra = false) (hm : f.msg1Mixed = true)
    (hs : f.sbfdSingle = true) (hx : x ∈ [8, 4, 2]) (hb : x ∈ f.bwpRepNumbers)
    (ht : ((f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x)) = some t) (h : f.rsrp < t) :
    (msg1RepDecision f .second).applicable = true ∧ x ∈ (msg1RepDecision f .second).numbers := by
  have e : msg1RepMixed f .second = msg1RepMixedSbfdSingle f := by simp [msg1RepMixed, hs]
  rw [msg1RepDecision_mixed f .second hc hl hm, e]
  have hq : x ∈ (msg1RepMixedSbfdSingle f).numbers := List.mem_filter.2 ⟨hx, by simp only [ht, hb, h, decide_true, Bool.and_self]⟩
  exact ⟨congrArg (!·) (isEmpty_false_of_mem hq), hq⟩

/-- Mixed BWP, second PRACH occasions with `sbfd-RACH-SingleConfig`: when no configured threshold is above the RSRP, Msg1
repetition is not applicable. -/
@[req "REQ-38321-5.1.1-066"]
theorem msg1Rep_mixed_sbfdSingle_none (f : RepFacts)
    (hc : f.cfraProvided = false) (hl : f.ltmCeCfra = false) (hm : f.msg1Mixed = true)
    (hs : f.sbfdSingle = true)
    (hno : ∀ x ∈ [8, 4, 2], ∀ t, ((f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x)) = some t → t ≤ f.rsrp) :
    (msg1RepDecision f .second).applicable = false := by
  have e : msg1RepMixed f .second = msg1RepMixedSbfdSingle f := by simp [msg1RepMixed, hs]
  rw [msg1RepDecision_mixed f .second hc hl hm, e]
  have hq : (msg1RepMixedSbfdSingle f).numbers = [] := by
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    have := hno y hy
    cases hg : ((f.sbfdThr.get y).orElse (fun _ => f.rsrpThr.get y)) with
    | none => simp [*]
    | some t => simp [*, Int.not_lt.2 (this t hg)]
  exact congrArg (fun l => !l.isEmpty) hq

/-- Mixed BWP, second PRACH occasions with `sbfd-RACH-DualConfig`: a number with a set in the BWP and a threshold
above the RSRP makes Msg1 repetition applicable and is one of its numbers. -/
@[req "REQ-38321-5.1.1-067" "REQ-38321-5.1.1-068" "REQ-38321-5.1.1-069"]
theorem msg1Rep_mixed_sbfdDual_includes (f : RepFacts) (x : Nat) (t : Int)
    (hc : f.cfraProvided = false) (hl : f.ltmCeCfra = false) (hm : f.msg1Mixed = true)
    (hs : f.sbfdSingle = false) (hu : f.sbfdDual = true) (hx : x ∈ [8, 4, 2]) (hb : x ∈ f.bwpRepNumbers)
    (ht : (f.sbfdThr.get x) = some t) (h : f.rsrp < t) :
    (msg1RepDecision f .second).applicable = true ∧ x ∈ (msg1RepDecision f .second).numbers := by
  have e : msg1RepMixed f .second = msg1RepMixedSbfdDual f := by simp [msg1RepMixed, hs, hu]
  rw [msg1RepDecision_mixed f .second hc hl hm, e]
  have hq : x ∈ (msg1RepMixedSbfdDual f).numbers := List.mem_filter.2 ⟨hx, by simp only [ht, hb, h, decide_true, Bool.and_self]⟩
  exact ⟨congrArg (!·) (isEmpty_false_of_mem hq), hq⟩

/-- Mixed BWP, second PRACH occasions with `sbfd-RACH-DualConfig`: when no configured threshold is above the RSRP, Msg1
repetition is not applicable. -/
@[req "REQ-38321-5.1.1-070"]
theorem msg1Rep_mixed_sbfdDual_none (f : RepFacts)
    (hc : f.cfraProvided = false) (hl : f.ltmCeCfra = false) (hm : f.msg1Mixed = true)
    (hs : f.sbfdSingle = false) (hu : f.sbfdDual = true)
    (hno : ∀ x ∈ [8, 4, 2], ∀ t, (f.sbfdThr.get x) = some t → t ≤ f.rsrp) :
    (msg1RepDecision f .second).applicable = false := by
  have e : msg1RepMixed f .second = msg1RepMixedSbfdDual f := by simp [msg1RepMixed, hs, hu]
  rw [msg1RepDecision_mixed f .second hc hl hm, e]
  have hq : (msg1RepMixedSbfdDual f).numbers = [] := by
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    have := hno y hy
    cases hg : (f.sbfdThr.get y) with
    | none => simp [*]
    | some t => simp [*, Int.not_lt.2 (this t hg)]
  exact congrArg (fun l => !l.isEmpty) hq

/-- Mixed BWP, neither second-occasion SBFD mode: a number with a set in the BWP and a threshold
above the RSRP makes Msg1 repetition applicable and is one of its numbers. -/
@[req "REQ-38321-5.1.1-071" "REQ-38321-5.1.1-072" "REQ-38321-5.1.1-073"]
theorem msg1Rep_mixed_plain_includes (f : RepFacts) (x : Nat) (t : Int)
    (hc : f.cfraProvided = false) (hl : f.ltmCeCfra = false) (hm : f.msg1Mixed = true)
    (ro : RoType) (hs : (ro == .second && f.sbfdSingle) = false)
    (hu : (ro == .second && f.sbfdDual) = false) (hx : x ∈ [8, 4, 2]) (hb : x ∈ f.bwpRepNumbers)
    (ht : (f.rsrpThr.get x) = some t) (h : f.rsrp < t) :
    (msg1RepDecision f ro).applicable = true ∧ x ∈ (msg1RepDecision f ro).numbers := by
  have e : msg1RepMixed f ro = msg1RepMixedPlain f := by simp [msg1RepMixed, hs, hu]
  rw [msg1RepDecision_mixed f ro hc hl hm, e]
  have hq : x ∈ (msg1RepMixedPlain f).numbers := List.mem_filter.2 ⟨hx, by simp only [ht, hb, h, decide_true, Bool.and_self]⟩
  exact ⟨congrArg (!·) (isEmpty_false_of_mem hq), hq⟩

/-- Mixed BWP, neither second-occasion SBFD mode: when no configured threshold is above the RSRP, Msg1
repetition is not applicable. -/
@[req "REQ-38321-5.1.1-074"]
theorem msg1Rep_mixed_plain_none (f : RepFacts)
    (hc : f.cfraProvided = false) (hl : f.ltmCeCfra = false) (hm : f.msg1Mixed = true)
    (ro : RoType) (hs : (ro == .second && f.sbfdSingle) = false)
    (hu : (ro == .second && f.sbfdDual) = false)
    (hno : ∀ x ∈ [8, 4, 2], ∀ t, (f.rsrpThr.get x) = some t → t ≤ f.rsrp) :
    (msg1RepDecision f ro).applicable = false := by
  have e : msg1RepMixed f ro = msg1RepMixedPlain f := by simp [msg1RepMixed, hs, hu]
  rw [msg1RepDecision_mixed f ro hc hl hm, e]
  have hq : (msg1RepMixedPlain f).numbers = [] := by
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    have := hno y hy
    cases hg : (f.rsrpThr.get y) with
    | none => simp [*]
    | some t => simp [*, Int.not_lt.2 (this t hg)]
  exact congrArg (fun l => !l.isEmpty) hq

/-- A BWP with only sets with `msg1-Repetitions`: Msg1 repetition is applicable. -/
@[req "REQ-38321-5.1.1-075"]
theorem msg1Rep_only_applicable (f : RepFacts) (ro : RoType)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true) :
    (msg1RepDecision f ro).applicable = true := by
  rw [msg1RepDecision_only f ro hn hd hm ho]
  exact msg1RepOnly_applicable f ro

/-- Only-repetition BWP, second PRACH occasions with `sbfd-RACH-SingleConfig`: a number whose threshold is configured
and above the RSRP is one of the applicable numbers. -/
@[req "REQ-38321-5.1.1-076" "REQ-38321-5.1.1-077" "REQ-38321-5.1.1-078"]
theorem msg1Rep_only_sbfdSingle_includes (f : RepFacts) (x : Nat) (t : Int)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (hs : f.sbfdSingle = true) (hx : x ∈ [8, 4, 2])
    (ht : ((f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x)) = some t) (h : f.rsrp < t) :
    x ∈ (msg1RepDecision f .second).numbers := by
  have e : msg1RepOnly f .second = msg1RepOnlySbfdSingle f := by simp [msg1RepOnly, hs]
  rw [msg1RepDecision_only f .second hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => ((f.sbfdThr.get y).orElse (fun _ => f.rsrpThr.get y)).isSome) = true :=
    List.any_eq_true.2 ⟨x, hx, by simp only [ht, Option.isSome_some]⟩
  have hq : x ∈ msg1RepOnlySbfdSingleThr f := by
    have hf : x ∈ [8, 4, 2].filter (fun y =>
        match ((f.sbfdThr.get y).orElse (fun _ => f.rsrpThr.get y)) with
        | some t => decide (f.rsrp < t)
        | none => false) := List.mem_filter.2 ⟨hx, by simp only [ht, h, decide_true]⟩
    unfold msg1RepOnlySbfdSingleThr
    simp only [isEmpty_false_of_mem hf]
    exact hf
  simpa only [msg1RepOnlySbfdSingle, hany, ite_true] using hq

/-- Only-repetition BWP, second PRACH occasions with `sbfd-RACH-SingleConfig`: thresholds are configured but none is above
the RSRP, so the number is the lowest one configured for the BWP. -/
@[req "REQ-38321-5.1.1-079"]
theorem msg1Rep_only_sbfdSingle_lowest (f : RepFacts) (x : Nat) (t : Int)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (hs : f.sbfdSingle = true) (hx : x ∈ [8, 4, 2])
    (ht : ((f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x)) = some t)
    (hno : ∀ y ∈ [8, 4, 2], ∀ u, ((f.sbfdThr.get y).orElse (fun _ => f.rsrpThr.get y)) = some u → u ≤ f.rsrp) :
    (msg1RepDecision f .second).numbers = [listMin f.bwpRepNumbers] := by
  have e : msg1RepOnly f .second = msg1RepOnlySbfdSingle f := by simp [msg1RepOnly, hs]
  rw [msg1RepDecision_only f .second hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => ((f.sbfdThr.get y).orElse (fun _ => f.rsrpThr.get y)).isSome) = true :=
    List.any_eq_true.2 ⟨x, hx, by simp only [ht, Option.isSome_some]⟩
  have hf : [8, 4, 2].filter (fun y =>
      match ((f.sbfdThr.get y).orElse (fun _ => f.rsrpThr.get y)) with
      | some u => decide (f.rsrp < u)
      | none => false) = [] := by
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    have := hno y hy
    cases hg : ((f.sbfdThr.get y).orElse (fun _ => f.rsrpThr.get y)) with
    | none => simp [*]
    | some u => simp [*, Int.not_lt.2 (this u hg)]
  simp only [msg1RepOnlySbfdSingle, hany, ite_true, msg1RepOnlySbfdSingleThr, hf, List.isEmpty_nil]

/-- Only-repetition BWP, second PRACH occasions with `sbfd-RACH-SingleConfig`: without any threshold the number is the one
configured for the BWP. -/
@[req "REQ-38321-5.1.1-080"]
theorem msg1Rep_only_sbfdSingle_unconfigured (f : RepFacts)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (hs : f.sbfdSingle = true)
    (hno : ∀ x ∈ [8, 4, 2], ((f.sbfdThr.get x).orElse (fun _ => f.rsrpThr.get x)) = none) :
    (msg1RepDecision f .second).numbers = f.bwpRepNumbers.take 1 := by
  have e : msg1RepOnly f .second = msg1RepOnlySbfdSingle f := by simp [msg1RepOnly, hs]
  rw [msg1RepDecision_only f .second hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => ((f.sbfdThr.get y).orElse (fun _ => f.rsrpThr.get y)).isSome) = false :=
    List.any_eq_false.2 fun y hy => by
      simp only [hno y hy, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
  simp only [msg1RepOnlySbfdSingle, hany, Bool.false_eq_true, ite_false]

/-- Only-repetition BWP, second PRACH occasions with `sbfd-RACH-DualConfig`: a number whose threshold is configured
and above the RSRP is one of the applicable numbers. -/
@[req "REQ-38321-5.1.1-081" "REQ-38321-5.1.1-082" "REQ-38321-5.1.1-083"]
theorem msg1Rep_only_sbfdDual_includes (f : RepFacts) (x : Nat) (t : Int)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (hs : f.sbfdSingle = false) (hu : f.sbfdDual = true) (hx : x ∈ [8, 4, 2])
    (ht : (f.sbfdThr.get x) = some t) (h : f.rsrp < t) :
    x ∈ (msg1RepDecision f .second).numbers := by
  have e : msg1RepOnly f .second = msg1RepOnlySbfdDual f := by simp [msg1RepOnly, hs, hu]
  rw [msg1RepDecision_only f .second hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => (f.sbfdThr.get y).isSome) = true :=
    List.any_eq_true.2 ⟨x, hx, by simp only [ht, Option.isSome_some]⟩
  have hq : x ∈ msg1RepOnlySbfdDualThr f := by
    have hf : x ∈ [8, 4, 2].filter (fun y =>
        match (f.sbfdThr.get y) with
        | some t => decide (f.rsrp < t)
        | none => false) := List.mem_filter.2 ⟨hx, by simp only [ht, h, decide_true]⟩
    unfold msg1RepOnlySbfdDualThr
    simp only [isEmpty_false_of_mem hf]
    exact hf
  simpa only [msg1RepOnlySbfdDual, hany, ite_true] using hq

/-- Only-repetition BWP, second PRACH occasions with `sbfd-RACH-DualConfig`: thresholds are configured but none is above
the RSRP, so the number is the lowest one configured for the BWP. -/
@[req "REQ-38321-5.1.1-084"]
theorem msg1Rep_only_sbfdDual_lowest (f : RepFacts) (x : Nat) (t : Int)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (hs : f.sbfdSingle = false) (hu : f.sbfdDual = true) (hx : x ∈ [8, 4, 2])
    (ht : (f.sbfdThr.get x) = some t)
    (hno : ∀ y ∈ [8, 4, 2], ∀ u, (f.sbfdThr.get y) = some u → u ≤ f.rsrp) :
    (msg1RepDecision f .second).numbers = [listMin f.bwpRepNumbers] := by
  have e : msg1RepOnly f .second = msg1RepOnlySbfdDual f := by simp [msg1RepOnly, hs, hu]
  rw [msg1RepDecision_only f .second hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => (f.sbfdThr.get y).isSome) = true :=
    List.any_eq_true.2 ⟨x, hx, by simp only [ht, Option.isSome_some]⟩
  have hf : [8, 4, 2].filter (fun y =>
      match (f.sbfdThr.get y) with
      | some u => decide (f.rsrp < u)
      | none => false) = [] := by
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    have := hno y hy
    cases hg : (f.sbfdThr.get y) with
    | none => simp [*]
    | some u => simp [*, Int.not_lt.2 (this u hg)]
  simp only [msg1RepOnlySbfdDual, hany, ite_true, msg1RepOnlySbfdDualThr, hf, List.isEmpty_nil]

/-- Only-repetition BWP, second PRACH occasions with `sbfd-RACH-DualConfig`: without any threshold the number is the one
configured for the BWP. -/
@[req "REQ-38321-5.1.1-085"]
theorem msg1Rep_only_sbfdDual_unconfigured (f : RepFacts)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (hs : f.sbfdSingle = false) (hu : f.sbfdDual = true)
    (hno : ∀ x ∈ [8, 4, 2], (f.sbfdThr.get x) = none) :
    (msg1RepDecision f .second).numbers = f.bwpRepNumbers.take 1 := by
  have e : msg1RepOnly f .second = msg1RepOnlySbfdDual f := by simp [msg1RepOnly, hs, hu]
  rw [msg1RepDecision_only f .second hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => (f.sbfdThr.get y).isSome) = false :=
    List.any_eq_false.2 fun y hy => by
      simp only [hno y hy, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
  simp only [msg1RepOnlySbfdDual, hany, Bool.false_eq_true, ite_false]

/-- Only-repetition BWP, neither second-occasion SBFD mode: a number whose threshold is configured
and above the RSRP is one of the applicable numbers. -/
@[req "REQ-38321-5.1.1-086" "REQ-38321-5.1.1-087" "REQ-38321-5.1.1-088"]
theorem msg1Rep_only_plain_includes (f : RepFacts) (x : Nat) (t : Int)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (ro : RoType) (hs : (ro == .second && f.sbfdSingle) = false)
    (hu : (ro == .second && f.sbfdDual) = false) (hx : x ∈ [8, 4, 2])
    (ht : (f.rsrpThr.get x) = some t) (h : f.rsrp < t) :
    x ∈ (msg1RepDecision f ro).numbers := by
  have e : msg1RepOnly f ro = msg1RepOnlyPlain f := by simp [msg1RepOnly, hs, hu]
  rw [msg1RepDecision_only f ro hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => (f.rsrpThr.get y).isSome) = true :=
    List.any_eq_true.2 ⟨x, hx, by simp only [ht, Option.isSome_some]⟩
  have hq : x ∈ msg1RepOnlyPlainThr f := by
    have hf : x ∈ [8, 4, 2].filter (fun y =>
        match (f.rsrpThr.get y) with
        | some t => decide (f.rsrp < t)
        | none => false) := List.mem_filter.2 ⟨hx, by simp only [ht, h, decide_true]⟩
    unfold msg1RepOnlyPlainThr
    simp only [isEmpty_false_of_mem hf]
    exact hf
  simpa only [msg1RepOnlyPlain, hany, ite_true] using hq

/-- Only-repetition BWP, neither second-occasion SBFD mode: thresholds are configured but none is above
the RSRP, so the number is the lowest one configured for the BWP. -/
@[req "REQ-38321-5.1.1-089"]
theorem msg1Rep_only_plain_lowest (f : RepFacts) (x : Nat) (t : Int)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (ro : RoType) (hs : (ro == .second && f.sbfdSingle) = false)
    (hu : (ro == .second && f.sbfdDual) = false) (hx : x ∈ [8, 4, 2])
    (ht : (f.rsrpThr.get x) = some t)
    (hno : ∀ y ∈ [8, 4, 2], ∀ u, (f.rsrpThr.get y) = some u → u ≤ f.rsrp) :
    (msg1RepDecision f ro).numbers = [listMin f.bwpRepNumbers] := by
  have e : msg1RepOnly f ro = msg1RepOnlyPlain f := by simp [msg1RepOnly, hs, hu]
  rw [msg1RepDecision_only f ro hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => (f.rsrpThr.get y).isSome) = true :=
    List.any_eq_true.2 ⟨x, hx, by simp only [ht, Option.isSome_some]⟩
  have hf : [8, 4, 2].filter (fun y =>
      match (f.rsrpThr.get y) with
      | some u => decide (f.rsrp < u)
      | none => false) = [] := by
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    have := hno y hy
    cases hg : (f.rsrpThr.get y) with
    | none => simp [*]
    | some u => simp [*, Int.not_lt.2 (this u hg)]
  simp only [msg1RepOnlyPlain, hany, ite_true, msg1RepOnlyPlainThr, hf, List.isEmpty_nil]

/-- Only-repetition BWP, neither second-occasion SBFD mode: without any threshold the number is the one
configured for the BWP. -/
@[req "REQ-38321-5.1.1-090"]
theorem msg1Rep_only_plain_unconfigured (f : RepFacts)
    (hn : (f.ltmCeCfra && f.ltmCeRepNum != 0) = false)
    (hd : (f.cfraProvided && f.dedicatedRepNum.isSome) = false)
    (hm : f.msg1Mixed = false) (ho : f.msg1Only = true)
    (ro : RoType) (hs : (ro == .second && f.sbfdSingle) = false)
    (hu : (ro == .second && f.sbfdDual) = false)
    (hno : ∀ x ∈ [8, 4, 2], (f.rsrpThr.get x) = none) :
    (msg1RepDecision f ro).numbers = f.bwpRepNumbers.take 1 := by
  have e : msg1RepOnly f ro = msg1RepOnlyPlain f := by simp [msg1RepOnly, hs, hu]
  rw [msg1RepDecision_only f ro hn hd hm ho, e]
  have hany : [8, 4, 2].any (fun y => (f.rsrpThr.get y).isSome) = false :=
    List.any_eq_false.2 fun y hy => by
      simp only [hno y hy, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
  simp only [msg1RepOnlyPlain, hany, Bool.false_eq_true, ite_false]

/-! ## `rach-ConfigAdapt` and availability of sets (clauses 5.1.1b, 5.1.1c) -/

/-- The features applicable to the procedure and the repetition decisions, as
clause 5.1.1c uses them. -/
structure RaFeatureCtx where
  eRedCap : Bool := false
  redCap : Bool := false
  sdt : Bool := false
  nsagIds : List Nat := []
  msg3 : Bool := false
  msg1 : Msg1Rep := {}
  deriving Repr, DecidableEq, Inhabited

/-- The features a set is associated with: none when no `FeatureCombination` is
configured; otherwise those of its indications (clause 5.1.1c). -/
@[req "REQ-38321-5.1.1-101"]
def RaSet.features (s : RaSet) : List RaFeature :=
  match s.featureCombination with
  | none => []
  | some _ =>
    (if s.eRedCap then [RaFeature.eRedCap] else []) ++ (if s.redCap then [.redCap] else []) ++
    (if s.smallData then [.sdt] else []) ++ (if s.nsagList.isEmpty then [] else [.slicing]) ++
    (if s.msg3Repetitions then [.msg3Repetition] else []) ++
    (if s.msg1Repetitions then [.msg1Repetition] else [])

/-- Device-type and small-data availability checks for a set of Random Access resources:
`eRedCap`, `redCap`, and `smallData` (RA-SDT) (clause 5.1.1c). -/
@[req "REQ-38321-5.1.1-095" "REQ-38321-5.1.1-096"]
def RaSet.availableDeviceFeatures (c : RaFeatureCtx) (s : RaSet) : Bool :=
  (!s.eRedCap || c.eRedCap) && (!s.redCap || c.redCap) && (!s.smallData || c.sdt)

/-- A set configured with `smallData` is available only to a Random Access procedure triggered
for RA-SDT by MO-SDT (clause 5.1.1c). -/
@[req "REQ-38321-5.1.1-097"]
def RaSet.smallDataAvailable (s : RaSet) (triggeredForRaSdtByMoSdt : Bool) : Bool :=
  !s.smallData || triggeredForRaSdtByMoSdt

/-- A set available for the device features is available for small data. -/
theorem RaSet.availableDeviceFeatures_smallData (c : RaFeatureCtx) (s : RaSet)
    (h : RaSet.availableDeviceFeatures c s = true) : s.smallDataAvailable c.sdt = true := by
  simp only [RaSet.availableDeviceFeatures, Bool.and_eq_true] at h
  exact h.2

/-- Slicing and repetition availability checks for a set of Random Access resources:
`NSAG-List`, `msg3-Repetitions`, and `msg1-Repetitions` (clause 5.1.1c). -/
@[req "REQ-38321-5.1.1-098" "REQ-38321-5.1.1-099" "REQ-38321-5.1.1-100"]
def RaSet.availableSliceAndRep (c : RaFeatureCtx) (s : RaSet) : Bool :=
  (s.nsagList.isEmpty || s.nsagList.any (· ∈ c.nsagIds)) &&
  (!s.msg3Repetitions || c.msg3) &&
  (!s.msg1Repetitions ||
    (c.msg1.applicable &&
      (match s.msg1RepNum with
       | some n => decide (n ∈ c.msg1.numbers)
       | none => false)))

/-- Availability of a set of Random Access resources (clause 5.1.1c): a set
with `eRedCap`, `redCap`, `smallData`, an `NSAG-List`, `msg3-Repetitions` or
`msg1-Repetitions` is not available when the corresponding feature is not
applicable (for `NSAG-List`, unless triggered for one of its NSAG-IDs; for
`msg1-Repetitions`, also when none of the applicable Msg1 repetition numbers
is the set's). -/
def RaSet.available (c : RaFeatureCtx) (s : RaSet) : Bool :=
  s.availableDeviceFeatures c && s.availableSliceAndRep c

/-- The available sets among the configured ones. -/
def availableSets (c : RaFeatureCtx) (sets : List RaSet) : List RaSet := sets.filter (·.available c)

/-- A set that is eRedCap-only is not available to a procedure for which
eRedCap is not applicable. -/
theorem RaSet.not_available_eRedCap (c : RaFeatureCtx) (s : RaSet) (hs : s.eRedCap = true)
    (hc : c.eRedCap = false) : s.available c = false := by
  simp [RaSet.available, RaSet.availableDeviceFeatures, hs, hc]

/-- A set without `FeatureCombination` is associated with no feature. -/
theorem RaSet.features_none (s : RaSet) (h : s.featureCombination = none) : s.features = [] := by
  simp [RaSet.features, h]

/-! ## Feature prioritization (clause 5.1.1d) -/

/-- The repetition number of a set (0 when it has none). -/
def RaSet.repNum (s : RaSet) : Nat := s.msg1RepNum.getD 0

/-- The set with the highest Msg1 repetition number (the first one on a tie). -/
def highestRep (l : List RaSet) : Option RaSet :=
  l.foldl (fun acc s => match acc with
    | none => some s
    | some a => if a.repNum < s.repNum then some s else acc) none

/-- The set with the lowest Msg1 repetition number (the first one on a tie). -/
def lowestRep (l : List RaSet) : Option RaSet :=
  l.foldl (fun acc s => match acc with
    | none => some s
    | some a => if s.repNum < a.repNum then some s else acc) none

/-- Whether all sets have a Msg1 repetition indication and the same
`featureCombination`. -/
def allRepSameCombination (l : List RaSet) : Bool :=
  match l with
  | [] => true
  | s :: r => l.all (·.msg1Repetitions) && r.all (·.featureCombination == s.featureCombination)

/-- Identify the candidate sets configured with feature `f` (clause 5.1.1d). -/
def identifyByFeature (f : RaFeature) (cands : List RaSet) : List RaSet :=
  cands.filter (fun s => decide (f ∈ s.features))

/-- Resolution step for feature prioritization: a single identified set is selected; several
sets with Msg1 repetition and identical feature combination pick the highest repetition number;
otherwise recurse on the identified sets (or on the previous candidates when none matched)
(clause 5.1.1d). -/
@[req "REQ-38321-5.1.1-104" "REQ-38321-5.1.1-105"]
def selectByPriorityStep (f : RaFeature) (cands : List RaSet)
    (cont : List RaSet → Option RaSet) : Option RaSet :=
  match identifyByFeature f cands with
  | [s] => some s
  | [] => cont cands
  | ident => if allRepSameCombination ident then highestRep ident else cont ident

/-- Selection by feature priority (clause 5.1.1d). `remaining` are the
applicable features ordered by decreasing priority and not yet considered; the
candidates are the available sets. The highest-priority remaining feature
identifies the candidate sets configured with it: a single one is selected; if
there are several and all have a Msg1 repetition indication and the same
feature combination, the one with the highest Msg1 repetition number is
selected, else the procedure is repeated on the identified sets with the
remaining features; if none is identified it is repeated on the previous
candidates. When all features are considered without a decision the first
remaining candidate is used (the specification does not say; see AMB-9612). -/
@[req "REQ-38321-5.1.1-106" "REQ-38321-5.1.1-107"]
def selectByPriority : List RaFeature → List RaSet → Option RaSet
  | [], cands => cands.head?
  | f :: rest, cands => selectByPriorityStep f cands (selectByPriority rest)

/-- The applicable features ordered by `featurePriorities` (highest first);
applicable features without a priority are not considered. -/
def orderedFeatures (prio applicable : List RaFeature) : List RaFeature :=
  prio.filter (· ∈ applicable)

/-- The available sets configured with the feature that has the highest priority assigned in
`featurePriorities` (highest first) among all the features applicable to the procedure. -/
@[req "REQ-38321-5.1.1-103"]
def identifyHighestPriority (featurePriorities applicable : List RaFeature)
    (available : List RaSet) : List RaSet :=
  match orderedFeatures featurePriorities applicable with
  | [] => []
  | top :: _ => identifyByFeature top available

/-- When a single set is identified, the selection by priority selects it. -/
theorem selectByPriority_identified (featurePriorities applicable : List RaFeature)
    (available : List RaSet) (s : RaSet)
    (h : identifyHighestPriority featurePriorities applicable available = [s]) :
    selectByPriority (orderedFeatures featurePriorities applicable) available = some s := by
  unfold identifyHighestPriority at h
  split at h
  · cases h
  · rename_i top rest ho
    simp [ho, selectByPriority, selectByPriorityStep, h]

/-- A single identified set is selected. -/
theorem selectByPriority_single (f : RaFeature) (rest : List RaFeature) (cands : List RaSet)
    (s : RaSet) (h : cands.filter (fun s => decide (f ∈ s.features)) = [s]) :
    selectByPriority (f :: rest) cands = some s := by
  simp [selectByPriority, selectByPriorityStep, identifyByFeature, h]

/-! ## Selection of the set of Random Access resources (clause 5.1.1b) -/

/-- Whether two feature lists hold the same features. -/
def sameFeatures (a b : List RaFeature) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- The first available set that is associated with no feature. -/
def noFeatureSet (avail : List RaSet) : Option RaSet := avail.find? (·.features.isEmpty)

/-- The first available set configured only with the given features (and with
the given Msg1 repetition number, when one is given). -/
def onlyFeatures (fs : List RaFeature) (num : Option Nat) (avail : List RaSet) : Option RaSet :=
  avail.find? fun s => sameFeatures s.features fs && (num.isNone || s.msg1RepNum == num)

/-- Set selection when contention-free resources were provided (by PDCCH order,
by the LTM Cell Switch Command MAC CE, in `rach-ConfigDedicated` or in the
BeamFailureRecoveryConfig): with RedCap the RedCap-only set, else the set
without feature; with eRedCap the eRedCap-only, then the RedCap-only set, else
the set without feature; without either the set without feature. When a Msg1
repetition number is indicated, the set only configured with the (e)RedCap
and Msg1 repetition indications and that number. -/
def cfraSet (avail : List RaSet) (redCap eRedCap : Bool) (rep : Option Nat) : Option RaSet :=
  let nf := noFeatureSet avail
  if redCap then
    match rep with
    | some n => onlyFeatures [.redCap, .msg1Repetition] (some n) avail
    | none => (onlyFeatures [.redCap] none avail).orElse fun _ => nf
  else if eRedCap then
    match rep with
    | some n => onlyFeatures [.eRedCap, .msg1Repetition] (some n) avail
    | none =>
      (onlyFeatures [.eRedCap] none avail).orElse fun _ =>
        (onlyFeatures [.redCap] none avail).orElse fun _ => nf
  else
    match rep with
    | some n => onlyFeatures [.msg1Repetition] (some n) avail
    | none => nf

/-- Set selection for SI request resources: with Msg1 repetition resources the
RedCap, eRedCap or plain repetition set of the indicated number (the RedCap
ones only when the BWP is `initialUplinkBWP-RedCap`), else the set without
feature. -/
def siSet (avail : List RaSet) (repNum : Option Nat) (redCapBwp redCap eRedCap : Bool) :
    Option RaSet :=
  match repNum with
  | none => noFeatureSet avail
  | some n =>
    if redCapBwp then
      if redCap then onlyFeatures [.redCap, .msg1Repetition] (some n) avail
      else if eRedCap then
        (onlyFeatures [.redCap, .msg1Repetition] (some n) avail).orElse fun _ =>
          onlyFeatures [.eRedCap, .msg1Repetition] (some n) avail
      else noFeatureSet avail
    else onlyFeatures [.msg1Repetition] (some n) avail

/-- The Msg1 repetition decision of a procedure: SI request uses clause 5.1.1e,
the others clause 5.1.1b. -/
def msg1RepOf (trig : RaTrigger) (f : SetSelFacts) (ro : RoType) : Msg1Rep :=
  if trig == .siRequest then siMsg1Rep f.rep else msg1RepDecision f.rep ro

/-- The applicability context of a procedure. -/
def featureCtxOf (trig : RaTrigger) (f : SetSelFacts) (ro : RoType) : RaFeatureCtx :=
  { eRedCap := f.eRedCapApplicable, redCap := f.redCapApplicable, sdt := f.sdtApplicable,
    nsagIds := f.nsagIds, msg3 := msg3RepApplicable f.rep, msg1 := msg1RepOf trig f ro }

/-- The features applicable to a procedure. -/
def applicableFeatures (c : RaFeatureCtx) : List RaFeature :=
  (if c.eRedCap then [RaFeature.eRedCap] else []) ++ (if c.redCap then [.redCap] else []) ++
  (if c.sdt then [.sdt] else []) ++ (if c.nsagIds.isEmpty then [] else [.slicing]) ++
  (if c.msg3 then [.msg3Repetition] else []) ++ (if c.msg1.applicable then [.msg1Repetition] else [])

/-- Selection of the set of Random Access resources (clause 5.1.1b), over the
configured `sets`. Without contention-free and SI request resources and with an
applicable feature: the set without feature when no set is available for any
applicable feature; the single set indicating all applicable features; the
highest-repetition one among several such when Msg1 repetition applies; else
the priority rule of clause 5.1.1d. Otherwise by the cases of the PDCCH order
(`additionalPCI`, LTM candidate cell), contention-free resources and SI request
resources. -/
def selectSet (sets : List RaSet) (trig : RaTrigger) (i : RaInitFacts) (ro : RoType) :
    Option RaSet :=
  let f := i.setSel
  let c := featureCtxOf trig f ro
  let avail := availableSets c sets
  let byId (o : Option Nat) : Option RaSet := o.bind fun n => avail.find? (·.id == n)
  let pdcchCfra := match trig with | .pdcchOrder k => k != 0 | _ => false
  let dedicatedCfra := trig.isReconfWithSync && (i.reconfCfra4 || i.reconfCfra2)
  let cfra := pdcchCfra || i.ltmCeCfra || dedicatedCfra || (trig.isBfr && (i.bfrCfra4 || f.bfrCfra))
  let si := trig == .siRequest && i.siResources
  let app := applicableFeatures c
  if !cfra && !si && !app.isEmpty then
    let forFeature := avail.filter fun s => app.any (· ∈ s.features)
    let coverAll := avail.filter fun s => app.all (· ∈ s.features)
    if forFeature.isEmpty then noFeatureSet avail
    else match coverAll with
      | [s] => some s
      | _ :: _ :: _ => if c.msg1.applicable then highestRep coverAll
                       else selectByPriority (orderedFeatures f.featurePriorities app) avail
      | [] => selectByPriority (orderedFeatures f.featurePriorities app) avail
  else if trig matches .pdcchOrder _ && i.prachAssociationIndicator && f.additionalPciConfigured then
    byId f.additionalPciSet
  else if trig matches .ltmCandidatePdcchOrder _ _ then byId f.earlyUlSyncSet
  else if pdcchCfra then cfraSet avail f.redCapApplicable f.eRedCapApplicable none
  else if i.ltmCeCfra then
    cfraSet avail f.redCapApplicable f.eRedCapApplicable
      (if f.rep.ltmCeRepNum != 0 then some f.rep.ltmCeRepNum else none)
  else if dedicatedCfra then
    cfraSet avail f.redCapApplicable f.eRedCapApplicable f.rep.dedicatedRepNum
  else if trig.isBfr && (i.bfrCfra4 || f.bfrCfra) then
    cfraSet avail f.redCapApplicable f.eRedCapApplicable none
  else if si then siSet avail f.siRepNum f.redCapInitialUlBwp f.redCapApplicable f.eRedCapApplicable
  else noFeatureSet avail

/-! ## Switching of the RO type and of the Msg1 repetition number (clauses 5.1.4, 5.1.5) -/

/-- Candidate sets for a switch: same feature combination, providing the target
RO type, and (when the preamble is transmitted with repetitions) with the same
or a higher Msg1 repetition number than the current set. -/
def switchCandidates (cur : RaSet) (avail : List RaSet) (target : RoType) (withRep : Bool) :
    List RaSet :=
  avail.filter fun s =>
    s.featureCombination == cur.featureCombination && decide (target ∈ s.roTypes) &&
    (!withRep || decide (cur.repNum ≤ s.repNum))

/-- Result of an RO type switch. -/
structure RoSwitch where
  newRo : RoType
  newSet : RaSet
  deriving Repr, DecidableEq, Inhabited

/-- Switch of the RO type after `preambleTransMaxRO-Type` transmissions: when it
is applied, no contention-free or SI request resources were provided and the
counter equals `preambleTransMaxRO-Type + 1`, the UE moves to the other kind of
PRACH occasions if a set with the same feature combination (and the same or a
higher repetition number when repeating) is available for it. The set is the
one with the same repetition number if available, else the next higher
(clause 5.1.4 and 5.1.5). -/
def roSwitch (roMax : Option Nat) (counter : Nat) (ro : RoType) (cfraOrSi : Bool)
    (cur : RaSet) (avail : List RaSet) (withRep : Bool) : Option RoSwitch :=
  match roMax with
  | none => none
  | some m =>
    if cfraOrSi || counter != m + 1 then none
    else
      let target := match ro with | .first => RoType.second | .second => RoType.first
      let cands := switchCandidates cur avail target withRep
      let pick := if withRep then lowestRep cands else cands.head?
      pick.map fun s => { newRo := target, newSet := s }

/-- A switch always changes the RO type. -/
theorem roSwitch_changes (roMax counter ro cfraOrSi cur avail withRep sw)
    (h : roSwitch roMax counter ro cfraOrSi cur avail withRep = some sw) : sw.newRo ≠ ro := by
  unfold roSwitch at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, _, rfl⟩ := h
      cases ro <;> simp

/-- A switch never happens with contention-free or SI request resources. -/
theorem roSwitch_cfra (roMax counter ro cur avail withRep) :
    roSwitch roMax counter ro true cur avail withRep = none := by
  unfold roSwitch; split <;> simp

/-- Variable updates when switching `RO_TYPE` to 1st-RO: record the previous ramping step,
re-initialize parameters from the selected set, re-initialize ramping step and `SCALING_FACTOR_BI`,
and compute `POWER_OFFSET_RO_TYPE` under `sbfd-RACH-DualConfig` (clause 5.1.5). -/
def applyRoSwitchToFirst (cfg : RaConfig) (v : RaVars) (sw : RoSwitch) (trig : RaTrigger)
    (bfrCfgOnBwp ded : Bool) : RaVars :=
  let v1 : RaVars := { v with roType := .first, setId := some sw.newSet.id }
  let cfg' := cfg.forSet (some sw.newSet.id)
  let part := ((cfg.setParams.lookup sw.newSet.id).map (·.partition)).getD v.partition
  if cfg.sbfdDualConfigured then
    let prev := v.powerRampingStep
    let v2 := { initTypeVars cfg' v1 trig false bfrCfgOnBwp ded with partition := part }
    { v2 with previousRoTypePowerRampingStep := prev
              powerOffsetRoType :=
                ((v.powerRampingCounter : Int) - 1) * (prev - v2.powerRampingStep) }
  else { v1 with partition := part }

/-- Variable updates when switching `RO_TYPE` to 2nd-RO: record the previous ramping step,
re-initialize parameters from the selected set, re-initialize ramping step and `SCALING_FACTOR_BI`,
and compute `POWER_OFFSET_RO_TYPE` under `sbfd-RACH-DualConfig` (clause 5.1.5). -/
def applyRoSwitchToSecond (cfg : RaConfig) (v : RaVars) (sw : RoSwitch) (trig : RaTrigger)
    (bfrCfgOnBwp ded : Bool) : RaVars :=
  let v1 : RaVars := { v with roType := .second, setId := some sw.newSet.id }
  let cfg' := cfg.forSet (some sw.newSet.id)
  let part := ((cfg.setParams.lookup sw.newSet.id).map (·.partition)).getD v.partition
  if cfg.sbfdDualConfigured then
    let prev := v.powerRampingStep
    let v2 := { initTypeVars cfg' v1 trig false bfrCfgOnBwp ded with partition := part }
    { v2 with previousRoTypePowerRampingStep := prev
              powerOffsetRoType :=
                ((v.powerRampingCounter : Int) - 1) * (prev - v2.powerRampingStep) }
  else { v1 with partition := part }

/-- Variable updates of an RO type switch (clauses 5.1.5): `RO_TYPE`, the set,
and with `sbfd-RACH-DualConfig` the previous ramping step, the re-initialized
step and scaling factor from the new set's values, and
`POWER_OFFSET_RO_TYPE = (PREAMBLE_POWER_RAMPING_COUNTER - 1) x
(PREVIOUS_RO_TYPE_PREAMBLE_POWER_RAMPING_STEP - PREAMBLE_POWER_RAMPING_STEP)`. -/
def applyRoSwitch (cfg : RaConfig) (v : RaVars) (sw : RoSwitch) (trig : RaTrigger)
    (bfrCfgOnBwp ded : Bool) : RaVars :=
  match sw.newRo with
  | .first => applyRoSwitchToFirst cfg v sw trig bfrCfgOnBwp ded
  | .second => applyRoSwitchToSecond cfg v sw trig bfrCfgOnBwp ded

/-- Switch to the set with the next higher Msg1 repetition number: when the
preamble is transmitted with repetitions, no contention-free or SI request
resources were provided and the counter equals `preambleTransMax-Msg1-Repetition
+ 1` or twice that plus one, a set with the same `prach-ConfigurationIndex`, a
higher repetition number and the same feature combination is selected (the one
with the lowest such number) and the partition parameters are initialized from
it (clauses 5.1.4, 5.1.5). -/
def repSwitch (repMax : Option Nat) (counter : Nat) (cfraOrSi withRep : Bool) (cur : RaSet)
    (avail : List RaSet) : Option RaSet :=
  match repMax with
  | none => none
  | some m =>
    if cfraOrSi || !withRep || !(counter == m + 1 || counter == 2 * m + 1) then none
    else lowestRep (avail.filter fun s =>
      s.prachConfigurationIndex == cur.prachConfigurationIndex &&
      s.featureCombination == cur.featureCombination && decide (cur.repNum < s.repNum))

theorem lowestRep_mem_aux (l : List RaSet) : ∀ (acc : Option RaSet) (s : RaSet),
    l.foldl (fun acc s => match acc with
      | none => some s
      | some a => if s.repNum < a.repNum then some s else acc) acc = some s →
    s ∈ l ∨ acc = some s := by
  induction l with
  | nil => intro acc s h; exact Or.inr h
  | cons x r ih =>
    intro acc s h
    simp only [List.foldl_cons] at h
    rcases ih _ _ h with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · cases acc with
      | none => simp at h1; subst h1; exact Or.inl (List.mem_cons_self ..)
      | some a =>
        simp only at h1
        split at h1
        · simp at h1; subst h1; exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr h1

theorem lowestRep_mem (l : List RaSet) (s : RaSet) (h : lowestRep l = some s) : s ∈ l := by
  rcases lowestRep_mem_aux l none s h with h1 | h1
  · exact h1
  · simp at h1

/-- A repetition switch always raises the repetition number. -/
theorem repSwitch_higher (repMax counter cfraOrSi withRep cur avail s)
    (h : repSwitch repMax counter cfraOrSi withRep cur avail = some s) : cur.repNum < s.repNum := by
  unfold repSwitch at h
  split at h
  · cases h
  · split at h
    · cases h
    · have hm := lowestRep_mem _ _ h
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.2.2

/-! ## PRACH occasions and their masks (clauses 5.1.2, 5.1.2a, 7.4) -/

/-- A PRACH occasion as the MAC entity sees it: when it starts, which SSB or
CSI-RS it corresponds to, its kind, its index among the occasions of the SSB
(1-based, as in Table 7.4-1), its association period and the group of
consecutive occasions it belongs to (clause 8.1 of TS 38.213). -/
structure PrachOcc where
  time : Nat := 0
  ssb : Option Nat := none
  csiRs : Option Nat := none
  roType : RoType := .first
  index : Nat := 1
  assocPeriod : Nat := 0
  cluster : Nat := 0
  /-- The indices of the occasion used to compute the RNTIs. -/
  ra : RaOccasion := {}
  /-- Configured by `rach-ConfigAdapt` in `RACH-ConfigCommon` of its set. -/
  adapt : Bool := false
  /-- Its set of Random Access resources is associated with Msg1 repetition. -/
  repSet : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Table 7.4-1: the PRACH occasions of an SSB that a mask index allows. Index
0 allows all, 1 to 8 the occasion with that index, 9 every even and 10 every
odd occasion; 11 to 15 are reserved and allow none. -/
def maskAllows (maskIdx occIdx : Nat) : Bool :=
  if maskIdx == 0 then true
  else if maskIdx ≤ 8 then occIdx == maskIdx
  else if maskIdx == 9 then occIdx % 2 == 0
  else if maskIdx == 10 then occIdx % 2 == 1
  else false

/-- Where the restriction on the PRACH occasions comes from. -/
inductive OccMaskSource where
  | raSsbOccasionMaskIndex
  | ssbSharedRoMaskIndex
  | msgASsbSharedRoMaskIndex
  | sib1RaSsbOccasionMaskIndex
  | indicatedByPdcch
  | indicatedByLtmCe
  deriving Repr, DecidableEq, Inhabited

/-- The constraints on the PRACH occasion to determine (clauses 5.1.2, 5.1.2a):
the selected SSB or CSI-RS, the RO type, the mask in force (if any), the
association period for SI and SIB1 requests, and the occasions listed for a
CSI-RS in `ra-OccasionList`. -/
structure OccConstraint where
  ssb : Option Nat := none
  csiRs : Option Nat := none
  roType : RoType := .first
  mask : Option (OccMaskSource × Nat) := none
  assocPeriod : Option Nat := none
  /-- The `ra-OccasionList` restricts the candidates to these occasion
  indices of the CSI-RS (for contention-free CSI-RS resources). -/
  occasionList : Option (List Nat) := none
  deriving Repr, Inhabited

/-- Whether the restrictions permit an occasion. The mask indices
`ra-ssb-OccasionMaskIndex`, `ssb-SharedRO-MaskIndex` (clause 7.4),
`msgA-SSB-SharedRO-MaskIndex`, `sib1-RA-SSB-OccasionMaskIndex` or the index
indicated by the PDCCH or the LTM Cell Switch Command MAC CE all use Table 7.4-1. -/
@[req "REQ-38321-5.1.1-002" "REQ-38321-5.1.1-004"]
def OccConstraint.permits (c : OccConstraint) (o : PrachOcc) : Bool :=
  (c.ssb.isNone || o.ssb == c.ssb) && (c.csiRs.isNone || o.csiRs == c.csiRs) &&
  o.roType == c.roType &&
  (match c.mask with | some (_, m) => maskAllows m o.index | none => true) &&
  (match c.assocPeriod with | some p => o.assocPeriod == p | none => true) &&
  (match c.occasionList with | some l => decide (o.index ∈ l) | none => true)

/-- `ssb-SharedRO-MaskIndex` (clause 7.4): the PRACH occasions of the SSB on which the preambles
of a feature or a combination of features are allocated (the set of Random Access resources is
configured with `FeatureCombination`) and in which the MAC entity may transmit. -/
@[req "REQ-38321-5.1.1-003"]
def sharedRoPermits (set : RaSet) (ssbSharedRoMaskIndex ssb : Nat) (o : PrachOcc) : Bool :=
  set.featureCombination.isSome && o.ssb == some ssb && maskAllows ssbSharedRoMaskIndex o.index

/-- An occasion that `sharedRoPermits` allows is one the restrictions of `permits` allow. -/
theorem sharedRoPermits_permits (set : RaSet) (m ssb : Nat) (o : PrachOcc)
    (h : sharedRoPermits set m ssb o = true) :
    OccConstraint.permits
      { ssb := some ssb, roType := o.roType, mask := some (.ssbSharedRoMaskIndex, m) } o = true := by
  simp only [sharedRoPermits, Bool.and_eq_true] at h
  simp [OccConstraint.permits, h.1.2, h.2]

/-- The next available PRACH occasion (clauses 5.1.2, 5.1.2a): among the
occasions not before `now` that satisfy the constraints and that the MAC entity
accepts (`gapOk`: it may take into account measurement and MUSIM gaps), take
the earliest one's group of consecutive occasions and select one randomly with
equal probability (the index `draw`, reduced modulo the group size). -/
def nextOccasion (occs : List PrachOcc) (now : Nat) (c : OccConstraint)
    (gapOk : PrachOcc → Bool := fun _ => true) (draw : Nat := 0) : Option PrachOcc :=
  let cands := occs.filter fun o => decide (now ≤ o.time) && c.permits o && gapOk o
  match cands.foldl (fun acc o => match acc with
      | none => some o
      | some a => if o.time < a.time then some o else acc) none with
  | none => none
  | some first =>
    let group := cands.filter (·.cluster == first.cluster)
    group[draw % group.length]?

theorem nextOccasion_permits (occs : List PrachOcc) (now : Nat) (c : OccConstraint)
    (gapOk : PrachOcc → Bool) (draw : Nat) (o : PrachOcc)
    (h : nextOccasion occs now c gapOk draw = some o) : c.permits o = true := by
  have hcore : nextOccasion occs now c gapOk draw = some o := h
  unfold nextOccasion at hcore
  dsimp only at hcore
  split at hcore
  · cases hcore
  · have hm := List.mem_of_getElem? hcore
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.2.1.2

/-- A set of PRACH occasions used for Msg1 repetition: its repetition number and
its occasions. -/
structure OccSet where
  repNum : Nat
  occs : List PrachOcc
  deriving Repr, Inhabited

/-- Start time of a set of occasions (the earliest occasion). -/
def OccSet.start (s : OccSet) : Nat := (s.occs.map (·.time)).foldl min (s.occs.headD {}).time

/-- The next available set of PRACH occasions for Msg1 repetition (clause 5.1.2):
sets with the applicable repetition number whose occasions all satisfy the
constraints and the gap rule, not before `now`; the earliest start wins, and
among the sets starting then one is drawn at random. -/
def nextOccasionSet (sets : List OccSet) (now : Nat) (repNum : Nat) (c : OccConstraint)
    (gapOk : PrachOcc → Bool := fun _ => true) (draw : Nat := 0) : Option OccSet :=
  let cands := sets.filter fun s =>
    s.repNum == repNum && !s.occs.isEmpty && decide (now ≤ s.start) &&
    s.occs.all fun o => c.permits o && gapOk o
  match cands.foldl (fun acc s => match acc with
      | none => some s.start
      | some t => if s.start < t then some s.start else acc) none with
  | none => none
  | some t =>
    let group := cands.filter (·.start == t)
    group[draw % group.length]?

/-- What the physical layer tells the MAC entity about PRACH occasions when a
preamble is to be transmitted: the occasions and sets of occasions it offers
(with the current time), the random draw, the mask in force, the occasions
excluded by measurement or MUSIM gaps (by start time), the association period
of an SI or SIB1 request, the `ra-OccasionList` of a CSI-RS, and the PRACH
association indicator of a PDCCH order. -/
structure OccFacts where
  occasions : List PrachOcc := []
  occSets : List OccSet := []
  now : Nat := 0
  draw : Nat := 0
  mask : Option (OccMaskSource × Nat) := none
  gapBlocked : List Nat := []
  assocPeriod : Option Nat := none
  occasionList : Option (List Nat) := none
  prachAssocIndicator : Bool := false
  deriving Repr, Inhabited

/-- Whether the physical layer supplied a list of occasions. When it did not,
the occasion given in `RaSelFacts.occasion` is taken as the physical layer's
choice. -/
def OccFacts.supplied (o : OccFacts) : Bool := !o.occasions.isEmpty || !o.occSets.isEmpty

/-- Whether a PRACH occasion may be used as far as `rach-ConfigAdapt` is concerned (clause
5.1.1b): an occasion that a set configures by `rach-ConfigAdapt` (`p.adapt`) is not applicable
for SI request, SIB1 request, reconfiguration with sync, beam failure recovery, LTM cell switch,
a PDCCH order for an LTM candidate cell, or a PDCCH order with the PRACH association indicator
set to 1; not applicable for a set associated with Msg1 repetition (`p.repSet`) when Msg1
repetition applies; otherwise applicable. -/
@[req "REQ-38321-5.1.1-091" "REQ-38321-5.1.1-092" "REQ-38321-5.1.1-093"]
def adaptOccasionsApplicable (trig : RaTrigger) (prachAssociationIndicator : Bool)
    (msg1RepApplicable : Bool) (p : PrachOcc) : Bool :=
  let excluded :=
    match trig with
    | .siRequest | .sib1Request | .reconfWithSync | .dapsHandover | .spCellBfr | .bfrBothSets
    | .sdtBfr | .ltmCellSwitch | .ltmCandidatePdcchOrder _ _ => true
    | .pdcchOrder _ => prachAssociationIndicator
    | _ => false
  !p.adapt || (!excluded && !(msg1RepApplicable && p.repSet))

/-- Whether an occasion may be used (`adaptOccasionsApplicable`). -/
def OccFacts.usable (o : OccFacts) (trig : RaTrigger) (rep : Msg1Rep) (p : PrachOcc) : Bool :=
  adaptOccasionsApplicable trig o.prachAssocIndicator rep.applicable p

/-- The restrictions on the PRACH occasion for the selected SSB or CSI-RS (clause 5.1.2): the RO
type and the mask in force; for SI and SIB1 requests also the association period; for a CSI-RS
with contention-free resources the occasions of `ra-OccasionList`. -/
def occasionConstraint (trig : RaTrigger) (ro : RoType) (ssb csi : Option Nat) (o : OccFacts) :
    OccConstraint :=
  let si := trig == .siRequest || trig == .sib1Request
  { ssb := ssb, csiRs := if ssb.isNone then csi else none, roType := ro, mask := o.mask,
    assocPeriod := if si then o.assocPeriod else none,
    occasionList := if ssb.isNone then o.occasionList else none }

/-- The PRACH occasion to transmit on (clauses 5.1.2, 5.1.2a): with a set of
Random Access resources associated with Msg1 repetition, the first occasion of
the next available set of occasions for its repetition number; otherwise the
next available occasion. Occasions of `rach-ConfigAdapt` that are not
applicable are not candidates. `none` when no occasion is available. -/
@[req "REQ-38321-5.1.2-032" "REQ-38321-5.1.2-033" "REQ-38321-5.1.2-037"]
def chooseOccasion (trig : RaTrigger) (ro : RoType) (rep : Msg1Rep) (setRepNum : Option Nat)
    (ssb csi : Option Nat) (o : OccFacts) : Option PrachOcc :=
  let c := occasionConstraint trig ro ssb csi o
  let gapOk := fun p : PrachOcc => !(o.gapBlocked.contains p.time)
  match setRepNum with
  | some n =>
    let sets := o.occSets.filter fun s => s.occs.all (o.usable trig rep)
    (nextOccasionSet sets o.now n c gapOk o.draw).bind fun s =>
      s.occs.foldl (fun acc p => match acc with
        | none => some p
        | some a => if p.time < a.time then some p else acc) none
  | none => nextOccasion (o.occasions.filter (o.usable trig rep)) o.now c gapOk o.draw

/-- An occasion that `chooseOccasion` returns for a single occasion satisfies
the constraints, in particular it is of the selected RO type. -/
theorem chooseOccasion_roType (trig : RaTrigger) (ro : RoType) (rep : Msg1Rep)
    (ssb csi : Option Nat) (o : OccFacts) (p : PrachOcc)
    (h : chooseOccasion trig ro rep none ssb csi o = some p) : p.roType = ro := by
  unfold chooseOccasion at h
  simp only at h
  have := nextOccasion_permits _ _ _ _ _ p h
  simp only [OccConstraint.permits, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.2

private theorem nextOccasion_mem (occs : List PrachOcc) (now : Nat) (c : OccConstraint)
    (gapOk : PrachOcc → Bool) (draw : Nat) (o : PrachOcc)
    (h : nextOccasion occs now c gapOk draw = some o) : o ∈ occs := by
  have hcore : nextOccasion occs now c gapOk draw = some o := h
  unfold nextOccasion at hcore
  dsimp only at hcore
  split at hcore
  · cases hcore
  · have hm := List.mem_of_getElem? hcore
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1

/-- A selected occasion is never a `rach-ConfigAdapt` occasion that the procedure excludes. -/
theorem chooseOccasion_adapt (trig : RaTrigger) (ro : RoType) (rep : Msg1Rep)
    (ssb csi : Option Nat) (o : OccFacts) (p : PrachOcc)
    (h : chooseOccasion trig ro rep none ssb csi o = some p) :
    adaptOccasionsApplicable trig o.prachAssocIndicator rep.applicable p = true := by
  unfold chooseOccasion at h
  simp only at h
  have hm := nextOccasion_mem _ _ _ _ _ p h
  simp only [List.mem_filter] at hm
  unfold OccFacts.usable at hm
  exact hm.2

/-! ## PUSCH occasion of the MSGA payload (clause 5.1.2a) -/

/-- The PUSCH occasion of a contention-free MSGA: among the occasions of
`msgA-CFRA-PUSCH` corresponding to the PRACH slot of the selected occasion, the
one given by `msgA-PUSCH-Resource-Index` of the selected SSB. -/
def cfraPuschOccasion (f : MsgAPuschFacts) (prachSlot : Nat) : Option PuschOcc :=
  f.cfraResourceIndex.bind fun idx =>
    f.cfraOccasions.find? fun o => o.prachSlot == prachSlot && o.index == idx

/-- The PUSCH occasion of a contention-based MSGA: the one the mapping of
clause 8.1A of TS 38.213 gives for the selected preamble and PRACH slot; none
when the pair is not mapped to a valid PUSCH occasion. -/
def cbPuschOccasion (f : MsgAPuschFacts) (preamble prachSlot : Nat) : Option PuschOcc :=
  (f.cbMapping.find? fun e => e.1 == preamble && e.2.1 == prachSlot).map (·.2.2)

/-- The PUSCH configuration of the MSGA payload of the selected group: the
resources of `msgA-PUSCH-ResourceGroupA` or `msgA-PUSCH-ResourceGroupB`, which
the UE shall use for that group. -/
@[req "REQ-38321-5.1.1-005" "REQ-38321-5.1.1-006"]
def puschResourceOfGroup (f : MsgAPuschFacts) : RaGroup → Option Nat
  | .a => f.groupA
  | .b => f.groupB

/-- The UL grant and HARQ information of the MSGA payload, delivered to the HARQ
entity (clause 5.1.2a): its PUSCH occasion and the PUSCH configuration of the
group (none for contention-free resources). -/
structure MsgAGrant where
  occasion : PuschOcc
  puschConfig : Option Nat
  /-- HARQ information: HARQ process identifier 0 is used for the MSGA payload (clause 5.4.1). -/
  harqProcessId : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Determine the UL grant for the MSGA payload: with a preamble not selected
among the contention-based ones, in the CFRA PUSCH occasion (determine the grant
and its HARQ information from it); otherwise in the occasion mapped to the
preamble and PRACH occasion, using the PUSCH configuration of the selected
group; the grant is delivered only when the pair is mapped to a valid PUSCH
occasion (clause 5.1.2a). -/
@[req "REQ-38321-5.1.2-054" "REQ-38321-5.1.2-057" "REQ-38321-5.1.2-053" "REQ-38321-5.1.2-056"]
def msgAGrant (f : MsgAPuschFacts) (contentionBased : Bool) (group : RaGroup)
    (preamble prachSlot : Nat) : Option MsgAGrant :=
  if contentionBased then
    (cbPuschOccasion f preamble prachSlot).map fun o =>
      { occasion := o, puschConfig := puschResourceOfGroup f group }
  else (cfraPuschOccasion f prachSlot).map fun o => { occasion := o, puschConfig := none }

/-- A contention-based grant exists only when the preamble and PRACH occasion
are mapped to a PUSCH occasion. -/
theorem msgAGrant_cb_mapped (f : MsgAPuschFacts) (g : RaGroup) (p t : Nat)
    (h : cbPuschOccasion f p t = none) : msgAGrant f true g p t = none := by
  simp [msgAGrant, h]

/-! ## Start of the response window and of the contention resolution timer -/

/-- Which configuration a window length comes from. -/
inductive WindowConfig where
  | beamFailureRecoveryConfig
  | rachConfigCommon
  | rachConfigSib1
  deriving Repr, DecidableEq, Inhabited

/-- When a window starts, relative to the transmission of the preamble. -/
inductive WindowAnchor where
  /-- At the PDCCH occasion given by TS 38.213 (non-terrestrial network: the
  offset is applied by the physical layer). -/
  | pdcchOccasion
  /-- At the first PDCCH occasion from the end of the preamble. -/
  | firstPdcchAfterPreamble
  /-- At the PDCCH occasion from the end of all repetitions. -/
  | pdcchAfterAllRepetitions
  /-- At the first PDCCH occasion from the end of all repetitions. -/
  | firstPdcchAfterAllRepetitions
  deriving Repr, DecidableEq, Inhabited

/-- What the MAC entity monitors while a window runs. -/
inductive MonitorTarget where
  | recoverySearchSpaceCRnti
  | raRnti
  /-- A Random Access Response identified by the MSGB-RNTI, on the PDCCH of the SpCell. -/
  | spCellMsgbRnti
  /-- A Random Access Response identified by the C-RNTI, on the PDCCH of the SpCell. -/
  | spCellCRnti
  deriving Repr, DecidableEq, Inhabited

/-- The plan of a response window: where it starts, which configuration gives
its length and what to monitor (regardless of a measurement gap). -/
structure WindowPlan where
  config : WindowConfig
  anchor : WindowAnchor
  monitor : List MonitorTarget
  regardlessOfGap : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- `ra-ResponseWindow` plan for contention-free SpCell beam failure recovery: length from
`BeamFailureRecoveryConfig`, anchored at the PDCCH occasion on NTN or first PDCCH after the
preamble on TN, monitoring `recoverySearchSpaceId` for the C-RNTI (clause 5.1.4). -/
def raWindowPlanBfr (ntn : Bool) : WindowPlan :=
  { config := .beamFailureRecoveryConfig,
    anchor := if ntn then .pdcchOccasion else .firstPdcchAfterPreamble,
    monitor := [.recoverySearchSpaceCRnti] }

/-- `ra-ResponseWindow` plan for non-terrestrial networks (non-BFR-CFRA): length from
`RACH-ConfigCommon`, anchored at the PDCCH occasion after all repetitions when repeating or at
the PDCCH occasion otherwise (clause 5.1.4). -/
def raWindowPlanCommonNtn (repetitions : Bool) : WindowPlan :=
  { config := .rachConfigCommon,
    anchor := if repetitions then .pdcchAfterAllRepetitions else .pdcchOccasion,
    monitor := [.raRnti] }

/-- `ra-ResponseWindow` plan for terrestrial networks (non-BFR-CFRA): handles Msg1 repetition
end-of-repetitions anchor, `RACH-ConfigSIB1` for SIB1 requests, `RACH-ConfigCommon` otherwise,
monitoring the RA-RNTI (clause 5.1.4). -/
def raWindowPlanCommonTn (repetitions sib1 : Bool) : WindowPlan :=
  if repetitions then
    { config := .rachConfigCommon, anchor := .firstPdcchAfterAllRepetitions, monitor := [.raRnti] }
  else if sib1 then
    { config := .rachConfigSib1, anchor := .firstPdcchAfterPreamble, monitor := [.raRnti] }
  else { config := .rachConfigCommon, anchor := .firstPdcchAfterPreamble, monitor := [.raRnti] }

/-- `ra-ResponseWindow` (clause 5.1.4). For a contention-free preamble for beam
failure recovery: the window of the `BeamFailureRecoveryConfig`, at the PDCCH
occasion on a non-terrestrial network, else at the first one from the end of the
preamble, monitoring the `recoverySearchSpaceId` of the SpCell for the C-RNTI.
Otherwise the window of `RACH-ConfigCommon` (`RACH-ConfigSIB1` for a SIB1
request), monitoring the RA-RNTI: on a non-terrestrial network at the PDCCH
occasion, from the end of all repetitions when repeating; on a terrestrial
network at the first PDCCH occasion, from the end of all repetitions when
repeating. -/
@[req "REQ-38321-5.1.4-002" "REQ-38321-5.1.4-003" "REQ-38321-5.1.4-004"]
def raResponseWindowPlan (bfrCfra ntn repetitions sib1 : Bool) : WindowPlan :=
  if bfrCfra then raWindowPlanBfr ntn
  else if ntn then raWindowPlanCommonNtn repetitions
  else raWindowPlanCommonTn repetitions sib1

/-- `ra-ResponseWindow` for BFR CFRA always monitors the recovery search space for C-RNTI. -/
theorem raResponseWindowPlan_bfr_monitor (ntn rep sib1 : Bool) :
    (raResponseWindowPlan true ntn rep sib1).monitor = [.recoverySearchSpaceCRnti] := rfl

/-- Not a contention-free beam failure recovery, non-terrestrial network: the window of
`RACH-ConfigCommon` starts at the PDCCH occasion (after all repetitions when the preamble is
repeated) and the RA-RNTI is monitored. -/
@[req "REQ-38321-5.1.4-005" "REQ-38321-5.1.4-006" "REQ-38321-5.1.4-010"]
theorem raResponseWindowPlan_ntn (sib1 : Bool) :
    (raResponseWindowPlan false true true sib1).anchor = .pdcchAfterAllRepetitions ∧
    (raResponseWindowPlan false true false sib1).anchor = .pdcchOccasion ∧
    (∀ rep, (raResponseWindowPlan false true rep sib1).config = .rachConfigCommon ∧
      (raResponseWindowPlan false true rep sib1).monitor = [.raRnti]) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Not a contention-free beam failure recovery, terrestrial network: the window starts at the
first PDCCH occasion, after all repetitions when the preamble is repeated, else from
`RACH-ConfigSIB1` for a SIB1 request and from `RACH-ConfigCommon` otherwise. -/
@[req "REQ-38321-5.1.4-007" "REQ-38321-5.1.4-008" "REQ-38321-5.1.4-009" "REQ-38321-5.1.4-010"]
theorem raResponseWindowPlan_tn (sib1 : Bool) :
    (raResponseWindowPlan false false true sib1).anchor = .firstPdcchAfterAllRepetitions ∧
    (raResponseWindowPlan false false false true).config = .rachConfigSib1 ∧
    (raResponseWindowPlan false false false false).config = .rachConfigCommon ∧
    (raResponseWindowPlan false false false sib1).anchor = .firstPdcchAfterPreamble ∧
    (∀ rep, (raResponseWindowPlan false false rep sib1).monitor = [.raRnti]) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · cases sib1 <;> rfl
  · intro rep
    cases rep <;> cases sib1 <;> rfl

/-- `msgB-ResponseWindow` (clause 5.1.4a): starts at the PDCCH occasion of clause
8.2A of TS 38.213, monitoring the MSGB-RNTI, and also the C-RNTI when a C-RNTI
MAC CE was included in the MSGA. -/
def msgBWindowPlan (cRntiCeIncluded : Bool) : WindowPlan :=
  { config := .rachConfigCommon, anchor := .pdcchOccasion,
    monitor := [.spCellMsgbRnti] ++ (if cRntiCeIncluded then [.spCellCRnti] else []) }

/-- When `ra-ContentionResolutionTimer` starts: in the first symbol after the
end of Msg3 (after all repetitions with PUSCH repetition Type A), plus the
UE-gNB round trip time on a non-terrestrial network. -/
structure CrTimerPlan where
  afterAllRepetitions : Bool
  plusRtt : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Start timing of `ra-ContentionResolutionTimer` covering all four combinations of PUSCH
repetition Type A and non-terrestrial network RTT delay (clause 5.1.5). -/
def crTimerStartPlan (puschRepTypeA ntn : Bool) : CrTimerPlan :=
  { afterAllRepetitions := puschRepTypeA, plusRtt := ntn }

/-- The number of ms by which the timer start is delayed after the end of the
Msg3 transmission: the round trip time on a non-terrestrial network. -/
def CrTimerPlan.delayMs (p : CrTimerPlan) (rtt : Nat) : Nat := if p.plusRtt then rtt else 0

/-- On a non-terrestrial network, `ra-ContentionResolutionTimer` is delayed by `rtt`. -/
theorem crTimerStartPlan_ntn_delay (rep : Bool) (rtt : Nat) :
    (crTimerStartPlan rep true).delayMs rtt = rtt := rfl

end FiveGLean.TS38321
