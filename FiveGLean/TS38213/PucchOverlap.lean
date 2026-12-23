/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.PucchUci
import FiveGLean.TS38213.PucchRepetition

/-!
# TS 38.213 clause 9.2.5: overlapping PUCCH and PUSCH, timeline conditions

* Timeline conditions for multiplexing UCI of overlapping PUCCHs and PUSCHs
  (the first symbol of the earliest channel of the group must start late enough
  after the last symbol of the PDSCH / PDCCH it responds to).
* Selection of the CSI report resources (first and additional resource).
* Resource exclusion rules and the merge loop of the pseudo-code (resources
  ordered by first symbol then by decreasing duration, overlapping resources of
  the same priority index merged into a single resource).
* Final action for a resource that overlaps a PUSCH.

Time is an integer in units of `T_c` (`κ = 64`, one normal-CP symbol of
numerology `μ` lasts `(2048+144)·κ·2^{-μ}·T_c = 140288·2^{-μ}·T_c`). The
equations of the clause (`T_proc,1^mux`, `T_proc,2^mux`, ...) are absent from
the converted text (AMB-3801); the processing times are inputs expressed as a
number of symbols (`N_1 + d_{1,1}`, `N_2 + d_{2,1}`, `Z + d`, ...), taken from
TS 38.214 as the clause says.
-/

namespace FiveGLean.TS38213
open PucchUci (Fmt)

/-! ### Timeline conditions -/

/-- `T_c` units of `n` symbols of numerology `μ` (`μ ≤ 10`). -/
def symbolsTc (mu n : Nat) : Nat := n * (140288 / 2 ^ mu)

/-- Smallest SCS configuration of a list (the one the timeline uses). -/
def muMin (l : List Nat) : Nat := l.foldl min (l.headD 0)

theorem muMin_le (l : List Nat) (x : Nat) (hx : x ∈ l) : muMin l ≤ x := by
  unfold muMin
  have key : ∀ (acc : Nat) (l : List Nat), x ∈ l → l.foldl min acc ≤ x := by
    intro acc l
    induction l generalizing acc with
    | nil => intro h; cases h
    | cons a t ih =>
      intro h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · have : ∀ (acc : Nat) (t : List Nat), t.foldl min acc ≤ acc := by
          intro acc t
          induction t generalizing acc with
          | nil => exact Nat.le_refl _
          | cons b t ih2 => exact Nat.le_trans (ih2 _) (Nat.min_le_left _ _)
        exact Nat.le_trans (this _ t) (Nat.min_le_right _ _)
      · exact ih _ h
  exact key _ l hx

/-- A reference event of the timeline: the end time of the last symbol of a
PDSCH or PDCCH (in `T_c`) and the number of processing symbols required after it. -/
structure TlItem where
  refEnd : Nat
  nSym : Nat
  deriving Repr

/-- `T_proc` condition on one item: the first symbol of the earliest PUCCH/PUSCH
of the group (start time of its cyclic prefix) is not before `refEnd + T_proc`. -/
def TlItem.ok (mu firstStart : Nat) (i : TlItem) : Bool :=
  decide (i.refEnd + symbolsTc mu i.nSym ≤ firstStart)

/-- Timeline conditions of a group of overlapping PUCCHs and PUSCHs, one list
per condition of clause 9.2.5: PDSCH → HARQ-ACK, PDCCH without PDSCH → HARQ-ACK,
the DCIs scheduling overlapping PUSCHs and the DCIs with HARQ-ACK in overlapping
PUCCHs (`T_proc,2^mux`, or the CSI variant when an aperiodic CSI report is
multiplexed). All must hold. -/
structure Timeline where
  mu : Nat
  firstStart : Nat
  pdsch : List TlItem
  pdcchNoPdsch : List TlItem
  dci : List TlItem
  deriving Repr

@[req "REQ-38213-9.2.5-015" "REQ-38213-9.2.5-016" "REQ-38213-9.2.5-017"
  "REQ-38213-9.2.5-021"]
def Timeline.ok (t : Timeline) : Bool :=
  (t.pdsch ++ t.pdcchNoPdsch ++ t.dci).all (·.ok t.mu t.firstStart)

/-- When all the HARQ-ACK is for SPS PDSCH and no PUSCH is scheduled by a DCI,
only the PDSCH condition applies, with the SCS terms of the PDCCH absent. -/
@[req "REQ-38213-9.2.5-028"]
def Timeline.okSps (t : Timeline) : Bool := t.pdsch.all (·.ok t.mu t.firstStart)

/-- The UE does not expect a PUCCH/PUSCH in response to a DCI format to overlap
a channel that violates the timeline: expected iff not DCI-triggered or ok. -/
@[req "REQ-38213-9.2.5-029"]
def overlapExpected (inResponseToDci : Bool) (t : Timeline) : Bool :=
  !inResponseToDci || t.ok

/-- Starting later never breaks the timeline. -/
theorem Timeline.ok_mono (t : Timeline) (d : Nat) (h : t.ok = true) :
    ({ t with firstStart := t.firstStart + d } : Timeline).ok = true := by
  unfold Timeline.ok at *
  rw [List.all_eq_true] at *
  intro x hx
  have := h x hx
  simp only [TlItem.ok, decide_eq_true_eq] at this ⊢
  omega

/-- The SPS condition is implied by the full one. -/
theorem Timeline.okSps_of_ok (t : Timeline) (h : t.ok = true) : t.okSps = true := by
  unfold Timeline.ok at h
  unfold Timeline.okSps
  rw [List.all_eq_true] at *
  intro x hx
  exact h x (by simp [hx])

/-- A triggered aperiodic CSI report is not required to be updated when the
channel starts before the last CSI-RS/CSI-IM symbol plus `Z` processing symbols. -/
@[req "REQ-38213-9.2.5-035" "REQ-38213-9.2.5-039"]
def csiUpdateNotRequired (mu firstStart : Nat) (csiEnds : List Nat) (zSym : Nat) : Bool :=
  csiEnds.any fun e => decide (firstStart < e + symbolsTc mu zSym)

/-! ### Overlap resources -/

/-- A PUCCH resource of the slot: first symbol, duration, priority index, UCI it
carries, its format. -/
structure Res where
  first : Nat
  dur : Nat
  prio : Nat := 0
  kind : UciKind
  fmt : Fmt
  /-- for an SR: whether it is positive -/
  positive : Bool := true
  deriving Repr

/-- Two resources overlap in time. -/
def Res.overlaps (a b : Res) : Bool :=
  decide (a.first < b.first + b.dur) && decide (b.first < a.first + a.dur)

/-- Order of the set: earlier first symbol first; same first symbol: longer
duration first. -/
@[req "REQ-38213-9.2.5-051" "REQ-38213-9.2.5-052" "REQ-38213-9.2.5-053"]
def Res.before (a b : Res) : Bool :=
  decide (a.first < b.first) || (a.first == b.first && decide (b.dur ≤ a.dur))

@[req "REQ-38213-9.2.5-080" "REQ-38213-9.2.5-087" "REQ-38213-9.2.5-089" "REQ-38213-9.2.5-092"]
def sortRes (rs : List Res) : List Res := rs.mergeSort Res.before

theorem sortRes_length (rs : List Res) : (sortRes rs).length = rs.length := by
  simp [sortRes]

/-- Exclusion of a negative SR resource: it is excluded when it overlaps no
HARQ-ACK or CSI resource of the set. -/
@[req "REQ-38213-9.2.5-055"]
def srKept (rs : List Res) (r : Res) : Bool :=
  r.positive ||
    rs.any fun o => (o.kind == .harq || o.kind == .csiHigh || o.kind == .csiLow) &&
      o.overlaps r

/-- Exclusion of a CSI resource when `simultaneousHARQ-ACK-CSI` is not provided:
with HARQ-ACK on format 0 or 2, formats 2, 3 and 4 are excluded when they overlap
a HARQ-ACK resource; with HARQ-ACK on format 1, 3 or 4, formats 3 and 4 are
excluded and format 2 is excluded when it overlaps a HARQ-ACK resource. -/
@[req "REQ-38213-9.2.5-056" "REQ-38213-9.2.5-057" "REQ-38213-9.2.5-058"
  "REQ-38213-9.2.5-059"]
def csiKept (simultaneous : Bool) (rs : List Res) (r : Res) : Bool :=
  let harq := rs.filter (·.kind == .harq)
  let hasF0F2 := harq.any fun h => h.fmt == .f0 || h.fmt == .f2
  let hasF1F3F4 := harq.any fun h => h.fmt == .f1 || h.fmt == .f3 || h.fmt == .f4
  let overlapsHarq (r : Res) := harq.any (Res.overlaps r)
  if simultaneous then true
  else if hasF1F3F4 then
    !(r.fmt == .f3 || r.fmt == .f4) && !(r.fmt == .f2 && overlapsHarq r)
  else if hasF0F2 then
    !((r.fmt == .f2 || r.fmt == .f3 || r.fmt == .f4) && overlapsHarq r)
  else true

/-- Exclusion rules before the merge loop. `simultaneous` is
`simultaneousHARQ-ACK-CSI`: see `srKept` and `csiKept`. -/
def excludeRes (simultaneous : Bool) (rs : List Res) : List Res :=
  rs.filter fun r =>
    match r.kind with
    | .sr => srKept rs r
    | .csiHigh | .csiLow => csiKept simultaneous rs r
    | _ => true

/-- Resources can be merged with the head of a group when they overlap and have
the same priority index, or different priority indexes with `uci-MuxWithDiffPrio`. -/
@[req "REQ-38213-9.2.5-067" "REQ-38213-9.2.5-068"]
def canMerge (muxDiffPrio : Bool) (a b : Res) : Bool :=
  a.overlaps b && (a.prio == b.prio || muxDiffPrio)

/-- The resources that join the head `r` of a group: the run of overlapping resources of its
priority, or, with `uci-MuxWithDiffPrio`, a single resource of the other priority when it is
the first one to join (`o = 0`). -/
@[req "REQ-38213-9.2.5-065" "REQ-38213-9.2.5-066" "REQ-38213-9.2.5-069" "REQ-38213-9.2.5-070"]
def groupOf (muxDiffPrio : Bool) (r : Res) : List Res → List Res
  | [] => []
  | s :: t =>
    if s.prio == r.prio then (s :: t).takeWhile (fun x => r.overlaps x && x.prio == r.prio)
    else if canMerge muxDiffPrio r s then [s] else []

theorem groupOf_length_le (m : Bool) (r : Res) (l : List Res) :
    (groupOf m r l).length ≤ l.length := by
  cases l with
  | nil => simp [groupOf]
  | cons s t =>
    simp only [groupOf]
    split
    · exact (List.takeWhile_prefix _).length_le
    · split <;> simp

/-- A group of mixed priority is a pair: only one resource of the other priority joins. -/
theorem groupOf_mixed (m : Bool) (r s : Res) (t : List Res) (h : (s.prio == r.prio) = false) :
    (groupOf m r (s :: t)).length ≤ 1 := by
  simp only [groupOf, h, Bool.false_eq_true, ite_false]
  split <;> simp

/-- First group of the (sorted) list: a resource followed by the resources that join it.
Returns prefix, group (length ≥ 2) and suffix. -/
def firstGroup (muxDiffPrio : Bool) :
    List Res → List Res → Option (List Res × List Res × List Res)
  | _, [] => none
  | acc, r :: rest =>
    let ov := groupOf muxDiffPrio r rest
    if ov.isEmpty then firstGroup muxDiffPrio (acc ++ [r]) rest
    else some (acc, r :: ov, rest.drop ov.length)
termination_by _ l => l.length

/-- The merge loop of the pseudo-code: while some resource overlaps the next
ones, replace the group by the single resource `merge` (determined as in clauses
9.2.5.1 to 9.2.5.3 and 18, a parameter here), re-sort and start again. `fuel`
bounds the number of rounds (each merge shortens the list, so `length` suffices). -/
@[req "REQ-38213-9.2.5-054" "REQ-38213-9.2.5-072" "REQ-38213-9.2.5-073"
  "REQ-38213-9.2.5-074"]
def mergeLoop (muxDiffPrio : Bool) (merge : List Res → Res) : Nat → List Res → List Res
  | 0, rs => sortRes rs
  | fuel + 1, rs =>
    match firstGroup muxDiffPrio [] (sortRes rs) with
    | none => sortRes rs
    | some (pre, g, post) => mergeLoop muxDiffPrio merge fuel (pre ++ merge g :: post)

theorem firstGroup_length (m : Bool) (acc l pre g post : List Res)
    (h : firstGroup m acc l = some (pre, g, post)) :
    pre.length + g.length + post.length = acc.length + l.length ∧ 2 ≤ g.length := by
  induction l generalizing acc with
  | nil => simp [firstGroup] at h
  | cons r rest ih =>
    unfold firstGroup at h
    simp only at h
    split at h
    · rename_i hov
      have := ih (acc ++ [r]) h
      simp at this ⊢
      omega
    · rename_i hov
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hne : ¬ (groupOf m r rest).isEmpty = true := hov
      have hpos : 0 < (groupOf m r rest).length := by
        cases hh : groupOf m r rest with
        | nil => simp [hh] at hne
        | cons _ _ => simp
      have hle := groupOf_length_le m r rest
      simp only [List.length_cons, List.length_drop]
      omega

/-- Merging never increases the number of resources. -/
theorem mergeLoop_length_le (m : Bool) (merge : List Res → Res) (fuel : Nat) (rs : List Res) :
    (mergeLoop m merge fuel rs).length ≤ rs.length := by
  induction fuel generalizing rs with
  | zero => simp [mergeLoop, sortRes_length]
  | succ f ih =>
    simp only [mergeLoop]
    split
    · simp [sortRes_length]
    · rename_i pre g post hg
      have h := firstGroup_length m [] _ pre g post hg
      have h2 := ih (pre ++ merge g :: post)
      simp only [sortRes_length, List.length_nil] at h
      simp only [List.length_append, List.length_cons] at h2
      omega

/-! ### The `order` function -/

theorem Res.before_trans (a b c : Res) (h1 : a.before b = true) (h2 : b.before c = true) :
    a.before c = true := by
  simp only [Res.before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    at h1 h2 ⊢
  omega

theorem Res.before_total (a b : Res) : (a.before b || b.before a) = true := by
  simp only [Res.before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

/-- After `order(Q)` every resource is placed before the later ones: the passes over `k` and
`l` leave no adjacent pair to swap. -/
@[req "REQ-38213-9.2.5-088" "REQ-38213-9.2.5-090" "REQ-38213-9.2.5-091" "REQ-38213-9.2.5-099"]
theorem sortRes_sorted (rs : List Res) :
    (sortRes rs).Pairwise (fun a b => a.before b = true) :=
  List.pairwise_mergeSort Res.before_trans Res.before_total rs

/-- The swaps of `order(Q)` only permute the set. -/
@[req "REQ-38213-9.2.5-093" "REQ-38213-9.2.5-094" "REQ-38213-9.2.5-095" "REQ-38213-9.2.5-097"]
theorem sortRes_perm (rs : List Res) : (sortRes rs).Perm rs :=
  List.mergeSort_perm rs Res.before

/-! ### What the merge loop guarantees -/

theorem groupOf_prefix (m : Bool) (r : Res) (l : List Res) : (groupOf m r l).IsPrefix l := by
  cases l with
  | nil => simp [groupOf]
  | cons s t =>
    simp only [groupOf]
    split
    · exact List.takeWhile_prefix _
    · split <;> simp

/-- The first group splits the list: nothing is lost or invented. -/
theorem firstGroup_append (m : Bool) (acc l pre g post : List Res)
    (h : firstGroup m acc l = some (pre, g, post)) : pre ++ g ++ post = acc ++ l := by
  induction l generalizing acc with
  | nil => simp [firstGroup] at h
  | cons r rest ih =>
    unfold firstGroup at h
    simp only at h
    split at h
    · have := ih (acc ++ [r]) h
      simpa using this
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hp := List.prefix_iff_eq_append.1 (groupOf_prefix m r rest)
      simp [hp]

/-- When no group is left in a sorted list of one priority, no two resources overlap. -/
theorem pairwise_of_firstGroup_none (m : Bool) (p : Nat) (acc l : List Res)
    (hs : l.Pairwise fun a b => a.before b = true) (hp : ∀ x ∈ l, x.prio = p ∧ 0 < x.dur)
    (h : firstGroup m acc l = none) : l.Pairwise fun a b => a.overlaps b = false := by
  induction l generalizing acc with
  | nil => exact List.Pairwise.nil
  | cons r rest ih =>
    unfold firstGroup at h
    simp only at h
    split at h
    · rename_i hov
      rw [List.pairwise_cons] at hs ⊢
      refine ⟨?_, ih _ hs.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx)) h⟩
      intro b hb
      cases rest with
      | nil => simp at hb
      | cons s t =>
        have hr := hp r (by simp)
        have hsp := hp s (by simp)
        have hrs : r.overlaps s = false := by
          have hprio : (s.prio == r.prio) = true := by simp [hr.1, hsp.1]
          simp only [groupOf, hprio, ite_true, List.isEmpty_iff, List.takeWhile_cons,
            Bool.and_true] at hov
          cases ho : r.overlaps s with
          | false => rfl
          | true => simp [ho] at hov
        have h1 : r.before s = true := hs.1 s (by simp)
        have h2 : r.first + r.dur ≤ s.first := by
          simp only [Res.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hrs
          simp only [Res.before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
            beq_iff_eq] at h1
          have := hsp.2
          omega
        have h3 : s.first ≤ b.first := by
          rcases List.mem_cons.1 hb with rfl | hbt
          · exact Nat.le_refl _
          · have := (List.pairwise_cons.1 hs.2).1 b hbt
            simp only [Res.before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
              beq_iff_eq] at this
            omega
        simp only [Res.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
    · simp at h

/-- With enough rounds the loop ends with no group left to merge. -/
theorem mergeLoop_done (m : Bool) (merge : List Res → Res) (fuel : Nat) (rs : List Res)
    (hf : rs.length ≤ fuel) : firstGroup m [] (mergeLoop m merge fuel rs) = none := by
  induction fuel generalizing rs with
  | zero =>
    have : rs = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp [mergeLoop, sortRes, firstGroup]
  | succ f ih =>
    simp only [mergeLoop]
    split
    · assumption
    · rename_i pre g post hg
      have h := firstGroup_length m [] _ pre g post hg
      simp only [sortRes_length, List.length_nil] at h
      apply ih
      simp only [List.length_append, List.length_cons]
      omega

theorem mergeLoop_sorted (m : Bool) (merge : List Res → Res) (fuel : Nat) (rs : List Res) :
    (mergeLoop m merge fuel rs).Pairwise fun a b => a.before b = true := by
  induction fuel generalizing rs with
  | zero => simpa only [mergeLoop] using sortRes_sorted rs
  | succ f ih =>
    simp only [mergeLoop]
    split
    · exact sortRes_sorted rs
    · exact ih _

/-- What `merge` preserves on non-empty groups is preserved by the loop. -/
theorem mergeLoop_forall (m : Bool) (merge : List Res → Res) (P : Res → Prop)
    (hm : ∀ g, g ≠ [] → (∀ x ∈ g, P x) → P (merge g)) (fuel : Nat) (rs : List Res)
    (h : ∀ x ∈ rs, P x) : ∀ x ∈ mergeLoop m merge fuel rs, P x := by
  have hsort : ∀ l : List Res, (∀ x ∈ l, P x) → ∀ x ∈ sortRes l, P x :=
    fun l hl x hx => hl x ((List.mergeSort_perm l _).mem_iff.1 hx)
  induction fuel generalizing rs with
  | zero => simpa only [mergeLoop] using hsort rs h
  | succ f ih =>
    simp only [mergeLoop]
    split
    · exact hsort rs h
    · rename_i pre g post hg
      have happ := firstGroup_append m [] _ pre g post hg
      have hlen := (firstGroup_length m [] _ pre g post hg).2
      have hall : ∀ x ∈ pre ++ g ++ post, P x := by
        rw [happ, List.nil_append]; exact hsort rs h
      apply ih
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hall x (by simp [hx])
      rcases List.mem_cons.1 hx with rfl | hx
      · apply hm g
        · intro hg0; simp [hg0] at hlen
        · exact fun y hy => hall y (by simp [hy])
      · exact hall x (by simp [hx])

/-- The point of the pseudo-code: for one priority index, the PUCCH resources that the loop
leaves in a slot never overlap, whatever the multiplexing does inside a group. -/
theorem mergeLoop_no_overlap (m : Bool) (merge : List Res → Res) (p fuel : Nat) (rs : List Res)
    (hm : ∀ g, g ≠ [] → (∀ x ∈ g, x.prio = p ∧ 0 < x.dur) →
      (merge g).prio = p ∧ 0 < (merge g).dur)
    (hrs : ∀ x ∈ rs, x.prio = p ∧ 0 < x.dur) (hf : rs.length ≤ fuel) :
    (mergeLoop m merge fuel rs).Pairwise fun a b => a.overlaps b = false :=
  pairwise_of_firstGroup_none m p [] _ (mergeLoop_sorted m merge fuel rs)
    (mergeLoop_forall m merge (fun x => x.prio = p ∧ 0 < x.dur) hm fuel rs hrs)
    (mergeLoop_done m merge fuel rs hf)

/-! ### CSI report resources (several CSI PUCCH resources in a slot) -/

/-- A CSI report with its PUCCH resource; a smaller `pri` is a higher priority. -/
structure CsiRes where
  pri : Nat
  first : Nat
  dur : Nat
  fmt : Fmt
  deriving Repr

def CsiRes.overlaps (a b : CsiRes) : Bool :=
  decide (a.first < b.first + b.dur) && decide (b.first < a.first + a.dur)

/-- Highest priority report (smallest `pri`; first in list order on ties). -/
def bestCsi : List CsiRes → Option CsiRes
  | [] => none
  | c :: t =>
    match bestCsi t with
    | none => some c
    | some d => if d.pri < c.pri then some d else some c

/-- Without `multi-CSI-PUCCH-ResourceList` (or with non-overlapping resources):
the first resource is the one of the highest priority CSI report; if it is
format 2, the additional resource is the highest priority report among the
remaining resources not overlapping it; if it is format 3 or 4, among the
remaining format 2 resources not overlapping it. -/
@[req "REQ-38213-9.2.5-004" "REQ-38213-9.2.5-005" "REQ-38213-9.2.5-006"]
def csiResources (cs : List CsiRes) : List CsiRes :=
  match bestCsi cs with
  | none => []
  | some first =>
    let rest := cs.filter fun c =>
      !(c.pri == first.pri && c.first == first.first && c.dur == first.dur && c.fmt == first.fmt)
    let eligible := rest.filter fun c =>
      !c.overlaps first &&
        (match first.fmt with
         | .f2 => true
         | .f3 | .f4 => c.fmt == .f2
         | _ => false)
    match bestCsi eligible with
    | none => [first]
    | some second => [first, second]

/-- With two CSI resources overlapping an SPS HARQ-ACK / SR resource, the HARQ-ACK
and SR go in the PUCCH of the higher priority CSI report; the other CSI report is
not transmitted. Returns the index (0 or 1) of the retained CSI report. -/
@[req "REQ-38213-9.2.5-047" "REQ-38213-9.2.5-048" "REQ-38213-9.2.5-049"]
def csiWinner (p0 p1 : Nat) : Nat := if p1 < p0 then 1 else 0

/-! ### Final step -/

/-- Outcome for a resource of the final set. -/
inductive FinalAction
  | transmitPucch
  /-- UCI multiplexed in a PUSCH; an SR is not transmitted. -/
  | multiplexInPusch (srDropped : Bool)
  deriving DecidableEq, Repr

/-- A resource overlapping a PUSCH in time has its HARQ-ACK / CSI multiplexed in
the PUSCH (and the SR is not transmitted); otherwise the PUCCH is transmitted. -/
@[req "REQ-38213-9.2.5-102" "REQ-38213-9.2.5-103" "REQ-38213-9.2.5-104"]
def finalAction (overlapsPusch : Bool) : FinalAction :=
  if overlapsPusch then .multiplexInPusch true else .transmitPucch

/-- When only CSI is multiplexed in a PUSCH that is not in response to a DCI
format, the timeline conditions do not apply; multiple PUCCHs without HARQ-ACK
and not overlapping a DCI-scheduled PUSCH also skip them. -/
@[req "REQ-38213-9.2.5-041" "REQ-38213-9.2.5-105"]
def timelineApplies (hasHarq overlapsDciPusch : Bool) : Bool := hasHarq || overlapsDciPusch

end FiveGLean.TS38213
