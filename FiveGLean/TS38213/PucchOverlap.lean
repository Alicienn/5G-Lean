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
  "REQ-38213-9.2.5-018" "REQ-38213-9.2.5-021" "REQ-38213-9.2.5-022"
  "REQ-38213-9.2.5-023"]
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

def sortRes (rs : List Res) : List Res := rs.mergeSort Res.before

theorem sortRes_length (rs : List Res) : (sortRes rs).length = rs.length := by
  simp [sortRes]

/-- Exclusion rules before the merge loop. `simultaneous` is
`simultaneousHARQ-ACK-CSI`. A negative SR that overlaps no HARQ-ACK or CSI
resource is excluded; without `simultaneousHARQ-ACK-CSI`, CSI resources that
cannot be multiplexed with HARQ-ACK are excluded. -/
@[req "REQ-38213-9.2.5-055" "REQ-38213-9.2.5-056" "REQ-38213-9.2.5-057"
  "REQ-38213-9.2.5-058" "REQ-38213-9.2.5-059"]
def excludeRes (simultaneous : Bool) (rs : List Res) : List Res :=
  let harq := rs.filter (·.kind == .harq)
  let hasF0F2 := harq.any fun h => h.fmt == .f0 || h.fmt == .f2
  let hasF1F3F4 := harq.any fun h => h.fmt == .f1 || h.fmt == .f3 || h.fmt == .f4
  let overlapsHarq (r : Res) := harq.any (Res.overlaps r)
  rs.filter fun r =>
    match r.kind with
    | .sr =>
      r.positive ||
        rs.any fun o => (o.kind == .harq || o.kind == .csiHigh || o.kind == .csiLow) &&
          o.overlaps r
    | .csiHigh | .csiLow =>
      if simultaneous then true
      else if hasF1F3F4 then
        !(r.fmt == .f3 || r.fmt == .f4) && !(r.fmt == .f2 && overlapsHarq r)
      else if hasF0F2 then
        !((r.fmt == .f2 || r.fmt == .f3 || r.fmt == .f4) && overlapsHarq r)
      else true
    | _ => true

/-- Resources can be merged with the head of a group when they overlap and have
the same priority index, or different priority indexes with `uci-MuxWithDiffPrio`. -/
@[req "REQ-38213-9.2.5-067" "REQ-38213-9.2.5-068"]
def canMerge (muxDiffPrio : Bool) (a b : Res) : Bool :=
  a.overlaps b && (a.prio == b.prio || muxDiffPrio)

/-- First group of the (sorted) list: a resource followed by the maximal run of
resources that overlap it. Returns prefix, group (length ≥ 2) and suffix. -/
def firstGroup (muxDiffPrio : Bool) :
    List Res → List Res → Option (List Res × List Res × List Res)
  | _, [] => none
  | acc, r :: rest =>
    let ov := rest.takeWhile (canMerge muxDiffPrio r)
    if ov.isEmpty then firstGroup muxDiffPrio (acc ++ [r]) rest
    else some (acc, r :: ov, rest.drop ov.length)
termination_by _ l => l.length

/-- The merge loop of the pseudo-code: while some resource overlaps the next
ones, replace the group by the single resource `merge` (determined as in clauses
9.2.5.1 to 9.2.5.3 and 18, a parameter here), re-sort and start again. `fuel`
bounds the number of rounds (each merge shortens the list, so `length` suffices). -/
@[req "REQ-38213-9.2.5-050" "REQ-38213-9.2.5-054" "REQ-38213-9.2.5-060"
  "REQ-38213-9.2.5-061" "REQ-38213-9.2.5-062" "REQ-38213-9.2.5-063"
  "REQ-38213-9.2.5-064" "REQ-38213-9.2.5-065" "REQ-38213-9.2.5-066"
  "REQ-38213-9.2.5-069" "REQ-38213-9.2.5-070" "REQ-38213-9.2.5-071"
  "REQ-38213-9.2.5-072" "REQ-38213-9.2.5-073" "REQ-38213-9.2.5-074"
  "REQ-38213-9.2.5-075" "REQ-38213-9.2.5-076" "REQ-38213-9.2.5-077"
  "REQ-38213-9.2.5-078" "REQ-38213-9.2.5-079" "REQ-38213-9.2.5-080"
  "REQ-38213-9.2.5-081" "REQ-38213-9.2.5-082" "REQ-38213-9.2.5-083"
  "REQ-38213-9.2.5-084" "REQ-38213-9.2.5-085" "REQ-38213-9.2.5-086"
  "REQ-38213-9.2.5-087"]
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
      have hne : ¬ (rest.takeWhile (canMerge m r)).isEmpty = true := hov
      have hpos : 0 < (rest.takeWhile (canMerge m r)).length := by
        cases hh : rest.takeWhile (canMerge m r) with
        | nil => simp [hh] at hne
        | cons _ _ => simp
      have hle : (rest.takeWhile (canMerge m r)).length ≤ rest.length := by
        exact (List.takeWhile_prefix (canMerge m r)).length_le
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
@[req "REQ-38213-9.2.5-088" "REQ-38213-9.2.5-089" "REQ-38213-9.2.5-090"]
def finalAction (overlapsPusch : Bool) : FinalAction :=
  if overlapsPusch then .multiplexInPusch true else .transmitPucch

/-- When only CSI is multiplexed in a PUSCH that is not in response to a DCI
format, the timeline conditions do not apply; multiple PUCCHs without HARQ-ACK
and not overlapping a DCI-scheduled PUSCH also skip them. -/
@[req "REQ-38213-9.2.5-041" "REQ-38213-9.2.5-092"]
def timelineApplies (hasHarq overlapsDciPusch : Bool) : Bool := hasHarq || overlapsDciPusch

end FiveGLean.TS38213
