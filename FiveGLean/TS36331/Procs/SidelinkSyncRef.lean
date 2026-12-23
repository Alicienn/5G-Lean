/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Sidelink
import FiveGLean.TS36331.SyncPriority

/-!
# TS 36.331 clauses 5.10.8.2 and 5.10.8a: keeping and choosing the reference

Losing a selected SyncRef UE or GNSS, selecting a new reference, and choosing
the synchronisation carrier frequency. The priority groups are in `SyncPriority`; a lower group number means
a higher priority.
-/

namespace FiveGLean.TS36331.Procs.SidelinkSyncRef

open FiveGLean.TS36331.Sidelink (SyncRef TxSync syncRef)
open FiveGLean.TS36331.SyncPriority (Priority Reference selectCarrier)

/-- With `typeTxSync` GNSS, or none, a reliable GNSS is the reference in
coverage. -/
@[req "REQ-36331-5.10.8.2-003"]
theorem reliable_gnss_selected (type : Option TxSync) (slss : Bool) (h : type ≠ some .enb) :
    syncRef type true slss = .gnss := by
  cases type with
  | none => rfl
  | some t => cases t
              · exact absurd rfl h
              · rfl

/-- Out of coverage for V2X, `syncPriority` `gnss` with a reliable GNSS selects
GNSS without a search. -/
@[req "REQ-36331-5.10.8.2-008"]
def gnssWithoutSearch (priority : Priority) (gnssReliable : Bool) : Bool :=
  priority == .gnss && gnssReliable

/-- SLSSID 0 is searched when neither a cell nor GNSS can serve. -/
@[req "REQ-36331-5.10.8.2-004"]
def searchesSlssidZero (type : Option TxSync) (gnssReliable : Bool) : Bool :=
  type != some .enb && !gnssReliable

/-- Out of coverage all subframes and SLSSIDs are searched, except when a
synchronisation carrier provides the reference. -/
@[req "REQ-36331-5.10.8.2-009"]
def searchesAll (v2x noneSelectedListed : Bool) (syncFreqList : Option (List Nat))
    (syncCarrier : Option Nat) : Bool :=
  !v2x || syncFreqList.isNone || noneSelectedListed || syncCarrier.isNone

/-- A measured SyncRef UE: S-RSRP and priority group. -/
structure Measured where
  rsrp : Int
  group : Nat

/-- The measurement thresholds of TS 36.133 with the two hysteresis values. -/
structure Levels where
  minimum : Int
  minHyst : Int
  diffHyst : Int

def Levels.qualifies (l : Levels) (c : Measured) : Bool := decide (l.minimum + l.minHyst < c.rsrp)

/-- The selected SyncRef UE is given up for a clearly stronger one of the same
group, for a better group (a UE or GNSS), or when it falls below the minimum. -/
@[req "REQ-36331-5.10.8.2-010"]
def dropSyncRef (l : Levels) (current : Measured) (candidates : List Measured)
    (gnssGroup : Nat) (gnssBecameReliable : Bool) : Bool :=
  candidates.any (fun c => l.qualifies c && c.group == current.group &&
      decide (current.rsrp + l.diffHyst < c.rsrp) &&
      candidates.all (fun d => decide (d.rsrp ≤ c.rsrp))) ||
    candidates.any (fun c => l.qualifies c && decide (c.group < current.group)) ||
    (gnssBecameReliable && decide (gnssGroup < current.group)) ||
    decide (current.rsrp < l.minimum)

/-- A UE of the same group within the difference hysteresis does not replace the
selected one: no ping-pong. -/
theorem keeps_within_hysteresis (l : Levels) (cur : Measured) (cands : List Measured) (g : Nat)
    (hc : ∀ s ∈ cands, s.group = cur.group ∧ s.rsrp ≤ cur.rsrp + l.diffHyst)
    (hm : l.minimum ≤ cur.rsrp) : dropSyncRef l cur cands g false = false := by
  have h1 : cands.any (fun c => l.qualifies c && c.group == cur.group &&
      decide (cur.rsrp + l.diffHyst < c.rsrp) &&
      cands.all (fun d => decide (d.rsrp ≤ c.rsrp))) = false := by
    rw [List.any_eq_false]
    intro s hs
    have : ¬ cur.rsrp + l.diffHyst < s.rsrp := by have := (hc s hs).2; omega
    simp [this]
  have h2 : cands.any (fun c => l.qualifies c && decide (c.group < cur.group)) = false := by
    rw [List.any_eq_false]
    intro s hs
    simp [(hc s hs).1]
  have h3 : ¬ cur.rsrp < l.minimum := by omega
  simp [dropSyncRef, h1, h2, h3]

/-- Selected GNSS is given up for a better ranked UE or when unreliable. -/
@[req "REQ-36331-5.10.8.2-011"]
def dropGnss (l : Levels) (candidate : Option Measured) (gnssGroup : Nat)
    (gnssReliable : Bool) : Bool :=
  !gnssReliable ||
    (candidate.map fun c => l.qualifies c && decide (c.group < gnssGroup)) == some true

/-- With `syncFreqList` configured and a synchronisation carrier selected, the
reference of that carrier is used on the other frequencies too. -/
@[req "REQ-36331-5.10.8.2-007" "REQ-36331-5.10.8.2-029"]
def referenceUsed {α : Type} (syncFreqList : Option (List Nat)) (syncCarrier : Option Nat)
    (onCarrier : Nat → α) (own : α) : α :=
  match syncFreqList, syncCarrier with
  | some _, some f => onCarrier f
  | _, _ => own

/-- Without `syncFreqList` every frequency keeps its own reference. -/
theorem own_reference_without_list {α : Type} (c : Option Nat) (f : Nat → α) (own : α) :
    referenceUsed none c f own = own := rfl

/-! ## The synchronisation carrier (clause 5.10.8a) -/

/-- The frequencies that may become the carrier. -/
def candidates (concerned syncFreqList : List Nat) : List Nat :=
  concerned.filter syncFreqList.contains

/-- In coverage: with an eNB or reliable GNSS timing any candidate, else one with
a SyncRef UE of SLSSID 0, else any one synchronised to a cell. -/
@[req "REQ-36331-5.10.8.2-030" "REQ-36331-5.10.8.2-031" "REQ-36331-5.10.8.2-032"
  "REQ-36331-5.10.8.2-033"]
def carrierInCoverage (type : Option TxSync) (gnssReliable : Bool)
    (concerned syncFreqList : List Nat) (slssZero : Nat → Bool) : Option Nat :=
  let cands := candidates concerned syncFreqList
  if type == some .enb || gnssReliable then cands.head?
  else (cands.find? slssZero).orElse fun _ => cands.head?

theorem carrier_is_candidate (t : Option TxSync) (g : Bool) (c l : List Nat)
    (z : Nat → Bool) (f : Nat) (h : carrierInCoverage t g c l z = some f) :
    f ∈ candidates c l := by
  unfold carrierInCoverage at h
  dsimp only at h
  split at h
  · exact List.mem_of_head? h
  · cases hf : (candidates c l).find? z with
    | none => rw [hf] at h; exact List.mem_of_head? h
    | some x =>
      rw [hf] at h
      cases h
      exact List.mem_of_find?_eq_some hf

/-- Out of coverage: any candidate with GNSS priority and reliable GNSS, else the
one whose reference ranks best. -/
@[req "REQ-36331-5.10.8.2-035" "REQ-36331-5.10.8.2-036" "REQ-36331-5.10.8.2-037"]
def carrierOutOfCoverage (p : Priority) (gnssReliable : Bool)
    (concerned syncFreqList : List Nat) (found : Nat → Option Reference) : Option Nat :=
  let cands := candidates concerned syncFreqList
  if p == .gnss && gnssReliable then cands.head?
  else selectCarrier p (cands.filterMap fun f => (found f).map (f, ·))

/-- The state of the reference on the selected carrier. -/
structure Health where
  usesGnss : Bool
  gnssReliable : Bool
  usesCell : Bool
  cellMeetsS : Bool
  usesUe : Bool
  ueAboveMinimum : Bool
  stillSelected : Bool

/-- In coverage the carrier is given up when its reference fails or the frequency
is no longer selected for communication. -/
@[req "REQ-36331-5.10.8.2-034"]
def loseCarrier (h : Health) : Bool :=
  (h.usesGnss && !h.gnssReliable) || (h.usesCell && !h.cellMeetsS) ||
    (h.usesUe && !h.ueAboveMinimum) || !h.stillSelected

/-- Out of coverage there is no cell to check. -/
@[req "REQ-36331-5.10.8.2-051"]
def loseCarrierOutOfCoverage (h : Health) : Bool :=
  (h.usesGnss && !h.gnssReliable) || (h.usesUe && !h.ueAboveMinimum) || !h.stillSelected

theorem healthy_carrier_kept (h : Health) (hg : h.gnssReliable = true) (hc : h.cellMeetsS = true)
    (hu : h.ueAboveMinimum = true) (hs : h.stillSelected = true) : loseCarrier h = false := by
  simp [loseCarrier, hg, hc, hu, hs]

/-! ## Selection and reselection as a state machine -/

/-- The synchronisation reference in use. -/
inductive Selected
  | nothing
  | ue (m : Measured)
  | gnss

/-- The better of two candidates: the lower group, then the higher S-RSRP. -/
def better (a b : Measured) : Measured :=
  if b.group < a.group ∨ (b.group = a.group ∧ a.rsrp < b.rsrp) then b else a

/-- The best detected UE that exceeds the minimum by the hysteresis. -/
def best (l : Levels) (cands : List Measured) : Option Measured :=
  match cands.filter l.qualifies with
  | [] => none
  | c :: cs => some (cs.foldl better c)

/-- Selection with nothing selected. `gnss` is the priority group of GNSS when it
is reliable and may be used (V2X). -/
def select (l : Levels) (cands : List Measured) (gnss : Option Nat) : Selected :=
  match best l cands, gnss with
  | some c, some g => if c.group < g then .ue c else .gnss
  | some c, none => .ue c
  | none, some _ => .gnss
  | none, none => .nothing

/-- One evaluation of the measurements. -/
structure Measurement where
  /-- The selected SyncRef UE as measured now. -/
  current : Measured
  detected : List Measured
  gnss : Option Nat

/-- Give up the reference if the conditions say so, then select if nothing is
left. -/
def step (l : Levels) (sel : Selected) (m : Measurement) : Selected :=
  match sel with
  | .nothing => select l m.detected m.gnss
  | .ue _ =>
    if dropSyncRef l m.current m.detected (m.gnss.getD 0) m.gnss.isSome then
      select l m.detected m.gnss
    else .ue m.current
  | .gnss =>
    if dropGnss l (best l m.detected) (m.gnss.getD 0) m.gnss.isSome then
      select l m.detected m.gnss
    else .gnss

theorem foldl_better_mem (c : Measured) (cs : List Measured) :
    cs.foldl better c ∈ c :: cs := by
  induction cs generalizing c with
  | nil => simp
  | cons d ds ih =>
    have h := ih (better c d)
    rcases List.mem_cons.mp h with he | hm
    · rw [List.foldl_cons, he]
      unfold better
      split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

theorem foldl_better_group (c : Measured) (cs : List Measured) :
    ∀ d ∈ c :: cs, (cs.foldl better c).group ≤ d.group := by
  induction cs generalizing c with
  | nil => simp
  | cons e es ih =>
    intro d hd
    have h := ih (better c e)
    have hb : (better c e).group ≤ c.group ∧ (better c e).group ≤ e.group := by
      unfold better
      split <;> omega
    have h0 := h _ List.mem_cons_self
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.le_trans h0 hb.1
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.le_trans h0 hb.2
      · exact h d (List.mem_cons_of_mem _ hd)

/-- The selected UE was detected, exceeds the minimum by the hysteresis, and no
such UE has a better priority group. -/
theorem best_spec (l : Levels) (cands : List Measured) (c : Measured)
    (h : best l cands = some c) :
    c ∈ cands ∧ l.qualifies c = true ∧ ∀ d ∈ cands, l.qualifies d = true → c.group ≤ d.group := by
  unfold best at h
  split at h
  · cases h
  · next x xs hf =>
    cases h
    have hm := foldl_better_mem x xs
    rw [← hf] at hm
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    refine ⟨h1, h2, fun d hd hq => foldl_better_group x xs d ?_⟩
    rw [← hf]
    exact List.mem_filter.mpr ⟨hd, hq⟩

/-- An unreliable GNSS is never kept or selected. -/
theorem no_unreliable_gnss (l : Levels) (sel : Selected) (m : Measurement)
    (h : m.gnss = none) : step l sel m ≠ .gnss := by
  have hs : select l m.detected m.gnss ≠ .gnss := by
    unfold select
    rw [h]
    cases best l m.detected <;> simp
  cases sel with
  | nothing => exact hs
  | ue _ =>
    simp only [step]
    split
    · exact hs
    · simp
  | gnss =>
    have hd : dropGnss l (best l m.detected) (m.gnss.getD 0) m.gnss.isSome = true := by
      simp [dropGnss, h]
    simp only [step, hd, ite_true]
    exact hs

end FiveGLean.TS36331.Procs.SidelinkSyncRef
