/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Rrc

/-!
# TS 36.300 clauses 10.1.1, 10.1.4, 10.2 and 10.5.0: idle mode

Cell selection is a preference of suitable over acceptable cells, reselection a ranking in which
CSG member cells and redirection targets come first, and paging a group based choice of
occasions and wake-up signals.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Cell selection (10.1.1) -/

structure IdleCell where
  pci : Nat
  freq : Nat
  suitable : Bool
  acceptable : Bool
  csgMember : Bool := false
  csg : Bool := false
  rank : Nat
  deriving DecidableEq, Repr

/-- The UE searches carrier by carrier, or first the stored ones. -/
@[req "REQ-36300-10.1.1.1-001" "REQ-36300-10.1.1.1-003"]
def searchOrder (stored carriers : List Nat) : List Nat :=
  stored.filter carriers.contains ++ carriers.filter fun c => !stored.contains c

theorem searchOrder_covers (s c : List Nat) (x : Nat) (h : x ∈ c) : x ∈ searchOrder s c := by
  unfold searchOrder
  by_cases hs : x ∈ s
  · refine List.mem_append_left _ ?_
    simp [List.mem_filter, hs, h]
  · refine List.mem_append_right _ ?_
    simp [List.mem_filter, hs, h]

/-- Leaving RRC_CONNECTED the UE camps on the last connected cell, or on the cell or frequency
RRC assigns in the release message. -/
@[req "REQ-36300-10.1.1.1-002"]
def campAfterRelease (last : Nat) (assigned : Option Nat) : Nat := assigned.getD last

/-- A suitable cell if there is one on any frequency, otherwise an acceptable one. -/
@[req "REQ-36300-10.1.1.1-004"]
def selectCell (cells : List IdleCell) : Option IdleCell :=
  (cells.find? (·.suitable)).or (cells.find? (·.acceptable))

theorem suitable_preferred (l : List IdleCell) (h : ∃ c ∈ l, c.suitable = true) :
    ∃ c, selectCell l = some c ∧ c.suitable = true := by
  obtain ⟨c, hc, hs⟩ := h
  have : (l.find? (·.suitable)).isSome := by
    rw [List.find?_isSome]
    exact ⟨c, hc, hs⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp this
  exact ⟨d, by simp [selectCell, hd], List.find?_some hd⟩

/-! ## Cell reselection (10.1.1.2 and 10.2.1) -/

/-- Measurements may be left out when the serving cell meets the search criteria. -/
@[req "REQ-36300-10.1.1.2-001" "REQ-36300-10.2.1-001"]
def measureNeighbours (servingValue threshold : Nat) : Bool := decide (servingValue ≤ threshold)

/-- Ranking value: the redirection target beats every configured priority. -/
def reselectionPriority (target : Option Nat) (configured : Nat → Nat) (top : Nat) (freq : Nat) :
    Nat :=
  if target = some freq then top + 1 else configured freq

/-- A redirected UE treats its redirection target as the highest priority while the validity
timer runs. -/
@[req "REQ-36300-10.1.1.2-003"]
def redirectedPriority (target : Option Nat) (timerRunning : Bool) (configured : Nat → Nat)
    (top freq : Nat) : Nat :=
  reselectionPriority (if timerRunning then target else none) configured top freq

theorem redirect_target_wins (conf : Nat → Nat) (top f g : Nat) (h : g ≠ f)
    (hc : conf g ≤ top) :
    redirectedPriority (some f) true conf top g < redirectedPriority (some f) true conf top f := by
  have hfg : ¬ some f = some g := fun e => h (Option.some.inj e).symm
  simp only [redirectedPriority, ite_true, reselectionPriority, hfg, ite_false]
  omega

/-- The best cell of the ranking is the one the UE camps on, for NB-IoT too. -/
@[req "REQ-36300-10.1.1.2-002" "REQ-36300-10.1.1.2-004" "REQ-36300-10.2.1-002"
  "REQ-36300-10.2.1-004"]
def reselect (cells : List IdleCell) : Option IdleCell :=
  cells.foldl (fun best c => match best with
    | none => some c
    | some b => if b.rank < c.rank then some c else some b) none

/-- The network can keep the UE from reselecting to given detected neighbours. -/
@[req "REQ-36300-10.2.1-003" "REQ-36300-10.2.1-005"]
def allowedNeighbours (blacklist : List Nat) (cells : List IdleCell) : List IdleCell :=
  cells.filter fun c => !blacklist.contains c.pci

theorem blacklisted_not_allowed (b : List Nat) (l : List IdleCell) (c : IdleCell)
    (h : c ∈ allowedNeighbours b l) : c.pci ∉ b := by
  simp [allowedNeighbours, List.mem_filter] at h
  exact h.2

/-! ## CSG cells in idle mode (10.5.0) -/

/-- Intra-frequency: the best cell principle, ignoring the CSG cells that are known not to be
member cells. -/
@[req "REQ-36300-10.5.0.1-001"]
def intraFrequencyCandidates (cells : List IdleCell) : List IdleCell :=
  cells.filter fun c => !(c.csg && !c.csgMember)

theorem nonmember_csg_ignored (l : List IdleCell) (c : IdleCell) (hc : c.csg = true)
    (hm : c.csgMember = false) : c ∉ intraFrequencyCandidates l := by
  simp [intraFrequencyCandidates, hc, hm]

/-- Inter-frequency: a CSG member cell takes precedence over the network frequency
priorities. -/
@[req "REQ-36300-10.5.0.2-001"]
def interFrequencyPriority (memberFreq : Nat → Bool) (configured : Nat → Nat) (top freq : Nat) :
    Nat :=
  if memberFreq freq then top + 1 else configured freq

theorem member_frequency_first (m : Nat → Bool) (conf : Nat → Nat) (top f g : Nat)
    (hf : m f = true) (hg : m g = false) (hc : conf g ≤ top) :
    interFrequencyPriority m conf top g < interFrequencyPriority m conf top f := by
  simp [interFrequencyPriority, hf, hg]
  omega

/-! ## Paging (10.1.4) -/

/-- The network may spread UEs over paging occasions in time. -/
@[req "REQ-36300-10.1.4-001"]
def pagingOccasion (ueIdentity occasions : Nat) : Nat := ueIdentity % occasions

theorem occasion_in_range (u n : Nat) (h : 0 < n) : pagingOccasion u n < n := Nat.mod_lt _ h

/-- With extended DRX the delay requirements of the public warning services may not be met. -/
@[req "REQ-36300-10.1.4-002"]
def pwsDelayGuaranteed (edrxCycleMs requirementMs : Nat) : Bool :=
  decide (edrxCycleMs ≤ requirementMs)

theorem long_edrx_misses (c r : Nat) (h : r < c) : pwsDelayGuaranteed c r = false := by
  simp [pwsDelayGuaranteed]
  omega

/-- For a UE supporting wake-up signal assistance the MME or AMF may provide the paging
probability. -/
@[req "REQ-36300-10.1.4-003"]
def pagingProbability (ueSupports : Bool) (probability : Nat) : Option Nat :=
  if ueSupports then some probability else none

/-- One WUS group may be common to all UEs monitoring the same wake-up resource. -/
@[req "REQ-36300-10.1.4-004"]
def wusWakes (group : Option Nat) (ueGroup : Nat) : Bool :=
  match group with
  | none => true
  | some g => g == ueGroup

theorem common_group_wakes_all (g : Nat) : wusWakes none g = true := rfl

/-- A detected WUS makes the UE monitor the control channel for the next `n` paging occasions,
or until it receives a paging message. -/
structure WusMonitor where
  remaining : Nat := 0
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.4-005" "REQ-36300-10.1.4-006"]
def WusMonitor.step (m : WusMonitor) (n : Nat) (wus paged : Bool) : WusMonitor :=
  if paged then ⟨0⟩
  else if wus then ⟨n⟩
  else ⟨m.remaining - 1⟩

theorem paging_stops_monitoring (m : WusMonitor) (n : Nat) (w : Bool) :
    (m.step n w true).remaining = 0 := by
  simp [WusMonitor.step]

/-- Some paging carriers may be configured for lower coverage enhancement levels. -/
@[req "REQ-36300-10.1.4-007"]
def pagingCarriers (carriers : List (Nat × Nat)) (level : Nat) : List Nat :=
  (carriers.filter fun c => level ≤ c.2).map Prod.fst

end FiveGLean.TS36300
