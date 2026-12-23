/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 10.4C and 10.4D: low-power wake-up signal

LP-SS and LP-WUS reception in RRC_IDLE/RRC_INACTIVE (10.4C) and in RRC_CONNECTED (10.4D):
occasions, quasi co-location, available time units and symbols, monitoring occasions, the
codepoint of a paging occasion and what a detected codepoint triggers.
Indices are zero based; the specification counts from one.
-/

namespace FiveGLean.TS38213.LpWus

/-! ### LP-SS reception occasions -/

/-- Consecutive slots needed for `k` LP-SS occasions with `perSlot` occasions per slot. -/
@[req "REQ-38213-10.4C-009"]
def lpssSlotCount (k perSlot : Nat) : Nat := (k + perSlot - 1) / perSlot

/-- The slots hold an occasion for every transmitted SS/PBCH block. -/
@[req "REQ-38213-10.4C-009"]
theorem lpss_capacity (k perSlot : Nat) (h : 0 < perSlot) :
    k ≤ lpssSlotCount k perSlot * perSlot := by
  unfold lpssSlotCount
  have h1 := Nat.div_add_mod (k + perSlot - 1) perSlot
  have h2 := Nat.mod_lt (k + perSlot - 1) h
  rw [Nat.mul_comm] at h1
  omega

/-- Slot (from the first slot of the period) and position in the slot of occasion `i`. -/
@[req "REQ-38213-10.4C-010"]
def lpssPosition (perSlot i : Nat) : Nat × Nat := (i / perSlot, i % perSlot)

/-- Occasions are numbered in time: the number is recovered from slot and position. -/
@[req "REQ-38213-10.4C-010"]
theorem lpss_sequential (perSlot i : Nat) :
    (lpssPosition perSlot i).1 * perSlot + (lpssPosition perSlot i).2 = i := by
  simp [lpssPosition, Nat.mul_comm, Nat.div_add_mod]

/-- The SS/PBCH blocks that give the quasi co-location of LP-SS and LP-WUS: the configured beam
subset, else all transmitted blocks. -/
@[req "REQ-38213-10.4C-012"]
def beams (subset : Option (List Nat)) (transmitted : List Nat) : List Nat :=
  subset.getD transmitted

/-- LP-SS occasion `k` is quasi co-located with the `k`-th transmitted block. -/
@[req "REQ-38213-10.4C-011"]
def lpssQcl (transmitted : List Nat) (k : Nat) : Option Nat := transmitted[k]?

/-! ### Wake-up occasions and their monitoring occasions -/

/-- Index of monitoring occasion `m` of SS/PBCH block `k`, with `perBeam` occasions per
block. -/
@[req "REQ-38213-10.4C-013" "REQ-38213-10.4C-014"]
def moIndex (perBeam k m : Nat) : Nat := k * perBeam + m

/-- A wake-up occasion has `blocks * perBeam` monitoring occasions. -/
@[req "REQ-38213-10.4C-013" "REQ-38213-10.4C-014"]
theorem moIndex_lt (blocks perBeam k m : Nat) (hk : k < blocks) (hm : m < perBeam) :
    moIndex perBeam k m < blocks * perBeam := by
  unfold moIndex
  calc k * perBeam + m < k * perBeam + perBeam := by omega
    _ = (k + 1) * perBeam := by rw [Nat.succ_mul]
    _ ≤ blocks * perBeam := Nat.mul_le_mul_right _ hk

/-- The monitoring occasion determines the block it is quasi co-located with. -/
@[req "REQ-38213-10.4C-015"]
theorem moIndex_block (perBeam k m : Nat) (hm : m < perBeam) :
    moIndex perBeam k m / perBeam = k := by
  have h : 0 < perBeam := by omega
  unfold moIndex
  rw [Nat.mul_comm, Nat.mul_add_div h, Nat.div_eq_of_lt hm, Nat.add_zero]

/-- First symbol of monitoring occasion `i`: the first occasion is at the configured offset from
the start of the first frame, and occasions follow each other. -/
@[req "REQ-38213-10.4C-035"]
def moStart (frameStart offset duration i : Nat) : Nat := frameStart + offset + i * duration

/-- Monitoring occasions of one period are consecutive. -/
@[req "REQ-38213-10.4C-036" "REQ-38213-10.4D-015" "REQ-38213-10.4C-028"
  "REQ-38213-10.4D-028"]
theorem moStart_consecutive (frameStart offset duration i : Nat) :
    moStart frameStart offset duration (i + 1) =
      moStart frameStart offset duration i + duration := by
  unfold moStart
  rw [Nat.succ_mul]
  omega

/-- Number of the frame where a wake-up occasion starts: `lead` frames before the first paging
frame associated with it, over the 1024 frames of the SFN cycle. -/
@[req "REQ-38213-10.4C-034"]
def occasionFrame (firstPagingFrame lead : Nat) : Nat :=
  (firstPagingFrame + 1024 - lead % 1024) % 1024

/-- Counting `lead` frames forward from the occasion frame returns to the paging frame. -/
@[req "REQ-38213-10.4C-034"]
theorem occasionFrame_lead (pf lead : Nat) (hpf : pf < 1024) :
    (occasionFrame pf lead + lead) % 1024 = pf := by
  unfold occasionFrame
  omega

/-! ### Time units available for wake-up monitoring -/

/-- The repeating set of time units and the bitmap of the available ones. -/
@[req "REQ-38213-10.4C-016" "REQ-38213-10.4D-017"]
structure TimeUnits where
  slotsPerUnit : Nat
  bitmap : List Bool

/-- A unit has one or two slots and a set has 10, 20 or 40 units. -/
@[req "REQ-38213-10.4C-017" "REQ-38213-10.4C-018" "REQ-38213-10.4D-018"
  "REQ-38213-10.4D-019"]
def TimeUnits.wellFormed (t : TimeUnits) : Bool :=
  (t.slotsPerUnit == 1 || t.slotsPerUnit == 2) &&
    (t.bitmap.length == 10 || t.bitmap.length == 20 || t.bitmap.length == 40)

/-- Duration in ms of the set for subcarrier spacing configuration `mu`. -/
def TimeUnits.durationMs (t : TimeUnits) (mu : Nat) : Nat :=
  t.bitmap.length * t.slotsPerUnit / 2 ^ mu

/-- A duration of at most 40 ms that divides 40 ms. -/
@[req "REQ-38213-10.4C-019" "REQ-38213-10.4D-020"]
def durationOk (p : Nat) : Bool := 0 < p && p ≤ 40 && 40 % p == 0

/-- Every `40 / p` periods of `p` ms the set starts again at a frame with `n_f mod 4 = 0`. -/
@[req "REQ-38213-10.4C-020" "REQ-38213-10.4D-021"]
theorem setStart_frame (p n : Nat) (h : durationOk p = true) :
    n * (40 / p) * p / 10 % 4 = 0 := by
  simp [durationOk] at h
  have h40 : 40 / p * p = 40 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)
  rw [Nat.mul_assoc, h40]
  omega

/-- Whether time unit `u` is available: all units are when no bitmap is provided. -/
@[req "REQ-38213-10.4C-022" "REQ-38213-10.4D-023"]
def unitAvailable (bitmap : Option (List Bool)) (u : Nat) : Bool :=
  match bitmap with
  | none => true
  | some b => b.getD (u % b.length) false

/-- The bitmap repeats continuously. -/
@[req "REQ-38213-10.4C-016" "REQ-38213-10.4D-017"]
theorem unitAvailable_periodic (b : List Bool) (u : Nat) :
    unitAvailable (some b) (u + b.length) = unitAvailable (some b) u := by
  simp [unitAvailable]

/-- Symbols of an available unit: all symbols of a one-slot unit unless a subset is
provided. -/
@[req "REQ-38213-10.4C-021" "REQ-38213-10.4C-023" "REQ-38213-10.4D-022"
  "REQ-38213-10.4D-024"]
def unitSymbols (configured : Option (List Nat)) : List Nat :=
  configured.getD (List.range 14)

/-- In idle or inactive state a symbol is lost to uplink, and to SS/PBCH blocks or CORESET 0
that overlap the signal in frequency. -/
@[req "REQ-38213-10.4C-024" "REQ-38213-10.4C-025" "REQ-38213-10.4C-026"
  "REQ-38213-10.4C-027"]
def idleSymbolAvailable (uplink ssb ssbOverlapsFreq coreset0 coresetOverlapsFreq : Bool) :
    Bool :=
  !(uplink || (ssb && ssbOverlapsFreq) || (coreset0 && coresetOverlapsFreq))

/-- In connected state a symbol is lost to uplink and to SS/PBCH blocks. -/
@[req "REQ-38213-10.4D-025" "REQ-38213-10.4D-026" "REQ-38213-10.4D-027"]
def connectedSymbolAvailable (uplink ssb : Bool) : Bool := !(uplink || ssb)

/-! ### Monitoring within an occasion -/

/-- The symbols monitored in an occasion whose available symbols are `available`: none when an
LP-SS symbol is among them or there are fewer than `actual`, else the earliest `actual`. -/
@[req "REQ-38213-10.4C-029" "REQ-38213-10.4C-030" "REQ-38213-10.4C-031"]
def monitoredSymbols (lpss : Nat → Bool) (actual : Nat) (available : List Nat) :
    Option (List Nat) :=
  if available.any lpss || available.length < actual then none
  else some (available.take actual)

/-- A monitored occasion uses exactly the actual duration, taken from the start of the
available symbols. -/
@[req "REQ-38213-10.4C-030" "REQ-38213-10.4D-029" "REQ-38213-10.4D-030"]
theorem monitoredSymbols_spec (lpss : Nat → Bool) (actual : Nat) (available s : List Nat)
    (h : monitoredSymbols lpss actual available = some s) :
    s.length = actual ∧ s <+: available := by
  unfold monitoredSymbols at h
  split at h
  · simp at h
  · next hc =>
    simp at hc
    cases h
    exact ⟨List.length_take_of_le hc.2, List.take_prefix _ _⟩

/-! ### Codepoint of a paging occasion -/

/-- Index of the paging occasion among those associated with a wake-up occasion. -/
@[req "REQ-38213-10.4C-037"]
def poIndex (ueId n ns is perWusOccasion : Nat) : Nat :=
  (ueId % n * ns + is) % perWusOccasion

@[req "REQ-38213-10.4C-037"]
theorem poIndex_lt (ueId n ns is perWusOccasion : Nat) (h : 0 < perWusOccasion) :
    poIndex ueId n ns is perWusOccasion < perWusOccasion :=
  Nat.mod_lt _ h

/-- Codepoint of subgroup `sg` of paging occasion `po` with `groups > 1` subgroups per
occasion. -/
@[req "REQ-38213-10.4C-038"]
def subgroupCodepoint (groups po sg : Nat) : Nat :=
  if 1 < groups then po * (groups + 1) + sg else po

/-- Codepoint that addresses all subgroups of paging occasion `po`. -/
@[req "REQ-38213-10.4C-038"]
def allCodepoint (groups po : Nat) : Nat :=
  if 1 < groups then (po + 1) * (groups + 1) - 1 else po

private theorem codepoint_div (groups po sg : Nat) (h : sg ≤ groups) :
    (po * (groups + 1) + sg) / (groups + 1) = po := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (by omega),
    Nat.add_zero]

/-- A codepoint of one subgroup never addresses all subgroups of any occasion. -/
@[req "REQ-38213-10.4C-038"]
theorem subgroup_ne_all (groups po po' sg : Nat) (hg : 1 < groups) (hs : sg < groups) :
    subgroupCodepoint groups po sg ≠ allCodepoint groups po' := by
  intro h
  simp [subgroupCodepoint, allCodepoint, hg] at h
  have hall : (po' + 1) * (groups + 1) - 1 = po' * (groups + 1) + groups := by
    rw [Nat.succ_mul]
    omega
  rw [hall] at h
  have hd := congrArg (· / (groups + 1)) h
  simp only [codepoint_div groups po sg (by omega), codepoint_div groups po' groups
    (Nat.le_refl _)] at hd
  subst hd
  omega

/-- Different subgroups or occasions have different codepoints. -/
@[req "REQ-38213-10.4C-038"]
theorem subgroupCodepoint_inj (groups po po' sg sg' : Nat) (hg : 1 < groups)
    (hs : sg < groups) (hs' : sg' < groups)
    (h : subgroupCodepoint groups po sg = subgroupCodepoint groups po' sg') :
    po = po' ∧ sg = sg' := by
  simp [subgroupCodepoint, hg] at h
  have hd := congrArg (· / (groups + 1)) h
  simp only [codepoint_div groups po sg (by omega), codepoint_div groups po' sg'
    (by omega)] at hd
  subst hd
  exact ⟨rfl, by omega⟩

/-- The UE monitors paging PDCCH when a detected codepoint is its own subgroup's or that of all
subgroups of its occasion. -/
@[req "REQ-38213-10.4C-039"]
def monitorsPaging (groups po sg : Nat) (detected : List Nat) : Bool :=
  detected.contains (subgroupCodepoint groups po sg) ||
    detected.contains (allCodepoint groups po)

/-- The codepoint for all subgroups wakes every subgroup. -/
@[req "REQ-38213-10.4C-039"]
theorem all_wakes_every_subgroup (groups po sg : Nat) (detected : List Nat)
    (h : allCodepoint groups po ∈ detected) : monitorsPaging groups po sg detected = true := by
  simp [monitorsPaging, h]

/-! ### Connected state (clause 10.4D) -/

/-- The wake-up signal is not monitored in Active Time or in the DTX inactive period. -/
@[req "REQ-38213-10.4D-007" "REQ-38213-10.4D-008"]
def mayMonitor (activeTime dtxInactive : Bool) : Bool := !activeTime && !dtxInactive

/-- Monitoring is not required within `gap` slots before the on-duration would start. -/
@[req "REQ-38213-10.4D-011" "REQ-38213-10.4D-012"]
def requiredAt (slot onDurationStart gap : Nat) : Bool :=
  !(decide (onDurationStart - gap ≤ slot) && decide (slot < onDurationStart))

/-- The monitoring occasions of a DRX cycle: from the first one not earlier than
`timeOffset` slots before the on-duration, the configured number of them. -/
@[req "REQ-38213-10.4D-009" "REQ-38213-10.4D-010"]
def monitoringOccasions (occasions : List Nat) (onDurationStart timeOffset count : Nat) :
    List Nat :=
  (occasions.filter (fun o => decide (onDurationStart - timeOffset ≤ o))).take count

/-- No monitoring occasion starts before the time offset, and there are at most the configured
number. -/
@[req "REQ-38213-10.4D-010"]
theorem monitoringOccasions_spec (occasions : List Nat) (start timeOffset count : Nat) :
    (∀ o ∈ monitoringOccasions occasions start timeOffset count, start - timeOffset ≤ o) ∧
      (monitoringOccasions occasions start timeOffset count).length ≤ count := by
  constructor
  · intro o ho
    have := List.mem_of_mem_take ho
    simpa using (List.mem_filter.1 this).2
  · simp [monitoringOccasions]
    omega

/-- With a PDCCH monitoring timer, the gap from the last monitoring occasion to the start of the
timer is at least the reported time. -/
@[req "REQ-38213-10.4D-014" "REQ-38213-10.4D-016"]
def timerGapOk (lastOccasion timerStart reported : Nat) : Bool :=
  decide (lastOccasion + reported ≤ timerStart)

/-- The PDCCH monitoring timer starts the configured time after the start of the first
monitoring occasion. -/
@[req "REQ-38213-10.4D-016"]
def timerStart (firstOccasion timeOffset : Nat) : Nat := firstOccasion + timeOffset

/-- The quasi co-location of the signal in connected state: the indicated unified TCI state when
a list is provided, else that of the CORESET pointed to by `lpwus-TCI-States`. -/
@[req "REQ-38213-10.4D-005"]
def connectedQcl {Tci : Type} (indicatedUnified : Option Tci) (coresetTci : Tci) : Tci :=
  indicatedUnified.getD coresetTci

/-- A detected codepoint starts PDCCH monitoring on all applicable serving cells of the cell
group. -/
@[req "REQ-38213-10.4D-013" "REQ-38213-10.4D-031"]
def cellsStartingPdcch (detected : Bool) (applicable : List Nat) : List Nat :=
  if detected then applicable else []

/-! ### Signal configuration assumptions -/

/-- In idle or inactive state the SCS is that of the initial DL BWP and of the SS/PBCH block
used to obtain SIB1. -/
@[req "REQ-38213-10.4C-005"]
def idleScsOk (signal initialBwp ssb : Nat) : Prop := signal = initialBwp ∧ signal = ssb

/-- The connected state uses the SCS of the active DL BWP. -/
@[req "REQ-38213-10.4D-006"]
def connectedScsOk (signal activeBwp : Nat) : Prop := signal = activeBwp

/-- The symbols of one LP-SS occasion are consecutive within a slot; one or two start symbols
can be provided. -/
@[req "REQ-38213-10.4C-006" "REQ-38213-10.4C-007"]
def lpssSymbols (start len : Nat) : List Nat := List.range' start len

/-- A slot starts LP-SS occasions when it matches the periodicity and offset counted from SFN
0. -/
@[req "REQ-38213-10.4C-008"]
def isLpssPeriodStart (period offset slot : Nat) : Bool := slot % period == offset

end FiveGLean.TS38213.LpWus
