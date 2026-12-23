/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PucchTdd

/-!
# TS 36.213 clauses 10.1.3A, 10.1.4 and 10.1.5: FDD-TDD bits, ACK repetition and SR

The number of HARQ-ACK bits with a TDD primary cell, HARQ-ACK repetition on PUCCH, and the SR
periodicity and offset of Tables 10.1.5-1, -1A and -1B. Every configuration index of those
tables gives an offset below its period, every period divides the system frame cycle, and the
index, period and offset determine each other.
-/

namespace FiveGLean.TS36213.Pucch

/-! ### FDD-TDD bits and repetition -/

/-- With a TDD primary cell, the bits of the uplink subframe: the sum over the cells. -/
@[req "REQ-36213-10.1.3A-001"]
def fddTddPcellBits (cells : List Nat) : Nat := tddAckBits cells

/-- The resources of a repeated HARQ-ACK: with a control channel, the derived resource once and
then the configured one; without, the configured one every time. `nRep` includes the first
transmission. -/
@[req "REQ-36213-10.1.4-001" "REQ-36213-10.1.4-002" "REQ-36213-10.1.4-003"]
def repetitionResources {α : Type} (nRep : Nat) (derived : Option α) (configured : α) :
    List α :=
  match derived, nRep with
  | some d, n + 1 => d :: List.replicate n configured
  | _, n => List.replicate n configured

/-- The response is transmitted `nRep` times. -/
theorem repetitionResources_length {α : Type} (n : Nat) (d : Option α) (c : α) :
    (repetitionResources n d c).length = n := by
  unfold repetitionResources
  split <;> simp

/-! ### Scheduling request -/

/-- The SR resource: the configured one, or multiplexed with a HARQ-ACK of format 3, 4 or 5
(`none`). -/
@[req "REQ-36213-10.1.5-001" "REQ-36213-10.1.5-002"]
def srResource {α : Type} (largeAckFormat : Bool) (configured : α) : Option α :=
  if largeAckFormat then none else some configured

/-- A row range of an SR configuration table: the first and last index and the period. The
offset is the index minus the first one. -/
structure SrRow where
  first : Nat
  last : Nat
  period : Nat

/-- Table 10.1.5-1: subframe-SR, periods in ms. -/
def srSubframeRows : List SrRow :=
  [⟨0, 4, 5⟩, ⟨5, 14, 10⟩, ⟨15, 34, 20⟩, ⟨35, 74, 40⟩, ⟨75, 154, 80⟩, ⟨155, 156, 2⟩,
    ⟨157, 157, 1⟩]

/-- Table 10.1.5-1A: slot-SR, periods in slots. -/
def srSlotRows : List SrRow :=
  [⟨0, 0, 1⟩, ⟨1, 2, 2⟩, ⟨3, 6, 4⟩, ⟨7, 16, 10⟩, ⟨17, 36, 20⟩]

/-- Table 10.1.5-1B: subslot-SR, periods in subslots. -/
def srSubslotRows : List SrRow :=
  [⟨0, 0, 1⟩, ⟨1, 2, 2⟩, ⟨3, 5, 3⟩, ⟨6, 9, 4⟩, ⟨10, 14, 5⟩, ⟨15, 20, 6⟩, ⟨21, 32, 12⟩,
    ⟨33, 62, 30⟩, ⟨63, 122, 60⟩]

/-- The period and offset of configuration index `i`. -/
@[req "REQ-36213-10.1.5-001"]
def srConfig (rows : List SrRow) (i : Nat) : Option (Nat × Nat) :=
  (rows.find? fun r => decide (r.first ≤ i ∧ i ≤ r.last)).map fun r => (r.period, i - r.first)

/-- A table is consistent when its index ranges are contiguous from 0 and each range holds one
index per offset of its period. -/
def srContiguous : Nat → List SrRow → Bool
  | _, [] => true
  | next, r :: rest =>
    r.first == next && r.last + 1 == r.first + r.period && srContiguous (r.last + 1) rest

/-- The three tables are consistent: indices run without gaps, and each period has exactly its
own number of offsets. -/
theorem srTables_contiguous :
    srContiguous 0 srSubframeRows = true ∧ srContiguous 0 srSlotRows = true ∧
      srContiguous 0 srSubslotRows = true := by
  decide

/-- The periods divide the number of subframes, slots and subslots of the 1024-frame cycle, so
the SR instances stay periodic across the wrap of the system frame number. -/
theorem srPeriods_divide_cycle :
    (∀ r ∈ srSubframeRows, 10 * 1024 % r.period = 0) ∧
      (∀ r ∈ srSlotRows, 20 * 1024 % r.period = 0) ∧
      (∀ r ∈ srSubslotRows, 60 * 1024 % r.period = 0) := by
  decide

/-- The time index of subslot `nSub` of slot `ns` of frame `nf`: `60 n_f + 6 ⌊n_s / 2⌋ +
n_sub`. -/
def subslotIndex (nf ns nSub : Nat) : Nat := 60 * nf + 6 * (ns / 2) + nSub

/-- An SR instance: the time index `t` (subframe `10 n_f + ⌊n_s / 2⌋`, slot `20 n_f + n_s` or
`subslotIndex`) is congruent to the offset. -/
@[req "REQ-36213-10.1.5-001" "REQ-36213-10.1.5-003"]
def isSrInstance (period offset t : Nat) : Bool := decide ((t + period - offset % period)
  % period = 0)

/-- With an offset below the period, the instances are the times `t ≡ offset`. -/
theorem isSrInstance_iff (period offset t : Nat) (h : offset < period) :
    isSrInstance period offset t = true ↔ t % period = offset := by
  unfold isSrInstance
  rw [decide_eq_true_iff, Nat.mod_eq_of_lt h]
  have h1 := Nat.mod_lt t (show 0 < period by omega)
  have h2 : t + period - offset = period * (t / period) + (t % period + period - offset) := by
    have := Nat.div_add_mod t period
    omega
  rw [h2, Nat.mul_add_mod]
  by_cases h3 : offset ≤ t % period
  · rw [show t % period + period - offset = period + (t % period - offset) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The subframes of a BL/CE SR transmission: one subframe from the start, or `nRep`
consecutive BL/CE uplink subframes from it (searched in the next `window` subframes). -/
@[req "REQ-36213-10.1.5-003"]
def blceSrSubframes (blceUl : Nat → Bool) (window start nRep : Nat) : List Nat :=
  if nRep = 1 then [start]
  else (((List.range window).map (start + ·)).filter blceUl).take nRep

/-- With repetitions, only BL/CE uplink subframes are used, none before the start. -/
theorem blceSrSubframes_spec (blceUl : Nat → Bool) (window start nRep : Nat) (h : nRep ≠ 1) :
    ∀ x ∈ blceSrSubframes blceUl window start nRep, blceUl x = true ∧ start ≤ x := by
  intro x hx
  unfold blceSrSubframes at hx
  rw [ite_eq_right h] at hx
  have := List.mem_of_mem_take hx
  rw [List.mem_filter, List.mem_map] at this
  obtain ⟨⟨a, _, rfl⟩, hb⟩ := this
  exact ⟨hb, Nat.le_add_right _ _⟩

end FiveGLean.TS36213.Pucch
