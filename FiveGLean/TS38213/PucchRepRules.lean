/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 9.2.6: repeated PUCCH, availability of slots and overlaps
-/

namespace FiveGLean.TS38213.PucchRepRules

/-! ### Before dedicated configuration -/

/-- Before dedicated configuration the UE repeats the PUCCH over `N_repeat` slots, with hopping
as for the common resources, and takes its parameters from Table 9.2.1-1. -/
@[req "REQ-38213-9.2.6-003" "REQ-38213-9.2.6-004" "REQ-38213-9.2.6-005"]
def commonRepetition (nRepeat : Nat) (hopping : Bool) : Nat × Bool := (nRepeat, hopping)

/-- With `N_repeat > 1` the UCI is repeated over that many slots. -/
@[req "REQ-38213-9.2.6-010" "REQ-38213-9.2.6-011"]
def repeats {α : Type} (nRepeat : Nat) (uci : α) : List α := List.replicate nRepeat uci

theorem repeats_length {α : Type} (n : Nat) (u : α) : (repeats n u).length = n := by
  simp [repeats]

/-- With multipanel SFN and both TCI states, a repetition uses both filters at once. -/
@[req "REQ-38213-9.2.6-012"]
def filtersPerRepetition (sfn both : Bool) : Nat := if sfn ∧ both then 2 else 1

/-- Hopping within a slot is not expected for repetitions with inter-slot hopping or
bundling. -/
@[req "REQ-38213-9.2.6-020" "REQ-38213-9.2.6-025"]
def intraSlotAllowed (interSlot intraSlot : Bool) : Bool := !(interSlot && intraSlot)

/-- With hopping within a slot only, every slot uses the same pattern. -/
@[req "REQ-38213-9.2.6-026"]
def slotPattern (first second : Nat) (_slot : Nat) : Nat × Nat := (first, second)

theorem slotPattern_const (a b i j : Nat) : slotPattern a b i = slotPattern a b j := rfl

/-! ### Slots of unpaired spectrum -/

/-- The kind of a symbol for slot availability. -/
inductive Sym | uplink | flexible | sbfd | downlink
  deriving Repr, DecidableEq

/-- A symbol of a candidate block: not an SS/PBCH block symbol. -/
@[req "REQ-38213-9.2.6-028"]
def usable (s : Sym) (ssb : Bool) : Bool := !ssb && s != .downlink

/-- A slot is used when from the first symbol there are at least `nrofSymbols` consecutive
symbols that are all SBFD, or all UL or flexible, and not SS/PBCH block symbols. -/
@[req "REQ-38213-9.2.6-029" "REQ-38213-9.2.6-030" "REQ-38213-9.2.6-031"]
def slotFits (sym : Nat → Sym) (ssb : Nat → Bool) (first nrofSymbols : Nat) : Bool :=
  let run (p : Sym → Bool) :=
    (List.range nrofSymbols).all fun i => p (sym (first + i)) && !ssb (first + i)
  run (· == .sbfd) || run (fun s => s == .uplink || s == .flexible)

/-- A slot fits only if all its symbols are usable. -/
theorem slotFits_usable (sym : Nat → Sym) (ssb : Nat → Bool) (first n i : Nat)
    (h : slotFits sym ssb first n = true) (hi : i < n) :
    usable (sym (first + i)) (ssb (first + i)) = true := by
  unfold slotFits at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  unfold usable
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := h i hi
    simp [eq_of_beq h1, h2]
  · obtain ⟨h1, h2⟩ := h i hi
    simp only [beq_iff_eq] at h1
    rcases h1 with h1 | h1 <;> simp [h1, h2]

/-- Without `sbfd-Config2-Transmission` all the slots are SBFD, or all are not. -/
@[req "REQ-38213-9.2.6-032"]
def sbfdUniform (config2 : Bool) (slotIsSbfd : List Bool) : Bool :=
  config2 || slotIsSbfd.all id || slotIsSbfd.all (!·)

/-! ### Overlaps -/

/-- A repeated PUCCH overlapping a PUSCH (repetition type A or B, or TB over slots) that could
carry its UCI is sent, and the PUSCH is not in the overlapping slots. -/
@[req "REQ-38213-9.2.6-034" "REQ-38213-9.2.6-035"]
def puschSent (pucchRepeats : Nat) (overlapping canMultiplex : Bool) : Bool :=
  !(decide (1 < pucchRepeats) && overlapping && canMultiplex)

/-- A repeated PUCCH carries one UCI type. -/
@[req "REQ-38213-9.2.6-036"]
def singleType (nRepeat nTypes : Nat) : Bool := decide (nRepeat ≤ 1) || decide (nTypes ≤ 1)

/-- UCI type priority: HARQ-ACK, SR, CSI of higher priority, CSI of lower priority. -/
inductive Uci | harq | sr | csiHigh | csiLow
  deriving Repr, DecidableEq

def Uci.rank : Uci → Nat
  | .harq => 0
  | .sr => 1
  | .csiHigh => 2
  | .csiLow => 3

structure Pucch where
  uci : Uci
  startSlot : Nat
  firstSymbol : Nat
  duration : Nat
  deriving Repr, DecidableEq

/-- Whether `a` is kept over `b`: better UCI type, then earlier start slot. -/
def Pucch.wins (a b : Pucch) : Bool :=
  decide (a.uci.rank < b.uci.rank) ||
    (a.uci.rank == b.uci.rank && decide (a.startSlot ≤ b.startSlot))

/-- The transmitted PUCCH of an overlapping group. -/
@[req "REQ-38213-9.2.6-037"]
def choose (first : Pucch) (others : List Pucch) : Pucch :=
  others.foldl (fun best c => if best.wins c then best else c) first

theorem choose_mem (f : Pucch) (l : List Pucch) : choose f l ∈ f :: l := by
  induction l generalizing f with
  | nil => simp [choose]
  | cons c t ih =>
    have h := ih (if f.wins c then f else c)
    simp only [choose, List.foldl_cons] at h ⊢
    rcases List.mem_cons.1 h with h | h
    · split at h <;> simp_all
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The procedure repeats until no PUCCH overlaps a repeated one. -/
@[req "REQ-38213-9.2.6-041"]
def done (overlapWithRepeated : List Bool) : Bool := overlapWithRepeated.all (!·)

/-- Two spatial settings or power control sets, or two TCI states used together without
multipanel SFN, alternate over the repetitions. -/
@[req "REQ-38213-9.2.6-042" "REQ-38213-9.2.6-043" "REQ-38213-9.2.6-044"]
def twoSettings (twoSpatialOrPower twoTciBoth sfn : Bool) : Bool :=
  twoSpatialOrPower || (twoTciBoth && !sfn)

/-- A PUCCH answering a DCI format may only overlap PUCCHs that meet the timing conditions. -/
@[req "REQ-38213-9.2.6-048"]
def overlapExpected (answersDci otherMeets overlap : Bool) : Bool :=
  !(answersDci && overlap) || otherMeets

/-- With DAPS, a slot dropped for the target MCG still counts among the repetitions. -/
@[req "REQ-38213-9.2.6-050"]
def countedSlots (transmitted droppedForTarget : Nat) : Nat := transmitted + droppedForTarget

end FiveGLean.TS38213.PucchRepRules
