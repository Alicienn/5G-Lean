/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.SlotFormat

/-!
# TS 38.213 clauses 9.2.4 and 9.2.6: SR occasions and PUCCH repetition

* Clause 9.2.4: scheduling request (and LRR) transmission occasions in a PUCCH
  (periodicity in slots or symbols, offset), positive-SR-only transmission.
* Clause 9.2.6: repetition over `N` slots (number of repetitions, Msg4
  HARQ-ACK repetitions, sub-slot length, inter-slot frequency hopping with and
  without DMRS bundling, slots available for unpaired spectrum, drop of a
  repetition without enough symbols, overlap between repetitions and other
  PUCCHs by UCI priority, alternation of two spatial settings).

Time is counted in absolute slots; a slot has 14 symbols. The equations of the
clause are absent from the converted text (AMB-3801); they follow the published
specification.
-/

namespace FiveGLean.TS38213

/-! ### Clause 9.2.4: SR occasions -/

/-- Periodicity of an SR configuration (`periodicityAndOffset`): in symbols
(`< 1` slot) or in slots. -/
inductive SrPeriod
  | symbols (n : Nat)
  | slots (n : Nat)
  deriving DecidableEq, Repr

/-- Slot-based SR occasion: slot `n` (absolute) is an occasion iff
`(n − o) mod k = 0` for a periodicity `k ≥ 2` slots; every slot is an occasion
for `k = 1` (then the offset is 0). -/
@[req "REQ-38213-9.2.4-008" "REQ-38213-9.2.4-009"]
def srSlotOccasion (k o n : Nat) : Bool :=
  if k = 1 then true else decide (0 < k) && (((n : Int) - o) % k == 0)

/-- Symbol-based SR occasion: the occasion starts in symbol `l` of absolute slot
`n` iff `(14 n + l − l0 − o) mod k = 0` where `l0` is `startingSymbolIndex`. -/
@[req "REQ-38213-9.2.4-010"]
def srSymbolOccasion (k o l0 n l : Nat) : Bool :=
  decide (0 < k) && ((((14 * n + l : Nat) : Int) - l0 - o) % k == 0)

/-- A configured SR occasion exists in absolute slot `n` (symbol-granular
periodicities: at least one starting symbol of the slot is an occasion). -/
def SrPeriod.occasionInSlot (p : SrPeriod) (o l0 n : Nat) : Bool :=
  match p with
  | .slots k => srSlotOccasion k o n
  | .symbols k => (List.range 14).any fun l => srSymbolOccasion k o l0 n l

/-- The PUCCH of an SR occasion is dropped when the slot offers fewer symbols
than `nrofSymbols`. -/
@[req "REQ-38213-9.2.4-011"]
def srOccasionUsable (availableSymbols nrofSymbols : Nat) : Bool :=
  nrofSymbols ≤ availableSymbols

/-- The UE transmits the PUCCH of an SR configuration only for a positive SR
(and only when the occasion is usable). -/
@[req "REQ-38213-9.2.4-011" "REQ-38213-9.2.4-013"]
def srTransmit (positive : Bool) (availableSymbols nrofSymbols : Nat) : Bool :=
  positive && srOccasionUsable availableSymbols nrofSymbols

/-- The SR priority index is 0 when `phy-PriorityIndex` is not provided. -/
@[req "REQ-38213-9.2.4-005" "REQ-38213-9.2.4-006"]
def srPriority (phyPriorityIndex : Option Nat) : Nat := phyPriorityIndex.getD 0

/-- Link recovery request configuration choice (clause 6, via 9.2.4): with only
the first configuration `schedulingRequestID-BFR` both sets use it; with both
configurations set 1 uses the first and set 2 the second. -/
@[req "REQ-38213-6-059" "REQ-38213-6-060" "REQ-38213-6-061"]
def lrrConfig (hasSecond : Bool) (set : Nat) : Nat :=
  if hasSecond && set == 2 then 2 else 1

theorem srSlotOccasion_every_slot (o n : Nat) : srSlotOccasion 1 o n = true := by
  simp [srSlotOccasion]

/-- A slot occasion repeats with its period. -/
theorem srSlotOccasion_periodic (k o n : Nat) (hk : 2 ≤ k) (_h : o ≤ n)
    (hocc : srSlotOccasion k o n = true) : srSlotOccasion k o (n + k) = true := by
  have hk1 : k ≠ 1 := by omega
  simp only [srSlotOccasion, hk1, ite_false, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hocc ⊢
  refine ⟨by omega, ?_⟩
  have h2 := hocc.2
  have : ((n + k : Nat) : Int) - o = ((n : Int) - o) + k := by omega
  rw [this, Int.add_emod_right]
  exact h2

/-! ### Clause 9.2.6: number of repetitions -/

/-- Number of repetition slots `N`: `pucch-RepetitionNrofSlots` when the PUCCH
resource is indicated by a DCI format and includes it, otherwise `nrofSlots`. -/
@[req "REQ-38213-9.2.6-006" "REQ-38213-9.2.6-007" "REQ-38213-9.2.6-008"]
def repetitionCount (byDci : Bool) (pucchRepetitionNrofSlots nrofSlots : Option Nat) :
    Option Nat :=
  match byDci, pucchRepetitionNrofSlots with
  | true, some n => some n
  | _, _ => nrofSlots

/-- Msg4 HARQ-ACK repetitions: `numberOfMsg4HARQ-ACK-Repetitions` provides a
list; when it has more than one value the DAI field of the DCI format 1_0
(scrambled by TC-RNTI) selects among them. -/
@[req "REQ-38213-9.2.6-001" "REQ-38213-9.2.6-002"]
def msg4Repetitions (values : List Nat) (dai : Nat) : Option Nat :=
  match values with
  | [v] => some v
  | _ => values[dai]?

/-- Symbols of a "slot" for repetition: `subslotLengthForPUCCH` when provided,
otherwise 14. -/
@[req "REQ-38213-9.2.6-009"]
def repSlotLength (subslot : Option Nat) : Nat := subslot.getD 14

/-- First symbol of every repetition: `startingSymbolIndex`, or
`startingSymbolIndex mod subslotLengthForPUCCH` with sub-slots. -/
@[req "REQ-38213-9.2.6-013" "REQ-38213-9.2.6-014"]
def repFirstSymbol (startingSymbolIndex : Nat) (subslot : Option Nat) : Nat :=
  match subslot with
  | none => startingSymbolIndex
  | some l => if l = 0 then startingSymbolIndex else startingSymbolIndex % l

theorem repFirstSymbol_lt (s l : Nat) (hl : 0 < l) : repFirstSymbol s (some l) < l := by
  simp only [repFirstSymbol]
  split
  · omega
  · exact Nat.mod_lt _ hl

/-! ### Inter-slot frequency hopping -/

/-- Hopping per slot (no DMRS bundling): repetition counter `i` counts every
slot from the first indicated slot (number 0), transmitted or not; even counters
use the first PRB, odd counters the second hop PRB. -/
@[req "REQ-38213-9.2.6-017" "REQ-38213-9.2.6-018" "REQ-38213-9.2.6-019"]
def hopPrbPerSlot (startingPrb secondHopPrb i : Nat) : Nat :=
  if i % 2 = 0 then startingPrb else secondHopPrb

/-- Hopping per interval of `w` consecutive slots with `pucch-DMRS-Bundling`
enabled: `w = pucch-FrequencyHoppingInterval` if provided, otherwise
`pucch-TimeDomainWindowLength`; the interval number is `⌊i / w⌋`. -/
@[req "REQ-38213-9.2.6-022" "REQ-38213-9.2.6-023" "REQ-38213-9.2.6-024"]
def hopPrbPerInterval (startingPrb secondHopPrb w i : Nat) : Nat :=
  if w = 0 then startingPrb else if (i / w) % 2 = 0 then startingPrb else secondHopPrb

/-- Hopping interval length. -/
def hopInterval (frequencyHoppingInterval timeDomainWindowLength : Option Nat) : Option Nat :=
  match frequencyHoppingInterval with
  | some w => some w
  | none => timeDomainWindowLength

/-- Which PRB the repetition `i` uses. `interslot` is `interslotFrequencyHopping`,
`bundling` is `pucch-DMRS-Bundling = enabled`, `intraslot` is intra-slot hopping
(then the pattern inside each slot is the same in every slot and there is no
inter-slot hopping). -/
@[req "REQ-38213-9.2.6-015" "REQ-38213-9.2.6-016" "REQ-38213-9.2.6-021"
  "REQ-38213-9.2.6-026"]
def repetitionPrb (interslot bundling : Bool) (w : Nat) (startingPrb secondHopPrb i : Nat) : Nat :=
  if !interslot then startingPrb
  else if bundling then hopPrbPerInterval startingPrb secondHopPrb w i
  else hopPrbPerSlot startingPrb secondHopPrb i

/-- Without inter-slot hopping every repetition uses the first PRB. -/
theorem repetitionPrb_noHop (b : Bool) (w s h i : Nat) : repetitionPrb false b w s h i = s := by
  simp [repetitionPrb]

/-- A PRB used by a hopping repetition is one of the two configured PRBs. -/
theorem repetitionPrb_mem (hop b : Bool) (w s h i : Nat) :
    repetitionPrb hop b w s h i = s ∨ repetitionPrb hop b w s h i = h := by
  unfold repetitionPrb hopPrbPerInterval hopPrbPerSlot
  by_cases h1 : hop <;> by_cases h2 : b <;> by_cases h3 : w = 0 <;>
    by_cases h4 : (i / w) % 2 = 0 <;> by_cases h5 : i % 2 = 0 <;> simp [*]

/-! ### Slots available for the repetitions -/

/-- Unpaired spectrum: a slot is available when its symbol `first` is UL or
flexible and not an SS/PBCH block symbol, and the `nsym` consecutive symbols
starting there are UL or flexible and not SS/PBCH block symbols
(`sym s` is the symbol type, `ssb s` tells SS/PBCH block symbols). -/
@[req "REQ-38213-9.2.6-029" "REQ-38213-9.2.6-030" "REQ-38213-9.2.6-031"]
def slotAvailable (sym : Nat → SlotFormat.Sym) (ssb : Nat → Bool) (first nsym : Nat) : Bool :=
  decide (first + nsym ≤ 14) &&
  (List.range nsym).all fun d =>
    let s := first + d
    (match sym s with | .D => false | _ => true) && !ssb s

/-- Slots chosen for the `n` repetitions: scanning absolute slots from `start`
(at most `fuel` of them) and keeping the available ones until `n` are found.
For paired spectrum (and SUL) every slot is available, so the repetitions use
the `n` consecutive slots (clause 9.2.6, paired case). -/
@[req "REQ-38213-9.2.6-029" "REQ-38213-9.2.6-033"]
def collectSlots (avail : Nat → Bool) (start n fuel : Nat) : List Nat :=
  match fuel, n with
  | 0, _ => []
  | _, 0 => []
  | f + 1, n + 1 =>
    if avail start then start :: collectSlots avail (start + 1) n f
    else collectSlots avail (start + 1) (n + 1) f

theorem collectSlots_length_le (avail : Nat → Bool) (start n fuel : Nat) :
    (collectSlots avail start n fuel).length ≤ n := by
  induction fuel generalizing start n with
  | zero => simp [collectSlots]
  | succ f ih =>
    cases n with
    | zero => simp [collectSlots]
    | succ n =>
      simp only [collectSlots]
      split
      · simpa using ih (start + 1) n
      · exact ih (start + 1) (n + 1)

theorem collectSlots_avail (avail : Nat → Bool) (start n fuel : Nat) :
    ∀ x ∈ collectSlots avail start n fuel, avail x = true := by
  induction fuel generalizing start n with
  | zero => simp [collectSlots]
  | succ f ih =>
    cases n with
    | zero => simp [collectSlots]
    | succ n =>
      simp only [collectSlots]
      split
      · rename_i h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact ih _ _ x hx
      · exact ih _ _

theorem collectSlots_ge (avail : Nat → Bool) (start n fuel : Nat) :
    ∀ x ∈ collectSlots avail start n fuel, start ≤ x := by
  induction fuel generalizing start n with
  | zero => simp [collectSlots]
  | succ f ih =>
    cases n with
    | zero => simp [collectSlots]
    | succ n =>
      simp only [collectSlots]
      split
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_of_succ_le (ih _ _ x hx)
      · intro x hx
        exact Nat.le_of_succ_le (ih _ _ x hx)

/-- Paired spectrum: all slots are available, so the first `n` slots from
`start` are used. -/
theorem collectSlots_paired (start n : Nat) :
    collectSlots (fun _ => true) start n n = (List.range n).map (start + ·) := by
  induction n generalizing start with
  | zero => simp [collectSlots]
  | succ n ih =>
    simp only [collectSlots, ite_true]
    rw [ih (start + 1), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp]
    omega

/-! ### Outcome of each counted slot -/

/-- What happens to the repetition of one counted slot. -/
inductive RepOutcome
  | sent
  /-- fewer symbols available than `nrofSymbols` -/
  | tooFewSymbols
  /-- dropped because of an overlapping higher priority PUCCH -/
  | overlapDropped
  deriving DecidableEq, Repr

/-- Outcome of a counted slot. A slot in which the UE does not transmit
(insufficient symbols or overlap with another PUCCH) is still counted in the
number of slots. -/
@[req "REQ-38213-9.2.6-027" "REQ-38213-9.2.6-049"]
def repOutcome (symbolsAvailable nrofSymbols : Nat) (overlapLost : Bool) : RepOutcome :=
  if symbolsAvailable < nrofSymbols then .tooFewSymbols
  else if overlapLost then .overlapDropped
  else .sent

/-- The schedule of one PUCCH with repetitions: one outcome per counted slot,
so exactly `N` outcomes however many repetitions are dropped. -/
def repSchedule (slots : List Nat) (symbols : Nat → Nat) (nrofSymbols : Nat)
    (lost : Nat → Bool) : List (Nat × RepOutcome) :=
  slots.map fun s => (s, repOutcome (symbols s) nrofSymbols (lost s))

theorem repSchedule_length (slots : List Nat) (symbols : Nat → Nat) (nrofSymbols : Nat)
    (lost : Nat → Bool) : (repSchedule slots symbols nrofSymbols lost).length = slots.length := by
  simp [repSchedule]

/-! ### Overlap of PUCCHs with repetitions -/

/-- UCI type priority: HARQ-ACK > SR > CSI with higher priority > CSI with lower
priority. Larger number = higher priority. -/
inductive UciKind
  | csiLow | csiHigh | sr | harq
  deriving DecidableEq, Repr

def UciKind.rank : UciKind → Nat
  | .csiLow => 0 | .csiHigh => 1 | .sr => 2 | .harq => 3

/-- A PUCCH (with or without repetitions) taking part in the overlap resolution:
the UCI type it carries and its first slot. -/
structure RepPucch where
  kind : UciKind
  startSlot : Nat
  deriving DecidableEq, Repr

/-- The PUCCH that is transmitted among overlapping PUCCHs: the one with the
highest UCI priority; among several of the same highest priority, the one that
starts at the earliest slot (the UE does not expect two of them to start in the
same slot; the first in list order is taken). All the others are not
transmitted. -/
@[req "REQ-38213-9.2.6-037" "REQ-38213-9.2.6-038" "REQ-38213-9.2.6-039"
  "REQ-38213-9.2.6-040"]
def repWinner (ps : List RepPucch) : Option RepPucch :=
  ps.foldl (fun acc p =>
    match acc with
    | none => some p
    | some w =>
      if w.kind.rank < p.kind.rank then some p
      else if w.kind.rank = p.kind.rank && p.startSlot < w.startSlot then some p
      else some w) none

/-- The winner is one of the candidates. -/
theorem repWinner_mem (ps : List RepPucch) (w : RepPucch) (h : repWinner ps = some w) :
    w ∈ ps := by
  unfold repWinner at h
  suffices H : ∀ (acc : Option RepPucch) (l : List RepPucch),
      (∀ a, acc = some a → a ∈ ps ∨ a ∈ l ∨ True) →
      ∀ w, List.foldl (fun acc p =>
        match acc with
        | none => some p
        | some w =>
          if w.kind.rank < p.kind.rank then some p
          else if w.kind.rank = p.kind.rank && p.startSlot < w.startSlot then some p
          else some w) acc l = some w → (acc = some w ∨ w ∈ l) by
    rcases H none ps (by simp) w h with h1 | h1
    · cases h1
    · exact h1
  intro acc l _
  induction l generalizing acc with
  | nil => intro w h; simp at h; exact Or.inl h
  | cons p t ih =>
    intro w h
    simp only [List.foldl_cons] at h
    have step : ∀ (a : Option RepPucch), (a = some w ∨ w ∈ t) →
        (acc = some w ∨ w ∈ p :: t) ∨ (∃ x, a = some x ∧ x = w ∧ (x = p ∨ acc = some x)) ∨ True := by
      intro _ _; exact Or.inr (Or.inr trivial)
    cases acc with
    | none =>
      simp only at h
      rcases ih (some p) (by simp) w h with h1 | h1
      · right; simp at h1; simp [h1]
      · right; exact List.mem_cons_of_mem _ h1
    | some a =>
      simp only at h
      split at h
      · rcases ih (some p) (by simp) w h with h1 | h1
        · right; simp at h1; simp [h1]
        · right; exact List.mem_cons_of_mem _ h1
      · split at h
        · rcases ih (some p) (by simp) w h with h1 | h1
          · right; simp at h1; simp [h1]
          · right; exact List.mem_cons_of_mem _ h1
        · rcases ih (some a) (by simp) w h with h1 | h1
          · left; exact h1
          · right; exact List.mem_cons_of_mem _ h1

/-- PUCCH with repetitions overlapping a PUSCH (repetition type A or multi-slot
TB): when UCI multiplexing in the PUSCH is possible in the overlapping slots,
the PUCCH is transmitted and the PUSCH is not. -/
@[req "REQ-38213-9.2.6-034" "REQ-38213-9.2.6-035"]
def pucchRepVsPusch (muxConditionsMet : Bool) : Bool := muxConditionsMet

/-! ### Two spatial settings / power control sets -/

/-- Setting (0 = first, 1 = second) used by repetition `i` (counted from 0) when
the PUCCH resource has two spatial settings: `cyclicMapping` alternates, the
sequential mapping uses each setting for two consecutive repetitions. -/
@[req "REQ-38213-9.2.6-045" "REQ-38213-9.2.6-046" "REQ-38213-9.2.6-047"]
def spatialSetting (cyclic : Bool) (i : Nat) : Nat :=
  if cyclic then i % 2 else (i / 2) % 2

theorem spatialSetting_lt (c : Bool) (i : Nat) : spatialSetting c i < 2 := by
  unfold spatialSetting
  split <;> omega

end FiveGLean.TS38213
