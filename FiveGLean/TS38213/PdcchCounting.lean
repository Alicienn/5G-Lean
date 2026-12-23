/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10.1: counting monitored PDCCH candidates

A candidate is not counted when an earlier one uses the same CCEs with the same scrambling and
DCI size, and the linked candidates of PDCCH repetition count as the UE reports.
-/

namespace FiveGLean.TS38213.PdcchCounting

/-- What makes two candidates indistinguishable for decoding. -/
structure Key where
  cces : List Nat
  scrambling : Nat
  dciSize : Nat
  deriving Repr, DecidableEq

/-- A candidate: its search space set, index, and key. -/
structure Candidate where
  set : Nat
  index : Nat
  key : Key
  deriving Repr, DecidableEq

/-- The counted candidates: the first of each key, the list being ordered by search space set
index and candidate index. -/
@[req "REQ-38213-10.1-225"]
def counted : List Candidate → List Candidate
  | [] => []
  | c :: rest => c :: (counted rest).filter (fun d => d.key != c.key)

theorem counted_subset (l : List Candidate) : ∀ c ∈ counted l, c ∈ l := by
  induction l with
  | nil => intro c hc; simp [counted] at hc
  | cons a t ih =>
    intro c hc
    simp only [counted, List.mem_cons, List.mem_filter] at hc
    rcases hc with h | ⟨h, _⟩
    · exact h ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih c h)

/-- No two counted candidates have the same key. -/
theorem counted_keys_nodup (l : List Candidate) : ((counted l).map (·.key)).Nodup := by
  induction l with
  | nil => simp [counted]
  | cons a t ih =>
    simp only [counted, List.map_cons, List.nodup_cons]
    constructor
    · simp [List.mem_map, List.mem_filter]
    · exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ih

/-- Every candidate has a counted representative with its key. -/
theorem counted_covers (l : List Candidate) :
    ∀ c ∈ l, ∃ d ∈ counted l, d.key = c.key := by
  induction l with
  | nil => simp
  | cons a t ih =>
    intro c hc
    rcases List.mem_cons.1 hc with h | h
    · exact ⟨a, List.mem_cons_self .., h ▸ rfl⟩
    · obtain ⟨d, hd, hk⟩ := ih c h
      by_cases hak : d.key = a.key
      · exact ⟨a, List.mem_cons_self .., hak ▸ hk⟩
      · refine ⟨d, ?_, hk⟩
        simp only [counted, List.mem_cons, List.mem_filter]
        exact Or.inr ⟨hd, by simp [hak]⟩

/-! ### Linked search space sets -/

/-- With two linked candidates the UE counts 2 or 3 (`searchSpaceLinkingId`, capability
`numBD-twoPDCCH`), or 1 or 2 (`searchSpaceLinkingId-CE`). -/
@[req "REQ-38213-10.1-201" "REQ-38213-10.1-202"]
def linkedCount (forCoverage : Bool) (capability : Nat) : Nat :=
  if forCoverage then (if capability == 1 then 1 else 2)
  else (if capability == 3 then 3 else 2)

theorem linkedCount_range (b : Bool) (c : Nat) :
    1 ≤ linkedCount b c ∧ linkedCount b c ≤ 3 := by
  unfold linkedCount
  cases b <;> simp <;> split <;> omega

/-- With Rel-16 span monitoring and 3 counts, the candidate in the later span counts twice. -/
@[req "REQ-38213-10.1-204" "REQ-38213-10.1-205" "REQ-38213-10.1-206" "REQ-38213-10.1-207"]
def laterSpanCount (r16 linked : Bool) (numBd : Nat) (inLaterSpan : Bool) : Nat :=
  if r16 && linked && numBd == 3 && inLaterSpan then 2 else 1

@[req "REQ-38213-10.1-208"]
theorem laterSpanCount_later : laterSpanCount true true 3 true = 2 := rfl

/-- A linked and an unlinked candidate of equal size using the same CCEs and scrambling: the
unlinked one is not counted and a detected DCI is the linked one. -/
@[req "REQ-38213-10.1-226" "REQ-38213-10.1-227" "REQ-38213-10.1-228" "REQ-38213-10.1-229"]
def unlinkedDuplicate (linkedKey otherKey : Key) : Bool := linkedKey == otherKey

@[req "REQ-38213-10.1-230"]
def interpretedAs {α : Type} (duplicate : Bool) (linkedFormat otherFormat : α) : α :=
  if duplicate then linkedFormat else otherFormat

/-- With the PBCH payload bit set and the UE capability, each Type0-PDCCH CSS candidate monitored
in slot `n0 + 1` counts as two candidates. -/
@[req "REQ-38213-10.1-210"]
def type0Count (bit capable : Bool) : Nat := if bit && capable then 2 else 1

/-- Linked CORESETs carry the TCI field in both or in neither, and have the same
`coresetPoolIndex` value 1 or not. -/
@[req "REQ-38213-10.1-199" "REQ-38213-10.1-200"]
def linkedCoresetsOk (tci1 tci2 : Bool) (pool1 pool2 : Nat) : Bool :=
  tci1 == tci2 && (pool1 == 1) == (pool2 == 1)

/-- Linked candidates of AL 8 and AL 16 with one symbol non-interleaved CORESETs start at
different CCEs. -/
@[req "REQ-38213-10.1-203" "REQ-38213-10.1-236"]
def linkedStartsOk (nonInterleavedOneSymbol : Bool) (first8 first16 : Nat) : Bool :=
  !nonInterleavedOneSymbol || first8 != first16

/-- Without linking, identical CCEs, scrambling and size occur only in the first span. -/
@[req "REQ-38213-10.1-209"]
def duplicateSpanOk (duplicate : Bool) (span : Nat) : Bool := !duplicate || span == 0

/-- No DL or UL unicast DCI with a sidelink DCI in the same occasion for one cell. -/
@[req "REQ-38213-10.1-224"]
def noSidelinkClash (unicastOrBroadcast sidelink : Bool) : Bool := !(unicastOrBroadcast && sidelink)

/-- `freqMonitorLocations` needs intra-cell guard bands. -/
@[req "REQ-38213-10.1-211"]
def locationsAllowed (noGuardBands locations : Bool) : Bool := !(noGuardBands && locations)

end FiveGLean.TS38213.PdcchCounting
