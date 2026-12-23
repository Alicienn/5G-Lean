/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Services

/-!
# TS 31.102: the phonebook (clauses 4.4.2, 5.3.1, 5.3.2)

Dialling numbers and their EXT1 extension chains, the order of creation and deletion, shared
records, hidden entries, the UID and change counter used for synchronisation and the structure
rules of the phonebook reference file.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Dialling number strings (clauses 4.4.2.3, 4.4.2.4) -/

/-- A half octet of a dialling number: '0' to '9', '*', '#', pause, wild and expansion; 'F' is
only the filler. -/
abbrev DialDigit := Fin 15

/-- Two digits in each byte, low nibble first. -/
def packDial : List DialDigit → Bytes
  | [] => []
  | [d] => [ofNibbles 15 ⟨d.val, by omega⟩]
  | a :: b :: r => ofNibbles ⟨b.val, by omega⟩ ⟨a.val, by omega⟩ :: packDial r

/-- The excess nibbles at the end of a number are 'F'. -/
@[req "REQ-31102-4.4.2.3-007" "REQ-31102-4.4.2.3-008" "REQ-31102-4.4.2.4-001"]
def encodeDial (size : Nat) (ds : List DialDigit) : Bytes := padFF size (packDial ds)

def nibblesOf (bs : Bytes) : List (Fin 16) := bs.flatMap fun b => [lo b, hi b]

def decodeDial (bs : Bytes) : List DialDigit :=
  ((nibblesOf bs).takeWhile (fun n => decide (n.val < 15))).filterMap fun n =>
    if h : n.val < 15 then some ⟨n.val, h⟩ else none

theorem nibblesOf_pad (k : Nat) :
    nibblesOf (List.replicate k 0xFF) = List.replicate (2 * k) 15 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : nibblesOf (List.replicate (k + 1) 0xFF) =
        15 :: 15 :: nibblesOf (List.replicate k 0xFF) := by
      simp only [List.replicate_succ, nibblesOf, List.flatMap_cons]
      have h1 : lo 0xFF = 15 := by decide
      have h2 : hi 0xFF = 15 := by decide
      rw [h1, h2]; rfl
    rw [e, ih, Nat.mul_succ]
    rfl

theorem decode_nibbles_of (ds : List DialDigit) (tail : List (Fin 16))
    (ht : tail = [] ∨ tail.head? = some 15) :
    ((ds.map (fun d : DialDigit => (⟨d.val, by omega⟩ : Fin 16)) ++ tail).takeWhile
        (fun n => decide (n.val < 15))).filterMap
        (fun n => if h : n.val < 15 then some ⟨n.val, h⟩ else none) = ds := by
  have h1 : ∀ x ∈ ds.map (fun d : DialDigit => (⟨d.val, by omega⟩ : Fin 16)),
      decide (x.val < 15) = true := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true d.isLt
  have h2 : tail.takeWhile (fun n => decide (n.val < 15)) = [] := by
    cases tail with
    | nil => rfl
    | cons a r =>
      have ha : a = 15 := by simpa using ht
      subst ha
      rfl
  rw [List.takeWhile_append_of_pos h1, h2, List.append_nil, List.filterMap_map]
  induction ds with
  | nil => rfl
  | cons d r ih =>
    have ih' := ih (fun x hx => h1 x (by simp only [List.map_cons, List.mem_cons]; exact .inr hx))
    have e : ((fun n : Fin 16 => if h : n.val < 15 then some (⟨n.val, h⟩ : DialDigit) else none) ∘
        fun d : DialDigit => (⟨d.val, by omega⟩ : Fin 16)) d = some d := dite_eq_left d.isLt
    rw [List.filterMap_cons_some e, ih']

theorem nibblesOf_packDial (ds : List DialDigit) :
    nibblesOf (packDial ds) =
      ds.map (fun d : DialDigit => (⟨d.val, by omega⟩ : Fin 16)) ++
        (if ds.length % 2 = 1 then [15] else []) := by
  induction ds using packDial.induct with
  | case1 => rfl
  | case2 d => simp [packDial, nibblesOf]
  | case3 a b r ih =>
    have e : nibblesOf (packDial (a :: b :: r)) =
        ⟨a.val, by omega⟩ :: ⟨b.val, by omega⟩ :: nibblesOf (packDial r) := by
      simp [packDial, nibblesOf]
    rw [e, ih]
    have l : (a :: b :: r).length % 2 = r.length % 2 := by simp; omega
    rw [l]
    simp

theorem decodeDial_encodeDial (size : Nat) (ds : List DialDigit) :
    decodeDial (encodeDial size ds) = ds := by
  unfold decodeDial encodeDial padFF
  have e : nibblesOf (packDial ds ++ List.replicate (size - (packDial ds).length) 0xFF) =
      nibblesOf (packDial ds) ++
        nibblesOf (List.replicate (size - (packDial ds).length) 0xFF) := by
    simp [nibblesOf]
  rw [e, nibblesOf_packDial, nibblesOf_pad, List.append_assoc]
  refine decode_nibbles_of ds _ ?_
  by_cases h : ds.length % 2 = 1
  · simp [h]
  · simp only [h, ite_false, List.nil_append]
    cases 2 * (size - (packDial ds).length) with
    | zero => simp
    | succ n => simp [List.replicate_succ]

/-- A number that is not a dialling number (a control string) has TON/NPI 'FF'. -/
@[req "REQ-31102-4.4.2.3-006"]
def tonNpi (isDiallingNumber : Bool) (value : UInt8) : UInt8 :=
  if isDiallingNumber then value else 0xFF

/-- An unused capability or extension record identifier is 'FF'. -/
@[req "REQ-31102-4.4.2.3-009" "REQ-31102-4.4.2.3-010" "REQ-31102-4.4.2.9-002"
  "REQ-31102-4.4.2.9-003"]
def recordIdByte : Option UInt8 → UInt8
  | some r => r
  | none => 0xFF

/-! ## Extension chains (clause 5.3.2) -/

/-- Split a digit string in blocks of 20 digits (10 bytes). -/
def chunks20 {α : Type} (l : List α) : List (List α) :=
  if h : l = [] then []
  else
    have : (l.drop 20).length < l.length := by
      have : 0 < l.length := List.length_pos_iff.2 h
      simp only [List.length_drop]; omega
    l.take 20 :: chunks20 (l.drop 20)
termination_by l.length

theorem flatten_chunks20 {α : Type} (l : List α) : (chunks20 l).flatten = l := by
  induction l using chunks20.induct with
  | case1 => simp [chunks20]
  | case2 l h _ ih =>
    rw [chunks20, dite_eq_right h, List.flatten_cons, ih, List.take_append_drop]

theorem chunks20_bound {α : Type} (l : List α) : ∀ c ∈ chunks20 l, c.length ≤ 20 := by
  induction l using chunks20.induct with
  | case1 => simp [chunks20]
  | case2 l h _ ih =>
    intro c hc
    rw [chunks20, dite_eq_right h, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp; omega
    · exact ih c hc

/-- An "additional data" record of EF_EXT1: up to 20 digits and the next record. -/
structure ExtRecord where
  data : List DialDigit
  next : Option Nat

/-- The records written for the blocks, at the free records `nums`: each points to the next. -/
def linkExt : List Nat → List (List DialDigit) → List (Nat × ExtRecord)
  | n :: ns, c :: cs => (n, ⟨c, if cs = [] then none else ns.head?⟩) :: linkExt ns cs
  | _, _ => []

/-- Follow a chain from a record identifier. -/
def followExt (file : Nat → Option ExtRecord) : Nat → Option Nat → List DialDigit
  | 0, _ => []
  | _ + 1, none => []
  | k + 1, some n =>
    match file n with
    | some r => r.data ++ followExt file k r.next
    | none => []

theorem followExt_linkExt (file : Nat → Option ExtRecord) (nums : List Nat)
    (cs : List (List DialDigit)) (h : cs.length ≤ nums.length)
    (hf : ∀ p ∈ linkExt nums cs, file p.1 = some p.2) :
    followExt file cs.length (if cs = [] then none else nums.head?) = cs.flatten := by
  induction cs generalizing nums with
  | nil => rfl
  | cons c cs ih =>
    cases nums with
    | nil => simp at h
    | cons n ns =>
      have h1 : file n = some ⟨c, if cs = [] then none else ns.head?⟩ :=
        hf (n, ⟨c, if cs = [] then none else ns.head?⟩) (by simp [linkExt])
      have h2 := ih ns (by simp at h; omega) fun p hp => hf p (by simp [linkExt, hp])
      have e : (if c :: cs = [] then (none : Option Nat) else (n :: ns).head?) = some n := by simp
      rw [e, List.length_cons, followExt]
      simp only [h1]
      rw [h2, List.flatten_cons]

/-- What the ME writes for a dialling number: up to 20 digits in EF_ADN, the rest in a chain of
free EXT1 records; the length byte of an extended number is 11. -/
structure StoredNumber where
  length : Nat
  head : List DialDigit
  ext : Option Nat
  chain : List (Nat × ExtRecord)

@[req "REQ-31102-5.3.2-004" "REQ-31102-5.3.2-005" "REQ-31102-5.3.2-007"
  "REQ-31102-5.3.2-009"]
def storeNumber (free : List Nat) (ds : List DialDigit) : StoredNumber :=
  if ds.length ≤ 20 then ⟨(ds.length + 1) / 2 + 1, ds, none, []⟩
  else ⟨11, ds.take 20, free.head?, linkExt free (chunks20 (ds.drop 20))⟩

/-- Read the number back: the digits of EF_ADN and then those of the chain. -/
@[req "REQ-31102-5.3.2-010" "REQ-31102-5.3.2-012" "REQ-31102-5.3.2-023"]
def readNumber (file : Nat → Option ExtRecord) (s : StoredNumber) : List DialDigit :=
  s.head ++ followExt file (chunks20 (s.chain.flatMap (·.2.data))).length s.ext

theorem chain_data (nums : List Nat) (cs : List (List DialDigit)) (h : cs.length ≤ nums.length) :
    (linkExt nums cs).flatMap (·.2.data) = cs.flatten := by
  induction cs generalizing nums with
  | nil => cases nums <;> rfl
  | cons c cs ih =>
    cases nums with
    | nil => simp at h
    | cons n ns => simp [linkExt, ih ns (by simp at h; omega)]

/-- The number is restored from what was written, provided enough free records were found. -/
@[req "REQ-31102-5.3.2-006"]
theorem readNumber_storeNumber (free : List Nat) (ds : List DialDigit)
    (file : Nat → Option ExtRecord) (h : (chunks20 (ds.drop 20)).length ≤ free.length)
    (hf : ∀ p ∈ (storeNumber free ds).chain, file p.1 = some p.2) :
    readNumber file (storeNumber free ds) = ds := by
  unfold storeNumber at hf ⊢
  by_cases l : ds.length ≤ 20
  · rw [ite_eq_left l]
    simp [readNumber, chunks20, followExt]
  · rw [ite_eq_right l] at hf ⊢
    have d : chunks20 (ds.drop 20) ≠ [] := by
      intro e
      have := flatten_chunks20 (ds.drop 20)
      rw [e] at this
      have h' := congrArg List.length this
      simp at h'; omega
    have s := followExt_linkExt file free _ h hf
    rw [ite_eq_right d] at s
    simp only [readNumber, chain_data _ _ h, s, flatten_chunks20, List.take_append_drop]

/-- The length byte of an extended number is 11 and each record stores at most 10 bytes. -/
@[req "REQ-31102-5.3.2-008" "REQ-31102-5.3.2-011"]
theorem storeNumber_long (free : List Nat) (ds : List DialDigit) (h : 20 < ds.length) :
    (storeNumber free ds).length = 11 ∧
      ∀ c ∈ chunks20 (ds.drop 20), c.length ≤ 20 := by
  refine ⟨?_, chunks20_bound _⟩
  simp [storeNumber, show ¬ds.length ≤ 20 by omega]

/-! ## Called party subaddress and reuse of records (clause 5.3.2) -/

/-- A subaddress record of EF_EXT1 (type "called party subaddress") holds 11 bytes; a longer
subaddress uses two records, the first one naming the second. -/
structure SubaddressRecord where
  data : Bytes
  next : Option Nat

@[req "REQ-31102-5.3.2-013" "REQ-31102-5.3.2-015" "REQ-31102-5.3.2-017"
  "REQ-31102-5.3.2-018"]
def storeSubaddress (first second : Nat) (s : Bytes) : List (Nat × SubaddressRecord) :=
  if s.length ≤ 11 then [(first, ⟨s, none⟩)]
  else [(first, ⟨s.take 11, some second⟩), (second, ⟨s.drop 11, none⟩)]

@[req "REQ-31102-5.3.2-014" "REQ-31102-5.3.2-016" "REQ-31102-5.3.2-019"]
theorem storeSubaddress_records (a b : Nat) (s : Bytes) :
    (storeSubaddress a b s).length = (if s.length ≤ 11 then 1 else 2) ∧
      (storeSubaddress a b s).flatMap (·.2.data) = s := by
  unfold storeSubaddress
  split <;> simp

/-- Writing a chain only fills free records: existing data, which other entries may share, is not
changed. -/
@[req "REQ-31102-5.3.2-020" "REQ-31102-5.3.2-021" "REQ-31102-5.3.2-022"]
def writeFree {R : Type} (file : Nat → Option R) (n : Nat) (r : R) : Nat → Option R :=
  fun m => if m = n ∧ (file n).isNone then some r else file m

theorem writeFree_keeps {R : Type} (file : Nat → Option R) (n m : Nat) (r x : R)
    (h : file m = some x) : writeFree file n r m = some x := by
  unfold writeFree
  by_cases e : m = n
  · subst e; simp [h]
  · simp [e, h]

/-- The purge of EF_EXT1 keeps the records referenced by EF_ADN, EF_EXT2, EF_EXT6 and the others
and frees the rest. -/
@[req "REQ-31102-5.3.2-024"]
def purge {R : Type} (referenced : List Nat) (file : Nat → Option R) : Nat → Option R :=
  fun n => if referenced.contains n then file n else none

theorem purge_keeps_referenced {R : Type} (refs : List Nat) (file : Nat → Option R) (n : Nat)
    (h : n ∈ refs) : purge refs file n = file n := by
  simp [purge, h]

theorem purge_frees_unreferenced {R : Type} (refs : List Nat) (file : Nat → Option R) (n : Nat)
    (h : n ∉ refs) : purge refs file n = none := by
  simp [purge, h]

/-! ## FDN and BDN state (clause 5.3.2) -/

/-- FDN is enabled when service n°2 is available in EF_UST and activated in EF_EST. -/
@[req "REQ-31102-5.3.2-025" "REQ-31102-5.3.2-027"]
def fdnEnabled (ust est : ServiceTable) : Bool := enabled ust est 2 1

/-- BDN is enabled when service n°6 is available and activated. -/
@[req "REQ-31102-5.3.2-028" "REQ-31102-5.3.2-029"]
def bdnEnabled (ust est : ServiceTable) : Bool := enabled ust est 6 2

@[req "REQ-31102-5.3.2-026"]
theorem fdn_restricts (ust est : ServiceTable) (l : List (List (Fin 10))) (o : Origination)
    (d : List (Fin 10)) (h : fdnEnabled ust est = true) :
    fdnAllows (fdnEnabled ust est) l o d = l.contains d := by
  simp [h, fdnAllows]

/-- The dialling procedures are abandoned, without changing any file, when the file is not
available in the service table. -/
@[req "REQ-31102-5.3.2-002"]
def guardAvailable {F : Type} (available : Bool) (update : F → F) (file : F) : F :=
  if available then update file else file

theorem guardAvailable_unchanged {F : Type} (u : F → F) (f : F) : guardAvailable false u f = f :=
  rfl

/-! ## Order of creation and deletion (clause 5.3.1.2) -/

/-- The state of one piece of phonebook data: is the reference pointer written, is the data. -/
structure Slot where
  pointer : Bool
  data : Bool
  deriving DecidableEq

inductive SlotOp where
  | writePointer
  | writeData
  | eraseData
  | erasePointer
  deriving DecidableEq

def Slot.step (s : Slot) : SlotOp → Slot
  | .writePointer => { s with pointer := true }
  | .writeData => { s with data := true }
  | .eraseData => { s with data := false }
  | .erasePointer => { s with pointer := false }

/-- No data without a pointer: it would fragment the file. -/
def Slot.Linked (s : Slot) : Prop := s.data = true → s.pointer = true

/-- The pointer is written before the data; on deletion the data is erased before the pointer. -/
@[req "REQ-31102-5.3.1.2-001" "REQ-31102-5.3.1.2-002"]
def createOps : List SlotOp := [.writePointer, .writeData]

@[req "REQ-31102-5.3.1.2-003"]
def deleteOps : List SlotOp := [.eraseData, .erasePointer]

/-- Every interruption of a creation leaves no unlinked data. -/
theorem create_prefix_linked (n : Nat) :
    ((createOps.take n).foldl Slot.step ⟨false, false⟩).Linked := by
  match n with
  | 0 => intro h; exact Bool.noConfusion h
  | 1 => intro _; rfl
  | n + 2 => intro _; simp [createOps, Slot.step]

/-- Every interruption of a deletion leaves no unlinked data. -/
theorem delete_prefix_linked (n : Nat) :
    ((deleteOps.take n).foldl Slot.step ⟨true, true⟩).Linked := by
  match n with
  | 0 => intro _; rfl
  | 1 => intro h; simp [deleteOps, Slot.step] at h
  | n + 2 => intro h; simp [deleteOps, Slot.step] at h

/-! ## Shared records and hidden entries (clauses 4.4.2.1, 5.3.1.3) -/

/-- The entry references of a file of type 2 or 3, and the records. -/
structure SharedFile (R : Type) where
  refs : Nat → Option Nat
  entries : List Nat
  data : Nat → Option R

def SharedFile.referenced {R : Type} (f : SharedFile R) (r : Nat) : Bool :=
  f.entries.any fun i => f.refs i == some r

/-- Change the reference of entry `i`; a record no longer referenced by any entry is emptied. -/
@[req "REQ-31102-4.4.2.1-004" "REQ-31102-4.4.2.1-005"]
def SharedFile.retarget {R : Type} (f : SharedFile R) (i : Nat) (new : Option Nat) :
    SharedFile R :=
  let f' : SharedFile R := { f with refs := fun j => if j = i then new else f.refs j }
  { f' with data := fun r => if f'.referenced r then f.data r else none }

theorem SharedFile.retarget_no_orphan {R : Type} (f : SharedFile R) (i : Nat) (new : Option Nat)
    (r : Nat) (h : (f.retarget i new).data r ≠ none) : (f.retarget i new).referenced r = true := by
  simp only [SharedFile.retarget] at h
  by_cases c : SharedFile.referenced { f with refs := fun j => if j = i then new else f.refs j } r
  · simpa [SharedFile.retarget, SharedFile.referenced] using c
  · simp [c] at h

/-- A hidden entry is only shown by a terminal that supports the hidden key procedure and has
verified the hidden key. -/
@[req "REQ-31102-5.3.1.3-001"]
def showsEntry (hidden supportsHidden keyVerified : Bool) : Bool :=
  !hidden || (supportsHidden && keyVerified)

theorem hidden_not_shown_without_support (k : Bool) : showsEntry true false k = false := rfl

/-! ## Synchronisation: UID, change counter and PSC (clause 4.4.2.12) -/

/-- The unique identifiers in use, the last one given out, the phonebook synchronisation counter
and the change counter. -/
structure Sync where
  uids : List Nat
  last : Nat
  psc : Fin (2 ^ 32)
  cc : Nat

/-- The change counter starts at '00 00'. -/
@[req "REQ-31102-4.4.2.12.3-002"]
def Sync.init : Sync := ⟨[], 0, 0, 0⟩

/-- A new phonebook synchronisation counter: the UIDs are reassigned from 1. -/
@[req "REQ-31102-4.4.2.12.1-004" "REQ-31102-4.4.2.12.2-001" "REQ-31102-4.4.2.12.2-006"]
def Sync.regenerate (s : Sync) : Sync :=
  { uids := (List.range s.uids.length).map (· + 1), last := s.uids.length,
    psc := ⟨(s.psc.val + 1) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩, cc := 0 }

/-- A new entry takes a UID never used before under the current counter; if the UIDs have run
out, the counter is regenerated first. -/
@[req "REQ-31102-4.4.2.12.1-003" "REQ-31102-4.4.2.12.2-002"]
def Sync.add (s : Sync) : Sync :=
  let t := if s.last ≥ 0xFFFF then s.regenerate else s
  { t with uids := t.uids ++ [t.last + 1], last := t.last + 1 }

/-- Deleting an entry frees its record but not its UID. -/
def Sync.delete (s : Sync) (uid : Nat) : Sync := { s with uids := s.uids.erase uid }

/-- A change updates the change counter, regenerating the PSC when it runs out. -/
@[req "REQ-31102-4.4.2.12.2-004" "REQ-31102-4.4.2.12.2-005" "REQ-31102-4.4.2.12.3-001"]
def Sync.changed (s : Sync) : Sync :=
  if s.cc ≥ 0xFFFF then s.regenerate else { s with cc := s.cc + 1 }

/-- UIDs are unique across the phonebook and all of them were given out. -/
structure Sync.Inv (s : Sync) : Prop where
  nodup : s.uids.Nodup
  bounded : ∀ u ∈ s.uids, 1 ≤ u ∧ u ≤ s.last

theorem Sync.init_inv : Sync.init.Inv := ⟨List.nodup_nil, fun u h => by simp [Sync.init] at h⟩

theorem Sync.regenerate_inv (s : Sync) : s.regenerate.Inv := by
  constructor
  · simp only [Sync.regenerate]
    exact List.nodup_range.map _ fun _ _ h e => h (Nat.add_right_cancel e)
  · intro u hu
    simp only [Sync.regenerate, List.mem_map, List.mem_range] at hu ⊢
    obtain ⟨a, ha, rfl⟩ := hu
    omega

@[req "REQ-31102-4.4.2.12.1-001" "REQ-31102-4.4.2.12.1-005" "REQ-31102-4.4.2.12.1-006"]
theorem Sync.add_inv (s : Sync) (h : s.Inv) : s.add.Inv := by
  have ht : (if s.last ≥ 0xFFFF then s.regenerate else s).Inv := by
    split
    · exact s.regenerate_inv
    · exact h
  unfold Sync.add
  generalize (if s.last ≥ 0xFFFF then s.regenerate else s) = t at ht ⊢
  constructor
  · simp only [List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, true_and, List.mem_singleton]
    refine ⟨ht.nodup, fun a ha b hb => ?_⟩
    have := (ht.bounded a ha).2
    omega
  · intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · have := ht.bounded u hu
      exact ⟨this.1, by simp; omega⟩
    · simp

/-- The new UID differs from every UID already in use. -/
theorem Sync.add_fresh (s : Sync) (h : s.Inv) :
    s.last + 1 ∉ s.uids := by
  intro m
  have := (h.bounded _ m).2
  omega

theorem Sync.delete_inv (s : Sync) (u : Nat) (h : s.Inv) : (s.delete u).Inv :=
  ⟨h.nodup.erase u, fun v hv => h.bounded v (List.mem_of_mem_erase hv)⟩

/-- A deleted UID is not given to the next entry. -/
theorem Sync.deleted_not_reused (s : Sync) (u : Nat) (h : s.Inv) (hu : u ∈ s.uids)
    (l : s.last < 0xFFFF) : ((s.delete u).add).uids.getLast? ≠ some u := by
  have := (h.bounded u hu).2
  have e : ¬ (s.delete u).last ≥ 0xFFFF := Nat.not_le.2 l
  simp only [Sync.add, ite_eq_right e, List.getLast?_append, List.getLast?_singleton]
  simp [Sync.delete]; omega

/-! ## Structure of the phonebook (clauses 4.4.2, 4.4.2.14) -/

/-- Record counts of the files of a phonebook. -/
structure PhonebookCounts where
  adn : Nat
  iap : Nat
  pbc : Nat
  anr : Nat
  sne : Nat
  email : Nat

/-- The index administration and control files follow EF_ADN record by record; the additional
files hold at most as many records. -/
@[req "REQ-31102-4.4.2.2-001" "REQ-31102-4.4.2.5-001" "REQ-31102-4.4.2.9-001"
  "REQ-31102-4.4.2.10-001"]
structure PhonebookCounts.Wf (c : PhonebookCounts) : Prop where
  iap : c.iap = c.adn
  pbc : c.pbc = c.adn
  anr : c.anr ≤ c.adn
  sne : c.sne ≤ c.adn
  email : c.email ≤ c.adn

/-- The files of a phonebook. -/
structure PhonebookFiles where
  adn : Bool
  pbr : Bool
  pbc : Bool
  others : Bool

/-- EF_ADN and EF_PBR always exist, and EF_PBC exists as soon as a file other than EF_ADN or
EF_EXT1 is used. -/
@[req "REQ-31102-4.4.2-005" "REQ-31102-4.4.2-006"]
def PhonebookFiles.Wf (f : PhonebookFiles) : Prop :=
  f.adn = true ∧ f.pbr = true ∧ (f.others = true → f.pbc = true)

/-- A reference in an EF_PBR record: the type of link (1, 2 or 3) and the kind of file. -/
structure PbrRef where
  type : Nat
  kind : Nat
  recordSize : Nat
  records : Nat
  deriving DecidableEq

/-- All EF_PBR records are formatted identically, type by type, and a record refers to each
kind of file linked by tag 'AA' once. -/
@[req "REQ-31102-4.4.2.1-003" "REQ-31102-4.4.2.14-001" "REQ-31102-4.4.2.14-002"
  "REQ-31102-4.4.2.14-004"]
def pbrUniform (records : List (List PbrRef)) : Prop := ∀ a ∈ records, ∀ b ∈ records, a = b

@[req "REQ-31102-4.4.2.14-005" "REQ-31102-4.4.2.14-006"]
def pbrType3Once (record : List PbrRef) : Prop := ((record.filter (·.type = 3)).map (·.kind)).Nodup

/-- A kind of file may appear both with a one-to-one (type 1) and an indirect (type 2) link. -/
@[req "REQ-31102-4.4.2.14-003"]
theorem pbr_email_two_ways :
    pbrUniform [[⟨1, 7, 30, 250⟩, ⟨2, 7, 30, 250⟩]] ∧
      pbrType3Once [⟨1, 7, 30, 250⟩, ⟨2, 7, 30, 250⟩] :=
  ⟨fun a ha b hb => by simp at ha hb; rw [ha, hb], by simp [pbrType3Once]⟩

end FiveGLean.TS31102
