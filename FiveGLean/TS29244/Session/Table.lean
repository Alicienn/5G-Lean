/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header

/-!
# Information element tables of PFCP session messages

A clause 7.5 message or grouped IE is a table of rows. The receiver check is a
computable function over the IE types actually received: every mandatory row
and every conditional row whose condition holds must be present, and an IE type
must not occur more often than its rows allow. IE types that no row mentions are
ignored.

The free-text condition of a conditional row is an input of the check
(`cond`, indexed by row position), not derived from the message.
-/

namespace FiveGLean.TS29244.Session

open FiveGLean.TS29244

/-- Interfaces of the applicability columns. -/
inductive Iface where
  | sxa | sxb | sxc | n4 | n4mb
  deriving DecidableEq, Repr

/-- Applicability columns of a row. -/
structure Appl where
  sxa : Bool
  sxb : Bool
  sxc : Bool
  n4 : Bool
  n4mb : Bool
  deriving DecidableEq, Repr

/-- Whether a row applies on an interface. -/
def Appl.on (a : Appl) : Iface → Bool
  | .sxa => a.sxa
  | .sxb => a.sxb
  | .sxc => a.sxc
  | .n4 => a.n4
  | .n4mb => a.n4mb

/-- One table row. -/
structure Row where
  ieType : Nat
  presence : Presence
  appl : Appl
  multiple : Bool := false
  deriving DecidableEq, Repr

/-- A message (`type = 0`) or grouped IE table. -/
structure Table where
  type : Nat
  rows : List Row
  deriving DecidableEq, Repr

/-- Whether a row must be present, given whether its condition holds. -/
def Row.required (r : Row) (i : Iface) (condition : Bool) : Bool :=
  r.appl.on i &&
    match r.presence with
    | .mandatory => true
    | .conditional => condition
    | .conditionalOptional => false
    | .optional => false

/-- Required rows that have no received IE of their type. -/
def Table.missing (t : Table) (i : Iface) (cond : Nat → Bool) (ies : List Nat) : List Row :=
  (t.rows.zipIdx.filter fun p => p.1.required i (cond p.2) && !ies.contains p.1.ieType).map (·.1)

/-- Whether an IE type occurs no more often than the rows allow. -/
def Table.countOk (t : Table) (ies : List Nat) (k : Nat) : Bool :=
  let same := t.rows.filter (·.ieType == k)
  same.isEmpty || same.any (·.multiple) || decide (ies.count k ≤ same.length)

/-- The receiver accepts the received IE types. -/
def Table.accepts (t : Table) (i : Iface) (cond : Nat → Bool) (ies : List Nat) : Bool :=
  (t.missing i cond ies).isEmpty && ies.all (t.countOk ies)

/-- An accepted message carries every required row. -/
theorem Table.accepts_required {t : Table} {i : Iface} {cond : Nat → Bool} {ies : List Nat}
    (h : t.accepts i cond ies = true) {r : Row} {n : Nat} (hr : (r, n) ∈ t.rows.zipIdx)
    (hreq : r.required i (cond n) = true) : r.ieType ∈ ies := by
  simp only [Table.accepts, Bool.and_eq_true] at h
  have hm := h.1
  simp only [Table.missing, List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hm
  have := hm (r, n) hr
  simpa [hreq] using this

/-- In an accepted message a single-instance IE type is not repeated beyond its rows. -/
theorem Table.accepts_bounded {t : Table} {i : Iface} {cond : Nat → Bool} {ies : List Nat}
    (h : t.accepts i cond ies = true) {k : Nat} (hk : k ∈ ies)
    (hrow : (t.rows.filter (·.ieType == k)).isEmpty = false)
    (hsingle : (t.rows.filter (·.ieType == k)).any (·.multiple) = false) :
    ies.count k ≤ (t.rows.filter (·.ieType == k)).length := by
  simp only [Table.accepts, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 k hk
  simpa [Table.countOk, hrow, hsingle] using this

/-- An accepted message carries every mandatory row that applies on the interface. -/
theorem Table.accepts_mandatory {t : Table} {i : Iface} {cond : Nat → Bool} {ies : List Nat}
    (h : t.accepts i cond ies = true) {r : Row} (hr : r ∈ t.rows)
    (hm : r.presence = .mandatory) (on : r.appl.on i = true) : r.ieType ∈ ies := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hr
  exact Table.accepts_required h (n := n) (List.mem_zipIdx_iff_getElem?.mpr hn)
    (by simp [Row.required, on, hm])

/-- The receiver never rejects an IE type for being repeated when one of its rows
allows several instances. -/
theorem Table.countOk_of_multiple {t : Table} {r : Row} (hr : r ∈ t.rows)
    (hm : r.multiple = true) (ies : List Nat) : t.countOk ies r.ieType = true := by
  have : (t.rows.filter (·.ieType == r.ieType)).any (·.multiple) = true := by
    rw [List.any_eq_true]
    exact ⟨r, by simp [hr], hm⟩
  simp [Table.countOk, this]

/-- An IE type that no row mentions never exceeds a count. -/
theorem Table.countOk_unknown (t : Table) (ies : List Nat) (k : Nat)
    (h : ∀ r ∈ t.rows, r.ieType ≠ k) : t.countOk ies k = true := by
  have : t.rows.filter (·.ieType == k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    simpa using h r hr
  simp [Table.countOk, this]

/-! ## Update semantics shared by the modification tables -/

/-- Sender rule "only provided if changed". -/
def onlyIfChanged {α : Type} [DecidableEq α] (old new : α) : Option α :=
  if new = old then none else some new

/-- Sender rule "rules that are not modified are not included". -/
def modifiedOnly {α : Type} [DecidableEq α] (old new : List α) : List α :=
  new.filter fun x => !old.contains x

/-- Receiver rule "a newly provided value replaces the stored one". -/
def replaceAll {α : Type} (old : α) (new : Option α) : α := new.getD old

/-- Applying what the sender included yields the sender's new value. -/
theorem replaceAll_onlyIfChanged {α : Type} [DecidableEq α] (old new : α) :
    replaceAll old (onlyIfChanged old new) = new := by
  unfold replaceAll onlyIfChanged
  split <;> simp [*]

/-- Unmodified entries are never re-sent. -/
theorem modifiedOnly_not_mem {α : Type} [DecidableEq α] (old new : List α) {x : α}
    (h : x ∈ modifiedOnly old new) : x ∉ old := by
  simp [modifiedOnly, List.mem_filter] at h
  exact h.2

/-- The IE of a grouped IE table: its value is the concatenation of the children. -/
def Table.group (t : Table) (children : List IE) : IE :=
  { kind := t.type, content := encodeIEs children, enterprise := none }

/-- Grouped IE children survive encoding. -/
theorem Table.group_children (t : Table) (children : List IE) (h : ∀ ie ∈ children, ie.wf) :
    decodeIEs (t.group children).content = some children :=
  decodeIEs_encodeIEs children h

end FiveGLean.TS29244.Session
