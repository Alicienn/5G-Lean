/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38413.Basic

/-!
# UE-associated logical connections and AP ID errors (TS 38.413 clause 10.6)

A node keeps, for each UE-associated logical connection of one NG interface,
the AP ID it allocated (local) and the one allocated by the peer (remote). The
same model serves the NG-RAN node (local = RAN UE NGAP ID, remote = AMF UE NGAP
ID) and the AMF (the other way round).

`apReceive` is the reaction of a node to one UE-associated message:
* a first message creates the connection;
* a first returned message completes it when its local AP ID is known;
* any other message must carry a local AP ID that is known and a remote AP ID
  equal to the stored one; otherwise an Error Indication is initiated (unless
  the message is the last one) and the connections having the erroneous AP ID
  are released locally.
-/

namespace FiveGLean.TS38413

open FiveGLean.Spec

/-- One UE-associated logical connection as seen by a node. -/
structure Conn where
  /-- AP ID allocated by this node. -/
  loc : Option Nat
  /-- AP ID allocated by the peer; `none` until the first returned message. -/
  rem : Option Nat
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A UE-associated message as seen by its receiver. -/
inductive ApMsg where
  /-- First message: carries only the sender's new AP ID. -/
  | first (rem : Nat)
  /-- First returned message: our AP ID and the sender's new AP ID. -/
  | firstReturned (loc rem : Nat)
  /-- Any other message; `last` marks the message that terminates the connection. -/
  | other (loc rem : Nat) (last : Bool)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Result of receiving a UE-associated message. -/
structure ApResult where
  table : List Conn
  /-- `some ids`: initiate an Error Indication including the received AP IDs. -/
  errorIndication : Option (List Nat × Cause)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Local release of every connection having one of `ids` as local or remote
identifier. -/
def release (tbl : List Conn) (ids : List Nat) : List Conn :=
  tbl.filter fun c =>
    !(ids.any fun i => c.loc == some i || c.rem == some i)

/-- Reaction to the reception of a UE-associated message. `fresh` is the local
AP ID allocated to a new connection (an implementation choice, assumed unused);
`cause` is the "appropriate cause value" of the Error Indication. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003"
  "REQ-38413-10.6-004" "REQ-38413-10.6-005"]
def apReceive (tbl : List Conn) (fresh : Nat) (cause : Cause) : ApMsg → ApResult
  | .first rem => ⟨tbl ++ [⟨some fresh, some rem⟩], none⟩
  | .firstReturned loc rem =>
      if tbl.any (fun c => c.loc == some loc && c.rem.isNone) then
        ⟨tbl.map fun c => if c.loc == some loc && c.rem.isNone then ⟨c.loc, some rem⟩ else c,
          none⟩
      else if tbl.any (fun c => c.loc == some loc && c.rem == some rem) then ⟨tbl, none⟩
      else ⟨release tbl [loc, rem], some ([loc, rem], cause)⟩
  | .other loc rem last =>
      if tbl.any (fun c => c.loc == some loc && c.rem == some rem) then ⟨tbl, none⟩
      else
        let bad := if tbl.any (fun c => c.loc == some loc) then [rem] else [loc]
        ⟨release tbl bad, if last then none else some ([loc, rem], cause)⟩

/-- The table is consistent: a local AP ID identifies at most one connection. -/
def Consistent (tbl : List Conn) : Prop :=
  ∀ c ∈ tbl, ∀ c' ∈ tbl, c.loc.isSome → c.loc = c'.loc → c = c'

theorem release_sublist (tbl : List Conn) (ids : List Nat) : (release tbl ids).Sublist tbl :=
  List.filter_sublist

/-- Releasing connections keeps the table consistent. -/
theorem release_consistent {tbl : List Conn} (h : Consistent tbl) (ids : List Nat) :
    Consistent (release tbl ids) := by
  intro c hc c' hc' hs he
  exact h c ((release_sublist tbl ids).subset hc) c' ((release_sublist tbl ids).subset hc') hs he

/-- A message carrying known, matching AP IDs changes nothing and raises no
error. -/
theorem apReceive_other_ok (tbl : List Conn) (fresh loc rem : Nat) (cause : Cause) (last : Bool)
    (h : ⟨some loc, some rem⟩ ∈ tbl) :
    apReceive tbl fresh cause (.other loc rem last) = ⟨tbl, none⟩ := by
  unfold apReceive
  have : tbl.any (fun c => c.loc == some loc && c.rem == some rem) = true := by
    simp only [List.any_eq_true]
    exact ⟨_, h, by simp⟩
  simp [this]

/-- The last message with an erroneous AP ID raises no Error Indication; any
other message with an erroneous AP ID does and includes both received AP IDs
(clause 10.6). -/
theorem apReceive_other_error (tbl : List Conn) (fresh loc rem : Nat) (cause : Cause) (last : Bool)
    (h : ¬ ⟨some loc, some rem⟩ ∈ tbl) :
    (apReceive tbl fresh cause (.other loc rem last)).errorIndication =
      if last then none else some ([loc, rem], cause) := by
  unfold apReceive
  have : ¬ (tbl.any (fun c => c.loc == some loc && c.rem == some rem) = true) := by
    simp only [List.any_eq_true, not_exists, not_and]
    intro c hc hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    apply h
    obtain ⟨h1, h2⟩ := hb
    have : c = ⟨some loc, some rem⟩ := by cases c; simp_all
    exact this ▸ hc
  simp [this]

/-- After an erroneous message, no remaining connection has the erroneous AP ID
as local or remote identifier (both nodes release them). -/
theorem release_removes (tbl : List Conn) (ids : List Nat) (i : Nat) (hi : i ∈ ids) :
    ∀ c ∈ release tbl ids, c.loc ≠ some i ∧ c.rem ≠ some i := by
  intro c hc
  have h2 := (List.mem_filter.mp hc).2
  have h3 : (ids.any fun j => c.loc == some j || c.rem == some j) = false := by simpa using h2
  have h4 := List.any_eq_false.mp h3 i hi
  simpa using h4

/-- A first message keeps the table consistent when the fresh local AP ID is not
in use. -/
theorem first_consistent {tbl : List Conn} (h : Consistent tbl) (fresh rem : Nat) (cause : Cause)
    (hf : ∀ c ∈ tbl, c.loc ≠ some fresh) :
    Consistent (apReceive tbl fresh cause (.first rem)).table := by
  intro c hc c' hc' hs he
  simp only [apReceive, List.mem_append, List.mem_singleton] at hc hc'
  rcases hc with hc | rfl <;> rcases hc' with hc' | rfl
  · exact h c hc c' hc' hs he
  · exact absurd he (by simpa using hf c hc)
  · exact absurd he.symm (by simpa using hf c' hc')
  · rfl

end FiveGLean.TS38413
