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

/-- The AP IDs regarded as erroneous for a message that is not a first returned message and
does not match the table (clause 10.6, AMB-6002). The text releases the connections "having the
erroneous AP ID as either the local or remote identifier" without saying which of the received
AP IDs is the erroneous one.
* `bothErroneous = false` (default reading): the unknown local AP ID when the local AP ID is
  unknown, the received remote AP ID when the local AP ID is known (a connection of that local
  AP ID with another remote AP ID is kept);
* `bothErroneous = true`: both received AP IDs. -/
def erroneousIds (bothErroneous : Bool) (tbl : List Conn) (loc rem : Nat) : List Nat :=
  if bothErroneous then [loc, rem]
  else if tbl.any (fun c => c.loc == some loc) then [rem] else [loc]

/-- Reaction to the reception of a UE-associated message, for either reading of AMB-6002
(`bothErroneous`, see `erroneousIds`). `fresh` is the local AP ID allocated to a new connection
(an implementation choice, assumed unused); `cause` is the "appropriate cause value" of the Error
Indication. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-003"]
def apReceiveWith (bothErroneous : Bool) (tbl : List Conn) (fresh : Nat) (cause : Cause) :
    ApMsg → ApResult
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
        ⟨release tbl (erroneousIds bothErroneous tbl loc rem),
          if last then none else some ([loc, rem], cause)⟩

/-- The default reading of AMB-6002 (`bothErroneous = false`). Every theorem about it below
is an instance of the theorem for `apReceiveWith`, which holds for both values. -/
abbrev apReceive (tbl : List Conn) (fresh : Nat) (cause : Cause) (m : ApMsg) : ApResult :=
  apReceiveWith false tbl fresh cause m

/-- The other reading of AMB-6002: both received AP IDs are erroneous. -/
abbrev apReceiveBoth (tbl : List Conn) (fresh : Nat) (cause : Cause) (m : ApMsg) : ApResult :=
  apReceiveWith true tbl fresh cause m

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
error (both readings). -/
theorem apReceiveWith_other_ok (b : Bool) (tbl : List Conn) (fresh loc rem : Nat) (cause : Cause)
    (last : Bool) (h : ⟨some loc, some rem⟩ ∈ tbl) :
    apReceiveWith b tbl fresh cause (.other loc rem last) = ⟨tbl, none⟩ := by
  unfold apReceiveWith
  have : tbl.any (fun c => c.loc == some loc && c.rem == some rem) = true := by
    simp only [List.any_eq_true]
    exact ⟨_, h, by simp⟩
  simp [this]

theorem apReceive_other_ok (tbl : List Conn) (fresh loc rem : Nat) (cause : Cause) (last : Bool)
    (h : ⟨some loc, some rem⟩ ∈ tbl) :
    apReceive tbl fresh cause (.other loc rem last) = ⟨tbl, none⟩ :=
  apReceiveWith_other_ok false tbl fresh loc rem cause last h

/-- The last message with an erroneous AP ID raises no Error Indication; any
other message with an erroneous AP ID does and includes both received AP IDs
(clause 10.6), for both readings of AMB-6002. -/
theorem apReceiveWith_other_error (b : Bool) (tbl : List Conn) (fresh loc rem : Nat)
    (cause : Cause) (last : Bool) (h : ¬ ⟨some loc, some rem⟩ ∈ tbl) :
    (apReceiveWith b tbl fresh cause (.other loc rem last)).errorIndication =
      if last then none else some ([loc, rem], cause) := by
  unfold apReceiveWith
  have : ¬ (tbl.any (fun c => c.loc == some loc && c.rem == some rem) = true) := by
    simp only [List.any_eq_true, not_exists, not_and]
    intro c hc hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    apply h
    obtain ⟨h1, h2⟩ := hb
    have : c = ⟨some loc, some rem⟩ := by cases c; simp_all
    exact this ▸ hc
  simp [this]

theorem apReceive_other_error (tbl : List Conn) (fresh loc rem : Nat) (cause : Cause) (last : Bool)
    (h : ¬ ⟨some loc, some rem⟩ ∈ tbl) :
    (apReceive tbl fresh cause (.other loc rem last)).errorIndication =
      if last then none else some ([loc, rem], cause) :=
  apReceiveWith_other_error false tbl fresh loc rem cause last h

/-- The Error Indication does not depend on the reading of AMB-6002. -/
theorem apReceiveWith_errorIndication_irrel (tbl : List Conn) (fresh : Nat) (cause : Cause)
    (m : ApMsg) :
    (apReceiveWith true tbl fresh cause m).errorIndication =
      (apReceiveWith false tbl fresh cause m).errorIndication := by
  cases m <;> simp only [apReceiveWith] <;> (try split) <;> rfl

/-- Releasing more identifiers keeps fewer connections. -/
theorem release_mono (tbl : List Conn) {ids ids' : List Nat} (h : ∀ i ∈ ids, i ∈ ids') :
    (release tbl ids').Sublist (release tbl ids) := by
  have key : ∀ l : List Conn, (l.filter fun c => !(ids'.any fun i => c.loc == some i || c.rem == some i)).Sublist
      (l.filter fun c => !(ids.any fun i => c.loc == some i || c.rem == some i)) := by
    intro l
    induction l with
    | nil => exact List.Sublist.slnil
    | cons c l ih =>
      by_cases hc : (!(ids'.any fun i => c.loc == some i || c.rem == some i)) = true
      · have hc2 : (!(ids.any fun i => c.loc == some i || c.rem == some i)) = true := by
          simp only [Bool.not_eq_true', List.any_eq_false] at hc ⊢
          intro i hi
          exact hc i (h i hi)
        rw [List.filter_cons, List.filter_cons, ite_eq_left hc, ite_eq_left hc2]
        exact ih.cons_cons c
      · rw [List.filter_cons, ite_eq_right hc]
        by_cases hc2 : (!(ids.any fun i => c.loc == some i || c.rem == some i)) = true
        · rw [List.filter_cons, ite_eq_left hc2]; exact ih.cons c
        · rw [List.filter_cons, ite_eq_right hc2]; exact ih
  exact key tbl

/-- The reading "both received AP IDs are erroneous" releases at least the connections that
the default reading releases. -/
theorem apReceive_both_sublist (tbl : List Conn) (fresh : Nat) (cause : Cause) (m : ApMsg) :
    (apReceiveBoth tbl fresh cause m).table.Sublist (apReceive tbl fresh cause m).table := by
  cases m with
  | first rem => simp [apReceiveBoth, apReceive, apReceiveWith]
  | firstReturned loc rem => simp only [apReceiveBoth, apReceive, apReceiveWith]; exact List.Sublist.refl _
  | other loc rem last =>
    simp only [apReceiveBoth, apReceive, apReceiveWith]
    split
    · exact List.Sublist.refl _
    · apply release_mono
      intro i hi
      simp only [erroneousIds] at hi ⊢
      by_cases h1 : tbl.any (fun c => c.loc == some loc) = true
      · simp [h1] at hi; simp [hi]
      · simp [h1] at hi; simp [hi]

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
  simp only [apReceive, apReceiveWith, List.mem_append, List.mem_singleton] at hc hc'
  rcases hc with hc | rfl <;> rcases hc' with hc' | rfl
  · exact h c hc c' hc' hs he
  · exact absurd he (by simpa using hf c hc)
  · exact absurd he.symm (by simpa using hf c' hc')
  · rfl

/-- The release by the node that receives the Error Indication about an AP ID error: the
connections having one of the AP IDs it carries. -/
def apOnErrorIndication (tbl : List Conn) (ids : List Nat) : List Conn := release tbl ids

/-- When an AP ID error makes the receiver initiate an Error Indication, the receiver (table
`tbl`) and the peer that gets the Error Indication (table `peer`) both release every connection
having an erroneous AP ID as local or remote identifier: both received AP IDs for a first
returned message, `erroneousIds` for any other message. -/
@[req "REQ-38413-10.6-002" "REQ-38413-10.6-004"]
theorem ap_error_both_release (b : Bool) (tbl peer : List Conn) (fresh loc rem : Nat)
    (cause : Cause) (msg : ApMsg)
    (hm : msg = .firstReturned loc rem ∨ msg = .other loc rem false)
    (ids : List Nat) (c : Cause)
    (h : (apReceiveWith b tbl fresh cause msg).errorIndication = some (ids, c)) :
    ∀ i ∈ (if msg = .firstReturned loc rem then [loc, rem]
        else erroneousIds b tbl loc rem),
      (∀ x ∈ (apReceiveWith b tbl fresh cause msg).table, x.loc ≠ some i ∧ x.rem ≠ some i) ∧
      (∀ x ∈ apOnErrorIndication peer (if msg = .firstReturned loc rem then [loc, rem]
        else erroneousIds b tbl loc rem), x.loc ≠ some i ∧ x.rem ≠ some i) := by
  intro i hi
  refine ⟨?_, fun x hx => release_removes _ _ i hi x hx⟩
  rcases hm with rfl | rfl
  · simp only [ite_true] at hi
    simp only [apReceiveWith] at h ⊢
    split at h
    · simp at h
    · rename_i h1
      split at h
      · simp at h
      · rename_i h2
        rw [ite_eq_right h1, ite_eq_right h2]
        exact release_removes _ _ i hi
  · simp only [reduceCtorEq, ite_false] at hi
    simp only [apReceiveWith] at h ⊢
    split at h
    · simp at h
    · rename_i h1
      rw [ite_eq_right h1]
      exact release_removes _ _ i hi

/-- The last message of a connection with an erroneous AP ID: no Error Indication, and the
receiver releases every connection having the erroneous AP ID. -/
@[req "REQ-38413-10.6-005"]
theorem ap_error_last_message (b : Bool) (tbl : List Conn) (fresh loc rem : Nat) (cause : Cause)
    (h : ¬ ⟨some loc, some rem⟩ ∈ tbl) :
    (apReceiveWith b tbl fresh cause (.other loc rem true)).errorIndication = none ∧
      ∀ i ∈ erroneousIds b tbl loc rem,
        ∀ x ∈ (apReceiveWith b tbl fresh cause (.other loc rem true)).table,
          x.loc ≠ some i ∧ x.rem ≠ some i := by
  refine ⟨by simpa using apReceiveWith_other_error b tbl fresh loc rem cause true h, ?_⟩
  intro i hi
  have : ¬ (tbl.any (fun c => c.loc == some loc && c.rem == some rem) = true) := by
    simp only [List.any_eq_true, not_exists, not_and]
    intro c hc hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    apply h
    obtain ⟨h1, h2⟩ := hb
    have : c = ⟨some loc, some rem⟩ := by cases c; simp_all
    exact this ▸ hc
  simp only [apReceiveWith]
  rw [ite_eq_right this]
  exact release_removes _ _ i hi

end FiveGLean.TS38413
