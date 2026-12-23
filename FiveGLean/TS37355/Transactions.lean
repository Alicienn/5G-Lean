/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Wire

/-!
# TS 37.355 clauses 4.1.2 and 4.2: LPP sessions and transactions

An endpoint keeps the identifiers it may not use again: those of ongoing transactions and those
whose final message is not yet known to have been received. `Book.distinct` is preserved by all
operations, so parallel transactions never share an identifier.
-/

namespace FiveGLean.TS37355.Transactions

open FiveGLean.Spec

/-- The identifiers that are taken: ongoing transactions, and transactions whose final message is
not yet known to have been received. -/
structure Book where
  active : List TransactionId := []
  closing : List TransactionId := []
  deriving Repr

/-- All identifiers that may not be used for a new transaction. -/
def Book.used (b : Book) : List TransactionId := b.active ++ b.closing

/-- No identifier is used twice. -/
def Book.distinct (b : Book) : Prop := b.used.Nodup

theorem Book.distinct_empty : ({} : Book).distinct := List.nodup_nil

/-- The smallest number free for an initiator. -/
def Book.freeNumber (b : Book) (i : Initiator) : Option (Fin 256) :=
  (List.finRange 256).find? fun n => !b.used.contains ⟨i, n⟩

/-- Starts a transaction with a free identifier; `none` when all 256 numbers are taken. -/
@[req "REQ-37355-4.2-006"]
def Book.start (b : Book) (i : Initiator) : Option (Book × TransactionId) :=
  (b.freeNumber i).map fun n => ({ b with active := ⟨i, n⟩ :: b.active }, ⟨i, n⟩)

/-- The final message of a transaction was sent: the identifier stays taken. -/
def Book.finish (b : Book) (t : TransactionId) : Book :=
  if t ∈ b.active then { active := b.active.erase t, closing := t :: b.closing } else b

/-- The final message is known to have been received: the identifier can be used again. -/
@[req "REQ-37355-4.2-006"]
def Book.confirm (b : Book) (t : TransactionId) : Book :=
  { b with closing := b.closing.erase t }

theorem Book.start_fresh {b b' : Book} {i : Initiator} {t : TransactionId}
    (h : b.start i = some (b', t)) : t ∉ b.used := by
  unfold Book.start Book.freeNumber at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨n, hn, e⟩ := h
  have hp := List.find?_some hn
  cases e
  simpa using hp

/-- A new transaction never takes an identifier that is already in use. -/
@[req "REQ-37355-4.2-006"]
theorem Book.start_distinct {b b' : Book} {i : Initiator} {t : TransactionId}
    (h : b.start i = some (b', t)) (hd : b.distinct) : b'.distinct ∧ t ∉ b.used := by
  have hf := Book.start_fresh h
  refine ⟨?_, hf⟩
  unfold Book.start at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨n, _, e⟩ := h
  cases e
  exact List.nodup_cons.2 ⟨hf, hd⟩

theorem Book.finish_distinct {b : Book} (t : TransactionId) (hd : b.distinct) :
    (b.finish t).distinct := by
  unfold Book.finish
  split
  · rename_i ht
    have hp : (b.active.erase t ++ t :: b.closing).Perm (b.active ++ b.closing) :=
      List.perm_middle.trans ((List.perm_cons_erase ht).symm.append_right b.closing)
    exact hp.nodup_iff.2 hd
  · exact hd

theorem Book.confirm_distinct {b : Book} (t : TransactionId) (hd : b.distinct) :
    (b.confirm t).distinct :=
  hd.sublist ((List.erase_sublist ..).append_left b.active)

/-- Transactions of a session may run one after the other or at the same time: a second one can be
started while the first is still ongoing, or after it ended. -/
@[req "REQ-37355-4.1.2-002"]
theorem parallel_or_serial :
    (((({} : Book).start .targetDevice).bind fun r => r.1.start .targetDevice).map
        fun r => r.1.active.length) = some 2 ∧
    ((((({} : Book).start .targetDevice).map fun r => (r.1.finish r.2).confirm r.2).bind
        fun b => b.start .targetDevice).map fun r => r.1.active.length) = some 1 := by
  decide

/-- A session: the endpoint that instigated it and the transactions started so far. -/
structure Session where
  instigator : Initiator
  transactions : List TransactionId
  deriving Repr

/-- Either endpoint, the target or the server, opens a session with an initial transaction of its
own. -/
@[req "REQ-37355-4.2-001" "REQ-37355-4.1.2-001"]
def Session.open_ (who : Initiator) (first : Fin 256) : Session := ⟨who, [⟨who, first⟩]⟩

/-- Further transactions may be instigated by either endpoint. -/
@[req "REQ-37355-4.2-003" "REQ-37355-4.1.2-001"]
def Session.instigate (s : Session) (who : Initiator) (n : Fin 256) : Session :=
  { s with transactions := s.transactions ++ [⟨who, n⟩] }

/-- The first transaction of a session belongs to its instigator, whatever follows. -/
@[req "REQ-37355-4.1.2-001"]
theorem Session.first_is_instigator (who other : Initiator) (n m : Fin 256) :
    ((Session.open_ who n).instigate other m).transactions.head? = some ⟨who, n⟩ := rfl

/-! ## The messages of a transaction -/

/-- The messages carrying the bodies of one transaction: all have its identifier and the last one
ends it. -/
@[req "REQ-37355-4.2-002" "REQ-37355-4.2-004" "REQ-37355-4.2-005"]
def inTransaction (t : TransactionId) : List Body → List Msg
  | [] => []
  | [b] => [{ transaction := some t, endTransaction := true, body := some b }]
  | b :: c :: l =>
    { transaction := some t, endTransaction := false, body := some b } :: inTransaction t (c :: l)

@[req "REQ-37355-4.2-004"]
theorem inTransaction_same_id (t : TransactionId) :
    ∀ (l : List Body), ∀ m ∈ inTransaction t l, m.transaction = some t
  | [] => by simp [inTransaction]
  | [b] => by simp [inTransaction]
  | b :: c :: l => by
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · rfl
    · exact inTransaction_same_id t (c :: l) m hm

@[req "REQ-37355-4.2-005"]
theorem inTransaction_ends (t : TransactionId) :
    ∀ (l : List Body), l ≠ [] →
      (inTransaction t l).map (·.endTransaction) =
        List.replicate (l.length - 1) false ++ [true]
  | [], h => absurd rfl h
  | [b], _ => rfl
  | b :: c :: l, _ => by
    have ih := inTransaction_ends t (c :: l) (by simp)
    simp only [inTransaction, List.map_cons, ih]
    rfl

end FiveGLean.TS37355.Transactions
