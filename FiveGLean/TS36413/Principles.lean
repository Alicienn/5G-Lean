/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# Specification principles, signalling transport and functions (clauses 4.1, 6 and 7)
-/

namespace FiveGLean.TS36413

/-- How the procedure text words a function of the receiving node. -/
inductive Strength where
  | shall
  | shallIfSupported
  deriving DecidableEq, Repr

/-- What happens to a requested function. -/
inductive Execution where
  | performed
  /-- The procedure goes on without the function; the requester may be told. -/
  | skipped
  /-- The unsuccessful outcome message with an appropriate cause. -/
  | unsuccessful (cause : Cause)
  deriving DecidableEq, Repr

/-- A node that supports the procedure: a "shall" function that it cannot perform in a Class 1
request fails the procedure; a "shall, if supported" function that it does not support is left
out and the procedure continues. -/
@[req "REQ-36413-4.1-004" "REQ-36413-4.1-007"]
def execute (s : Strength) (supported able : Bool) (cause : Cause) : Execution :=
  if supported && able then .performed
  else match s with
    | .shall => .unsuccessful cause
    | .shallIfSupported => .skipped

@[req "REQ-36413-4.1-002" "REQ-36413-4.1-003"]
theorem shall_fails (supported able : Bool) (c : Cause) (h : (supported && able) = false) :
    execute .shall supported able c = .unsuccessful c := by simp [execute, h]

@[req "REQ-36413-4.1-005" "REQ-36413-4.1-006"]
theorem optional_never_fails (supported able : Bool) (c d : Cause) :
    execute .shallIfSupported supported able c ≠ .unsuccessful d := by
  unfold execute
  split <;> simp

/-- An optional IE is in a response only when the procedure text asks for it. -/
@[req "REQ-36413-4.1-008"]
def responseOptionalIes (requestedByText : List String) (available : List String) : List String :=
  available.filter requestedByText.contains

theorem unrequested_not_included (r a : List String) (i : String) (h : i ∉ r) :
    i ∉ responseOptionalIes r a := by
  simp [responseOptionalIes, h]

/-! ## Signalling transport (clause 6) -/

/-- The signalling connection as the S1AP layer sees it. -/
structure Transport (α : Type) where
  queue : List α := []
  broken : Bool := false
  deriving Repr

/-- A sent message is queued behind the ones already there. -/
def Transport.send {α : Type} (t : Transport α) (m : α) : Transport α :=
  if t.broken then t else { t with queue := t.queue ++ [m] }

/-- The receiver takes the oldest message; a broken connection is notified. -/
def Transport.receive {α : Type} (t : Transport α) : Option (Option α) × Transport α :=
  if t.broken then (some none, t)
  else match t.queue with
    | [] => (none, t)
    | m :: rest => (some (some m), { t with queue := rest })

/-- Messages are delivered in the order in which they were sent. -/
@[req "REQ-36413-6-001"]
theorem in_sequence {α : Type} (a b : α) :
    let t := (Transport.send (Transport.send {} a) b)
    t.receive.1 = some (some a) ∧ t.receive.2.receive.1 = some (some b) := by
  simp [Transport.send, Transport.receive]

/-- A broken signalling connection is notified to S1AP. -/
@[req "REQ-36413-6-002"]
theorem break_notified {α : Type} (t : Transport α) (h : t.broken = true) :
    t.receive.1 = some none := by simp [Transport.receive, h]

/-! ## Functions (clause 7) -/

/-- The operations on established E-RABs. -/
inductive ErabOperation where
  | setup
  | modify
  | release
  deriving DecidableEq, Repr

/-- The nodes that may trigger an operation: the eNB also triggers release and modification. -/
@[req "REQ-36413-7-001"]
def triggers : ErabOperation → List Node
  | .setup => [.mme]
  | .modify => [.mme, .enb]
  | .release => [.mme, .enb]

theorem enb_may_release_and_modify :
    Node.enb ∈ triggers .release ∧ Node.enb ∈ triggers .modify := by decide

end FiveGLean.TS36413
