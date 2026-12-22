/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Part3

/-!
# Load control and overload control (clause 12)

The receiver side store of Load and Overload Control Information with its
sequence number rule and validity timer, the instance limits, the "Loss"
throttling algorithm and message prioritisation. How a sender computes its
metrics is implementation dependent and is not modelled.
-/

namespace FiveGLean.TS29274.LoadControl

open FiveGLean.Spec FiveGLean.TS29274

/-! ## Instances -/

/-- One instance of Load or Overload Control Information: sequence number,
metric and APN list (empty for the whole node). -/
structure Instance where
  seq : Nat
  metric : Nat
  apns : List String := []
  deriving DecidableEq, Repr

/-- A node level instance has no APN list. -/
@[req "REQ-29274-12.2.5.1.2.3-004" "REQ-29274-12.3.5.1.2.4-003"]
def Instance.nodeLevel (i : Instance) : Bool := i.apns.isEmpty

/-- All instances of one sender in a message carry the same sequence number. -/
@[req "REQ-29274-12.2.5.1.1-003" "REQ-29274-12.2.5.1.2.1-006" "REQ-29274-12.3.5.1.1-004"
  "REQ-29274-12.3.5.1.2.1-007"]
def sameSeq (is : List Instance) : Bool :=
  is.all (fun a => is.all (fun b => a.seq == b.seq))

/-- At most one node level instance per node and ten APN level instances. -/
@[req "REQ-29274-12.2.5.3-003" "REQ-29274-12.3.5.3-004" "REQ-29274-12.2.5.3-004"
  "REQ-29274-12.3.5.3-005"]
def instanceLimit (is : List Instance) : Bool :=
  decide ((is.filter Instance.nodeLevel).length ≤ 1) &&
    decide ((is.filter (!Instance.nodeLevel ·)).length ≤ 10)

/-- At most ten APNs are named; a receiver keeps the first ten. -/
@[req "REQ-29274-12.2.5.1.2.3-008" "REQ-29274-12.2.5.1.2.3-009" "REQ-29274-12.2.5.1.2.3-011"
  "REQ-29274-12.3.5.1.2.4-010"]
def keptApns (apns : List String) : List String := apns.take 10

theorem keptApns_le (a : List String) : (keptApns a).length ≤ 10 := by
  simp [keptApns, Nat.min_le_left]

/-- The metric of clauses 12.2.5.1.2.2 and 12.3.5.1.2.3 is a percentage;
other values count as 0. -/
@[req "REQ-29274-12.3.5.1.2.3-001"]
def metricOf (v : Nat) : Nat := Ie.percentage 0 v

theorem metricOf_le (v : Nat) : metricOf v ≤ 100 := Ie.percentage_le 0 v

/-- A change of five units or more is worth advertising. -/
@[req "REQ-29274-12.2.5.1.2.2-006" "REQ-29274-12.3.5.1.2.3-003" "REQ-29274-12.2.5.1.2.2-005"
  "REQ-29274-12.3.5.1.2.3-002"]
def worthAdvertising (old new : Nat) : Bool := decide (old + 5 ≤ new ∨ new + 5 ≤ old)

/-! ## Sender -/

/-- Sender state: the last information advertised. -/
structure Sender where
  seq : Nat
  metric : Nat
  apns : List String
  deriving DecidableEq, Repr

/-- The sequence number is incremented exactly when the information changes. -/
@[req "REQ-29274-12.2.5.1.2.1-003" "REQ-29274-12.2.5.1.2.1-004" "REQ-29274-12.3.5.1.2.1-004"
  "REQ-29274-12.3.5.1.2.1-005"]
def Sender.update (s : Sender) (metric : Nat) (apns : List String) : Sender :=
  if metric = s.metric ∧ apns = s.apns then s else { seq := s.seq + 1, metric, apns }

theorem Sender.update_same (s : Sender) : s.update s.metric s.apns = s := by
  simp [Sender.update]

theorem Sender.update_seq_lt (s : Sender) (m : Nat) (a : List String)
    (h : ¬(m = s.metric ∧ a = s.apns)) : s.seq < (s.update m a).seq := by
  simp [Sender.update, h]

/-! ## Receiver -/

/-- Stored information of one peer, with the expiry time of an overload
condition. -/
structure Stored where
  instances : List Instance
  seq : Nat
  expiry : Option Nat := none
  deriving DecidableEq, Repr

/-- Newly received information replaces the stored set only when its sequence
number is newer; a number that restarted from a base value far below the stored
one (node restart or roll-over) is also newer. -/
@[req "REQ-29274-12.2.5.1.1-005" "REQ-29274-12.2.5.1.2.1-009" "REQ-29274-12.3.5.1.1-007"
  "REQ-29274-12.3.5.1.2.1-011"]
def newer (stored new : Nat) (window : Nat) : Bool :=
  decide (stored < new) || decide (new + window < stored)

/-- Receipt of a message with a full set of instances; `validity` is the
Period of Validity of Overload Control Information. -/
@[req "REQ-29274-12.3.5.1.2.2-001" "REQ-29274-12.3.5.1.2.2-002" "REQ-29274-12.2.5.1.2.1-007"
  "REQ-29274-12.3.5.1.2.1-008"]
def receive (st : Option Stored) (is : List Instance) (now window : Nat)
    (validity : Option Nat) : Option Stored :=
  match is with
  | [] => st
  | i :: _ =>
    let fresh : Stored := { instances := is, seq := i.seq, expiry := validity.map (now + ·) }
    match st with
    | none => some fresh
    | some old => if newer old.seq i.seq window then some fresh else some old

/-- The same sequence number changes nothing, neither the set nor the timer. -/
@[req "REQ-29274-12.3.5.1.2.1-010"]
theorem receive_same_seq (old : Stored) (i : Instance) (is : List Instance) (now w : Nat)
    (v : Option Nat) (h : i.seq = old.seq) :
    receive (some old) (i :: is) now w v = some old := by
  have : newer old.seq i.seq w = false := by simp [newer, h]
  simp [receive, this]

/-- A retransmitted or reordered older set is ignored. -/
theorem receive_stale (old : Stored) (i : Instance) (is : List Instance) (now w : Nat)
    (v : Option Nat) (h : i.seq ≤ old.seq) (hw : old.seq ≤ i.seq + w) :
    receive (some old) (i :: is) now w v = some old := by
  have : newer old.seq i.seq w = false := by
    simp only [newer, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [receive, this]

/-- After the validity period the condition is obsolete. -/
@[req "REQ-29274-12.3.5.1.2.2-003" "REQ-29274-12.3.5.1.2.2-004"]
def valid (s : Stored) (now : Nat) : Bool :=
  match s.expiry with
  | some e => decide (now < e)
  | none => true

/-- The instances to act upon at a time. -/
def active (s : Stored) (now : Nat) : List Instance := if valid s now then s.instances else []

theorem active_expired (s : Stored) (now e : Nat) (h : s.expiry = some e) (hn : e ≤ now) :
    active s now = [] := by
  have : valid s now = false := by simp only [valid, h, decide_eq_false_iff_not]; omega
  simp [active, this]

/-- The information that applies to an APN: the instances naming it, otherwise
the node level ones. A receiver without APN level support ignores the APN
instances. -/
@[req "REQ-29274-12.2.5.1.2.3-006" "REQ-29274-12.2.5.1.2.3-007" "REQ-29274-12.2.5.1.2.3-013"
  "REQ-29274-12.2.5.1.2.3-001"]
def forApn (apnSupport : Bool) (is : List Instance) (apn : String) : List Instance :=
  let named := is.filter (fun i => apnSupport && i.apns.contains apn)
  if named.isEmpty then is.filter Instance.nodeLevel else named

/-! ## Message throttling: the "Loss" algorithm -/

/-- Accumulator of the loss algorithm. -/
structure Loss where
  acc : Nat := 0
  seen : Nat := 0
  dropped : Nat := 0
  deriving DecidableEq, Repr

/-- Offer one initial message with a reduction of `m` percent; `true` means
it is discarded. -/
@[req "REQ-29274-12.3.9.1-002" "REQ-29274-12.3.9.1-007" "REQ-29274-12.3.9.2.1-002"]
def Loss.offer (s : Loss) (m : Nat) : Loss × Bool :=
  if 100 ≤ s.acc + m then
    ({ acc := s.acc + m - 100, seen := s.seen + 1, dropped := s.dropped + 1 }, true)
  else ({ acc := s.acc + m, seen := s.seen + 1, dropped := s.dropped }, false)

/-- Offer `n` messages with a constant reduction. -/
def Loss.run (m : Nat) : Nat → Loss
  | 0 => {}
  | n + 1 => ((Loss.run m n).offer m).1

theorem Loss.run_invariant (m n : Nat) (h : m ≤ 100) :
    (Loss.run m n).seen = n ∧ (Loss.run m n).acc < 100 ∧
      (Loss.run m n).dropped * 100 + (Loss.run m n).acc = n * m := by
  induction n with
  | zero => simp [Loss.run]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [Loss.run, Loss.offer, Nat.succ_mul]
    split <;> exact ⟨by simp [h1], by simp; omega, by simp; omega⟩

/-- With a reduction of `m` percent, exactly the floor of `m` percent of the
offered messages is discarded. -/
@[req "REQ-29274-12.3.9.2.1-001" "REQ-29274-12.3.9.2.1-003"]
theorem Loss.run_dropped (m n : Nat) (h : m ≤ 100) : (Loss.run m n).dropped = n * m / 100 := by
  obtain ⟨_, h2, h3⟩ := Loss.run_invariant m n h
  omega

/-- Triggered and triggered reply messages are not throttled. -/
@[req "REQ-29274-12.3.9.1-003" "REQ-29274-12.3.9.1-004"]
def mayThrottle (initial : Bool) : Bool := initial

/-- A piggybacked initial message is throttled like any other: the response is
then sent alone. -/
@[req "REQ-29274-12.3.9.1-005" "REQ-29274-12.3.9.1-006"]
def piggybackAfterThrottle {α : Type} (response : α) (initial : α) (discard : Bool) :
    List α := if discard then [response] else [response, initial]

/-! ## Message prioritisation -/

/-- Categories of procedures of clause 12.3.9.3.2, highest priority first. -/
inductive Category where
  | mobility | release | miscellaneous | newBearer
  deriving DecidableEq, Repr

/-- Rank: a higher rank is throttled in preference. -/
@[req "REQ-29274-12.3.9.3.2-003" "REQ-29274-12.3.9.3.2-006" "REQ-29274-12.3.9.3.2-008"
  "REQ-29274-12.3.9.3.2-013"]
def Category.rank : Category → Nat
  | .mobility => 0 | .release => 1 | .miscellaneous => 2 | .newBearer => 3

/-- Category of a message by its name, for the messages the clause lists. -/
@[req "REQ-29274-12.3.9.3.2-009" "REQ-29274-12.3.9.3.2-010" "REQ-29274-12.3.9.3.2-017"
  "REQ-29274-12.3.9.3.2-025"]
def category? : String → Option Category
  | "Delete Session Request" | "Delete Bearer Request" | "Delete Bearer Command"
  | "Delete Indirect Data Forwarding Tunnel Request" => some .release
  | "Release Access Bearers Request" | "Modify Bearer Request" | "Change Notification"
  | "Suspend Notification" | "Resume Notification" => some .miscellaneous
  | "Create Session Request" | "Create Bearer Request" | "Update Bearer Request"
  | "Bearer Resource Command" | "Modify Bearer Command"
  | "Create Indirect Data Forwarding Tunnel Request" => some .newBearer
  | _ => none

/-- Priority and emergency sessions are throttled last. -/
@[req "REQ-29274-12.3.9.3.1-001" "REQ-29274-12.3.1-007"]
def throttledBefore (priorityOrEmergency₁ : Bool) (c₁ : Category)
    (priorityOrEmergency₂ : Bool) (c₂ : Category) : Bool :=
  (!priorityOrEmergency₁ && priorityOrEmergency₂) ||
    (priorityOrEmergency₁ == priorityOrEmergency₂ && decide (c₂.rank < c₁.rank))

theorem priority_last (c₁ c₂ : Category) : throttledBefore true c₁ false c₂ = false := by
  simp [throttledBefore]

/-! ## Rejection under overload and message priority -/

/-- Cause of a rejection for overload: node level or APN level. The values are
"GTP-C Entity Congestion" (120) and "APN Congestion" (113) of Table 8.4-1. -/
@[req "REQ-29274-12.3.10.2.3-005" "REQ-29274-12.3.8-003" "REQ-29274-12.3.10.2.3-003"
  "REQ-29274-12.3.13-001"]
def overloadCause (apnLevel : Bool) : Nat := if apnLevel then 113 else 120

/-- Message Priority of a triggered or triggered reply message: that of the
message it answers. An initial message without one gets the default. -/
@[req "REQ-29274-12.3.9.3.4-006" "REQ-29274-12.3.9.3.4-009" "REQ-29274-12.3.9.3.4-010"]
def priorityFor (default : Nat) (answered incoming : Option Nat) : Nat :=
  (incoming.or answered).getD default

/-- The priority of a message that affects several bearers is that of the
highest priority ARP, the lowest value. -/
@[req "REQ-29274-12.3.9.3.4-005"]
def bearerSetPriority (default : Nat) (arps : List Nat) : Nat := arps.min?.getD default

/-- A node enforces the reduction for its direct peers and for remote nodes on
its own messages; an intermediate node does not enforce it again. -/
@[req "REQ-29274-12.3.10.3-001" "REQ-29274-12.3.10.4.1-001" "REQ-29274-12.3.10.4.1-002"]
def enforces (source : Bool) : Bool := source

#guard (Loss.run 10 100).dropped = 10
#guard forApn true [⟨1, 50, []⟩, ⟨1, 80, ["ims"]⟩] "ims" = [⟨1, 80, ["ims"]⟩]
#guard forApn false [⟨1, 50, []⟩, ⟨1, 80, ["ims"]⟩] "ims" = [⟨1, 50, []⟩]

end FiveGLean.TS29274.LoadControl
