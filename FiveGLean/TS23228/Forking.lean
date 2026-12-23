/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Qos

/-!
# TS 23.228 clause 4.2.7: forking

The S-CSCF builds a target set from the registered contacts, their capabilities and preference
values, and the UE and MGCF cope with the several responses a forked request produces.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-- A registered contact of a Public User Identity: the capabilities the UE indicated (RFC 3840)
and the preference value (RFC 3261 `q`), in thousandths. -/
structure Contact where
  address : String
  capabilities : List String := []
  q : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether a contact matches the features wanted by the caller (RFC 3841). A contact with no
indicated capabilities is not excluded. -/
def Contact.matches (c : Contact) (wanted : List String) : Bool :=
  c.capabilities.isEmpty || wanted.all c.capabilities.contains

/-- The target contact set: the S-CSCF keeps the registered contacts whose capabilities match;
contacts registered without capabilities stay in the set. -/
@[req "REQ-23228-4.2.7.2-002" "REQ-23228-4.2.7.2-004" "REQ-23228-4.2.7.2-005"]
def targetSet (contacts : List Contact) (wanted : List String) : List Contact :=
  contacts.filter (·.matches wanted)

theorem targetSet_registered (cs : List Contact) (w : List String) :
    ∀ c ∈ targetSet cs w, c ∈ cs := by
  intro c hc
  exact (List.mem_filter.1 hc).1

theorem uncapable_contacts_kept (cs : List Contact) (w : List String) (c : Contact)
    (hc : c ∈ cs) (h : c.capabilities = []) : c ∈ targetSet cs w := by
  refine List.mem_filter.2 ⟨hc, ?_⟩
  simp [Contact.matches, h]

/-- How the set is tried. -/
inductive ForkingMode where
  | parallel | sequential
  deriving DecidableEq, Repr

/-- The preference values decide: contacts with equal preference are rung together, different
preference values give sequential forking. Without indicated preference the S-CSCF forks in
parallel. -/
@[req "REQ-23228-4.2.7.2-006" "REQ-23228-4.2.7.2-007"]
def forkingMode (cs : List Contact) : ForkingMode :=
  match cs.filterMap (·.q) with
  | [] => .parallel
  | x :: xs => if xs.all (· == x) then .parallel else .sequential

theorem no_preference_parallel (cs : List Contact) (h : ∀ c ∈ cs, c.q = none) :
    forkingMode cs = .parallel := by
  have : cs.filterMap (·.q) = [] := by
    rw [List.filterMap_eq_nil_iff]
    exact h
  simp [forkingMode, this]

/-- The request is proxied to every matching registered contact: the fork set of an incoming
request. -/
@[req "REQ-23228-4.2.7.2-001" "REQ-23228-4.2.7.2-003"]
def fork (contacts : List Contact) (wanted : List String) : List String :=
  (targetSet contacts wanted).map (·.address)

theorem fork_covers_matching (cs : List Contact) (w : List String) (c : Contact)
    (hc : c ∈ cs) (hm : c.matches w = true) : c.address ∈ fork cs w :=
  List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, hm⟩, rfl⟩

/-- An Application Server never forks towards the S-CSCF: it passes at most one branch. -/
@[req "REQ-23228-4.2.7.2-008"]
def asBranches (branches : List String) : List String := branches.take 1

theorem as_never_forks (b : List String) : (asBranches b).length ≤ 1 := by
  simp [asBranches]
  omega

/-! ## Forked requests at the UE and MGCF -/

/-- A final 200 OK answering one branch of a forked INVITE, with the termination's tag. -/
structure Answer where
  tag : String
  deriving DecidableEq, Repr

/-- What the UE or MGCF sends for a 200 OK. -/
inductive Reaction where
  | ack (tag : String)
  | ackThenBye (tag : String)
  deriving DecidableEq, Repr

/-- The dialog the UE or MGCF keeps. -/
structure ForkState where
  accepted : Option String := none
  /-- Resources reserved for the accepted answer. -/
  reserved : Nat := 0
  deriving DecidableEq, Repr

/-- The first 200 OK is acknowledged and fixes the dialog, resources being updated if needed;
every later one from another termination is acknowledged and immediately ended with BYE. A
retransmission of the accepted answer is only acknowledged. -/
@[req "REQ-23228-4.2.7.3-003" "REQ-23228-4.2.7.3-004" "REQ-23228-4.2.7.3-005"]
def on200 (s : ForkState) (a : Answer) (needed : Nat) : ForkState × Reaction :=
  match s.accepted with
  | none => ({ accepted := some a.tag, reserved := needed }, .ack a.tag)
  | some t => if t == a.tag then (s, .ack a.tag) else (s, .ackThenBye a.tag)

theorem first_answer_accepted (a : Answer) (n : Nat) :
    on200 {} a n = ({ accepted := some a.tag, reserved := n }, .ack a.tag) := rfl

theorem later_answer_dropped (s : ForkState) (t : String) (a : Answer) (n : Nat)
    (h : s.accepted = some t) (ht : t ≠ a.tag) : on200 s a n = (s, .ackThenBye a.tag) := by
  simp [on200, h, ht]

theorem accepted_never_changes (s : ForkState) (t : String) (a : Answer) (n : Nat)
    (h : s.accepted = some t) : (on200 s a n).1.accepted = some t := by
  unfold on200
  rw [h]
  simp only
  split <;> exact h

/-- A UE with limited capacity accepts early dialogs only up to its limit; it is always ready
to receive the responses of a forked request. -/
@[req "REQ-23228-4.2.7.3-001" "REQ-23228-4.2.7.3-002"]
def acceptEarlyDialog (limit : Nat) (dialogs : List String) (tag : String) : List String :=
  if dialogs.contains tag || limit ≤ dialogs.length then dialogs else dialogs ++ [tag]

theorem early_dialogs_bounded (limit : Nat) (d : List String) (t : String)
    (h : d.length ≤ limit) : (acceptEarlyDialog limit d t).length ≤ limit := by
  unfold acceptEarlyDialog
  split
  · exact h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- A request carrying the no-fork preference (RFC 3841) is not forked by the S-CSCF or AS: only
the best target is used. -/
@[req "REQ-23228-4.2.7.3-006" "REQ-23228-4.2.7.3-007"]
def honourNoFork (noFork : Bool) (targets : List String) : List String :=
  if noFork then targets.take 1 else targets

theorem no_fork_single (t : List String) : (honourNoFork true t).length ≤ 1 := by
  simp [honourNoFork]
  omega

/-- A terminating UE or MGCF receives several requests of the same dialog forked earlier and
keeps the dialog once, per RFC 3261; Application Servers and MRFCs handle forked requests the
same way. -/
@[req "REQ-23228-4.2.7.3-008" "REQ-23228-4.2.7.3-009"]
def mergeForked (dialog : String) (seen : List String) : List String × Bool :=
  if seen.contains dialog then (seen, false) else (seen ++ [dialog], true)

theorem merged_once (d : String) (s : List String) :
    (mergeForked d (mergeForked d s).1).2 = false := by
  unfold mergeForked
  cases h : s.contains d
  · simp
  · simp [List.contains_iff_mem.1 h]

end FiveGLean.TS23228
