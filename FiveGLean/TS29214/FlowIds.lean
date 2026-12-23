/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29214.Values

/-!
# TS 29.214 Annex B: flow identifiers

A flow identifier is the pair of the ordinal number of the media component and the ordinal
number of the IP flow. UE and AF compute it independently, so the assignment has to be a
function of the port numbers and, when the flows of a session change, a removed number must
never be given to another flow. The worked examples of clauses B.2 to B.4 are checked at the
end of the module.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-- A flow identifier. -/
structure FlowId where
  component : Nat
  flow : Nat
  deriving DecidableEq, Repr

/-! ## Sorting by insertion, so that the examples can be evaluated by the kernel -/

/-- Insert into a sorted list. -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

theorem insertBy_perm {α : Type} (le : α → α → Bool) (x : α) (l : List α) :
    (insertBy le x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertBy
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortBy_perm {α : Type} (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertBy_perm le x _).trans (ih.cons x)

theorem sortBy_length {α : Type} (le : α → α → Bool) (l : List α) :
    (sortBy le l).length = l.length :=
  (sortBy_perm le l).length_eq

theorem insertBy_sorted {α : Type} (le : α → α → Bool)
    (total : ∀ a b, (le a b || le b a) = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) (x : α) (l : List α)
    (h : l.Pairwise (fun a b => le a b = true)) :
    (insertBy le x l).Pairwise (fun a b => le a b = true) := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    unfold insertBy
    split
    · rename_i hxy
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, h⟩
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hxy
      · exact trans _ _ _ hxy (h.1 a ha)
    · rename_i hxy
      have hyx : le y x = true := by
        have := total x y
        simp only [Bool.or_eq_true] at this
        exact this.resolve_left hxy
      rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro a ha
      rcases List.mem_cons.1 ((insertBy_perm le x ys).mem_iff.1 ha) with rfl | ha
      · exact hyx
      · exact h.1 a ha

theorem sortBy_sorted {α : Type} (le : α → α → Bool)
    (total : ∀ a b, (le a b || le b a) = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) (l : List α) :
    (sortBy le l).Pairwise (fun a b => le a b = true) := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => exact insertBy_sorted le total trans x _ ih

/-! ## Shared ordering algorithm (clause B.1.1) -/

/-- An IP flow, or a bidirectional combination of two, of a media component, by its
destination ports. -/
structure FlowPorts where
  downlink : Option Nat := none
  uplink : Option Nat := none
  deriving DecidableEq, Repr

/-- Order of clause B.1.1: by downlink destination port; flows without one come after, by
uplink destination port. -/
def portsLe (a b : FlowPorts) : Bool :=
  match a.downlink, b.downlink with
  | some x, some y => x ≤ y
  | some _, none => true
  | none, some _ => false
  | none, none => a.uplink.getD 0 ≤ b.uplink.getD 0

theorem portsLe_total (a b : FlowPorts) : (portsLe a b || portsLe b a) = true := by
  unfold portsLe
  rcases a.downlink <;> rcases b.downlink <;> simp <;> omega

theorem portsLe_trans (a b c : FlowPorts) (h₁ : portsLe a b = true) (h₂ : portsLe b c = true) :
    portsLe a c = true := by
  unfold portsLe at *
  rcases ha : a.downlink <;> rcases hb : b.downlink <;> rcases hc : c.downlink <;>
    simp [ha, hb, hc] at * <;> omega

/-- Number a list from a first ordinal number. -/
def numberFrom {α : Type} (first : Nat) (l : List α) : List (α × Nat) :=
  l.zip (List.range' first l.length)

theorem numberFrom_length {α : Type} (n : Nat) (l : List α) : (numberFrom n l).length = l.length := by
  simp [numberFrom]

theorem numberFrom_snd {α : Type} (n : Nat) (l : List α) :
    (numberFrom n l).map Prod.snd = List.range' n l.length := by
  simp [numberFrom, List.map_snd_zip]

theorem numberFrom_fst {α : Type} (n : Nat) (l : List α) :
    (numberFrom n l).map Prod.fst = l := by
  simp [numberFrom, List.map_fst_zip]

/-- The ordinal numbers of the flows of a component when UE and AF share the algorithm:
numbered from 1 in the order of the downlink, then uplink, destination ports. -/
@[req "REQ-29214-B.1.1-001" "REQ-29214-B.1.1-002" "REQ-29214-B.1.1-003"]
def sharedNumbering (flows : List FlowPorts) : List (FlowPorts × Nat) :=
  numberFrom 1 (sortBy portsLe flows)

/-- Every flow gets exactly one number, from 1 upwards, without gaps. -/
theorem sharedNumbering_numbers (flows : List FlowPorts) :
    (sharedNumbering flows).map Prod.snd = List.range' 1 flows.length := by
  simp [sharedNumbering, numberFrom_snd, sortBy_length]

/-- The assignment keeps the flows, only their order changes. -/
theorem sharedNumbering_perm (flows : List FlowPorts) :
    ((sharedNumbering flows).map Prod.fst).Perm flows := by
  rw [sharedNumbering, numberFrom_fst]
  exact sortBy_perm _ _

/-- The numbers follow the order of the ports. -/
theorem sharedNumbering_sorted (flows : List FlowPorts) :
    ((sharedNumbering flows).map Prod.fst).Pairwise (portsLe · ·) := by
  rw [sharedNumbering, numberFrom_fst]
  exact sortBy_sorted _ portsLe_total portsLe_trans flows

/-! ### Ordinal numbers of the media components -/

/-- The number of a media component: the position in the session description when UE and AF
share the algorithm, else zero. -/
@[req "REQ-29214-B.1.1-006" "REQ-29214-B.1.1-005" "REQ-29214-B.1.1-004"]
def componentNumber (shared : Bool) (position : Nat) : Nat :=
  if shared then position else 0

/-- Modifying the session description does not renumber a component: the position is kept. -/
def modifyDescription (numbers : List Nat) (_newSdp : List String) : List Nat := numbers

theorem modifyDescription_keeps (n : List Nat) (sdp : List String) :
    modifyDescription n sdp = n := rfl

/-- AF signalling without flow information: component 0 and flow 0. With flow information the
component is 0 and the flows follow the rules of the case without a shared algorithm. -/
@[req "REQ-29214-B.1.1-015" "REQ-29214-B.1.1-016"]
def signallingFlowId : FlowId := ⟨0, 0⟩

/-! ## No shared algorithm: an allocator which never reuses a number -/

/-- The IP flow of a session without a shared algorithm. -/
structure UnsharedFlow where
  direction : Direction
  /-- IANA protocol number, for example 6 for TCP and 17 for UDP. -/
  protocol : Nat
  port : Nat := 0
  deriving DecidableEq, Repr

def Direction.rank : Direction → Nat
  | .uplink => 0
  | .downlink => 1

/-- Uplink before downlink, then by protocol number, then by port. -/
def unsharedLe (a b : UnsharedFlow) : Bool :=
  decide (a.direction.rank < b.direction.rank) ||
    (decide (a.direction.rank = b.direction.rank) &&
      (decide (a.protocol < b.protocol) ||
        (decide (a.protocol = b.protocol) && decide (a.port ≤ b.port))))

theorem unsharedLe_total (a b : UnsharedFlow) : (unsharedLe a b || unsharedLe b a) = true := by
  simp only [unsharedLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem unsharedLe_trans (a b c : UnsharedFlow) (h₁ : unsharedLe a b = true)
    (h₂ : unsharedLe b c = true) : unsharedLe a c = true := by
  simp only [unsharedLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- The flows of a session with their numbers, and the first unused number. -/
structure Allocation where
  next : Nat := 1
  flows : List (UnsharedFlow × Nat) := []
  deriving DecidableEq, Repr

/-- Numbers handed out so far are below `next` and no two flows share one. -/
def Allocation.wellFormed (a : Allocation) : Prop :=
  (∀ p ∈ a.flows, p.2 < a.next) ∧ (a.flows.map Prod.snd).Nodup

/-- Add flows: they take numbers from the first unused one, in the order of the rules. -/
@[req "REQ-29214-B.1.1-007" "REQ-29214-B.1.1-008" "REQ-29214-B.1.1-009"
  "REQ-29214-B.1.1-011"]
def Allocation.add (a : Allocation) (new : List UnsharedFlow) : Allocation :=
  { next := a.next + new.length
    flows := a.flows ++ numberFrom a.next (sortBy unsharedLe new) }

/-- Remove flows: the others keep their binding and the numbers are not freed for reuse. -/
@[req "REQ-29214-B.1.1-010" "REQ-29214-B.1.1-012" "REQ-29214-B.1.1-013"
  "REQ-29214-B.1.1-014"]
def Allocation.remove (a : Allocation) (gone : List UnsharedFlow) : Allocation :=
  { a with flows := a.flows.filter (fun p => !gone.contains p.1) }

theorem Allocation.empty_wellFormed : ({} : Allocation).wellFormed := by
  simp [Allocation.wellFormed]

theorem Allocation.add_wellFormed (a : Allocation) (l : List UnsharedFlow) (h : a.wellFormed) :
    (a.add l).wellFormed := by
  obtain ⟨hlt, hnd⟩ := h
  have hsnd : (numberFrom a.next (sortBy unsharedLe l)).map Prod.snd =
      List.range' a.next l.length := by
    simp [numberFrom_snd, sortBy_length]
  constructor
  · intro p hp
    simp only [Allocation.add, List.mem_append] at hp ⊢
    rcases hp with hp | hp
    · have := hlt p hp; omega
    · have : p.2 ∈ List.range' a.next l.length := hsnd ▸ List.mem_map_of_mem hp
      rw [List.mem_range'] at this
      obtain ⟨i, hi, he⟩ := this
      omega
  · simp only [Allocation.add, List.map_append, hsnd]
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_range', ?_⟩
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have h1 := hlt p hp
    rw [List.mem_range'] at hy
    obtain ⟨i, _, hi⟩ := hy
    omega

theorem Allocation.remove_wellFormed (a : Allocation) (l : List UnsharedFlow)
    (h : a.wellFormed) : (a.remove l).wellFormed := by
  obtain ⟨hlt, hnd⟩ := h
  constructor
  · intro p hp
    exact hlt p (List.mem_filter.1 hp).1
  · exact hnd.sublist (List.filter_sublist.map _)

/-- A change of the flows of a session. -/
inductive AllocationStep where
  | add (flows : List UnsharedFlow)
  | remove (flows : List UnsharedFlow)
  deriving Repr

def Allocation.step (a : Allocation) : AllocationStep → Allocation
  | .add l => a.add l
  | .remove l => a.remove l

def Allocation.run (a : Allocation) (steps : List AllocationStep) : Allocation :=
  steps.foldl Allocation.step a

theorem Allocation.run_wellFormed (steps : List AllocationStep) (a : Allocation)
    (h : a.wellFormed) : (a.run steps).wellFormed := by
  induction steps generalizing a with
  | nil => exact h
  | cons s t ih =>
    cases s with
    | add l => exact ih _ (a.add_wellFormed l h)
    | remove l => exact ih _ (a.remove_wellFormed l h)

theorem Allocation.step_next_mono (a : Allocation) (s : AllocationStep) :
    a.next ≤ (a.step s).next := by
  cases s <;> simp [Allocation.step, Allocation.add, Allocation.remove]

/-- After any history a number which a flow once had is never given to a flow added later. -/
theorem Allocation.run_add_fresh (a : Allocation) (steps : List AllocationStep)
    (new : List UnsharedFlow) (h : a.wellFormed) (p : UnsharedFlow × Nat) (hp : p ∈ a.flows) :
    ∀ q ∈ numberFrom (a.run steps).next (sortBy unsharedLe new), p.2 < q.2 := by
  have hmono : a.next ≤ (a.run steps).next := by
    clear h hp
    induction steps generalizing a with
    | nil => exact Nat.le_refl _
    | cons s t ih => exact Nat.le_trans (a.step_next_mono s) (ih _)
  intro q hq
  have h1 := h.1 p hp
  have h2 : q.2 ∈ List.range' (a.run steps).next (sortBy unsharedLe new).length := by
    rw [← numberFrom_snd]
    exact List.mem_map_of_mem hq
  rw [List.mem_range'] at h2
  obtain ⟨i, _, hi⟩ := h2
  omega

/-! ## Early session disposition (clauses B.1.2.1 and B.1.2.2) -/

/-- The disposition of the SDP from which a media component is derived. -/
inductive Disposition where
  | session | earlySession
  deriving DecidableEq, Repr

/-- The procedure of clause B.1.2.1: the ordinal of the component is the position of its `m=`
line; for "early session" SDP the procedure of B.1.2.2 applies instead. -/
@[req "REQ-29214-B.1.2.1-001" "REQ-29214-B.1.2.2-001"]
def sdpComponentNumber (d : Disposition) (position : Nat) (merged : Option Nat) : Nat :=
  match d with
  | .session => position
  | .earlySession => merged.getD (position + 1000)

/-- A single component in both dispositions takes the number of the session one; otherwise
the early session one is offset by 1000. -/
@[req "REQ-29214-B.1.2.2-002" "REQ-29214-B.1.2.2-003"]
def earlyComponentNumber (earlyPosition : Nat) (sessionSame : List Nat) (singleEarly : Bool) :
    Nat :=
  match singleEarly, sessionSame with
  | true, [n] => n
  | _, _ => earlyPosition + 1000

theorem earlyComponentNumber_offset (p : Nat) (l : List Nat) (h : l.length ≠ 1) (s : Bool) :
    earlyComponentNumber p l s = p + 1000 := by
  unfold earlyComponentNumber
  split <;> simp_all

/-- With fewer than 1000 `m=` lines, early session numbers never collide with session ones. -/
theorem early_disjoint (p q : Nat) (hq : q ≤ 1000) (hp : 0 < p) : p + 1000 ≠ q := by
  omega

/-! ## Numbers of ports per `m=` line (clause B.3) -/

/-- The destination ports of an `m=` line with a number of ports: RTP on every other port,
RTCP on the next one. -/
@[req "REQ-29214-B.3-001"]
def rtpPorts (first count : Nat) : List (Nat × Nat) :=
  (List.range count).map (fun i => (first + 2 * i, first + 2 * i + 1))

theorem rtpPorts_length (f c : Nat) : (rtpPorts f c).length = c := by
  simp [rtpPorts]

/-! ## The examples of clauses B.2 to B.4 -/

/-- Clause B.3: one `m=audio 50330/2` line, one RTP and one RTCP flow per port pair, RTCP
bidirectional. -/
def exampleB3 : List FlowPorts :=
  [{ downlink := some 50333, uplink := some 49173 },
   { downlink := some 50332 },
   { downlink := some 50331, uplink := some 49171 },
   { downlink := some 50330 }]

theorem exampleB3_numbering :
    (sharedNumbering exampleB3).map (fun p => (p.1.downlink, p.2)) =
      [(some 50330, 1), (some 50331, 2), (some 50332, 3), (some 50333, 4)] := by
  decide +kernel

/-- Clause B.2, second component: the audio RTP flow is uplink only but its downlink
destination port (50330) is available from the offer, so it is numbered before RTCP. -/
def exampleB2Audio : List FlowPorts :=
  [{ downlink := some 50331, uplink := some 49171 },
   { downlink := some 50330, uplink := some 49170 }]

theorem exampleB2_numbering :
    (sharedNumbering exampleB2Audio).map (fun p => (p.1.uplink, p.2)) =
      [(some 49170, 1), (some 49171, 2)] := by
  decide +kernel

/-- Without a shared algorithm: all uplink flows come first, TCP before UDP. -/
theorem unshared_example :
    ((({} : Allocation).add [⟨.downlink, 17, 5000⟩, ⟨.uplink, 17, 6000⟩,
        ⟨.uplink, 6, 7000⟩]).flows.map (fun p => (p.1.port, p.2))) =
      [(7000, 1), (6000, 2), (5000, 3)] := by
  decide +kernel

end FiveGLean.TS29214
