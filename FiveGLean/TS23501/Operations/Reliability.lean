/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Exposure

/-!
# TS 23.501: AMF planned removal, failure and NF sets (clause 5.21)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clauses 5.21.0 and 5.21.1: TNL associations -/

/-- Deployment enablers for AMFs: adding or removing TNL associations or AMFs,
and rebinding UE associations. -/
@[req "REQ-23501-5.21.0-001" "REQ-23501-5.21.0-002" "REQ-23501-5.21.0-003"]
inductive Enabler where
  | addTnla
  | removeTnla
  | addAmf
  | removeAmf
  | rebind
  deriving DecidableEq, Repr

/-- A TNL association of an AMF with its weight and use. -/
@[req "REQ-23501-5.21.1.1-001" "REQ-23501-5.21.1.1-002" "REQ-23501-5.21.1.1-003"
  "REQ-23501-5.21.1.1-004"]
structure Tnla where
  id : Nat
  weight : Nat
  ueSignalling : Bool
  nonUeSignalling : Bool
  available : Bool := true
  deriving DecidableEq, Repr

/-- The initial N2 message goes on an available association for UE signalling,
weighted; a paging may use any non UE one. -/
@[req "REQ-23501-5.21.1.3-001" "REQ-23501-5.21.1.3-002" "REQ-23501-5.21.1.3-003"
  "REQ-23501-5.21.1.3-004"]
def selectTnla (l : List Tnla) : Option Tnla :=
  Slicing.chooseByLoad (fun t => 1000000 - t.weight) (l.filter fun t => t.available && t.ueSignalling)

/-- The binding of a connected UE stays until the AMF changes it, by any means,
or releases it keeping N3. -/
@[req "REQ-23501-5.21.1.2-001" "REQ-23501-5.21.1.2-002" "REQ-23501-5.21.1.2-003"
  "REQ-23501-5.21.1.2-004"]
structure Binding where
  tnla : Option Nat
  n3 : Bool
  deriving DecidableEq, Repr

def Binding.rebind (b : Binding) (t : Nat) : Binding := { b with tnla := some t }

def Binding.release (b : Binding) : Binding := { b with tnla := none }

theorem release_keeps_n3 (b : Binding) : b.release.n3 = b.n3 := rfl

/-! ## Clause 5.21.2.1: AMF information -/

/-- The AMF publishes itself in NRF and DNS, possibly with backup information,
and the GUMMEI and GUAMI spaces do not overlap so that the MME finds it. -/
@[req "REQ-23501-5.21.2.1-001" "REQ-23501-5.21.2.1-002" "REQ-23501-5.21.2.1-003"
  "REQ-23501-5.21.2.1-004"]
structure AmfInfo where
  set : Nat
  guamis : List Nat
  pointer : Nat
  backup : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-23501-5.21.2.1-005" "REQ-23501-5.21.2.1-006" "REQ-23501-5.21.2.1-007"
  "REQ-23501-5.21.2.1-008"]
def disjointSpaces (gummeis guamis : List Nat) : Bool := gummeis.all (!guamis.contains ·)

theorem disjoint_no_ambiguity (g u x) (h : disjointSpaces g u = true) (hx : x ∈ g) : x ∉ u := by
  unfold disjointSpaces at h
  rw [List.all_eq_true] at h
  have := h x hx
  simpa using this

/-! ## Clause 5.21.2.2: planned removal -/

/-- What a peer (5G-AN or CP NF) knows about AMFs. -/
structure PeerView where
  /-- GUAMIs marked unavailable, with their target when the AMF names one. -/
  unavailable : List (Nat × Option Nat) := []
  deriving DecidableEq, Repr

/-- An AMF tells the 5G-AN and subscribed CP NFs (directly or through the NRF),
optionally with target AMFs. -/
@[req "REQ-23501-5.21.2.2.1-002" "REQ-23501-5.21.2.2.1-009" "REQ-23501-5.21.2.2.1-010"
  "REQ-23501-5.21.2.2.2-002"]
def PeerView.markUnavailable (v : PeerView) (guamis : List Nat) (target : Option Nat) : PeerView :=
  ⟨guamis.map (fun g => (g, target)) ++ v.unavailable⟩

def PeerView.available (v : PeerView) (g : Nat) : Bool := !(v.unavailable.map (·.1)).contains g

@[req "REQ-23501-5.21.2.2.1-003" "REQ-23501-5.21.2.2.1-004" "REQ-23501-5.21.2.2.1-011"
  "REQ-23501-5.21.2.2.1-012"]
theorem marked_unavailable (v : PeerView) (gs : List Nat) (t : Option Nat) (g : Nat) (h : g ∈ gs) :
    (v.markUnavailable gs t).available g = false := by
  have : g ∈ (v.markUnavailable gs t).unavailable.map (·.1) := by
    simp [PeerView.markUnavailable, h]
  unfold PeerView.available
  rw [List.contains_iff_mem.mpr this]
  rfl

/-- Selecting for a UE whose AMF is unavailable: the target if named, else
another AMF of the set; a UE stays registered. -/
@[req "REQ-23501-5.21.2.2.1-006" "REQ-23501-5.21.2.2.1-007" "REQ-23501-5.21.2.2.1-008"
  "REQ-23501-5.21.2.2.1-014"]
def nextAmf (v : PeerView) (guami : Nat) (setMembers : List Nat) : Option Nat :=
  match (v.unavailable.lookup guami) with
  | some (some t) => some t
  | some none => setMembers.find? (fun a => a != guami && v.available a)
  | none => some guami

@[req "REQ-23501-5.21.2.2.1-013" "REQ-23501-5.21.2.2.2-004" "REQ-23501-5.21.2.2.2-005"
  "REQ-23501-5.21.2.2.2-006"]
theorem nextAmf_available (v g ms a) (h : nextAmf v g ms = some a)
    (hn : (v.unavailable.lookup g) = some none) : v.available a = true := by
  simp only [nextAmf, hn] at h
  have := List.find?_some h
  simp only [Bool.and_eq_true] at this
  exact this.2

@[req "REQ-23501-5.21.2.2.2-011" "REQ-23501-5.21.2.2.2-012" "REQ-23501-5.21.2.2.2-013"]
theorem nextAmf_target (v g ms t) (h : v.unavailable.lookup g = some (some t)) :
    nextAmf v g ms = some t := by
  simp [nextAmf, h]

/-- With set-unique 5G-S-TMSI; the AMF may warn at NGAP Setup that it will
rebind or release bindings per UE. -/
@[req "REQ-23501-5.21.2.2.1-001" "REQ-23501-5.21.2.2.1-005" "REQ-23501-5.21.2.2.2-001"
  "REQ-23501-5.21.2.2.2-007"]
def uniqueTmsi (tmsis : List Nat) : Bool := tmsis.Nodup

@[req "REQ-23501-5.21.2.2.2-003" "REQ-23501-5.21.2.2.2-008" "REQ-23501-5.21.2.2.2-009"
  "REQ-23501-5.21.2.2.2-010"]
def takeOver (v : PeerView) (old : List Nat) (target : Nat) : PeerView :=
  v.markUnavailable old (some target)

/-- The new AMF: context from the UDSF, subscription notification addresses
rewritten, a new GUAMI and UE identity index, or forced registration without
context. -/
@[req "REQ-23501-5.21.2.2.1-015" "REQ-23501-5.21.2.2.1-016" "REQ-23501-5.21.2.2.1-017"
  "REQ-23501-5.21.2.2.1-018"]
def onUeContext (context : Option Nat) : String :=
  if context.isSome then "continue" else "force-initial-registration"

@[req "REQ-23501-5.21.2.2.1-019" "REQ-23501-5.21.2.2.1-021" "REQ-23501-5.21.2.2.2-021"
  "REQ-23501-5.21.2.3-009"]
theorem no_context_forces_registration : onUeContext none = "force-initial-registration" := rfl

/-- Another AMF serving the UE: forward, or reject with a cause naming it. -/
@[req "REQ-23501-5.21.2.2.1-020" "REQ-23501-5.21.2.2.2-014" "REQ-23501-5.21.2.2.2-015"]
def onForeignUe (knownServing : Option Nat) (canForward : Bool) : String :=
  match knownServing with
  | some _ => if canForward then "forward" else "reject-new-amf"
  | none => "handle"

/-- The target keeps old GUAMI associations for a configured time, pointing
ongoing transactions at the old AMF, and allocates no 5G-GUTI from it. -/
@[req "REQ-23501-5.21.2.2.2-016" "REQ-23501-5.21.2.2.2-017" "REQ-23501-5.21.2.2.2-018"
  "REQ-23501-5.21.2.2.2-019"]
def redirectOngoing (since now keep : Nat) (old target : Nat) : Nat :=
  if now < since + keep then old else target

theorem redirectOngoing_after (s n k o t) (h : s + k ≤ n) : redirectOngoing s n k o t = t := by
  simp [redirectOngoing, Nat.not_lt.mpr h]

@[req "REQ-23501-5.21.2.2.2-020" "REQ-23501-5.21.2.2.2-022" "REQ-23501-5.21.2.3-006"
  "REQ-23501-5.21.2.3-007"]
def mayAllocateGuti (guami oldGuami : Nat) : Bool := guami != oldGuami

/-! ## Clause 5.21.2.3: failure -/

/-- On failure the backup AMF is used, else another of the set. -/
@[req "REQ-23501-5.21.2.3-001" "REQ-23501-5.21.2.3-002" "REQ-23501-5.21.2.3-003"
  "REQ-23501-5.21.2.3-005"]
def onFailure (backup : Option Nat) (setMembers : List Nat) (failed : Nat) : Option Nat :=
  match backup with
  | some b => some b
  | none => setMembers.find? (· != failed)

theorem onFailure_not_failed (m f a) (h : onFailure none m f = some a) : a ≠ f := by
  have := List.find?_some h
  simpa using this

/-- Notification addresses are rewritten to the new AMF; peers may wait and
resend; connected UEs get a new association. -/
@[req "REQ-23501-5.21.2.3-004" "REQ-23501-5.21.2.3-008" "REQ-23501-5.21.2.3-010"]
def rewriteAddress (address : Nat × Nat) (newAmf : Nat) : Nat × Nat := (newAmf, address.2)

/-! ## Clauses 5.21.3 and 5.21.4: NF sets -/

/-- Reliability works with direct and indirect communication. -/
@[req "REQ-23501-5.21.3.1-001"]
inductive Mode where
  | direct
  | indirect
  deriving DecidableEq, Repr

/-- NF Set members are interchangeable and share context, for instance any SMF
of the set controls the N4 session, one at a time. -/
@[req "REQ-23501-5.21.3.2-001" "REQ-23501-5.21.3.2-002" "REQ-23501-5.21.3.2-003"
  "REQ-23501-5.21.3.2-004"]
structure NfSet where
  members : List Nat
  serving : Option Nat
  deriving DecidableEq, Repr

/-- Replacing an unavailable or overloaded member by another of the set, also on
NRF status or NWDAF signalling storm analytics, in either mode; an NF may have
several service instances. -/
@[req "REQ-23501-5.21.3.2-005" "REQ-23501-5.21.3.3-001" "REQ-23501-5.21.3.3-002"
  "REQ-23501-5.21.3.3-003"]
def reselectInSet (s : NfSet) (bad : List Nat) : NfSet :=
  match s.serving with
  | some x =>
    if bad.contains x then { s with serving := s.members.find? (!bad.contains ·) } else s
  | none => { s with serving := s.members.find? (!bad.contains ·) }

theorem reselectInSet_good (s : NfSet) (bad : List Nat) (a : Nat)
    (h : (reselectInSet s bad).serving = some a) : a ∉ bad := by
  have key : ∀ b, s.members.find? (!bad.contains ·) = some b → b ∉ bad := by
    intro b hb
    have := List.find?_some hb
    simpa using this
  unfold reselectInSet at h
  cases hs : s.serving with
  | none =>
    simp only [hs] at h
    exact key a h
  | some x =>
    simp only [hs] at h
    split at h
    · exact key a h
    · rename_i c
      rw [hs] at h
      cases h
      simpa using c

/-- A storm analytics notification may trigger the same action, and a source NF
moves only idle UEs. -/
@[req "REQ-23501-5.21.3.4-001" "REQ-23501-5.21.4.1-001"]
def mayTransfer (ueActive : Bool) : Bool := !ueActive

end FiveGLean.TS23501.Operations
