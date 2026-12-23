/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.E2E.Release
import FiveGLean.E2E.Dereg
import FiveGLean.E2E.DeregNetwork
import FiveGLean.TS29512.Delete
import FiveGLean.TS29507.Lifecycle

/-!
# No policy association is left behind

The scenarios with a PCF next to them. The SMF creates an SM policy association
(`Npcf_SMPolicyControl`, TS 29.512, `pcfCreate` and `pcfDelete`) when its session context appears
and deletes it when the context goes. The AMF does the same with the AM policy association
(`Npcf_AMPolicyControl`, TS 29.507, `Lifecycle.step`) for the registration (TS 23.502 clauses
4.3.2.2.1, 4.3.4.2 and 4.2.2.3).

The exchanges with the PCF travel on their own ordered links and interleave freely with the rest of
the network: the procedures do not wait for the PCF. A release can therefore overtake a creation
that is still in flight; the consumer then deletes the association when the answer arrives. The
links to the PCF are reliable (service-based interface). Policy decisions have no effect on the
network here, and the PCF does not start procedures of its own.
-/

namespace FiveGLean.E2E.Policy

open FiveGLean.Core FiveGLean.TS29507

/-- The SUPI of the UE. -/
def supi : String := "imsi-001010000000001"

/-- The SM policy context of the PDU session. -/
def smContext : TS29512.SmPolicyContextData :=
  { supi := some supi, pduSessionId := some Ngap.psId }

/-- The PCF for session management knows the UE and authorizes the session. -/
def smCfg : TS29512.PcfConfig :=
  { apiRoot := "https://pcf", knownUser := fun _ => true, authorize := fun _ => .authorized {} }

/-- The PCF for access and mobility knows the UE. -/
def amData : Create.PcfData := { knownSupis := [supi], features := [] }

def amRequest : Create.Request := { supi := supi, notificationUri := "https://amf" }

/-- The requests to the PCF. -/
inductive PcfReq where
  | create
  | delete (id : Nat)

/-- The answer to a creation: the identifier of the association, if one was created. -/
abbrev PcfAns := Option Nat

/-- The consumer of one kind of association, with its two links to the PCF. -/
structure Side where
  /-- The association the consumer holds. -/
  id : Option Nat := none
  /-- A creation is waiting for its answer. -/
  creating : Bool := false
  up : List PcfReq := []
  down : List PcfAns := []

/-- The consumer follows the existence `has` of what the association is for: it asks for an
association when there is none, and deletes it when the thing is gone. -/
def follow (has : Bool) (c : Side) : Side :=
  if has then
    if c.id.isNone ∧ !c.creating then { c with creating := true, up := c.up ++ [.create] } else c
  else
    match c.id with
    | some i => { c with id := none, up := c.up ++ [.delete i] }
    | none => c

/-- The consumer takes the answer to its creation; if the thing is already gone it deletes the
association at once. -/
def takeAnswer (has : Bool) (c : Side) : Option Side :=
  match c.down with
  | [] => none
  | a :: rest => some (follow has { c with down := rest, creating := false, id := a })

/-- The PCF for session management serves the first request. -/
@[req "REQ-29512-4.2.5.2-006"]
def smServe (p : TS29512.PcfState) (c : Side) : Option (TS29512.PcfState × Side) :=
  match c.up with
  | [] => none
  | .create :: rest =>
    let r := TS29512.pcfCreate smCfg [] p none smContext
    let a : PcfAns := match r.2 with
      | .created _ _ => some p.nextId
      | _ => none
    some (r.1, { c with up := rest, down := c.down ++ [a] })
  | .delete i :: rest =>
    let r := TS29512.pcfDelete [] none p i
    match r.2 with
    | .noContent => some (r.1, { c with up := rest })
    | _ => none

/-- The PCF for access and mobility serves the first request. -/
@[req "REQ-29507-4.2.5-005"]
def amServe (p : Lifecycle.Store) (c : Side) : Option (Lifecycle.Store × Side) :=
  match c.up with
  | [] => none
  | .create :: rest =>
    let r := Lifecycle.step amData p (.create amRequest)
    let a : PcfAns := match r.2 with
      | .created i => some i
      | _ => none
    some (r.1, { c with up := rest, down := c.down ++ [a] })
  | .delete i :: rest =>
    let r := Lifecycle.step amData p (.delete i)
    match r.2 with
    | .noContent => some (r.1, { c with up := rest })
    | _ => none

/-- A scenario of the network with the PCF next to it. -/
structure With (α : Type) where
  net : α
  sm : Side := {}
  am : Side := {}
  smPcf : TS29512.PcfState := {}
  amPcf : Lifecycle.Store := {}

/-- What the policies follow: the session context of the SMF and the registration in the AMF. -/
structure View (α : Type) where
  session : α → Bool
  registered : α → Bool

variable {α : Type}

/-- The consumers react to what the network did. -/
def observe (v : View α) (s : With α) : With α :=
  { s with sm := follow (v.session s.net) s.sm, am := follow (v.registered s.net) s.am }

/-- A step of the network, of one of the two PCFs, or an answer reaching its consumer. -/
def succ (v : View α) (step : α → List (Option α)) (s : With α) : List (Option (With α)) :=
  (step s.net).map (·.map fun n => observe v { s with net := n }) ++
  (match smServe s.smPcf s.sm with
    | some (p, c) => [some { s with smPcf := p, sm := c }]
    | none => []) ++
  (match amServe s.amPcf s.am with
    | some (p, c) => [some { s with amPcf := p, am := c }]
    | none => []) ++
  (match takeAnswer (v.session s.net) s.sm with
    | some c => [some { s with sm := c }]
    | none => []) ++
  (match takeAnswer (v.registered s.net) s.am with
    | some c => [some { s with am := c }]
    | none => [])

/-- Exactly one association if the thing exists, none otherwise, held under the right
identifier, with nothing left in flight. -/
def matched (has : Bool) (c : Side) (ids : List Nat) : Bool :=
  !c.creating && c.up.isEmpty && c.down.isEmpty &&
  match has, c.id with
  | true, some i => ids == [i]
  | false, none => ids.isEmpty
  | _, _ => false

def smIds (p : TS29512.PcfState) : List Nat := p.resources.map (·.smPolicyId)

/-- Every PCF holds exactly the associations of what still exists. -/
def noOrphan (v : View α) (s : With α) : Bool :=
  matched (v.session s.net) s.sm (smIds s.smPcf) &&
  matched (v.registered s.net) s.am s.amPcf.ids

/-- The PCF never holds two associations for the one session or registration of the UE. -/
def atMostOne (s : With α) : Bool := s.smPcf.resources.length ≤ 1 && s.amPcf.entries.length ≤ 1

def safe (inner : α → Bool) (s : With α) : Bool := inner s.net && atMostOne s

/-- The goal of the network scenario, and no orphan. -/
def goal (v : View α) (inner : α → Bool) (s : With α) : Bool := inner s.net && noOrphan v s

/-- A scenario that starts with the associations its network state calls for. -/
def settled (v : View α) (n : α) : With α :=
  let s := observe v { net := n }
  let sm := match smServe s.smPcf s.sm with
    | some (p, c) => (p, (takeAnswer (v.session n) c).getD c)
    | none => (s.smPcf, s.sm)
  let am := match amServe s.amPcf s.am with
    | some (p, c) => (p, (takeAnswer (v.registered n) c).getD c)
    | none => (s.amPcf, s.am)
  { net := n, smPcf := sm.1, sm := sm.2, amPcf := am.1, am := am.2 }

/-! ## The scenarios -/

def netView (n : Nodes) : Bool × Bool := (n.smf.session.isSome, n.amf.rm.state == .registered)

def configView : View Config :=
  { session := fun s => (netView s.1).1, registered := fun s => (netView s.1).2 }

def releaseView : View Release.Lossy :=
  { session := fun s => (netView s.c.1.n).1, registered := fun s => (netView s.c.1.n).2 }

def deregView : View Dereg.Lossy :=
  { session := fun s => (netView s.c.1.n).1, registered := fun s => (netView s.c.1.n).2 }

def deregNetView : View DeregNetwork.Lossy :=
  { session := fun s => (netView s.c.1.n).1, registered := fun s => (netView s.c.1.n).2 }

/-- The establishment of a session, with the invariant and the final state of `E2E.net`. -/
def establishSafe (s : Config) : Bool := FiveGLean.E2E.safe s.1
def establishDone (s : Config) : Bool := sessionConsistent s.1 .sran

theorem establish_check :
    Explore.check (succ configView net.succ) (safe establishSafe) (goal configView establishDone)
      80 (settled configView sessionStart) = true := by
  decide

/-- PDU session establishment by a registered UE: whenever nothing is left to do, the PCF holds
one SM policy association for the session and one AM policy association. -/
@[req "REQ-29512-4.2.2.2-021" "REQ-29512-4.2.2.2-022"]
theorem establish_policies {k : Nat} {t : With Config}
    (h : Explore.Steps (succ configView net.succ) (settled configView sessionStart) k t) :
    safe establishSafe t = true ∧ none ∉ succ configView net.succ t ∧
    (succ configView net.succ t = [] → goal configView establishDone t = true) ∧ k < 80 :=
  Explore.check_sound establish_check h

theorem ue_release_check :
    Explore.check (succ releaseView Release.succ) (safe Release.safeL)
      (goal releaseView Release.released) 80 (settled releaseView (Release.byUe 2)) = true := by
  decide

/-- UE-requested release with lost radio messages leaves no SM policy association. -/
@[req "REQ-29512-4.2.5.2-006" "REQ-29512-4.2.5.2-007"]
theorem ue_release_policies {k : Nat} {t : With Release.Lossy}
    (h : Explore.Steps (succ releaseView Release.succ) (settled releaseView (Release.byUe 2)) k t) :
    safe Release.safeL t = true ∧ none ∉ succ releaseView Release.succ t ∧
    (succ releaseView Release.succ t = [] → goal releaseView Release.released t = true) ∧ k < 80 :=
  Explore.check_sound ue_release_check h

theorem network_release_check :
    Explore.check (succ releaseView Release.succ) (safe Release.safeL)
      (goal releaseView Release.released) 80 (settled releaseView (Release.byNetwork 2)) = true := by
  decide

/-- Network-requested release leaves no SM policy association. -/
@[req "REQ-29512-4.2.5.2-006" "REQ-29512-4.2.5.2-007"]
theorem network_release_policies {k : Nat} {t : With Release.Lossy}
    (h : Explore.Steps (succ releaseView Release.succ)
      (settled releaseView (Release.byNetwork 2)) k t) :
    safe Release.safeL t = true ∧ none ∉ succ releaseView Release.succ t ∧
    (succ releaseView Release.succ t = [] → goal releaseView Release.released t = true) ∧ k < 80 :=
  Explore.check_sound network_release_check h

theorem dereg_check :
    Explore.check (succ deregView Dereg.succ) (safe Dereg.safeL) (goal deregView Dereg.gone)
      80 (settled deregView (Dereg.start false 1)) = true := by
  decide +kernel

/-- UE-initiated deregistration with up to one lost radio message leaves neither association. -/
@[req "REQ-29512-4.2.5.2-006" "REQ-29507-4.2.5-005"]
theorem dereg_policies {k : Nat} {t : With Dereg.Lossy}
    (h : Explore.Steps (succ deregView Dereg.succ)
      (settled deregView (Dereg.start false 1)) k t) :
    safe Dereg.safeL t = true ∧ none ∉ succ deregView Dereg.succ t ∧
    (succ deregView Dereg.succ t = [] → goal deregView Dereg.gone t = true) ∧ k < 80 :=
  Explore.check_sound dereg_check h

theorem network_dereg_check :
    Explore.check (succ deregNetView DeregNetwork.succ) (safe DeregNetwork.safeL)
      (goal deregNetView DeregNetwork.gone) 80
      (settled deregNetView { c := DeregNetwork.start, losses := 1 }) = true := by
  decide +kernel

/-- Network-initiated deregistration with up to one lost radio message leaves neither
association. -/
@[req "REQ-29512-4.2.5.2-006" "REQ-29507-4.2.5-005"]
theorem network_dereg_policies {k : Nat} {t : With DeregNetwork.Lossy}
    (h : Explore.Steps (succ deregNetView DeregNetwork.succ)
      (settled deregNetView { c := DeregNetwork.start, losses := 1 }) k t) :
    safe DeregNetwork.safeL t = true ∧ none ∉ succ deregNetView DeregNetwork.succ t ∧
    (succ deregNetView DeregNetwork.succ t = [] →
      goal deregNetView DeregNetwork.gone t = true) ∧ k < 80 :=
  Explore.check_sound network_dereg_check h

end FiveGLean.E2E.Policy
