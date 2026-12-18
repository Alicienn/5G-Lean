/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.TS38412.Model

/-!
# TS 38.412: dynamic behaviour of the NG-C transport of one interface instance

An executable `Machine` that monitors the use of the SCTP associations and streams of
one NG-RAN node / AMF pair. Inputs are transport events (association established,
failed or removed, AMF restriction request, NGAP procedure or message sent on a stream,
UE-associated signalling released, TNL binding update, INIT on an established
association); the outputs are the violations detected and the association of an
additional TNLA to the interface instance.

The static parameters (capabilities, reservations, IANA values) are those of a `Config`.
Rules enforced:

* the NG-RAN node establishes every association; the destination port is the IANA port,
  or any dynamic port for an association added at the AMF's request;
* the first NGAP procedure on an additional TNLA is the RAN Configuration Update,
  which carries the Global RAN node ID; the AMF then associates the TNLA with the
  interface instance;
* a non UE-associated (resp. UE-associated) message uses a stream pair reserved for it,
  on an association whose restriction allows it;
* all the UE-associated signalling of one UE uses one association and one stream until
  the association fails or is removed, the UE signalling ends, or a TNL binding update.
-/

namespace FiveGLean.TS38412

open FiveGLean.Core FiveGLean.Spec

/-- NGAP procedure kinds that matter to the transport rules. -/
inductive ProcKind where
  | ngSetup
  | ranConfigurationUpdate
  | other
  deriving DecidableEq, Repr

/-- Transport events. -/
inductive Ev where
  /-- An SCTP association is established (by `by`), described by `Assoc`. -/
  | establish (a : Assoc) (by_ : Role)
  /-- The association failed or was removed (SCTP failure, or removal requested by the AMF). -/
  | down (assoc : Nat)
  /-- The AMF asks for a restriction of the usage of an association. -/
  | restrict (assoc : Nat) (r : Restriction)
  /-- First or later NGAP procedure on a TNLA; `ranId` is the Global RAN node ID carried. -/
  | proc (assoc : Nat) (p : ProcKind) (ranId : Option Nat)
  /-- A non UE-associated NGAP message on a stream pair. -/
  | nonUeMsg (assoc stream : Nat)
  /-- A UE-associated NGAP message of a UE on a stream pair. -/
  | ueMsg (ue assoc stream : Nat)
  /-- The UE-associated signalling of the UE ends (UE context released). -/
  | ueEnd (ue : Nat)
  /-- TNL binding update (TS 23.502) for the UE. -/
  | tnlBindingUpdate (ue : Nat)
  /-- An INIT arrives on an already established association. -/
  | initOnEstablished (assoc : Nat)
  /-- The SCTP congestion control of the association asks the higher layers to reduce the
  signalling traffic and to prioritise certain messages. -/
  | congestion (assoc : Nat)
  deriving DecidableEq, Repr

/-- Outputs: a detected violation, or the association of a TNLA to the interface
instance identified by a Global RAN node ID. -/
inductive Out where
  | viol (v : Violation)
  | associated (assoc ranId : Nat)
  deriving DecidableEq, Repr

/-- Violations of the dynamic rules. -/
inductive DViol where
  | firstProcNotRanConfigUpdate (assoc : Nat)
  | missingGlobalRanNodeId (assoc : Nat)
  | unknownAssoc (assoc : Nat)
  | wrongStream (assoc stream : Nat)
  | restricted (assoc : Nat)
  | ueStreamChanged (ue : Nat)
  /-- A NGAP message other than the RAN Configuration Update (which is `Ev.proc`) was sent
  on an additional TNLA that has not yet carried it. -/
  | msgBeforeRanConfigUpdate (assoc : Nat)
  deriving DecidableEq, Repr

/-- Strength of a dynamic violation (AMB-6503): the report that a UE-associated signalling
changed its association or stream is a `shall` or only advisory (`should`) according to
`TransportParams.ueRebindIsShall`. -/
@[req "REQ-38412-7-013"]
def DViol.strength (p : TransportParams) : DViol → Strength
  | .ueStreamChanged _ => if p.ueRebindIsShall then .shall else .should
  | _ => .shall

/-- State of the monitor. -/
structure St where
  /-- Established associations. -/
  assocs : List Assoc := []
  /-- Additional TNLAs awaiting their first NGAP procedure. -/
  pending : List Nat := []
  /-- Associations already associated with the interface instance, with its RAN node ID. -/
  linked : List (Nat × Nat) := []
  /-- Binding of each UE-associated signalling to its association and stream. -/
  bind : List (Nat × (Nat × Nat)) := []
  /-- Associations on which the SCTP congestion control asked the higher layers to reduce
  the signalling traffic (REQ-38412-7-016, a `may`: informative state, never a violation). -/
  congested : List Nat := []
  deriving Repr

/-- Dynamic violations are reported as `Out.viol`-like values through `Out2`. -/
inductive Out2 where
  | base (o : Out)
  | dyn (v : DViol)
  deriving DecidableEq, Repr

namespace St

def findAssoc (s : St) (id : Nat) : Option Assoc := s.assocs.find? (·.id == id)

/-- Is `(assoc, stream)` reserved for kind `k`? -/
def reserved (cfg : Config) (k : SigKind) (assoc stream : Nat) : Bool :=
  cfg.reservations.any fun r => r.kind == k && r.assoc == assoc && r.stream == stream

end St

/-- Checks shared by both kinds of message: the association exists, the stream pair is
reserved for the kind, and the restriction allows the kind. -/
@[req "REQ-38412-7-006" "REQ-38412-7-010" "REQ-38412-7-011"]
def msgChecks (cfg : Config) (s : St) (k : SigKind) (assoc stream : Nat) : List Out2 :=
  match s.findAssoc assoc with
  | none => [.dyn (.unknownAssoc assoc)]
  | some a =>
    (if St.reserved cfg k assoc stream then [] else [.dyn (.wrongStream assoc stream)]) ++
    (if !cfg.params.restrictionBinds || a.restriction.allows k then []
     else [.dyn (.restricted assoc)])

/-- A message on a TNLA that is still awaiting its first procedure is not the RAN
Configuration Update: every NGAP message sent on a pending TNLA is checked. -/
def pendingCheck (s : St) (assoc : Nat) : List Out2 :=
  if s.pending.contains assoc then [.dyn (.msgBeforeRanConfigUpdate assoc)] else []

/-- Bind a UE to its first association and stream; keep an existing binding. -/
def ueBindUpd (bind : List (Nat × (Nat × Nat))) (ue a st : Nat) : List (Nat × (Nat × Nat)) :=
  match bind.lookup ue with
  | none => (ue, (a, st)) :: bind
  | some _ => bind

/-- Transition function. -/
@[req "REQ-38412-7-005" "REQ-38412-7-006" "REQ-38412-7-007" "REQ-38412-7-008"
  "REQ-38412-7-009" "REQ-38412-7-010" "REQ-38412-7-011" "REQ-38412-7-013"
  "REQ-38412-7-015" "REQ-38412-7-016"]
def step (cfg : Config) (s : St) : Ev → St × List Out2
  | .establish a by_ =>
    let vs := (if by_ == .ngRan then [] else [Out2.base (.viol (.notEstablishedByRan a.id))]) ++
      ((if portOk cfg.params a then [] else [.wrongDestPort a.id]).map (Out2.base ∘ Out.viol))
    -- an "additional" TNLA: added by the NG-RAN node (not at the AMF's request) to an
    -- interface instance that is already set up, when multiple endpoints are supported
    let additional := !s.assocs.isEmpty && !a.dynamic && cfg.caps.multiEndpoints
    ({ s with assocs := a :: s.assocs.filter (·.id != a.id),
              pending := if additional then a.id :: s.pending.filter (· != a.id)
                         else s.pending.filter (· != a.id) }, vs)
  | .down id =>
    ({ s with assocs := s.assocs.filter (·.id != id),
              pending := s.pending.filter (· != id),
              linked := s.linked.filter (·.1 != id),
              congested := s.congested.filter (· != id),
              bind := s.bind.filter (fun b => b.2.1 != id) }, [])
  | .restrict id r =>
    ({ s with assocs := s.assocs.map fun a => if a.id == id then { a with restriction := r } else a },
     if (s.findAssoc id).isSome then [] else [.dyn (.unknownAssoc id)])
  | .proc id p ranId =>
    if s.pending.contains id then
      if p != .ranConfigurationUpdate then
        (s, [.dyn (.firstProcNotRanConfigUpdate id)])
      else match ranId with
        | none => (s, [.dyn (.missingGlobalRanNodeId id)])
        | some r => ({ s with pending := s.pending.filter (· != id),
                              linked := (id, r) :: s.linked },
                     [.base (.associated id r)])
    else (s, [])
  | .nonUeMsg a st => (s, pendingCheck s a ++ msgChecks cfg s .nonUe a st)
  | .ueMsg ue a st =>
    ({ s with bind := ueBindUpd s.bind ue a st },
     pendingCheck s a ++ msgChecks cfg s .ue a st ++
       (if (s.bind.lookup ue).any (· != (a, st)) then [.dyn (.ueStreamChanged ue)] else []))
  | .ueEnd ue => ({ s with bind := s.bind.filter (·.1 != ue) }, [])
  | .tnlBindingUpdate ue => ({ s with bind := s.bind.filter (·.1 != ue) }, [])
  | .initOnEstablished _ =>
    (s, if cfg.caps.initOnEstablished then [] else [.base (.viol .noInitHandling)])
  | .congestion id =>
    ({ s with congested := if s.congested.contains id then s.congested else id :: s.congested },
     if (s.findAssoc id).isSome then [] else [.dyn (.unknownAssoc id)])

/-- The monitor as a machine. -/
def machine (cfg : Config) : Machine St Ev (List Out2) where
  init := {}
  step s e := let r := step cfg s e; (r.1, [r.2])

/-! ## Properties -/

/-- UE-associated messages of one UE always use the same association and stream: a
message accepted (no `ueStreamChanged` reported) while the UE has a binding is on that
binding. -/
@[req "REQ-38412-7-013"]
theorem ue_same_stream (cfg : Config) (s : St) (ue a st : Nat) (b : Nat × Nat)
    (hb : s.bind.lookup ue = some b)
    (hacc : Out2.dyn (.ueStreamChanged ue) ∉ (step cfg s (.ueMsg ue a st)).2) :
    b = (a, st) := by
  refine Classical.byContradiction fun hne => hacc ?_
  simp [step, hb, hne]

/-- After a UE-associated message, the UE is bound to the stream it used, or keeps its
earlier binding. -/
@[req "REQ-38412-7-013"]
theorem ue_bind_after (cfg : Config) (s : St) (ue a st : Nat) :
    (s.bind.lookup ue = none →
      (step cfg s (.ueMsg ue a st)).1.bind.lookup ue = some (a, st)) ∧
    (∀ b, s.bind.lookup ue = some b →
      (step cfg s (.ueMsg ue a st)).1.bind.lookup ue = some b) := by
  constructor
  · intro h; simp [step, ueBindUpd, h]
  · intro b h; simp [step, ueBindUpd, h]

/-- A UE-associated message on an unreserved stream is always reported. -/
@[req "REQ-38412-7-011"]
theorem ue_unreserved_reported (cfg : Config) (s : St) (ue a st : Nat) (as : Assoc)
    (ha : s.findAssoc a = some as) (hr : St.reserved cfg .ue a st = false) :
    Out2.dyn (.wrongStream a st) ∈ (step cfg s (.ueMsg ue a st)).2 := by
  simp only [step, msgChecks, ha, hr]
  simp

/-- A UE-associated message on an association whose restriction does not allow
UE-associated signalling is always reported. -/
@[req "REQ-38412-7-006"]
theorem ue_restricted_reported (cfg : Config) (s : St) (ue a st : Nat) (as : Assoc)
    (ha : s.findAssoc a = some as) (hr : as.restriction.allows .ue = false)
    (hb : cfg.params.restrictionBinds = true) :
    Out2.dyn (.restricted a) ∈ (step cfg s (.ueMsg ue a st)).2 := by
  simp [step, msgChecks, ha, hr, hb]

/-- With the other reading of AMB-6502 (`restrictionBinds = false`) a restriction is never
reported, for any message. -/
@[req "REQ-38412-7-006"]
theorem restricted_unreported (cfg : Config) (s : St) (k : SigKind) (a st : Nat)
    (hb : cfg.params.restrictionBinds = false) :
    Out2.dyn (.restricted a) ∉ msgChecks cfg s k a st := by
  unfold msgChecks
  split <;> simp [hb]

/-- The UE rebinding report is a `shall` in the default reading and advisory in the other
(AMB-6503); it is reported in both. -/
@[req "REQ-38412-7-013"]
theorem ue_rebind_strength (p : TransportParams) (ue : Nat) :
    (DViol.strength p (.ueStreamChanged ue) = .shall ↔ p.ueRebindIsShall = true) := by
  unfold DViol.strength; cases p.ueRebindIsShall <;> simp

/-- The first NGAP procedure on an additional TNLA must be the RAN Configuration Update:
any other one is reported and the TNLA stays unassociated. -/
@[req "REQ-38412-7-009"]
theorem first_proc_rcu (cfg : Config) (s : St) (id : Nat) (p : ProcKind) (r : Option Nat)
    (hp : s.pending.contains id = true) (hne : p ≠ .ranConfigurationUpdate) :
    (step cfg s (.proc id p r)).2 = [.dyn (.firstProcNotRanConfigUpdate id)] ∧
    (step cfg s (.proc id p r)).1 = s := by
  have hp' : id ∈ s.pending := by simpa using hp
  have : (p != .ranConfigurationUpdate) = true := by simpa using hne
  simp [step, hp', this]

/-- The RAN Configuration Update that carries a Global RAN node ID links the TNLA to the
interface instance. -/
@[req "REQ-38412-7-009"]
theorem rcu_links (cfg : Config) (s : St) (id r : Nat) (hp : s.pending.contains id = true) :
    (step cfg s (.proc id .ranConfigurationUpdate (some r))).2 = [.base (.associated id r)] ∧
    ((id, r) ∈ (step cfg s (.proc id .ranConfigurationUpdate (some r))).1.linked) := by
  have hp' : id ∈ s.pending := by simpa using hp
  simp [step, hp']

/-- A failed or removed association is no longer used by any UE binding. -/
@[req "REQ-38412-7-013"]
theorem down_unbinds (cfg : Config) (s : St) (id : Nat) :
    ∀ b ∈ (step cfg s (.down id)).1.bind, b.2.1 ≠ id := by
  intro b hb
  simp only [step, List.mem_filter, bne_iff_ne, ne_eq] at hb
  exact hb.2

/-- Invariant: each UE has at most one binding. -/
def BindNodup (s : St) : Prop := (s.bind.map (·.1)).Nodup

theorem step_bindNodup (cfg : Config) (s : St) (e : Ev) (h : BindNodup s) :
    BindNodup (step cfg s e).1 := by
  have hf : ∀ (p : Nat × (Nat × Nat) → Bool),
      ((s.bind.filter p).map (·.1)).Nodup := fun p =>
    List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h
  unfold BindNodup at *
  cases e with
  | establish a r => exact h
  | down id => exact hf _
  | restrict id r => exact h
  | proc id p r =>
    simp only [step]
    repeat' split
    all_goals exact h
  | nonUeMsg a st => exact h
  | ueMsg ue a st =>
    show BindNodup { s with bind := ueBindUpd s.bind ue a st }
    unfold BindNodup ueBindUpd
    cases hl : s.bind.lookup ue with
    | none =>
      have hn : ue ∉ s.bind.map (·.1) := by
        intro hm
        obtain ⟨⟨k, v⟩, hmem, hk⟩ := List.mem_map.mp hm
        have := List.lookup_eq_none_iff.mp hl (k, v) hmem
        simp_all
      exact List.nodup_cons.mpr ⟨hn, h⟩
    | some b => exact h
  | ueEnd ue => exact hf _
  | tnlBindingUpdate ue => exact hf _
  | initOnEstablished a => exact h
  | congestion a => exact h

/-- A NGAP message on an additional TNLA that has not yet carried the RAN Configuration
Update is always reported, for non UE-associated and UE-associated messages alike. -/
@[req "REQ-38412-7-009"]
theorem pending_msg_reported (cfg : Config) (s : St) (id st ue : Nat)
    (hp : s.pending.contains id = true) :
    Out2.dyn (.msgBeforeRanConfigUpdate id) ∈ (step cfg s (.nonUeMsg id st)).2 ∧
    Out2.dyn (.msgBeforeRanConfigUpdate id) ∈ (step cfg s (.ueMsg ue id st)).2 := by
  have hp' : id ∈ s.pending := by simpa using hp
  simp [step, pendingCheck, hp']

/-- A TNLA established at the AMF's request is never an additional TNLA. -/
@[req "REQ-38412-7-009" "REQ-38412-7-005"]
theorem amf_requested_not_pending (cfg : Config) (s : St) (a : Assoc) (r : Role)
    (hd : a.dynamic = true) (_h : ∀ x ∈ s.pending, x ≠ a.id) :
    a.id ∉ (step cfg s (.establish a r)).1.pending := by
  simp [step, hd]

/-- Without support of multiple SCTP endpoints no TNLA is additional. -/
@[req "REQ-38412-7-009"]
theorem no_multi_no_pending (cfg : Config) (s : St) (a : Assoc) (r : Role)
    (hm : cfg.caps.multiEndpoints = false) (_h : ∀ x ∈ s.pending, x ≠ a.id) :
    a.id ∉ (step cfg s (.establish a r)).1.pending := by
  simp [step, hm]

/-- The SCTP congestion indication never reports a violation on an established association
and does not change what any message check reports: the `may` of REQ-38412-7-016 is an
option of the node, not a constraint. -/
@[req "REQ-38412-7-016"]
theorem congestion_optional (cfg : Config) (s : St) (id : Nat) (a : Assoc)
    (ha : s.findAssoc id = some a) :
    (step cfg s (.congestion id)).2 = [] ∧
    ∀ k as st, msgChecks cfg (step cfg s (.congestion id)).1 k as st = msgChecks cfg s k as st := by
  refine ⟨by simp [step, ha], ?_⟩
  intro k as st
  simp only [step, msgChecks, St.findAssoc]

/-- The monitor keeps at most one binding per UE, in every reachable state. -/
@[req "REQ-38412-7-013"]
theorem machine_stable (cfg : Config) : (machine cfg).Stable BindNodup := by
  intro s i h
  exact step_bindNodup cfg s i h

end FiveGLean.TS38412
