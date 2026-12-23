/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.Events

/-!
# TS 29.214 clauses 4.4.5 and 4.4.5A: the AF signalling path

Subscription to the status of the signalling path and provisioning of the AF signalling flows,
with the rules which the PCRF keeps for them.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-! ## Subscription to the status of the signalling path (clause 4.4.5) -/

/-- The AA-Request which subscribes: the address, loss and release of bearer, and component 0
with one sub-component of flow 0 used for AF signalling, without further AVPs. -/
@[req "REQ-29214-4.4.5-001" "REQ-29214-4.4.5-002" "REQ-29214-4.4.5-003"
  "REQ-29214-4.4.5-004"]
def signallingSubscription (address : Option Nat) (ipv6 : Option (List UInt8)) : AaRequest :=
  { framedIp := address, ipv6Prefix := ipv6
    specificActions := [.lossOfBearer, .releaseOfBearer]
    components := [{ number := 0, subs := [{ flowNumber := 0, usage := some .afSignalling }] }] }

@[req "REQ-29214-4.4.5-005" "REQ-29214-4.4.5-006"]
theorem signallingSubscription_shape (a : Option Nat) (p : Option (List UInt8)) :
    ∃ c s, (signallingSubscription a p).components = [c] ∧ c.number = 0 ∧ c.subs = [s] ∧
      s.flowNumber = 0 ∧ s.usage = some .afSignalling ∧ s.descriptions = [] ∧
      s.flowStatus = none ∧ s.signallingProtocol = none ∧ c.flowStatus = none ∧
      c.mediaType = none :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The subscribed actions are the ones which the loss of a bearer reports. -/
theorem signallingSubscription_wants (a : Option Nat) (p : Option (List UInt8))
    (s : Subscriptions) :
    ((s.receive true (signallingSubscription a p).specificActions).wants .lossOfBearer = true) ∧
      (s.receive true (signallingSubscription a p).specificActions).wants .releaseOfBearer
        = true := by
  refine ⟨wants_after_initial _ _ _ ?_, wants_after_initial _ _ _ ?_⟩ <;>
    simp [signallingSubscription]

/-- The PCRF binds the session and answers; it may install the rule of the signalling flows if
none exists yet (they are normally installed when the signalling bearer is set up). -/
@[req "REQ-29214-4.4.5-007" "REQ-29214-4.4.5-008" "REQ-29214-4.4.5-009"]
def signallingSubscribe (bound : Option Nat) (installed mayInstall : Bool) : Result × Bool :=
  match bound with
  | none => (.error .ipCanSessionNotAvailable, installed)
  | some _ => (.success, installed || mayInstall)

/-- An installed signalling rule is never removed by the subscription. -/
theorem signallingSubscribe_keeps (b : Option Nat) (m : Bool) :
    (signallingSubscribe b true m).2 = true := by
  cases b <;> rfl

/-- A session which only serves the subscription is cancelled by ending it. -/
@[req "REQ-29214-4.4.5-010" "REQ-29214-4.4.5-011"]
def cancelSignalling (onlySubscription : Bool) : Option AfEvent :=
  if onlySubscription then some .release else none

theorem cancel_sends_str (now : Nat) (s : AfSession) (h : s.phase = .established) :
    (s.step now .release).2 = [.str] := by
  simp [AfSession.step, h]

/-! ## Provisioning of the AF signalling flows (clause 4.4.5A) -/

/-- One IP flow of the AF signalling: its flow descriptions (one or two) and protocol. -/
structure SignallingFlow where
  descriptions : List FilterRule := []
  protocol : SignallingProtocol := .sip
  deriving DecidableEq, Repr

/-- The sub-component of the `i`-th signalling flow: number by Annex B, enabled, used for
signalling, with the protocol. -/
@[req "REQ-29214-4.4.5A-007" "REQ-29214-4.4.5A-008"]
def signallingSub (i : Nat) (f : SignallingFlow) : SubComponent :=
  { flowNumber := i + 1, descriptions := f.descriptions, usage := some .afSignalling
    flowStatus := some .enabled, signallingProtocol := some f.protocol }

/-- The AA-Request which provisions the signalling flows. -/
@[req "REQ-29214-4.4.5A-001" "REQ-29214-4.4.5A-004" "REQ-29214-4.4.5A-005"
  "REQ-29214-4.4.5A-006"]
def signallingProvision (address : Option Nat) (ipv6 : Option (List UInt8))
    (flows : List SignallingFlow) : AaRequest :=
  { framedIp := address, ipv6Prefix := ipv6
    components := [{ number := 0
                     subs := flows.zipIdx.map (fun p => signallingSub p.2 p.1) }] }

theorem signallingProvision_subs (a : Option Nat) (p : Option (List UInt8))
    (flows : List SignallingFlow) (c : MediaComponent)
    (hc : c ∈ (signallingProvision a p flows).components) (s : SubComponent) (hs : s ∈ c.subs) :
    c.number = 0 ∧ s.usage = some .afSignalling ∧ s.flowStatus = some .enabled := by
  simp only [signallingProvision, List.mem_singleton] at hc
  subst hc
  simp only [List.mem_map] at hs
  obtain ⟨q, _, rfl⟩ := hs
  exact ⟨rfl, rfl, rfl⟩

/-- The AF uses the Rx session of its signalling when one exists, else opens one. -/
@[req "REQ-29214-4.4.5A-002" "REQ-29214-4.4.5A-003" "REQ-29214-4.4.12-002"
  "REQ-29214-4.4.13-003"]
def signallingSession (existing : Option Nat) (fresh : Nat) : Nat := existing.getD fresh

theorem signallingSession_reuses (e n : Nat) : signallingSession (some e) n = e := rfl

/-! ### The rules of the PCRF -/

/-- The flows of a request which are not removed. -/
def activeFlows (r : AaRequest) : List (Nat × Nat) :=
  r.components.flatMap (fun c =>
    (c.subs.filter (fun s => s.flowStatus != some .removed)).map (fun s =>
      (c.number, s.flowNumber)))

/-- The flows which a request removes. -/
def removedFlows (r : AaRequest) : List (Nat × Nat) :=
  r.components.flatMap (fun c =>
    (c.subs.filter (fun s => s.flowStatus == some .removed)).map (fun s =>
      (c.number, s.flowNumber)))

/-- The PCRF installs the rules of the provisioned flows and removes those of removed ones. -/
@[req "REQ-29214-4.4.5A-009" "REQ-29214-4.4.5A-010"]
def updateRules (rules : List (Nat × Nat)) (r : AaRequest) : List (Nat × Nat) :=
  rules.filter (fun x => !(removedFlows r).contains x) ++
    (activeFlows r).filter (fun x => !rules.contains x)

theorem updateRules_installs (rules : List (Nat × Nat)) (r : AaRequest) (x : Nat × Nat)
    (h : x ∈ activeFlows r) (hr : x ∉ removedFlows r) : x ∈ updateRules rules r := by
  unfold updateRules
  rw [List.mem_append]
  by_cases hx : x ∈ rules
  · exact Or.inl (List.mem_filter.2 ⟨hx, by simpa using hr⟩)
  · exact Or.inr (List.mem_filter.2 ⟨h, by simpa using hx⟩)

/-- The request which removes all flows of an earlier one. -/
def removeAll (r : AaRequest) : AaRequest :=
  { r with components := r.components.map (fun c =>
      { c with subs := c.subs.map (fun s => { s with flowStatus := some .removed }) }) }

/-- De-provisioning: end the session if it only carries the signalling flows, else mark them
`REMOVED`. -/
inductive Deprovision where
  | terminate
  | modify (r : AaRequest)
  deriving DecidableEq, Repr

@[req "REQ-29214-4.4.5A-011" "REQ-29214-4.4.5A-012" "REQ-29214-4.4.5A-013"]
def deprovision (onlySignalling : Bool) (r : AaRequest) : Deprovision :=
  if onlySignalling then .terminate else .modify (removeAll r)

/-- The rules after the de-provisioning of the flows of `r`. -/
def rulesAfter (rules : List (Nat × Nat)) (r : AaRequest) : Deprovision → List (Nat × Nat)
  | .terminate => rules.filter (fun x => !(activeFlows r).contains x)
  | .modify r' => updateRules rules r'

theorem removeAll_active (r : AaRequest) : activeFlows (removeAll r) = [] := by
  unfold activeFlows removeAll
  induction r.components with
  | nil => rfl
  | cons c t ih =>
    simp only [List.map_cons, List.flatMap_cons, List.append_eq_nil_iff, List.map_eq_nil_iff,
      List.filter_eq_nil_iff, List.mem_map]
    refine ⟨?_, ih⟩
    rintro s ⟨u, _, rfl⟩
    simp

theorem removeAll_removes (r : AaRequest) (x : Nat × Nat) (h : x ∈ activeFlows r) :
    x ∈ removedFlows (removeAll r) := by
  simp only [activeFlows, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨c, hc, s, ⟨hs, _⟩, rfl⟩ := h
  simp only [removedFlows, removeAll, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact ⟨{ c with subs := c.subs.map (fun s => { s with flowStatus := some .removed }) },
    ⟨c, hc, rfl⟩, { s with flowStatus := some .removed },
    ⟨List.mem_map.2 ⟨s, hs, rfl⟩, by simp⟩, rfl⟩

/-- In both cases the rules of the signalling flows are gone. -/
@[req "REQ-29214-4.4.5A-014"]
theorem deprovision_removes (rules : List (Nat × Nat)) (r : AaRequest) (only : Bool)
    (x : Nat × Nat) (h : x ∈ activeFlows r) : x ∉ rulesAfter rules r (deprovision only r) := by
  cases only
  · have hr := removeAll_removes r x h
    simp [deprovision, rulesAfter, updateRules, removeAll_active, hr]
  · simp [deprovision, rulesAfter, h]

end FiveGLean.TS29214
