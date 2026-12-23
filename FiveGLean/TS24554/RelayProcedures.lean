/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelayDiscovery

/-!
# TS 24.554 clauses 8.2.2 to 8.2.9: relay selection, reselection, resources, addresses, QoS,
N3IWF access, additional parameters and AA message transport
-/

namespace FiveGLean.TS24554.Relay

open Discovery

/-! ## Selection (8.2.2) -/

structure RelayCandidate where
  id : Nat
  layer2 : Bool := false
  /-- PLMNs announced by a layer-2 relay. -/
  plmns : List Nat := []
  meetsProseCriteria : Bool := true
  meetsRadioCriteria : Bool := true
  hasResources : Bool := true
  signal : Nat := 0
  deriving Repr, DecidableEq

structure SelectionContext where
  authorisedLayer3 : Bool
  /-- PLMNs in which layer-2 relaying is authorised. -/
  authorisedPlmns : List Nat
  selectedPlmn : Nat
  deriving Repr, DecidableEq

/-- A candidate may be selected only when the authorisation matching its layer and both
criteria hold. -/
@[req "REQ-24554-8.2.2.2-001" "REQ-24554-8.2.2.2-002" "REQ-24554-8.2.2.2-003"
  "REQ-24554-8.2.2.2-004"]
def eligible (x : SelectionContext) (c : RelayCandidate) : Bool :=
  (if c.layer2 then
      c.plmns.contains x.selectedPlmn && x.authorisedPlmns.contains x.selectedPlmn
    else x.authorisedLayer3) && c.meetsProseCriteria && c.meetsRadioCriteria

@[req "REQ-24554-8.2.2.2-005" "REQ-24554-8.2.2.2-006"]
theorem eligible_meets_criteria (x : SelectionContext) (c : RelayCandidate)
    (h : eligible x c = true) :
    c.meetsProseCriteria = true ∧ c.meetsRadioCriteria = true := by
  simp [eligible] at h
  exact ⟨h.1.2, h.2⟩

/-- Ineligible candidates are discarded; among the rest, one with resources is preferred
and then the best signal. -/
@[req "REQ-24554-8.2.2.3-001" "REQ-24554-8.2.2.3-002"]
def selectRelay (x : SelectionContext) (cs : List RelayCandidate) : Option RelayCandidate :=
  let ok := cs.filter (eligible x)
  let pool := if ok.any (·.hasResources) then ok.filter (·.hasResources) else ok
  pool.foldl (fun best c => match best with
    | none => some c
    | some b => if b.signal < c.signal then some c else some b) none

theorem best_mem (l : List RelayCandidate) :
    ∀ (acc : Option RelayCandidate) (r : RelayCandidate),
      l.foldl (fun best c => match best with
        | none => some c
        | some b => if b.signal < c.signal then some c else some b) acc = some r →
      r ∈ l ∨ acc = some r := by
  induction l with
  | nil => intro acc r h; exact Or.inr h
  | cons a t ih =>
    intro acc r h
    rcases ih _ r h with m | e
    · exact Or.inl (List.mem_cons_of_mem _ m)
    · cases acc with
      | none => cases e; exact Or.inl List.mem_cons_self
      | some b =>
        simp only at e
        split at e
        · cases e; exact Or.inl List.mem_cons_self
        · exact Or.inr e

theorem selected_eligible (x : SelectionContext) (cs : List RelayCandidate)
    (r : RelayCandidate) (h : selectRelay x cs = some r) : eligible x r = true := by
  unfold selectRelay at h
  rcases best_mem _ _ _ h with m | e
  · split at m
    · exact (List.mem_filter.1 (List.mem_filter.1 m).1).2
    · exact (List.mem_filter.1 m).2
  · cases e

/-! ## Reselection (8.2.3) -/

inductive ReselectionTrigger where
  | radioCriteriaLost
  /-- The relay parameters changed; the serving relay may or may not still qualify. -/
  | parametersUpdated (stillEligible : Bool)
  | establishmentRejected (cause : Nat)
  | releaseRequested (cause : Nat)
  | noResponseToSignalling | noResponseToDiscovery
  deriving Repr, DecidableEq

/-- Whether an event triggers reselection. -/
@[req "REQ-24554-8.2.3.2-001" "REQ-24554-8.2.3.2-002" "REQ-24554-8.2.3.2-003"
  "REQ-24554-8.2.3.2-004"]
def triggersReselection : ReselectionTrigger → Bool
  | .establishmentRejected c => c == 1 || c == 13 || c == 15
  | .releaseRequested c => c == 1 || c == 4 || c == 13
  | .parametersUpdated stillEligible => !stillEligible
  | _ => true

@[req "REQ-24554-8.2.3.2-005" "REQ-24554-8.2.3.2-006" "REQ-24554-8.2.3.2-007"
  "REQ-24554-8.2.3.2-008"]
theorem triggering_causes (c : Nat) :
    triggersReselection (.releaseRequested c) = true ↔ c = 1 ∨ c = 4 ∨ c = 13 := by
  simp [triggersReselection, or_assoc]

/-- A rejection for congestion also starts the reselection. -/
@[req "REQ-24554-8.2.3.2-014" "REQ-24554-8.2.3.2-015"]
theorem congestion_triggers : triggersReselection (.establishmentRejected 13) = true ∧
    triggersReselection (.releaseRequested 13) = true := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.3.2-016"]
theorem security_failure_triggers :
    triggersReselection (.establishmentRejected 15) = true := rfl

/-- The relay that sent a rejection or release with cause #1 or #13 is left out of the
reselection, and so is one that rejected with cause #15 an establishment whose request
identified the UE by SUCI. -/
def excludesRelay (t : ReselectionTrigger) (sentSuci : Bool) : Bool :=
  match t with
  | .establishmentRejected c => c == 1 || c == 13 || (c == 15 && sentSuci)
  | .releaseRequested c => c == 1 || c == 13
  | _ => false

@[req "REQ-24554-8.2.3.2-009" "REQ-24554-8.2.3.2-010"]
def candidatesAfter (t : ReselectionTrigger) (sentSuci : Bool) (serving : Nat)
    (cs : List RelayCandidate) : List RelayCandidate :=
  if excludesRelay t sentSuci then cs.filter (·.id != serving) else cs

theorem excluded_relay_gone (t : ReselectionTrigger) (u : Bool) (serving : Nat)
    (cs : List RelayCandidate) (h : excludesRelay t u = true) :
    ∀ r ∈ candidatesAfter t u serving cs, r.id ≠ serving := by
  intro r hr
  simp [candidatesAfter, h] at hr
  exact hr.2

/-- Which discovery procedures the reselection starts with. -/
@[req "REQ-24554-8.2.3.2-011" "REQ-24554-8.2.3.2-012" "REQ-24554-8.2.3.2-013"]
def reselectionDiscovery (modelA modelB : Bool) : List Nat :=
  (if modelA then [1] else []) ++ (if modelB then [2] else [])

/-! ## Radio resources (8.2.4) -/

@[req "REQ-24554-8.2.4-001" "REQ-24554-8.2.4-002" "REQ-24554-8.2.4-003" "REQ-24554-8.2.4-004"]
def communicationDecision (s : RadioSituation) : RadioDecision := decide6216 s

@[req "REQ-24554-8.2.4-005" "REQ-24554-8.2.4-006" "REQ-24554-8.2.4-007" "REQ-24554-8.2.4-008"]
theorem communication_without_area (s : RadioSituation) (h : s.area = none) :
    communicationDecision s = .stop := no_area_no_discovery s h

@[req "REQ-24554-8.2.4-009" "REQ-24554-8.2.4-010"]
def communicationOnAreaChange (s : RadioSituation) (area : Option Nat) : RadioDecision :=
  onAreaChange s area

/-! ## IP address allocation (8.2.5) -/

inductive RouterIndication where
  | dhcpv4Server | ipv6Router | both
  deriving Repr, DecidableEq

inductive AddressMethod where
  | dhcpv4 | slaac
  deriving Repr, DecidableEq

/-- The remote UE configures its address as the relay indicates; with both, it chooses. -/
@[req "REQ-24554-8.2.5-001" "REQ-24554-8.2.5-002" "REQ-24554-8.2.5-003" "REQ-24554-8.2.5-004"]
def addressMethod (i : RouterIndication) (preferV6 : Bool) : AddressMethod :=
  match i with
  | .dhcpv4Server => .dhcpv4
  | .ipv6Router => .slaac
  | .both => if preferV6 then .slaac else .dhcpv4

@[req "REQ-24554-8.2.5-005" "REQ-24554-8.2.5-006" "REQ-24554-8.2.5-007"]
theorem addressMethod_follows (p : Bool) :
    addressMethod .dhcpv4Server p = .dhcpv4 ∧ addressMethod .ipv6Router p = .slaac := ⟨rfl, rfl⟩

/-! ## QoS handling (8.2.6) -/

structure QosRule where
  qfi : Nat
  pqi : Nat
  gfbr : Option Nat := none
  mfbr : Option Nat := none
  window : Option Nat := none
  filters : List Nat := []
  deriving Repr, DecidableEq

structure SmfQos where
  qfi : Nat
  fiveQi : Nat
  gfbr : Option Nat := none
  mfbr : Option Nat := none
  window : Option Nat := none
  filters : List Nat := []
  deriving Repr, DecidableEq

/-- The PC5 rule derived from a Uu rule: the PQI from the configured mapping, the bit rates
and window from the SMF. -/
@[req "REQ-24554-8.2.6.3.2-001" "REQ-24554-8.2.6.3.2-002" "REQ-24554-8.2.6.3.2-003"
  "REQ-24554-8.2.6.3.2-004"]
def derivedRule (mapping : Nat → Nat) (q : SmfQos) : QosRule :=
  { qfi := q.qfi, pqi := mapping q.fiveQi, gfbr := q.gfbr, mfbr := q.mfbr, window := q.window,
    filters := q.filters }

inductive LinkAction where
  | associate (pqi : Nat)
  | addFlow (pqi : Nat)
  deriving Repr, DecidableEq

/-- With a PC5 flow of the determined PQI the application is associated to it, otherwise a
new flow is added by link modification. -/
@[req "REQ-24554-8.2.6.3.2-005" "REQ-24554-8.2.6.3.2-006" "REQ-24554-8.2.6.3.2-007"
  "REQ-24554-8.2.6.3.2-008"]
def linkAction (flows : List Nat) (rule : QosRule) : LinkAction :=
  if flows.contains rule.pqi then .associate rule.pqi else .addFlow rule.pqi

@[req "REQ-24554-8.2.6.3.2-009" "REQ-24554-8.2.6.3.2-010" "REQ-24554-8.2.6.3.2-011"
  "REQ-24554-8.2.6.3.2-012"]
theorem existing_flow_reused (flows : List Nat) (r : QosRule) (h : flows.contains r.pqi = true) :
    linkAction flows r = .associate r.pqi := by
  unfold linkAction
  rw [ite_eq_left h]

@[req "REQ-24554-8.2.6.3.2-013" "REQ-24554-8.2.6.3.2-014" "REQ-24554-8.2.6.3.2-015"]
theorem missing_flow_added (flows : List Nat) (r : QosRule) (h : flows.contains r.pqi = false) :
    linkAction flows r = .addFlow r.pqi := by
  unfold linkAction
  have n : ¬(flows.contains r.pqi = true) := by rw [h]; simp
  rw [ite_eq_right n]

/-- The relay's answer to a remote UE request: derive packet filters, ask the SMF, then
return the PQI that matches the authorised 5QI. -/
@[req "REQ-24554-8.2.6.3.3-001" "REQ-24554-8.2.6.3.3-002" "REQ-24554-8.2.6.3.3-003"
  "REQ-24554-8.2.6.3.3-004"]
def relayRequest (mapping : Nat → Nat) (requested : Nat) (rules : List Nat) : SmfQos :=
  { qfi := 0, fiveQi := requested, filters := rules.map mapping }

@[req "REQ-24554-8.2.6.3.3-005" "REQ-24554-8.2.6.3.3-006" "REQ-24554-8.2.6.3.3-007"
  "REQ-24554-8.2.6.3.3-008"]
def answeredPqi (mapping : Nat → Nat) (requested authorised : Nat) (chosenPqi : Nat) : Nat :=
  if authorised = requested then chosenPqi else mapping authorised

theorem unchanged_authorisation_keeps_pqi (m : Nat → Nat) (q p : Nat) :
    answeredPqi m q q p = p := by simp [answeredPqi]

structure QosNotify where
  additionalQos : Option (List Nat) := none
  n3iwfAddress : Nat
  childSpi : Nat
  dscp : Option Nat := none
  deriving Repr, DecidableEq

structure FilterN3iwf where
  address : Nat
  spi : Nat
  dscp : Option Nat
  deriving Repr, DecidableEq

/-- With QoS signalling through N3IWF, the remote UE builds flow descriptions and packet
filters from the notification. -/
@[req "REQ-24554-8.2.6.4.2-001" "REQ-24554-8.2.6.4.2-002" "REQ-24554-8.2.6.4.2-003"]
def fromNotify (n : QosNotify) : List Nat × FilterN3iwf :=
  (n.additionalQos.getD [], ⟨n.n3iwfAddress, n.childSpi, n.dscp⟩)

@[req "REQ-24554-8.2.6.4.2-004" "REQ-24554-8.2.6.4.2-005"]
def toSmf (rules : List FilterN3iwf) : List FilterN3iwf := rules

/-! ## N3IWF access (8.2.7) -/

/-- The remote UE selects a relay service code that provides N3IWF access, and the response
carries the code that was requested. -/
@[req "REQ-24554-8.2.7.1-001" "REQ-24554-8.2.7.1-002" "REQ-24554-8.2.7.1-003"
  "REQ-24554-8.2.7.1-005"]
def selectN3iwfRsc (cs : List Candidate) : Option Candidate := cs.find? (·.n3iwf)

theorem selected_provides_n3iwf (cs : List Candidate) (c : Candidate)
    (h : selectN3iwfRsc cs = some c) : c.n3iwf = true := by
  unfold selectN3iwfRsc at h
  exact List.find?_some h

@[req "REQ-24554-8.2.7.1-004" "REQ-24554-8.2.7.1-006" "REQ-24554-8.2.7.1-007"]
def responseMatches (requested received : Nat) : Bool := requested == received

/-- The PDU session to the N3IWF survives a change of relay when the two relays can reach
it. -/
@[req "REQ-24554-8.2.7.2-001"]
def sessionKeptOnRelayChange (newRelayReachesN3iwf : Bool) : Bool := newRelayReachesN3iwf

/-! ## Additional parameters announcement (8.2.8) -/

structure AdditionalTimers where
  t5106 : Nat
  t5107 : Nat
  deriving Repr, DecidableEq

structure AdditionalParties where
  remoteAuthorised : Bool
  relayAuthorised : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.8.1-001" "REQ-24554-8.2.8.1-002" "REQ-24554-8.2.8.2-001"
  "REQ-24554-8.2.8.2-002"]
def mayRequestAdditional (p : AdditionalParties) : Bool :=
  p.remoteAuthorised && p.relayAuthorised

/-- The relay's timers: T5107 must exceed the refresh timer T5106. -/
@[req "REQ-24554-8.2.8.3-001" "REQ-24554-8.2.8.3-002" "REQ-24554-8.2.8.3-003"]
def allocateTimers (refresh margin : Nat) : AdditionalTimers := ⟨refresh, refresh + margin + 1⟩

@[req "REQ-24554-8.2.8.3-004" "REQ-24554-8.2.8.4-001"]
theorem t5107_longer (r m : Nat) : (allocateTimers r m).t5106 < (allocateTimers r m).t5107 := by
  simp [allocateTimers]; omega

@[req "REQ-24554-8.2.8.5.1-001"]
def retransmitAdditional (delivered answered : Bool) : Bool := delivered && !answered

/-! ## AA message reliable transport (8.2.9) -/

structure AaTransport where
  /-- T5093 is running for the target. -/
  t5093Running : Bool := false
  retransmissions : Nat := 0
  maximum : Nat
  aborted : Bool := false
  deriving Repr, DecidableEq

structure AaMessage where
  eap : List UInt8
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

/-- A new request is sent only when T5093 is not running; it carries the network's EAP
message to the target UE's layer-2 ID. -/
@[req "REQ-24554-8.2.9.1-001" "REQ-24554-8.2.9.1-002" "REQ-24554-8.2.9.2-001"
  "REQ-24554-8.2.9.2-002"]
def sendAa (t : AaTransport) (eap : List UInt8) (self target : Nat) :
    Option (AaTransport × AaMessage) :=
  if t.t5093Running || t.aborted then none
  else some ({ t with t5093Running := true }, ⟨eap, self, target⟩)

@[req "REQ-24554-8.2.9.2-003" "REQ-24554-8.2.9.2-004" "REQ-24554-8.2.9.2-005"
  "REQ-24554-8.2.9.2-006"]
theorem no_parallel_aa (t : AaTransport) (e : List UInt8) (s d : Nat)
    (h : t.t5093Running = true) : sendAa t e s d = none := by simp [sendAa, h]

/-- The target passes the EAP message up and answers with the upper layer's reply. -/
@[req "REQ-24554-8.2.9.3-001" "REQ-24554-8.2.9.3-002" "REQ-24554-8.2.9.3-003"]
def answerAa (m : AaMessage) (upperReply : List UInt8 → List UInt8) : AaMessage :=
  ⟨upperReply m.eap, m.destinationL2, m.sourceL2⟩

theorem answerAa_returns (m : AaMessage) (f : List UInt8 → List UInt8) :
    (answerAa m f).destinationL2 = m.sourceL2 := rfl

@[req "REQ-24554-8.2.9.4-001"]
def onAaResponse (t : AaTransport) : AaTransport := { t with t5093Running := false }

/-- On expiry of T5093 the request is retransmitted up to the maximum, then the procedure
and the one that triggered it are aborted. -/
@[req "REQ-24554-8.2.9.5.1-001" "REQ-24554-8.2.9.5.1-002" "REQ-24554-8.2.9.5.1-003"]
def onT5093Expiry (t : AaTransport) : AaTransport × Bool :=
  if t.retransmissions < t.maximum then
    ({ t with retransmissions := t.retransmissions + 1 }, true)
  else ({ t with t5093Running := false, aborted := true }, false)

theorem aa_aborts_after_maximum (t : AaTransport) (h : t.retransmissions = t.maximum) :
    (onT5093Expiry t).1.aborted = true := by simp [onT5093Expiry, h]

end FiveGLean.TS24554.Relay
