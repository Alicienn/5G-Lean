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
@[req "REQ-24554-8.2.5-001" "REQ-24554-8.2.5-002" "REQ-24554-8.2.5-003" "REQ-24554-8.2.5-005"]
def addressMethod (i : RouterIndication) (preferV6 : Bool) : AddressMethod :=
  match i with
  | .dhcpv4Server => .dhcpv4
  | .ipv6Router => .slaac
  | .both => if preferV6 then .slaac else .dhcpv4

theorem addressMethod_follows (p : Bool) :
    addressMethod .dhcpv4Server p = .dhcpv4 ∧ addressMethod .ipv6Router p = .slaac := ⟨rfl, rfl⟩

/-- Stateless DHCPv6 for additional parameters is open to a remote UE behind a relay that
indicated "IPv6 Router". -/
@[req "REQ-24554-8.2.5-004"]
def mayUseStatelessDhcpv6 (i : RouterIndication) : Bool := i == .ipv6Router

/-- When the network reactivates a PDU session of SSC mode 3 (cause #39), the relay
advertises the new IPv6 prefix and the address configuration is selected again. -/
@[req "REQ-24554-8.2.5-006" "REQ-24554-8.2.5-007"]
def onReactivation (actsAsRelay : Bool) (sscMode cause : Nat) (i : RouterIndication)
    (preferV6 : Bool) : Option AddressMethod :=
  if actsAsRelay && sscMode == 3 && cause == 39 then some (addressMethod i preferV6) else none

theorem reactivation_advertises (i : RouterIndication) (p : Bool) :
    onReactivation true 3 39 i p = some (addressMethod i p) := rfl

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
@[req "REQ-24554-8.2.6.3.2-006" "REQ-24554-8.2.6.3.2-010"]
def linkAction (flows : List Nat) (rule : QosRule) : LinkAction :=
  if flows.contains rule.pqi then .associate rule.pqi else .addFlow rule.pqi

@[req "REQ-24554-8.2.6.3.2-011" "REQ-24554-8.2.6.3.2-012"]
theorem existing_flow_reused (flows : List Nat) (r : QosRule) (h : flows.contains r.pqi = true) :
    linkAction flows r = .associate r.pqi := by
  unfold linkAction
  rw [ite_eq_left h]

@[req "REQ-24554-8.2.6.3.2-013" "REQ-24554-8.2.6.3.2-014"]
theorem missing_flow_added (flows : List Nat) (r : QosRule) (h : flows.contains r.pqi = false) :
    linkAction flows r = .addFlow r.pqi := by
  unfold linkAction
  have n : ¬(flows.contains r.pqi = true) := by rw [h]; simp
  rw [ite_eq_right n]

/-- The packet filters of the PC5 rule may be those used over Uu. -/
@[req "REQ-24554-8.2.6.3.2-005"]
theorem derivedRule_filters (mapping : Nat → Nat) (q : SmfQos) :
    (derivedRule mapping q).filters = q.filters := rfl

/-- The PC5 rules may be sent to a remote UE whose IP address the Uu filters name. -/
@[req "REQ-24554-8.2.6.3.2-007"]
def mayIncludeRules (remoteAddress : Nat) (uuFilterAddresses : List Nat) : Bool :=
  uuFilterAddresses.contains remoteAddress

/-- Reflective QoS: the derived PC5 rule of the QoS flow is replaced, or created. -/
@[req "REQ-24554-8.2.6.3.2-008" "REQ-24554-8.2.6.3.2-009"]
def upsertDerived (mapping : Nat → Nat) (rules : List QosRule) (q : SmfQos) : List QosRule :=
  derivedRule mapping q :: rules.filter (·.qfi != q.qfi)

theorem upsert_single (m : Nat → Nat) (rules : List QosRule) (q : SmfQos) :
    (upsertDerived m rules q).filter (·.qfi == q.qfi) = [derivedRule m q] := by
  have d : (derivedRule m q).qfi = q.qfi := rfl
  simp [upsertDerived, d, List.filter_filter]

/-- When a derived rule is deleted the application moves to a flow whose PQI is the one
mapped from the 5QI of the signalled rule. -/
@[req "REQ-24554-8.2.6.3.2-015"]
def onDerivedDeleted (mapping : Nat → Nat) (flows : List Nat) (signalled : SmfQos) :
    LinkAction :=
  linkAction flows (derivedRule mapping signalled)

/-! ### Flows asked for by the remote UE (8.2.6.3.3) -/

inductive Pc5Carrier where
  | establishment | modification
  deriving Repr, DecidableEq

structure RemoteQosRequest where
  /-- End-to-end requirement carried in the PC5 QoS flow context. -/
  requirement : Nat
  /-- Packet filters of the PC5 QoS rules, when flows are added or modified. -/
  rules : Option (List Nat)
  carrier : Pc5Carrier
  deriving Repr, DecidableEq

/-- The remote UE sends the flow context, and may add its rules, in the establishment of the
link or in a modification of it. -/
@[req "REQ-24554-8.2.6.3.3-001" "REQ-24554-8.2.6.3.3-002"]
def remoteQosRequest (linkExists : Bool) (requirement : Nat) (rules : Option (List Nat)) :
    RemoteQosRequest :=
  ⟨requirement, rules, if linkExists then .modification else .establishment⟩

structure QosMappingEntry where
  requirement : Nat
  fiveQi : Nat
  pqi : Nat
  deriving Repr, DecidableEq

/-- The 5QI and PQI of a configured entry supporting the requirement, else the relay's
own choice. -/
@[req "REQ-24554-8.2.6.3.3-003"]
def selectQos (mapping : List QosMappingEntry) (own : Nat → QosMappingEntry)
    (requirement : Nat) : QosMappingEntry :=
  (mapping.find? (·.requirement == requirement)).getD (own requirement)

theorem configured_entry_used (mapping : List QosMappingEntry) (own : Nat → QosMappingEntry)
    (r : Nat) (e : QosMappingEntry) (h : mapping.find? (·.requirement == r) = some e) :
    selectQos mapping own r = e := by simp [selectQos, h]

structure SessionModification where
  /-- 5QI of the requested QoS flow descriptions. -/
  fiveQi : Nat
  /-- Packet filters of the requested QoS rules. -/
  filters : Option (List Nat)
  deriving Repr, DecidableEq

/-- The PDU session is modified only when a Uu flow has to be added or changed; Uu filters
may be derived from the rules of the remote UE. -/
@[req "REQ-24554-8.2.6.3.3-004" "REQ-24554-8.2.6.3.3-005" "REQ-24554-8.2.6.3.3-006"]
def sessionModification (needed : Bool) (chosen : QosMappingEntry) (req : RemoteQosRequest)
    (derive : List Nat → List Nat) : Option SessionModification :=
  if needed then some ⟨chosen.fiveQi, req.rules.map derive⟩ else none

theorem no_modification_without_need (c : QosMappingEntry) (r : RemoteQosRequest)
    (d : List Nat → List Nat) : sessionModification false c r d = none := rfl

/-- The PQI given to the remote UE: the chosen one, or the one mapped from a different
authorised 5QI. -/
@[req "REQ-24554-8.2.6.3.3-007" "REQ-24554-8.2.6.3.3-008"]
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

/-- The remote UE selects, in a received discovery message, a relay service code that
provides N3IWF access. -/
@[req "REQ-24554-8.2.7.1-005"]
def selectN3iwfRsc (cs : List Candidate) : Option Candidate := cs.find? (·.n3iwf)

theorem selected_provides_n3iwf (cs : List Candidate) (c : Candidate)
    (h : selectN3iwfRsc cs = some c) : c.n3iwf = true := by
  unfold selectN3iwfRsc at h
  exact List.find?_some h

/-- Model A: the announcement of the relay carries the relay service code. -/
@[req "REQ-24554-8.2.7.1-002"]
theorem n3iwf_rsc_announced (sec : Discovery.Pc5Security) (s : Discovery.Sender)
    (r : RelayState) (p : RscPolicy) (x : RelaySend) (h : announceRelay sec s r p = some x) :
    x.message.rsc = p.rsc := (announce_fields sec s r p x h).2.1

/-- Model B: the solicitation of the remote UE carries the relay service code. -/
@[req "REQ-24554-8.2.7.1-003"]
theorem n3iwf_rsc_solicited (sec : Discovery.Pc5Security) (s : Discovery.Sender)
    (u rsc plmn l2 : Nat) (t : Option Nat) (x : RelaySend)
    (h : solicitRelay sec s u rsc plmn l2 t = some x) : x.message.rsc = rsc :=
  (solicit_fields sec s u rsc plmn l2 t x h).1

def responseMatches (requested received : Nat) : Bool := requested == received

/-- The remote UE only takes a response carrying the code it solicited. -/
@[req "REQ-24554-8.2.7.1-004"]
theorem response_matches (a b : Nat) : responseMatches a b = true ↔ a = b := by
  simp [responseMatches]

inductive N3iwfSecurity where
  | userPlane | controlPlane
  deriving Repr, DecidableEq

structure N3iwfRequest where
  rsc : Nat
  security : N3iwfSecurity
  deriving Repr, DecidableEq

/-- The establishment request carries the selected code and uses one of the two security
procedures. -/
@[req "REQ-24554-8.2.7.1-006" "REQ-24554-8.2.7.1-007"]
def n3iwfRequest (cs : List Candidate) (security : N3iwfSecurity) : Option N3iwfRequest :=
  (selectN3iwfRsc cs).map (fun c => ⟨c.rsc, security⟩)

structure RelayConnection where
  rsc : Nat
  reachesN3iwf : Bool
  deriving Repr, DecidableEq

/-- The relay provides, for the requested code, a connection from which the N3IWF is
reachable. -/
@[req "REQ-24554-8.2.7.1-001"]
def connectionFor (req : N3iwfRequest) : RelayConnection := ⟨req.rsc, true⟩

/-- The PDU sessions through the N3IWF are kept across a change of relay when both the
remote UE and the N3IWF support MOBIKE. -/
@[req "REQ-24554-8.2.7.2-001"]
def sessionKeptOnRelayChange (remoteMobike n3iwfMobike : Bool) : Bool :=
  remoteMobike && n3iwfMobike

/-! ## Additional parameters announcement (8.2.8) -/

structure AdditionalTimers where
  t5106 : Nat
  t5107 : Nat
  deriving Repr, DecidableEq

structure AdditionalParties where
  remoteAuthorised : Bool
  relayAuthorised : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.8.1-001" "REQ-24554-8.2.8.1-002"]
def mayRequestAdditional (p : AdditionalParties) : Bool :=
  p.remoteAuthorised && p.relayAuthorised

/-- Over an established link the remote UE asks when the cell of the relay is wanted and
discovery did not give it, or when T5106 expires and it is still wanted. -/
@[req "REQ-24554-8.2.8.2-001"]
def initiatesAdditional (linked wanted fromDiscovery t5106Expired : Bool) : Bool :=
  linked && wanted && (!fromDiscovery || t5106Expired)

structure AdditionalRequest where
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.8.2-002"]
def additionalRequest (remoteL2 relayL2 : Nat) : AdditionalRequest := ⟨remoteL2, relayL2⟩

/-- The relay's timers: T5107 must exceed the refresh timer T5106. -/
def allocateTimers (refresh margin : Nat) : AdditionalTimers := ⟨refresh, refresh + margin + 1⟩

@[req "REQ-24554-8.2.8.3-002"]
theorem t5107_longer (r m : Nat) : (allocateTimers r m).t5106 < (allocateTimers r m).t5107 := by
  simp [allocateTimers]; omega

structure RelayAdditional where
  timers : AdditionalTimers
  /-- T5106 value sent in the response. -/
  response : Nat
  announcingCell : Bool
  deriving Repr, DecidableEq

/-- On the request the relay starts its timers, answers with T5106 and starts announcing
the serving cell. -/
@[req "REQ-24554-8.2.8.3-001" "REQ-24554-8.2.8.3-003" "REQ-24554-8.2.8.3-004"]
def onAdditionalRequest (refresh margin : Nat) : RelayAdditional :=
  ⟨allocateTimers refresh margin, refresh, true⟩

/-- The remote UE runs T5106 with the received value. -/
@[req "REQ-24554-8.2.8.4-001"]
def onAdditionalResponse (received : Nat) : Nat := received

theorem remote_timer_below_relay (r m : Nat) :
    onAdditionalResponse (onAdditionalRequest r m).response <
      (onAdditionalRequest r m).timers.t5107 := t5107_longer r m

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

@[req "REQ-24554-8.2.9.1-001" "REQ-24554-8.2.9.1-002"]
def mayTransportAa (p : AdditionalParties) : Bool := p.remoteAuthorised && p.relayAuthorised

/-- A new request is sent only when T5093 is not running; it carries the network's EAP
message to the target UE's layer-2 ID. -/
@[req "REQ-24554-8.2.9.2-001" "REQ-24554-8.2.9.2-002" "REQ-24554-8.2.9.2-005"]
def sendAa (t : AaTransport) (eap : List UInt8) (self target : Nat) :
    Option (AaTransport × AaMessage) :=
  if t.t5093Running || t.aborted then none
  else some ({ t with t5093Running := true }, ⟨eap, self, target⟩)

@[req "REQ-24554-8.2.9.2-003" "REQ-24554-8.2.9.2-004"]
theorem aa_request_fields (t t' : AaTransport) (e : List UInt8) (s d : Nat) (m : AaMessage)
    (h : sendAa t e s d = some (t', m)) : m.eap = e ∧ m.sourceL2 = s ∧ m.destinationL2 = d := by
  unfold sendAa at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-8.2.9.2-006"]
theorem no_parallel_aa (t : AaTransport) (e : List UInt8) (s d : Nat)
    (h : t.t5093Running = true) : sendAa t e s d = none := by simp [sendAa, h]

/-- The target passes the EAP message up and answers with the upper layer's reply. -/
@[req "REQ-24554-8.2.9.3-001" "REQ-24554-8.2.9.3-002" "REQ-24554-8.2.9.3-003"]
def answerAa (m : AaMessage) (upperReply : List UInt8 → List UInt8) : AaMessage :=
  ⟨upperReply m.eap, m.destinationL2, m.sourceL2⟩

theorem answerAa_returns (m : AaMessage) (f : List UInt8 → List UInt8) :
    (answerAa m f).destinationL2 = m.sourceL2 := rfl

/-- On the response T5093 stops and the EAP message goes down to the NAS, which starts its
own reliable transport towards the network. -/
@[req "REQ-24554-8.2.9.4-001"]
def onAaResponse (t : AaTransport) (m : AaMessage) : AaTransport × List UInt8 :=
  ({ t with t5093Running := false }, m.eap)

/-- On expiry of T5093 the request is retransmitted up to the maximum, then the procedure
and the one that triggered it are aborted. -/
@[req "REQ-24554-8.2.9.5.1-001" "REQ-24554-8.2.9.5.1-002"]
def onT5093Expiry (t : AaTransport) : AaTransport × Bool :=
  if t.retransmissions < t.maximum then
    ({ t with retransmissions := t.retransmissions + 1 }, true)
  else ({ t with t5093Running := false, aborted := true }, false)

theorem aa_aborts_after_maximum (t : AaTransport) (h : t.retransmissions = t.maximum) :
    (onT5093Expiry t).1.aborted = true := by simp [onT5093Expiry, h]

/-- The procedure is also aborted when the link is no longer needed. -/
@[req "REQ-24554-8.2.9.5.1-003"]
def onLinkNotNeeded (t : AaTransport) : AaTransport :=
  { t with t5093Running := false, aborted := true }

theorem aborted_sends_nothing (t : AaTransport) (e : List UInt8) (s d : Nat) :
    sendAa (onLinkNotNeeded t) e s d = none := by simp [sendAa, onLinkNotNeeded]

end FiveGLean.TS24554.Relay
