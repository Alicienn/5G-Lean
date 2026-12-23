/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.FlowIds
import FiveGLean.TS29214.Pcscf

/-!
# TS 29.214 annex A, clauses A.3 to A.8: forking, signalling, emergency and early sessions

The authorization of forked dialogues at the PCRF, the subscriptions which the P-CSCF makes at
registration, the request of EPC identities for emergency sessions, the provisioning of
"early session" SDP and of the SIP signalling flows.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-! ## Forking (clause A.3) -/

/-- What the PCRF has authorized for one IP flow (component number, flow number). -/
structure AuthFlow where
  id : Nat × Nat
  uplink : Bool
  downlink : Bool
  bandwidth : Nat
  deriving DecidableEq, Repr

/-- What one Diameter request says about an IP flow. -/
structure ForkedFlow where
  id : Nat × Nat
  status : FlowStatus
  bandwidth : Nat
  deriving DecidableEq, Repr

def ForkedFlow.toAuth (f : ForkedFlow) : AuthFlow :=
  { id := f.id, uplink := f.status.open .uplink, downlink := f.status.open .downlink
    bandwidth := f.bandwidth }

/-- The authorization of a flow which several early dialogues use: a gate once open stays
open and the bandwidth is the largest one, not the sum. -/
def AuthFlow.merge (old new : AuthFlow) : AuthFlow :=
  { old with
    uplink := old.uplink || new.uplink
    downlink := old.downlink || new.downlink
    bandwidth := max old.bandwidth new.bandwidth }

theorem AuthFlow.merge_bandwidth_not_sum (o n : AuthFlow) :
    (o.merge n).bandwidth ≤ o.bandwidth + n.bandwidth ∧ o.bandwidth ≤ (o.merge n).bandwidth ∧
      n.bandwidth ≤ (o.merge n).bandwidth := by
  simp only [AuthFlow.merge]
  omega

/-- The effect of one request on an authorized flow; `REMOVED` is ignored. -/
def severalOn (info : List ForkedFlow) (a : AuthFlow) : AuthFlow :=
  match info.find? (fun i => i.id == a.id) with
  | some i => if i.status == .removed then a else a.merge i.toAuth
  | none => a

/-- The flows which a request adds. -/
def severalNew (auth : List AuthFlow) (info : List ForkedFlow) : List AuthFlow :=
  (info.filter (fun i => i.status != .removed && auth.all (fun a => a.id != i.id))).map
    ForkedFlow.toAuth

/-- A request with `SEVERAL_DIALOGUES`: the existing authorization is found by the flow, the
new flows are added and increased demands authorized. -/
@[req "REQ-29214-A.3.1-005" "REQ-29214-A.3.1-006" "REQ-29214-A.3.1-007"
  "REQ-29214-A.3.1-009"]
def severalUpdate (auth : List AuthFlow) (info : List ForkedFlow) : List AuthFlow :=
  auth.map (severalOn info) ++ severalNew auth info

/-- The bandwidth of a flow is the maximum over the dialogues. -/
@[req "REQ-29214-A.3.1-008"]
theorem several_bandwidth (info : List ForkedFlow) (a : AuthFlow) (i : ForkedFlow)
    (h : info.find? (fun i => i.id == a.id) = some i) (hr : i.status ≠ .removed) :
    (severalOn info a).bandwidth = max a.bandwidth i.bandwidth := by
  simp [severalOn, h, hr, AuthFlow.merge, ForkedFlow.toAuth]

/-- A flow which was enabled in a direction stays enabled in it, whatever a later request
with `SEVERAL_DIALOGUES` says. -/
@[req "REQ-29214-A.3.1-010"]
theorem several_stays_enabled (auth : List AuthFlow) (info : List ForkedFlow) (a : AuthFlow)
    (h : a ∈ auth) :
    ∃ b ∈ severalUpdate auth info, b.id = a.id ∧ (a.uplink = true → b.uplink = true) ∧
      (a.downlink = true → b.downlink = true) := by
  refine ⟨severalOn info a, List.mem_append.2 (Or.inl (List.mem_map.2 ⟨a, h, rfl⟩)), ?_⟩
  unfold severalOn
  split
  · split
    · exact ⟨rfl, id, id⟩
    · refine ⟨rfl, ?_, ?_⟩ <;> intro hx <;> simp [AuthFlow.merge, hx]
  · exact ⟨rfl, id, id⟩

/-- A `REMOVED` component changes nothing. -/
@[req "REQ-29214-A.3.1-011"]
theorem several_removed_ignored (auth : List AuthFlow) (info : List ForkedFlow)
    (h : ∀ i ∈ info, i.status = .removed) : severalUpdate auth info = auth := by
  have h1 : severalNew auth info = [] := by
    unfold severalNew
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro i hi
    simp [h i hi]
  have h2 : ∀ a ∈ auth, severalOn info a = a := by
    intro a _
    unfold severalOn
    split
    · rename_i i hi
      simp [h i (List.mem_of_find?_eq_some hi)]
    · rfl
  simp only [severalUpdate, h1, List.append_nil]
  exact (List.map_congr_left h2).trans (List.map_id' auth)

/-- The indication which the P-CSCF puts in a request: none for the first dialogue, several
dialogues for each later one and for every later offer and answer within an early dialogue. -/
@[req "REQ-29214-A.3.0-001" "REQ-29214-A.3.1-003" "REQ-29214-A.3.1-004"]
def forkIndication (establishedDialogues : Nat) : Option SipForking :=
  if establishedDialogues = 0 then none else some .severalDialogues

/-- The P-CSCF stores the SDP of each early dialogue until the first final answer. -/
@[req "REQ-29214-A.3.1-001" "REQ-29214-A.3.1-002" "REQ-29214-A.3.2-001"]
def storeDialogue (dialogue : Nat) (flows : List ForkedFlow)
    (stored : List (Nat × List ForkedFlow)) : List (Nat × List ForkedFlow) :=
  (dialogue, flows) :: stored.filter (fun p => p.1 != dialogue)

theorem storeDialogue_keeps (d e : Nat) (f : List ForkedFlow) (s : List (Nat × List ForkedFlow))
    (h : (e, f) ∈ s) (hd : e ≠ d) (g : List ForkedFlow) : (e, f) ∈ storeDialogue d g s := by
  refine List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h, ?_⟩)
  simpa using hd

/-- The request after the first final answer: the full service information of its dialogue,
without the forking indication. -/
@[req "REQ-29214-A.3.2-002" "REQ-29214-A.3.2-003"]
def finalRequest (dialogue : Nat) (stored : List (Nat × List ForkedFlow)) :
    Option SipForking × List ForkedFlow :=
  (none, (stored.lookup dialogue).getD [])

/-- A request without the indication (or with `SINGLE_DIALOGUE`) replaces the authorization:
what is not in it is removed at once, and the gates follow its flow status. -/
@[req "REQ-29214-A.3.2-004" "REQ-29214-A.3.2-005" "REQ-29214-A.3.2-006"]
def singleUpdate (info : List ForkedFlow) : List AuthFlow :=
  (info.filter (fun i => i.status != .removed)).map ForkedFlow.toAuth

theorem singleUpdate_only_requested (info : List ForkedFlow) (a : AuthFlow)
    (h : a ∈ singleUpdate info) : ∃ i ∈ info, i.id = a.id ∧ i.status ≠ .removed := by
  simp only [singleUpdate, List.mem_map, List.mem_filter] at h
  obtain ⟨i, ⟨hi, hr⟩, rfl⟩ := h
  exact ⟨i, hi, rfl, by simpa using hr⟩

/-! ## Registration (clauses A.4 and A.6) -/

/-- At the initial REGISTER the P-CSCF may subscribe to the state of the signalling path. -/
@[req "REQ-29214-A.4-001"]
def registrationSubscription (address : Option Nat) (ipv6 : Option (List UInt8)) : AaRequest :=
  signallingSubscription address ipv6

/-- It then receives the loss and release notifications. -/
@[req "REQ-29214-A.4-002"]
theorem registration_notified (a : Option Nat) (p : Option (List UInt8)) (s : Subscriptions) :
    (s.receive true (registrationSubscription a p).specificActions).wants .lossOfBearer = true :=
  (signallingSubscription_wants a p s).1

/-- De-registration cancels the subscription. -/
@[req "REQ-29214-A.4-003"]
def onDeregistration (subscribedOnly : Bool) : Option AfEvent := cancelSignalling subscribedOnly

theorem onDeregistration_releases : onDeregistration true = some .release := rfl

/-- The notification of lost connectivity is handled as TS 24.229 says; this is the flag that
the P-CSCF has such a notification. -/
@[req "REQ-29214-A.4-004"]
def isSignallingLoss (a : SpecificAction) : Bool := a == .lossOfBearer

/-- The request for the IP-CAN type asks in the same AA-Request for changes of it. -/
@[req "REQ-29214-A.6-001" "REQ-29214-A.6-002" "REQ-29214-A.6-003"]
def ipCanRequest (address : Option Nat) : AaRequest :=
  { framedIp := address, specificActions := [.ipCanChange] }

@[req "REQ-29214-A.6-004"]
theorem ipCan_notified (a : Option Nat) (s : Subscriptions) :
    (s.receive true (ipCanRequest a).specificActions).wants .ipCanChange = true :=
  wants_after_initial _ _ _ (by simp [ipCanRequest])

/-! ## Emergency registration and sessions (clause A.5) -/

/-- The request without service information: address, the EPC level identities and the service
URN `sos`. -/
@[req "REQ-29214-A.5-002" "REQ-29214-A.5-003" "REQ-29214-A.5-004"]
def identityRequest (address : Option Nat) (ipv6 : Option (List UInt8)) : AaRequest :=
  { framedIp := address, ipv6Prefix := ipv6, epcIdentitiesRequested := true
    serviceUrn := some "sos" }

/-- At an emergency registration or session the P-CSCF may ask for the identities when there
are no IMS level roaming interfaces. -/
@[req "REQ-29214-A.5-001"]
def emergencyIdentityRequest (imsRoaming : Bool) (address : Option Nat)
    (ipv6 : Option (List UInt8)) : Option AaRequest :=
  if imsRoaming then none else some (identityRequest address ipv6)

theorem emergencyIdentityRequest_roaming (a : Option Nat) (p : Option (List UInt8)) :
    emergencyIdentityRequest true a p = none := rfl

theorem identityRequest_emergency (a : Option Nat) (p : Option (List UInt8)) :
    (identityRequest a p).isEmergency = true := by
  simp [identityRequest, AaRequest.isEmergency, emergencyUrn]

/-- The PCRF binds the session, may apply special policies to the emergency session and gives
the identities in its answer. -/
@[req "REQ-29214-A.5-005" "REQ-29214-A.5-006" "REQ-29214-A.5-007"
  "REQ-29214-4.4.1-011"]
def identityAnswer (bound : Option Nat) (operatorSpecial equipmentExtension : Bool)
    (subscriber equipment : Bool) (r : AaRequest) : Result × (Bool × Bool) × List String :=
  match bound with
  | none => (.error .ipCanSessionNotAvailable, (false, false), [])
  | some _ =>
    (.success, emergencyPolicies operatorSpecial r,
      identityAvps (r.isEmergency && r.epcIdentitiesRequested) equipmentExtension subscriber
        equipment)

theorem identityAnswer_provides (n : Nat) (a : Option Nat) (p : Option (List UInt8)) (s e : Bool) :
    "Subscription-Id" ∈ (identityAnswer (some n) s e true e (identityRequest a p)).2.2 := by
  have h : (identityRequest a p).epcIdentitiesRequested = true := rfl
  simp [identityAnswer, identityRequest_emergency, identityAvps, h]

/-- The P-CSCF may end the session at any time, with a Session-Termination-Request. -/
@[req "REQ-29214-A.5-008" "REQ-29214-A.5-009"]
theorem identity_session_release (now : Nat) (s : AfSession) (h : s.phase = .established) :
    (s.step now .release).2 = [.str] := cancel_sends_str now s h

/-- A URN of the `sos` service is provisioned with its sub-service; other received service URNs
may be provisioned as well. -/
@[req "REQ-29214-A.5-010" "REQ-29214-A.5-011"]
def urnToProvision (provisionOthers : Bool) (urn : String) : Option String :=
  if emergencyUrn urn || provisionOthers then some urn else none

theorem urn_sos_kept (b : Bool) : urnToProvision b "sos" = some "sos" := by
  simp [urnToProvision, emergencyUrn]

/-! ## Early session SDP (clause A.7) -/

/-- One SDP media line as service information sees it. -/
structure SdpLine where
  media : String
  uplink : Bool
  downlink : Bool
  /-- Its position among the early lines. -/
  position : Nat := 0
  deriving DecidableEq, Repr

/-- The component number of an early line: that of the matching session line when there is
exactly one early and one session line of the media type, with the same directionality; else
a component of its own. -/
@[req "REQ-29214-A.7.2-002" "REQ-29214-A.7.2-003" "REQ-29214-A.7.2-004"]
def componentOfEarly (early : SdpLine) (earlyLines : List SdpLine)
    (sessionLines : List (Nat × SdpLine)) : Nat :=
  let same := sessionLines.filter (fun p =>
    p.2.media == early.media && p.2.uplink == early.uplink && p.2.downlink == early.downlink)
  earlyComponentNumber early.position (same.map (·.1))
    ((earlyLines.filter (fun l => l.media == early.media)).length == 1)

/-- Early lines alone, before any session SDP, use dedicated components. -/
@[req "REQ-29214-A.7.2-006"]
theorem early_before_session_dedicated (e : SdpLine) (l : List SdpLine) :
    componentOfEarly e l [] = e.position + 1000 := by
  simp only [componentOfEarly, List.filter_nil, List.map_nil, earlyComponentNumber]
  split <;> simp_all

/-- The P-CSCF may still provision a separate component for an early line, for example to
apply special policies; the number is then the dedicated one. -/
@[req "REQ-29214-A.7.2-005"]
def separateComponent (early : SdpLine) : Nat := early.position + 1000

/-- As a network option the service information is derived from both kinds of SDP, else from
the "session" SDP only. -/
@[req "REQ-29214-A.7.1-001" "REQ-29214-A.7.2-001"]
def serviceLines (earlyOption : Bool) (early session : List SdpLine) : List SdpLine :=
  if earlyOption then early ++ session else session

theorem serviceLines_without_option (e s : List SdpLine) : serviceLines false e s = s := rfl

/-- When a component relates to both kinds, the two are provisioned in separate requests: the
first without (or with `SINGLE_DIALOGUE`) indication, all later ones with
`SEVERAL_DIALOGUES`. -/
@[req "REQ-29214-A.7.2-007" "REQ-29214-A.7.2-008" "REQ-29214-A.7.2-009"
  "REQ-29214-A.7.2-010"]
def separateProvisioning {α : Type} (first : α) (later : List α) :
    List (α × Option SipForking) :=
  (first, some .singleDialogue) :: later.map (fun x => (x, some .severalDialogues))

theorem separateProvisioning_later {α : Type} (f : α) (l : List α) :
    ∀ x ∈ (separateProvisioning f l).tail, x.2 = some .severalDialogues := by
  intro x hx
  simp only [separateProvisioning, List.tail_cons, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- The next request is only sent after the answer to the previous one: a change made while a
request is outstanding waits. -/
theorem early_request_waits (now : Nat) (s : AfSession) (r : AaRequest)
    (h : s.phase = .awaitingUpdate) : (s.step now (.modify r)).2 = [] := by
  simp [AfSession.step, h]

/-- The SDP of the "session" type is stored until the first final answer. -/
@[req "REQ-29214-A.7.3-001"]
def storedSessionSdp {α : Type} (finalSeen : Bool) (sdp : α) : Option α :=
  if finalSeen then none else some sdp

/-- A PCEF failure is told to the AF, which ends the early media. -/
@[req "REQ-29214-A.7.3-002"]
theorem early_media_pcef_failure (ctx : PcrfContext) (r : AaRequest)
    (hd : ctx.pcefFailureDetection = true) (hf : ctx.pcefFailed = true) :
    authorize ctx r = .error .pcefFailure := pcef_failure_reported ctx r hd hf

/-- The components at the final answer: those of early media only get `REMOVED`. -/
@[req "REQ-29214-A.7.3-003" "REQ-29214-A.7.3-005" "REQ-29214-A.7.3-006"]
def finalEarlyComponents (components : List (MediaComponent × Bool)) : List MediaComponent :=
  components.map (fun p => if p.2 then { p.1 with flowStatus := some .removed } else p.1)

theorem finalEarly_removes (l : List (MediaComponent × Bool)) (c : MediaComponent)
    (h : (c, true) ∈ l) : { c with flowStatus := some .removed } ∈ finalEarlyComponents l :=
  List.mem_map.2 ⟨(c, true), h, rfl⟩

/-- The request which sets up the final state has no forking indication (or
`SINGLE_DIALOGUE`). -/
@[req "REQ-29214-A.7.3-004"]
def finalEarlyRequest (components : List (MediaComponent × Bool)) : AaRequest :=
  { components := finalEarlyComponents components, sipForking := some .singleDialogue }

/-! ## Signalling flows (clause A.8) -/

/-- After the 200 (OK) of REGISTER the P-CSCF may provision the SIP signalling flows. -/
@[req "REQ-29214-A.8-001"]
def registrationFlows (registered : Bool) (address : Option Nat) (ipv6 : Option (List UInt8))
    (flows : List SignallingFlow) : Option AaRequest :=
  if registered then some (signallingProvision address ipv6 flows) else none

theorem registrationFlows_unregistered (a : Option Nat) (p : Option (List UInt8))
    (l : List SignallingFlow) : registrationFlows false a p l = none := rfl

/-- It reuses an open Rx session for the signalling of the UE. -/
@[req "REQ-29214-A.8-002"]
theorem signalling_session_reused (e n : Nat) : signallingSession (some e) n = e := rfl

/-- The description of a SIP signalling flow as seen on the wire, with protocol `SIP`. -/
@[req "REQ-29214-A.8-003" "REQ-29214-A.8-004"]
def sipFlow (sourceAddress destinationAddress : String) (protocol sourcePort destinationPort : Nat) :
    SignallingFlow :=
  { descriptions := [{ permit := true, protocol := some protocol
                       source := .literal sourceAddress, sourcePorts := [.single sourcePort]
                       destination := .literal destinationAddress
                       destinationPorts := [.single destinationPort] }]
    protocol := .sip }

theorem sipFlow_admissible (a b : String) (p s d : Nat) :
    (sipFlow a b p s d).descriptions.all FilterRule.admissible = true := by
  rfl

/-- De-registration de-provisions the signalling flows. -/
@[req "REQ-29214-A.8-005"]
theorem deregistration_removes_flows (rules : List (Nat × Nat)) (r : AaRequest) (only : Bool)
    (x : Nat × Nat) (h : x ∈ activeFlows r) : x ∉ rulesAfter rules r (deprovision only r) :=
  deprovision_removes rules r only x h

end FiveGLean.TS29214
