/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Session

/-!
# TS 23.228 clauses 5.4.7 to 5.4.13 and 5.5 to 5.8: resources, preconditions and call flows

Policy and Charging Control over the SDP of a session, gate control, resource sharing and
priority sharing, QoS preconditions, service information messages, Public Service Identity
configuration, and the originating, terminating and inter-operator call flows.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 5.4.7: authorization of resources -/

/-- A media flow of a session as PCC sees it: direction limits and peer. -/
structure MediaFlowAuth where
  session : Nat
  mediaType : String
  bitRate : Nat
  destination : String := ""
  port : Nat := 0
  deriving DecidableEq, Repr

/-- The P-CSCF derives the session information from the SDP and forwards it to the PCRF/PCF, which
computes the authorization as IP resources with limits per media flow and restrictions on
destination address and port. -/
@[req "REQ-23228-5.4.7.1-001" "REQ-23228-5.4.7.1-002" "REQ-23228-5.4.7.1-003"]
def authorization (sdp : List MediaFlowAuth) : List MediaFlowAuth := sdp

/-- The IP resources authorized for one session. -/
def authorizedRate (a : List MediaFlowAuth) (session : Nat) : Nat :=
  ((a.filter (·.session == session)).map (·.bitRate)).sum

/-- Each SIP session is authorized on its own, the subscription limiting the total. -/
@[req "REQ-23228-5.4.7.1-004"]
def authorizeSession (limit : Nat) (current : List MediaFlowAuth) (new : List MediaFlowAuth) :
    Option (List MediaFlowAuth) :=
  if (current.map (·.bitRate)).sum + (new.map (·.bitRate)).sum ≤ limit then some (current ++ new)
  else none

theorem authorization_within_subscription (l : Nat) (c n r : List MediaFlowAuth)
    (h : authorizeSession l c n = some r) : (r.map (·.bitRate)).sum ≤ l := by
  unfold authorizeSession at h
  split at h
  · rename_i hle
    obtain rfl := Option.some.inj h
    simpa using hle
  · exact absurd h (by simp)

theorem parallel_session_authorized_alone (c n : List MediaFlowAuth) (s : Nat)
    (h : ∀ f ∈ n, f.session ≠ s) : authorizedRate (c ++ n) s = authorizedRate c s := by
  have : n.filter (·.session == s) = [] :=
    List.filter_eq_nil_iff.2 fun f hf => by simpa using h f hf
  simp [authorizedRate, List.filter_append, this]

/-- A resource request is verified against the authorized sum, within the tolerance of the
conversion between formats. -/
@[req "REQ-23228-5.4.7.1-008"]
def verifyRequest (authorized requested tolerance : Nat) : Bool :=
  decide (requested ≤ authorized + tolerance)

theorem excess_refused (a r t : Nat) (h : a + t < r) : verifyRequest a r t = false := by
  simp [verifyRequest, h]

/-- Authorization of IP-CAN and IP QoS resources is required to use IMS; the IP-CAN decides
whether it is needed, from provisioning or requested parameters. -/
@[req "REQ-23228-5.4.7.1-005" "REQ-23228-5.4.7.1-006"]
def authorizationNeeded (provisioned requestedQos : Bool) : Bool := provisioned || requestedQos

/-- A reservation request carries traffic mapping information, where the IP-CAN can, so that it
is matched to the authorization (UE initiated) or to the SIP media (network initiated). -/
@[req "REQ-23228-5.4.7.1-007" "REQ-23228-5.4.7.1-009"]
structure ReservationRequest where
  byUe : Bool
  trafficMapping : Option (String × Nat) := none
  deriving DecidableEq, Repr

def matchAuthorization (a : List MediaFlowAuth) (r : ReservationRequest) : Option MediaFlowAuth :=
  r.trafficMapping.bind fun m => a.find? fun f => f.destination == m.1 && f.port == m.2

/-! ### Gates -/

/-- The IP-CAN's gate on a media flow: resources are restricted until PCRF/PCF says they may be
used, unless local policy allows use as soon as they are authorized. -/
structure GateState where
  open_ : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.7.2-002" "REQ-23228-5.4.7.2-003"]
def onAuthorized (localPolicyAllowsEarly : Bool) : GateState := { open_ := localPolicyAllowsEarly }

theorem gate_closed_by_default : (onAuthorized false).open_ = false := rfl

/-- On a forked session the PCRF/PCF may authorize the logical OR of the resources of the
responses. -/
@[req "REQ-23228-5.4.7.2-001"]
def forkedAuthorization (responses : List Nat) : Nat := responses.foldl Nat.max 0

theorem covers_every_branch (r : List Nat) (x : Nat) (h : x ∈ r) : x ≤ forkedAuthorization r :=
  le_foldl_max r 0 x h

/-- The enable and disable indications are separate decisions; after disable the flow is
blocked again. -/
@[req "REQ-23228-5.4.7.3-001" "REQ-23228-5.4.7.3-002"]
def gateAfter : List Bool → GateState
  | [] => {}
  | l => { open_ := l.getLast?.getD false }

theorem closed_after_disable (l : List Bool) : (gateAfter (l ++ [false])).open_ = false := by
  cases l with
  | nil => rfl
  | cons a l =>
    change ((a :: l) ++ [false]).getLast?.getD false = false
    rw [List.getLast?_concat]
    rfl

/-- At session release the UE should deactivate, and the IP-CAN deactivates, the bearer of the
session. -/
@[req "REQ-23228-5.4.7.4-001" "REQ-23228-5.4.7.4-002"]
def releaseBearers (bearers : List (Nat × String)) (session : Nat) : List (Nat × String) :=
  bearers.filter (·.1 != session)

theorem released_bearers_gone (b : List (Nat × String)) (s : Nat) :
    ∀ x ∈ releaseBearers b s, x.1 ≠ s := by
  intro x hx
  simpa using (List.mem_filter.1 hx).2

/-- Any release of an authorized bearer is reported to the PCRF/PCF and forwarded to the
P-CSCF, which may release the session if all bearers of the session are gone. -/
@[req "REQ-23228-5.4.7.5-001" "REQ-23228-5.4.7.5-002"]
def pcscfOnBearerRelease (remaining : List (Nat × String)) (session : Nat) : Bool :=
  remaining.all (·.1 != session)

theorem all_released_may_end_session (b : List (Nat × String)) (s : Nat) :
    pcscfOnBearerRelease (releaseBearers b s) s = true := by
  refine List.all_eq_true.2 fun x hx => ?_
  simpa using (List.mem_filter.1 hx).2

/-- A bearer modification beyond the authorized limits (or with new binding) is verified by the
PCEF, which asks the PCRF when it cannot decide itself. -/
inductive ModificationDecision where
  | apply | askPcrf | refuse
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.7.6-001" "REQ-23228-5.4.7.6-002"]
def verifyModification (authorized : Option Nat) (requested : Nat) : ModificationDecision :=
  match authorized with
  | none => .askPcrf
  | some a => if requested ≤ a then .apply else .refuse

theorem unknown_authorization_asks (r : Nat) : verifyModification none r = .askPcrf := rfl

/-- On a session information update from the P-CSCF, when the IP-CAN controls bearer
establishment, the PCRF/PCF sends an updated authorization to the PCEF. -/
@[req "REQ-23228-5.4.7.6-003"]
def updatedAuthorization (ipCanControlsBearers : Bool) (session : List MediaFlowAuth) :
    Option (List MediaFlowAuth) :=
  if ipCanControlsBearers then some (authorization session) else none

/-- A bearer whose maximum bit rate drops to 0, or comes back from 0 within the authorized limits,
is reported, forwarded to the P-CSCF, which may release the session. -/
@[req "REQ-23228-5.4.7.7-001" "REQ-23228-5.4.7.7-002"]
def reportModification (before after authorized : Nat) : Bool :=
  (before != 0 && after == 0) || (before == 0 && after != 0 && decide (after ≤ authorized))

theorem drop_to_zero_reported (b a : Nat) (h : b ≠ 0) : reportModification b 0 a = true := by
  simp [reportModification, h]

/-! ### 5.4.7.8: resource sharing between concurrent sessions -/

/-- A media component of a session with its sharing tag and hold state. -/
structure Component where
  session : Nat
  mediaType : String
  onHold : Bool := false
  emergency : Bool := false
  tag : Option Nat := none
  /-- Resources are reserved according to TS 23.203 or TS 23.503. -/
  reserved : Bool := true
  deriving DecidableEq, Repr

/-- Two components can share resources: same type, different sessions, only one active at a time,
resources reserved per PCC, and no emergency session. -/
@[req "REQ-23228-5.4.7.8.1-001" "REQ-23228-5.4.7.8.1-002" "REQ-23228-5.4.7.8.1-003"
  "REQ-23228-5.4.7.8.1-004"]
def canShare (a b : Component) : Bool :=
  a.mediaType == b.mediaType && a.session != b.session && (a.onHold || b.onHold) &&
  a.reserved && b.reserved && !a.emergency && !b.emergency

theorem emergency_never_shares (a b : Component) (h : a.emergency = true) :
    canShare a b = false := by
  simp [canShare, h]

/-- A configured P-CSCF assigns tags to the components of each IMS session except emergency
ones; the first session of a UE gets new tags. -/
@[req "REQ-23228-5.4.7.8.2-001" "REQ-23228-5.4.7.8.2-002"]
def firstTags (configured : Bool) (cs : List Component) : List Component :=
  if configured then
    cs.mapIdx fun i c => if c.emergency then c else { c with tag := some i }
  else cs

theorem emergency_untagged (cs : List Component) (h : ∀ c ∈ cs, c.tag = none) :
    ∀ d ∈ firstTags true cs, d.emergency = true → d.tag = none := by
  intro d hd he
  simp only [firstTags, ite_true, List.mem_mapIdx] at hd
  obtain ⟨i, hi, hd⟩ := hd
  split at hd
  · exact hd ▸ h _ (List.getElem_mem hi)
  · rename_i hne
    exact absurd (hd ▸ he : ({ cs[i] with tag := some i } : Component).emergency = true) hne

/-- With several sessions the P-CSCF gives a shareable component the existing tag, and otherwise
a tag never used before for the UE. -/
@[req "REQ-23228-5.4.7.8.2-003" "REQ-23228-5.4.7.8.2-004" "REQ-23228-5.4.7.8.2-005"
  "REQ-23228-5.4.7.8.2-006"]
def tagNew (existing : List Component) (c : Component) : Component :=
  match existing.find? (fun e => canShare e c && e.tag.isSome) with
  | some e => { c with tag := e.tag }
  | none => { c with tag := some ((existing.filterMap (·.tag)).foldl Nat.max 0 + 1) }

theorem new_tag_is_fresh (ex : List Component) (c : Component)
    (h : ex.find? (fun e => canShare e c && e.tag.isSome) = none) (t : Nat)
    (ht : (tagNew ex c).tag = some t) : ∀ e ∈ ex, e.tag ≠ some t := by
  intro e he hc
  simp only [tagNew, h, Option.some.injEq] at ht
  have hm : t ∈ ex.filterMap (·.tag) := List.mem_filterMap.2 ⟨e, he, hc⟩
  have := le_foldl_max _ 0 t hm
  omega

/-- While sharing is active only one session's flow with a given tag is let through. -/
@[req "REQ-23228-5.4.7.8.2-007"]
def gatesFor (cs : List Component) (activeSession : Nat) : List (Component × Bool) :=
  cs.map fun c => (c, c.session == activeSession || c.tag.isNone ||
    !cs.any fun d => d.session == activeSession && d.tag == c.tag)

theorem other_sessions_gated (cs : List Component) (s t : Nat) (c d : Component) (hd : d ∈ cs)
    (hs : d.session = s) (hcs : c.session ≠ s) (ht : c.tag = some t) (hdt : d.tag = some t)
    (b : Bool) (h : (c, b) ∈ gatesFor cs s) : b = false := by
  simp only [gatesFor, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨x, _, rfl, rfl⟩ := h
  have hany : (cs.any fun e => e.session == s && e.tag == x.tag) = true :=
    List.any_eq_true.2 ⟨d, hd, by simp [hs, ht, hdt]⟩
  simp [hcs, ht] at hany ⊢
  exact hany

/-- A SIP AS may ask for resource sharing per media line, which the P-CSCF follows by local
policy. -/
@[req "REQ-23228-5.4.7.8.2-008" "REQ-23228-5.4.7.8.2-009"]
def followAsSharing (localPolicyAllows : Bool) (asSaysShare : List String) (c : Component) : Bool :=
  localPolicyAllows && asSaysShare.contains c.mediaType

/-- Priority sharing: the P-CSCF tells the PCRF/PCF that a flow may use the same priority as the
other flows of the same media type of the UE, with an optional pre-emption control. -/
@[req "REQ-23228-5.4.7.9-001" "REQ-23228-5.4.7.9-002"]
structure PrioritySharing where
  indicator : Bool
  preemption : Option String := none
  deriving DecidableEq, Repr

def toPcrf (s : PrioritySharing) : Option PrioritySharing := if s.indicator then some s else none

theorem indicator_conveyed (p : Option String) :
    toPcrf { indicator := true, preemption := p } = some { indicator := true, preemption := p } :=
  rfl

/-! ## 5.4.8: QoS-assured preconditions -/

/-- The state of one direction of a media stream in a session with preconditions. -/
structure Precondition where
  /-- The IP-CAN bearer is established at the local access for this direction. -/
  localBearer : Bool := false
  /-- The endpoint needs a bearer resource at all. -/
  needsBearer : Bool := true
  deriving DecidableEq, Repr

/-- The minimum requirement: an appropriate bearer at the local access. An endpoint that needs
no reservation meets it at once. -/
@[req "REQ-23228-5.4.8-002" "REQ-23228-5.4.8-003" "REQ-23228-5.4.8-011"]
def Precondition.met (p : Precondition) : Bool := p.localBearer || !p.needsBearer

theorem no_reservation_needed_met : ({ needsBearer := false } : Precondition).met = true := rfl

/-- The success response and alerting happen only once all preconditions of the streams are met. -/
@[req "REQ-23228-5.4.8-001"]
def mayAnswer (streams : List Precondition) : Bool := streams.all (·.met)

theorem unmet_blocks_answer (l : List Precondition) (p : Precondition) (h : p ∈ l)
    (hp : p.met = false) : mayAnswer l = false := by
  simp only [mayAnswer, List.all_eq_false]
  exact ⟨p, h, by simp [hp]⟩

/-- Segmented reservation: each end point reserves its access with local mechanisms; the end
points offer what they support and negotiate to an agreed set, over several steps if needed, and
the final set is updated between them. -/
@[req "REQ-23228-5.4.8-004" "REQ-23228-5.4.8-005" "REQ-23228-5.4.8-006"
  "REQ-23228-5.4.8-007"]
def negotiate (offered : List String) (answers : List (List String)) : List String :=
  answers.foldl (fun s a => s.filter a.contains) offered

theorem negotiated_offered (o : List String) (as_ : List (List String)) (x : String)
    (h : x ∈ negotiate o as_) : x ∈ o := by
  induction as_ generalizing o with
  | nil => exact h
  | cons a as_ ih => exact (List.mem_filter.1 (ih _ h)).1

/-- Why preconditions failed decides what the UE does. -/
inductive PreconditionFailure where
  | noResources | reservationProtocolError | other
  deriving DecidableEq, Repr

inductive FailureAction where
  | failSession | continueWithoutExtra
  deriving DecidableEq, Repr

/-- With no resources in the network the UE fails the session; otherwise it may fail it or drop
the additional actions. -/
@[req "REQ-23228-5.4.8-008" "REQ-23228-5.4.8-009" "REQ-23228-5.4.8-010"]
def onFailure (preferContinue : Bool) : PreconditionFailure → FailureAction
  | .noResources => .failSession
  | _ => if preferContinue then .continueWithoutExtra else .failSession

theorem lack_of_resources_fails (b : Bool) : onFailure b .noResources = .failSession := rfl

/-- Reservation confirmations need not be sent by an end point that reserved nothing. -/
@[req "REQ-23228-5.4.8-012"]
def sendsConfirmation (p : Precondition) : Bool := p.needsBearer

/-! ## 5.4.9 to 5.4.11: service information -/

/-- A SIP message carrying service information: a text, an URL or a list of URIs to other media
formats. -/
structure ServiceInfo where
  text : Option String := none
  uris : List String := []
  /-- Related to an ongoing session, to none, or independent. -/
  session : Option Nat := none
  deriving DecidableEq, Repr

/-- The S-CSCF and the AS can send service information to end points, on a request-response
exchange along the IMS signalling path (which includes the S-CSCF and may include AS), with the
routing, security and charging of IMS sessions. -/
@[req "REQ-23228-5.4.9.0-001" "REQ-23228-5.4.9.0-002" "REQ-23228-5.4.9.0-006"
  "REQ-23228-5.4.9.0-007"]
def serviceInfoPath (viaAs : List String) : List String := "S-CSCF" :: viaAs

theorem path_includes_scscf (a : List String) : "S-CSCF" ∈ serviceInfoPath a :=
  List.mem_cons_self

/-- End points can send each other information in SIP messages, subject to the same mechanisms;
its stimulus may be AS service logic, it may be session related or not, and it may carry text,
a URL or other descriptions. -/
@[req "REQ-23228-5.4.9.0-003" "REQ-23228-5.4.9.0-004" "REQ-23228-5.4.9.0-005"
  "REQ-23228-5.4.9.0-008"]
def serviceMessage (fromAs : Bool) (info : ServiceInfo) : String × ServiceInfo :=
  (if fromAs then "application server" else "end point", info)

@[req "REQ-23228-5.4.9.0-009" "REQ-23228-5.4.9.0-010" "REQ-23228-5.4.9.0-013"]
def ServiceInfo.wellFormed (i : ServiceInfo) : Bool := i.text.isSome || !i.uris.isEmpty

/-- A UE's support depends on its capabilities and configuration, and a UE that does not take
part is unaffected by an exchange with another UE of the session. -/
@[req "REQ-23228-5.4.9.0-011" "REQ-23228-5.4.9.0-012"]
def receives (participates : Bool) (msg : ServiceInfo) : Option ServiceInfo :=
  if participates then some msg else none

theorem non_participant_unaffected (m : ServiceInfo) : receives false m = none := rfl

/-- A user can fetch information once or monitor changes over a time, about its own subscription
(e.g. registration state) or another user's (presence). -/
inductive EventSubscription where
  | once (ownSubscription : Bool)
  | monitor (ownSubscription : Bool) (seconds : Nat)
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.9.1-001" "REQ-23228-5.4.9.1-002"]
def EventSubscription.expires : EventSubscription → Nat
  | .once _ => 0
  | .monitor _ s => s

theorem fetch_once_no_monitor (b : Bool) : (EventSubscription.once b).expires = 0 := rfl

/-- The signalling gateway function stands alone or lives inside another entity. -/
@[req "REQ-23228-5.4.11-001"]
inductive SignallingGatewayPlacement where
  | standalone | inside (entity : String)
  deriving DecidableEq, Repr

/-! ## 5.4.12: Public Service Identities -/

/-- A PSI configuration of the HSS: distinct PSIs and wildcarded ranges. -/
structure PsiConfig where
  distinct : List Psi := []
  ranges : List String := []
  deriving Repr

/-- A PSI is created only if it is unique; it may then be routed like any IMS identity. -/
@[req "REQ-23228-5.4.12.0-001" "REQ-23228-5.4.12.0-002" "REQ-23228-5.4.12.0-003"]
def PsiConfig.add (c : PsiConfig) (p : Psi) : PsiConfig :=
  if c.distinct.any (·.uri == p.uri) then c else { c with distinct := c.distinct ++ [p] }

theorem psi_unique (c : PsiConfig) (p : Psi) (h : (c.distinct.map (·.uri)).Nodup) :
    ((c.add p).distinct.map (·.uri)).Nodup := by
  unfold PsiConfig.add
  split
  · exact h
  · rename_i hn
    rw [List.map_append, List.nodup_append]
    refine ⟨h, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    subst hb
    intro e
    exact hn (List.any_eq_true.2 ⟨x, hx, by simpa using e⟩)

/-- Distinct PSIs and wildcarded ranges are configured by O&M procedures, with access verified as
"PSI user" of the hosting AS, without the CS/PS data of an IMS user. -/
@[req "REQ-23228-5.4.12.4-001" "REQ-23228-5.4.12.4-002" "REQ-23228-5.4.12.4-003"
  "REQ-23228-5.4.12.4-005"]
structure PsiUser where
  psi : Psi
  wildcard : Bool := false
  assignedScscf : Option String := none
  deriving Repr

def authorizePsiUser (u : PsiUser) (requestingAs : String) : Bool := u.psi.asName == requestingAs

theorem only_hosting_as_authorized (u : PsiUser) (a : String) (h : authorizePsiUser u a = true) :
    a = u.psi.asName := by
  unfold authorizePsiUser at h
  exact (beq_iff_eq.1 h).symm

/-- CSCF nodes read "PSI user" information, such as the assigned S-CSCF, over Cx. -/
@[req "REQ-23228-5.4.12.4-004"]
def cxPsiInfo (u : PsiUser) : Option String := u.assignedScscf

/-- The hosting AS may be invoked as an originating or a terminating AS, the latter from HSS data
where the AS activates the PSI over Sh. -/
@[req "REQ-23228-5.4.12.1-001" "REQ-23228-5.4.12.2-001" "REQ-23228-5.4.12.2-002"]
def invokeForPsi (originating : Bool) (activated : Bool) : Bool := originating || activated

/-- Subdomain based PSIs may be resolved by DNS as in RFC 3263: a NAPTR query then an SRV
query. -/
@[req "REQ-23228-5.4.12.3-001" "REQ-23228-5.4.12.3-002"]
def resolveSubdomain (naptr : String → Option String) (srv : String → Option String)
    (domain : String) : Option String :=
  (naptr domain).bind srv

/-- A request the hosting AS originates for a PSI gets network domain security and charging; a
TEL target is translated with ENUM and routed by the result. -/
@[req "REQ-23228-5.4.12.5-001" "REQ-23228-5.4.12.5-002" "REQ-23228-5.4.12.5-003"
  "REQ-23228-5.4.12.5-004"]
structure PsiRequest where
  originator : Psi
  securedDomain : Bool := true
  charged : Bool := true
  target : String
  deriving Repr

/-- How an AS sends a request on: directly if it can route (ENUM for a TEL URI), otherwise to the
IMS Transit Functions. -/
inductive AsForward where
  | direct (uri : String) | toTransit
  deriving DecidableEq, Repr

@[req "REQ-23228-5.4.12.5-005" "REQ-23228-5.4.12.5-006" "REQ-23228-5.4.12.5-007"
  "REQ-23228-5.4.12.5-008"]
def forwardFromAs (canRoute : Bool) (enum : String → Option String) (target : String)
    (isTel : Bool) : AsForward :=
  if !canRoute then .toTransit
  else if isTel then (enum target).elim .toTransit .direct
  else .direct target

theorem no_routing_uses_transit (e : String → Option String) (t : String) (b : Bool) :
    forwardFromAs false e t b = .toTransit := rfl

/-- Security and authentication towards the AS guard against fraudulent AS originated traffic. -/
@[req "REQ-23228-5.4.12.5-009"]
def acceptFromAs (authenticated : Bool) : Bool := authenticated

/-! ## 5.4.13: transcoding -/

/-- A control plane entity that checks SDP to see whether transcoding is needed. -/
inductive ControlEntity where
  | pcscf | applicationServer | ibcf
  deriving DecidableEq, Repr

/-- The check needs the codecs of both end points and is done in the originating or terminating
network according to agreements or local policy. -/
@[req "REQ-23228-5.4.13-001" "REQ-23228-5.4.13-002"]
def transcodingNeeded (_e : ControlEntity) (offer answer : List String) : Bool :=
  needsTranscoding offer answer

/-- The media negotiation takes one or several steps, later responses maybe only confirming the
first agreement; preconditions may or may not be used, and IMS elements also support transit. -/
@[req "REQ-23228-5.4.13-003" "REQ-23228-5.4.13-004" "REQ-23228-5.4.13-005"
  "REQ-23228-5.4.13-006"]
def laterResponse (agreed : List String) : Option (List String) → List String
  | none => agreed
  | some sdp => agreed.filter sdp.contains

theorem confirmation_without_media_keeps (a : List String) : laterResponse a none = a := rfl

end FiveGLean.TS23228
