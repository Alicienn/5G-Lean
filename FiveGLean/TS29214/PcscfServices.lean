/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.PcscfSessions

/-!
# TS 29.214 annex A, clauses A.10 to A.22: services of the P-CSCF

Retrieval of network provided location information, resource sharing, PLMN change, volume based
charging, restricted local operator services, CHEM, FLUS and data channel QoS hints, and the
health monitoring of the core network functions.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec
open FiveGLean.TS29513 (Sdp.Plr Sdp.maxPacketLossRate Sdp.plrDl Sdp.plrUl Sdp.Served)

/-! ## Network provided location information (clause A.10) -/

/-- The request which asks for access network information, with or without service
information; information derived from an offer is preliminary. -/
@[req "REQ-29214-A.10.2-002" "REQ-29214-A.10.2-003" "REQ-29214-A.10.3-003"
  "REQ-29214-A.10.3-004"]
def netlocAar (required : List RequiredAccessInfo) (components : List MediaComponent)
    (preliminary : Bool) : AaRequest :=
  { specificActions := [.accessNetworkInfoReport], requiredAccessInfo := required
    components
    serviceInfoStatus := if preliminary then some .preliminaryInformation else none }

theorem netlocAar_subscribes (r : List RequiredAccessInfo) (c : List MediaComponent) (p : Bool)
    (s : Subscriptions) :
    (s.receive true (netlocAar r c p).specificActions).wants .accessNetworkInfoReport = true :=
  wants_after_initial _ _ _ (by simp [netlocAar])

/-- The SIP messages before which the location may be needed. -/
inductive LocationMessage where
  | invite | update | message
  deriving DecidableEq, Repr

/-- Which procedure carries the request: 4.4.6.7 without session information, 4.4.1 with
preliminary information, 4.4.2 for a later message. -/
inductive Procedure where
  | withoutSessionInfo | initialProvisioning | modification
  deriving DecidableEq, Repr

@[req "REQ-29214-A.10.2-001" "REQ-29214-A.10.2-004" "REQ-29214-A.10.4-003"
  "REQ-29214-A.10.4-013"]
def locationProcedure (initial hasSessionInfo : Bool) : Procedure :=
  if !initial then .modification
  else if hasSessionInfo then .initialProvisioning
  else .withoutSessionInfo

theorem location_without_sdp : locationProcedure true false = .withoutSessionInfo := rfl

/-- Before a MESSAGE request: the address and a component 0 with flow 0 for AF signalling, the
action and the required information. -/
@[req "REQ-29214-A.10.2-005" "REQ-29214-A.10.2-006" "REQ-29214-A.10.2-007"
  "REQ-29214-A.10.2-008"]
def messageLocation (address : Option Nat) (ipv6 : Option (List UInt8))
    (required : List RequiredAccessInfo) : AaRequest :=
  { signallingSubscription address ipv6 with
    specificActions := [.accessNetworkInfoReport], requiredAccessInfo := required }

@[req "REQ-29214-A.10.2-009" "REQ-29214-A.10.2-010" "REQ-29214-A.10.2-011"
  "REQ-29214-A.10.4-027"]
theorem messageLocation_shape (a : Option Nat) (p : Option (List UInt8))
    (r : List RequiredAccessInfo) :
    (messageLocation a p r).components = (signallingSubscription a p).components ∧
      (messageLocation a p r).specificActions = [.accessNetworkInfoReport] ∧
      (messageLocation a p r).requiredAccessInfo = r := ⟨rfl, rfl, rfl⟩

/-- A TWAN identifier may also be mapped to a geographical identifier for routing. -/
@[req "REQ-29214-A.10.2-012" "REQ-29214-A.10.3-009" "REQ-29214-A.10.4-026"
  "REQ-29214-A.10.5-004"]
def geographicalIdentifier (mapping : List (String × String)) (twan : String) : Option String :=
  mapping.lookup twan

@[req "REQ-29214-A.10.6-007"]
theorem geographicalIdentifier_unmapped (t : String) : geographicalIdentifier [] t = none := rfl

/-- A session which only served to get the location may be ended after it was received. -/
@[req "REQ-29214-A.10.2-013"]
def terminateAfterLocation (onlyLocation received : Bool) : Option AfEvent :=
  if onlyLocation && received then some .release else none

/-- Whether the request for the answer carries the location request: it must when the offer
did not. -/
@[req "REQ-29214-A.10.3-001" "REQ-29214-A.10.3-002" "REQ-29214-A.10.3-005"
  "REQ-29214-A.10.4-012"]
def requestLocationAgain (policyNeeds requestedBefore : Bool) : Bool :=
  policyNeeds && !requestedBefore

/-- With it, the action and the required information are included. -/
@[req "REQ-29214-A.10.3-006" "REQ-29214-A.10.3-007" "REQ-29214-A.10.4-015"
  "REQ-29214-A.10.4-016"]
def answerLocation (requestedBefore : Bool) (required : List RequiredAccessInfo)
    (components : List MediaComponent) : AaRequest :=
  if requestedBefore then { components } else netlocAar required components false

/-- The content of a retrieved report is put into the SIP message which is forwarded. -/
@[req "REQ-29214-A.10.3-008" "REQ-29214-A.10.4-025" "REQ-29214-A.10.6-006"]
def forwardedInfo (report : Option AccessData) (message : List String) : List String :=
  match report with
  | some d => message ++ accessDataAvps d true
  | none => message

theorem forwardedInfo_keeps (r : Option AccessData) (m : List String) (x : String) (h : x ∈ m) :
    x ∈ forwardedInfo r m := by
  cases r with
  | none => exact h
  | some d => exact List.mem_append_left _ h

/-- The terminating side: the request on an INVITE and on a response, by the SDP which the
message carries. -/
inductive Sdp' where
  | offer | answer | none
  deriving DecidableEq, Repr

@[req "REQ-29214-A.10.4-001" "REQ-29214-A.10.4-002" "REQ-29214-A.10.4-004"
  "REQ-29214-A.10.4-009"]
def terminatingLocation (sdp : Sdp') (required : List RequiredAccessInfo)
    (derived : List MediaComponent) : AaRequest :=
  match sdp with
  | .offer => netlocAar required derived true
  | .answer => netlocAar required derived false
  | .none => netlocAar required [] false

@[req "REQ-29214-A.10.4-005" "REQ-29214-A.10.4-006" "REQ-29214-A.10.4-007"
  "REQ-29214-A.10.4-008"]
theorem terminating_offer (r : List RequiredAccessInfo) (c : List MediaComponent) :
    (terminatingLocation .offer r c).components = c ∧
      (terminatingLocation .offer r c).serviceInfoStatus = some .preliminaryInformation ∧
      (terminatingLocation .offer r c).requiredAccessInfo = r := ⟨rfl, rfl, rfl⟩

@[req "REQ-29214-A.10.4-010" "REQ-29214-A.10.4-011" "REQ-29214-A.10.4-017"
  "REQ-29214-A.10.4-014"]
theorem terminating_no_sdp (r : List RequiredAccessInfo) (c : List MediaComponent) :
    (terminatingLocation .none r c).components = [] ∧
      (terminatingLocation .none r c).specificActions = [.accessNetworkInfoReport] ∧
      (terminatingLocation .answer r c).components = c := ⟨rfl, rfl, rfl⟩

@[req "REQ-29214-A.10.4-018" "REQ-29214-A.10.4-019"]
theorem terminating_response_no_sdp (r : List RequiredAccessInfo) :
    (terminatingLocation .none r []).specificActions = [.accessNetworkInfoReport] ∧
      (terminatingLocation .none r []).requiredAccessInfo = r := ⟨rfl, rfl⟩

@[req "REQ-29214-A.10.4-020" "REQ-29214-A.10.4-021"]
theorem terminating_response_action (r : List RequiredAccessInfo) (c : List MediaComponent) :
    (terminatingLocation .offer r c).specificActions = [.accessNetworkInfoReport] := rfl

@[req "REQ-29214-A.10.4-022" "REQ-29214-A.10.4-023" "REQ-29214-A.10.4-024"]
theorem terminating_response_offer (r : List RequiredAccessInfo) (c : List MediaComponent) :
    (terminatingLocation .offer r c).components = c ∧
      (terminatingLocation .offer r c).serviceInfoStatus = some .preliminaryInformation :=
  ⟨rfl, rfl⟩

/-- At session release the P-CSCF sends an STR which asks for the information, and puts what
comes back in the SIP release or its reply. -/
@[req "REQ-29214-A.10.5-001" "REQ-29214-A.10.5-002" "REQ-29214-A.10.5-003"]
def releaseLocation (required : List RequiredAccessInfo) : TerminationNeeds :=
  strNeeds required {}

theorem releaseLocation_defers (r : List RequiredAccessInfo) (h : r ≠ []) :
    mustDeferSta (releaseLocation r) = true := strNeeds_defers r {} h

/-- At mid call the request combines the location with the service information of the
modification. -/
@[req "REQ-29214-A.10.6-001" "REQ-29214-A.10.6-002" "REQ-29214-A.10.6-003"
  "REQ-29214-A.10.6-004"]
def midCallLocation (required : List RequiredAccessInfo) (changed : List MediaComponent) :
    AaRequest := netlocAar required changed false

@[req "REQ-29214-A.10.6-005"]
theorem midCall_carries_service (r : List RequiredAccessInfo) (c : List MediaComponent) :
    (midCallLocation r c).components = c := rfl

/-! ## Resource sharing (clause A.12) -/

/-- Each component of the AF session gets its own key, unless the session is an emergency
one, which gets none. -/
@[req "REQ-29214-A.12-001" "REQ-29214-A.12-002" "REQ-29214-A.12-003" "REQ-29214-A.12-004"]
def assignSharingKeys (emergency : Bool) (first : Nat) (components : List MediaComponent) :
    List MediaComponent :=
  if emergency then components
  else components.zipIdx.map (fun p =>
    { p.1 with sharingKeyUl := some (first + p.2), sharingKeyDl := some (first + p.2) })

theorem assignSharingKeys_emergency (n : Nat) (l : List MediaComponent) :
    assignSharingKeys true n l = l := rfl

theorem assignSharingKeys_distinct (first : Nat) (l : List MediaComponent) :
    ((assignSharingKeys false first l).map (·.sharingKeyUl)).Nodup := by
  have h : (assignSharingKeys false first l).map (·.sharingKeyUl)
      = (List.range' first l.length).map some := by
    apply List.ext_getElem
    · simp [assignSharingKeys]
    · intro i h1 h2
      simp [assignSharingKeys]
  rw [h]
  exact (List.nodup_range' (step := 1)).map some (fun a b hab e => hab (Option.some.inj e))

/-- The PCRF puts no sharing key on the rules of RTCP traffic. -/
@[req "REQ-29214-A.12-005"]
def ruleSharingKey (usage : Option FlowUsage) (key : Option Nat) : Option Nat :=
  if usage = some .rtcp then none else key

theorem ruleSharingKey_rtcp (k : Option Nat) : ruleSharingKey (some .rtcp) k = none := by
  simp [ruleSharingKey]

/-! ## Change of PLMN (clause A.14) -/

/-- At the initial REGISTER the P-CSCF may subscribe to changes of the PLMN. -/
@[req "REQ-29214-A.14-001"]
def plmnSubscription (address : Option Nat) : AaRequest :=
  { framedIp := address, specificActions := [.plmnChange] }

@[req "REQ-29214-A.14-002"]
theorem plmn_cancelled_at_deregistration : onDeregistration true = some .release := rfl

/-! ## Volume based charging (clause A.16) -/

/-- The IMS service or dialogue which the media belong to; both at establishment and at
modification. -/
@[req "REQ-29214-A.16-001" "REQ-29214-A.16-002" "REQ-29214-A.16-003"
  "REQ-29214-A.16-004"]
def withVbcContent (features : FeatureSet) (identifier : Option String)
    (type : Option ImsContentType) (r : AaRequest) : AaRequest :=
  if "VBC" ∈ features then { r with imsContentIdentifier := identifier, imsContentType := type }
  else r

theorem withVbcContent_without_feature (i : Option String) (t : Option ImsContentType)
    (r : AaRequest) : withVbcContent [] i t r = r := by
  simp [withVbcContent]

/-- With `VBCLTE` the caller and callee are indicated at establishment, only the callee at
modification. -/
@[req "REQ-29214-A.16-005" "REQ-29214-A.16-006" "REQ-29214-A.16-007"]
def withParties (establishment : Bool) (caller callee : Option String) (r : AaRequest) :
    AaRequest :=
  { r with callingParty := if establishment then caller else r.callingParty
           calleeInformation := callee }

theorem withParties_modification (c d : Option String) (r : AaRequest) :
    (withParties false c d r).callingParty = r.callingParty := rfl

/-! ## Restricted local operator services (clause A.17) -/

/-- RLOS is the emergency handling of clause A.5 with its own names, without prioritization
and without call back. -/
structure SessionKind where
  urn : String
  prioritized : Bool
  callBack : Bool
  refusal : RxError
  deriving DecidableEq, Repr

@[req "REQ-29214-A.17-001" "REQ-29214-A.17-002" "REQ-29214-A.17-003"
  "REQ-29214-A.17-004"]
def sessionKind (rlos : Bool) : SessionKind :=
  if rlos then
    { urn := "g.3gpp.rlos", prioritized := false, callBack := false
      refusal := .unauthorizedNonRlosSession }
  else
    { urn := "sos", prioritized := true, callBack := true
      refusal := .unauthorizedNonEmergencySession }

@[req "REQ-29214-A.17-005" "REQ-29214-A.17-006" "REQ-29214-A.17-007"
  "REQ-29214-A.17-008"]
theorem rlos_differences :
    (sessionKind true).urn = "g.3gpp.rlos" ∧ (sessionKind true).refusal.code = 5069 ∧
      (sessionKind true).prioritized = false ∧ (sessionKind true).callBack = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Coverage and handoff enhancements (clause A.18) -/

/-- The maximum tolerable packet loss rate of a media line: the largest value over the RTP
payload types, only when `PLR_adapt` is in both offer and answer. -/
@[req "REQ-29214-A.18-001" "REQ-29214-A.18-002" "REQ-29214-A.18-003"]
def maxPlr (offerAdapt answerAdapt : Bool) (f : Sdp.Plr → Nat) (payloads : List Sdp.Plr) :
    Option Nat :=
  Sdp.maxPacketLossRate (offerAdapt && answerAdapt) f payloads

theorem maxPlr_needs_both (a b : Bool) (f : Sdp.Plr → Nat) (l : List Sdp.Plr)
    (h : (a && b) = false) : maxPlr a b f l = none := by
  simp [maxPlr, h, Sdp.maxPacketLossRate]

/-- Downlink and uplink values of the originating and the terminating P-CSCF. -/
@[req "REQ-29214-A.18-004" "REQ-29214-A.18-005" "REQ-29214-A.18-006"
  "REQ-29214-A.18-007"]
def plrAvps (side : Sdp.Served) (adapt : Bool) (payloads : List Sdp.Plr) :
    Option Nat × Option Nat :=
  (maxPlr adapt adapt (Sdp.plrDl side) payloads, maxPlr adapt adapt (Sdp.plrUl side) payloads)

theorem plrAvps_without_adapt (s : Sdp.Served) (l : List Sdp.Plr) :
    plrAvps s false l = (none, none) := rfl

/-! ## FLUS and data channel media (clauses A.19 and A.20) -/

/-- The FLUS identifiers of the media descriptions, only with the feature. -/
@[req "REQ-29214-A.19-001"]
def flusIdentifiers (features : FeatureSet) (lines : List String) : List String :=
  if "FLUS" ∈ features then lines.filterMap flusIdentifierOf else []

theorem flusIdentifiers_without_feature (l : List String) : flusIdentifiers [] l = [] := rfl

/-- A QoS hint in the request is turned into desired latency and loss; data channel media need
the `QoSHint` feature. -/
@[req "REQ-29214-A.19-002" "REQ-29214-A.20-001"]
def withHintIfSupported (supported : Bool) (latency loss : Option Nat) (c : MediaComponent) :
    MediaComponent :=
  if supported then withQosHint c latency loss c.flusIdentifier else c

theorem withHintIfSupported_unsupported (l m : Option Nat) (c : MediaComponent) :
    withHintIfSupported false l m c = c := rfl

/-- The PCRF derives the QoS information from the hints when it supports the feature. -/
@[req "REQ-29214-A.19-003" "REQ-29214-A.20-002"]
def pcrfUsesHints (features : FeatureSet) (flus : Bool) (c : MediaComponent) : Bool :=
  decide ((if flus then "FLUS" else "QoSHint") ∈ features) && hintsUsable features c

theorem pcrfUsesHints_without_feature (f : Bool) (c : MediaComponent) :
    pcrfUsesHints [] f c = false := by
  simp [pcrfUsesHints]

/-! ## Health of the core network functions at the terminating P-CSCF (clause A.22) -/

/-- The AA-Request which asks for the health information together with the session: the event
and the binding information. -/
@[req "REQ-29214-A.22-001" "REQ-29214-A.22-002" "REQ-29214-A.22-003"
  "REQ-29214-A.22-004"]
def terminatingHealthRequest (address : Option Nat) (apn domain subscriber : Option String)
    (service : List MediaComponent) : AaRequest :=
  { healthRequest address apn domain subscriber with components := service }

@[req "REQ-29214-A.22-005"]
theorem terminatingHealth_binding (a : Option Nat) (p d i : Option String)
    (c : List MediaComponent) :
    (terminatingHealthRequest a p d i c).framedIp = a ∧
      (terminatingHealthRequest a p d i c).subscriptionId = i ∧
      (terminatingHealthRequest a p d i c).calledStationId = p ∧
      (terminatingHealthRequest a p d i c).ipDomainId = d := ⟨rfl, rfl, rfl, rfl⟩

/-- What happened, as the P-CSCF learns it. -/
inductive HealthEvent where
  | answerError (e : RxError)
  | abort (cause : AbortCause)
  | recovery (status : RecoveryStatus)
  deriving DecidableEq, Repr

/-- The SIP status code which the P-CSCF sends towards the S-CSCF, `none` to carry on with the
current procedure. -/
@[req "REQ-29214-A.22-006" "REQ-29214-A.22-007"]
def sipReaction : HealthEvent → Option Nat
  | .answerError .ipCanSessionNotAvailable => some 503
  | .answerError _ => none
  | .abort .pcefFailure => some 503
  | .abort _ => none
  | .recovery .restorationTriggered => some 500
  | .recovery .sessionNotFound => some 503
  | .recovery _ => none

@[req "REQ-29214-A.22-008" "REQ-29214-A.22-009" "REQ-29214-A.22-010"]
theorem sipReaction_recovery :
    sipReaction (.recovery .restorationTriggered) = some 500 ∧
      sipReaction (.recovery .sessionNotFound) = some 503 ∧
      sipReaction (.recovery .restorationNotTriggered) = none := ⟨rfl, rfl, rfl⟩

end FiveGLean.TS29214
