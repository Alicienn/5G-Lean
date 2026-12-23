/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.SessionFlows

/-!
# TS 23.228 clauses 5.5 to 5.8: origination, termination and inter-operator call flows

The session establishment flows share one shape: an offer in the INVITE, an answer, a
confirmation that may repeat or narrow the answer, resource reservation by the UE or by the
IP-CAN, optional alerting and the enabling of the authorized media. Each flow of the
specification is an instance.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## The shared establishment steps -/

/-- Who starts resource reservation, by the bearer establishment mode of the IP-CAN session. -/
inductive BearerMode where
  | ueInitiated | networkInitiated
  deriving DecidableEq, Repr

/-- The media of an SDP: each entry a media line. -/
abbrev Sdp := List String

/-- A session establishment between an originating and a terminating side. -/
structure Establishment where
  offer : Sdp
  answer : Sdp
  /-- The SDP repeated in the Response Confirmation, when present. -/
  confirmation : Option Sdp := none
  mode : BearerMode
  alerts : Bool := false
  deriving DecidableEq, Repr

/-- The answer only selects from the offer, and a confirmation repeats it or a subset. -/
def Establishment.wellFormed (e : Establishment) : Bool :=
  e.answer.all e.offer.contains && e.confirmation.all (·.all e.answer.contains)

/-- The reserving side. -/
def Establishment.reserver (e : Establishment) : String :=
  match e.mode with
  | .ueInitiated => "UE"
  | .networkInitiated => "IP-CAN"

/-- The INVITE offers the media of the session, one or several. -/
def Establishment.invite (media : Sdp) (mode : BearerMode) : Establishment :=
  { offer := media, answer := [], mode }

/-- Answering selects from the offer; the confirmation may carry the same SDP or a subset. -/
def Establishment.answerWith (e : Establishment) (accept : String → Bool) : Establishment :=
  { e with answer := e.offer.filter accept }

def Establishment.confirm (e : Establishment) (narrow : Option (String → Bool)) : Establishment :=
  { e with confirmation := narrow.map fun p => e.answer.filter p }

theorem answered_wellFormed (e : Establishment) (accept : String → Bool)
    (narrow : Option (String → Bool)) :
    ((e.answerWith accept).confirm narrow).wellFormed = true := by
  simp only [Establishment.wellFormed, Establishment.confirm, Establishment.answerWith,
    Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.2 fun x hx => ?_
    exact List.contains_iff_mem.2 (List.mem_filter.1 hx).1
  · cases narrow with
    | none => rfl
    | some p =>
      refine List.all_eq_true.2 fun x hx => ?_
      exact List.contains_iff_mem.2 (List.mem_filter.1 hx).1

/-! ## 5.6: origination -/

/-- The P-CSCF performs resource authorization in every origination flow and may handle emergency
and priority sessions additionally. -/
@[req "REQ-23228-5.6.0-001"]
structure PcscfOrigination where
  authorizesResources : Bool := true
  handlesEmergency : Bool := false
  handlesPriority : Bool := false
  deriving DecidableEq, Repr

/-- MO#1, mobile origination while roaming. -/
@[req "REQ-23228-5.6.1-001" "REQ-23228-5.6.1-002" "REQ-23228-5.6.1-003"]
def mo1 (media : Sdp) (mode : BearerMode) (accept : String → Bool)
    (narrow : Option (String → Bool)) : Establishment :=
  ((Establishment.invite media mode).answerWith accept).confirm narrow

theorem mo1_wellFormed (m : Sdp) (b : BearerMode) (a : String → Bool)
    (n : Option (String → Bool)) : (mo1 m b a n).wellFormed = true :=
  answered_wellFormed _ _ _

@[req "REQ-23228-5.6.1-004"]
theorem mo1_reserver (m : Sdp) (a : String → Bool) :
    (mo1 m .ueInitiated a none).reserver = "UE" ∧
    (mo1 m .networkInitiated a none).reserver = "IP-CAN" := ⟨rfl, rfl⟩

/-- The terminating end may ring; the indication comes back along the session path, and the
P-CSCF then indicates that the authorized media are enabled. -/
@[req "REQ-23228-5.6.1-005" "REQ-23228-5.6.1-006"]
def completeOrigination (ringing : Bool) (path : List String) : List String × List String :=
  (if ringing then path.reverse else [], ["P-CSCF: enable media"])

theorem ringing_returns_along_path (p : List String) :
    (completeOrigination true p).1 = p.reverse := rfl

/-- MO#2, mobile origination from the home network, has the same shape. -/
@[req "REQ-23228-5.6.2-001" "REQ-23228-5.6.2-002" "REQ-23228-5.6.2-003"
  "REQ-23228-5.6.2-004"]
def mo2 := mo1

theorem mo2_wellFormed (m : Sdp) (b : BearerMode) (a : String → Bool)
    (n : Option (String → Bool)) : (mo2 m b a n).wellFormed = true :=
  mo1_wellFormed m b a n

/-- In MO#2 alerting at the destination is optional, and the P-CSCF enables the media. -/
@[req "REQ-23228-5.6.2-005" "REQ-23228-5.6.2-006"]
def completeHomeOrigination (alerting : Bool) : List String :=
  (if alerting then ["alert"] else []) ++ ["P-CSCF: enable media"]

theorem media_enabled_with_or_without_alert (a : Bool) :
    "P-CSCF: enable media" ∈ completeHomeOrigination a := by
  cases a <;> simp [completeHomeOrigination]

/-! ### PSTN and non-IMS origination -/

/-- An MGCF does not invoke service control; this is done in the PSTN or at the terminating
S-CSCF. -/
@[req "REQ-23228-5.5.0-001" "REQ-23228-5.6.3-001"]
def serviceControlBy (originator : String) : String :=
  if originator == "MGCF" then "terminating S-CSCF" else "originating S-CSCF"

/-- Because of forwarding and lawful interception the destination of a PSTN origination can be
another PSTN termination; its endpoint may alert. -/
@[req "REQ-23228-5.6.3-002" "REQ-23228-5.6.3-003"]
def pstnDestination (forwardedToPstn alerting : Bool) : String × Bool :=
  (if forwardedToPstn then "PSTN" else "IMS", alerting)

/-- A request from an external SIP client without the IMS SIP extensions: the UE detects it, the
reservation is started by the UE or the IP-CAN and may run in parallel with answering, and by
operator policy the P-CSCF has the resources authorized. -/
@[req "REQ-23228-5.6.4-001" "REQ-23228-5.6.4-002" "REQ-23228-5.6.4-003"
  "REQ-23228-5.6.4-004"]
structure NonImsOrigination where
  originatorExtensions : List String
  mode : BearerMode
  policyAuthorizes : Bool
  deriving DecidableEq, Repr

def NonImsOrigination.detected (o : NonImsOrigination) : Bool :=
  !o.originatorExtensions.contains "precondition" || !o.originatorExtensions.contains "100rel"

def NonImsOrigination.authorizes (o : NonImsOrigination) : Bool := o.policyAuthorizes

/-! ## 5.6.5: origination at an Application Server -/

/-- The user an AS originates for: an IMS user (a Public User Identity) or a non-IMS one, or a
Public Service Identity. -/
@[req "REQ-23228-5.6.5.1-001"]
inductive ServedParty where
  | imsUser (id : PublicId)
  | nonIms (number : String)
  | psi (uri : String)
  deriving DecidableEq, Repr

/-- The S-CSCF runs the unregistered origination logic before forwarding the AS request for an IMS
user or a PSI, and may keep its name in the HSS so that the AS can find it over Sh. -/
@[req "REQ-23228-5.6.5.1-002" "REQ-23228-5.6.5.1-003"]
def scscfForAsRequest (registered : Bool) (party : ServedParty) (logic : List String) :
    List String :=
  match party with
  | .nonIms _ => ["forward"]
  | _ => originationFromAs registered logic

theorem unregistered_logic_first (i : PublicId) (l : List String) :
    scscfForAsRequest false (.imsUser i) l = l ++ ["forward"] := rfl

/-- The AS contacts the S-CSCF only when it knows it (from Sh or third party registration),
otherwise an I-CSCF; with routing capability it follows RFC 3263, without it uses the IMS
Transit Functions. -/
@[req "REQ-23228-5.6.5.1-004" "REQ-23228-5.6.5.1-005" "REQ-23228-5.6.5.1-007"
  "REQ-23228-5.6.5.1-008"]
def asNextHop (knownScscf : Option String) (icscf : String) (canRoute direct : Bool)
    (target : String) : String :=
  if direct then (if canRoute then target else "IMS Transit Functions")
  else knownScscf.getD icscf

theorem no_routing_capability_uses_transit (k : Option String) (i t : String) :
    asNextHop k i false true t = "IMS Transit Functions" := rfl

theorem unknown_scscf_icscf (i t : String) (r : Bool) : asNextHop none i r false t = i := rfl

/-- The two ways an AS may proceed (through the CSCFs or its own routing), the Transit Functions
following clause 5.19; the AS sends the INVITE with the initial SDP to the S-CSCF. -/
@[req "REQ-23228-5.6.5.1-006" "REQ-23228-5.6.5.1-009" "REQ-23228-5.6.5.1-014"]
inductive AsOrigination where
  | viaCscf (scscf : String) (sdp : Sdp)
  | viaRouting (nextHop : String) (sdp : Sdp)
  | viaTransit (sdp : Sdp)
  deriving Repr

@[req "REQ-23228-5.6.5.1-010" "REQ-23228-5.6.5.1-011" "REQ-23228-5.6.5.1-012"
  "REQ-23228-5.6.5.1-013"]
def asEstablishment (media : Sdp) (accept : String → Bool) (narrow : Option (String → Bool))
    (alerts : Bool) : Establishment :=
  { mo1 media .ueInitiated accept narrow with alerts }

theorem as_establishment_wellFormed (m : Sdp) (a : String → Bool)
    (n : Option (String → Bool)) (al : Bool) : (asEstablishment m a n al).wellFormed = true := by
  simpa [asEstablishment, Establishment.wellFormed] using mo1_wellFormed m .ueInitiated a n

/-- An AS originating through an I-CSCF indicates that the request is originating, on behalf of a
Public User Identity or PSI; the HSS answers with capabilities or the stored S-CSCF name, stores
the S-CSCF and returns the user information, which the S-CSCF keeps. -/
@[req "REQ-23228-5.6.5.3-001" "REQ-23228-5.6.5.3-002"]
def asOriginationQuery (h : HssRecord) (originating : Bool) : Option QueryAnswer :=
  if originating then some (match h.scscf with
    | some s => .assigned s
    | none => .select h.capabilities)
  else none

theorem stored_scscf_returned (h : HssRecord) (s : String) (hs : h.scscf = some s) :
    asOriginationQuery h true = some (.assigned s) := by
  simp [asOriginationQuery, hs]

@[req "REQ-23228-5.6.5.3-003" "REQ-23228-5.6.5.3-004"]
def storeAssignment (h : HssRecord) (scscf : String) : HssRecord × HssRecord :=
  let h' := { h with scscf := some scscf }
  (h', h')

theorem stored_both_sides (h : HssRecord) (s : String) :
    (storeAssignment h s).1 = (storeAssignment h s).2 := rfl

/-! ## 5.7: termination -/

/-- The P-CSCF authorizes the resources of sessions to the UE and may handle priority. -/
@[req "REQ-23228-5.7.0-001"]
def terminationPcscf : PcscfOrigination := {}

/-- MT#1, mobile termination while roaming: the INVITE may offer one or several media, the
confirmation may carry SDP equal to the offer response or a subset, the request may pass the
I-CSCF by configuration and reservation is by the UE or the IP-CAN. -/
@[req "REQ-23228-5.7.1-001" "REQ-23228-5.7.1-002" "REQ-23228-5.7.1-003"
  "REQ-23228-5.7.1-004"]
def mt1 (media : Sdp) (mode : BearerMode) (accept : String → Bool)
    (narrow : Option (String → Bool)) (icscfOnPath : Bool) : Establishment × List String :=
  (mo1 media mode accept narrow,
    ["S-CSCF"] ++ (if icscfOnPath then ["I-CSCF"] else []) ++ ["P-CSCF", "UE"])

theorem mt1_wellFormed (m : Sdp) (b : BearerMode) (a : String → Bool)
    (n : Option (String → Bool)) (i : Bool) : (mt1 m b a n i).1.wellFormed = true :=
  mo1_wellFormed m b a n

@[req "REQ-23228-5.7.1-005" "REQ-23228-5.7.1-006"]
def mt1Reserver (mode : BearerMode) (configurationHiding : Bool) : String × Bool :=
  ((Establishment.invite [] mode).reserver, configurationHiding)

/-- The UE may alert the user and wait for them before completing the set-up, and the P-CSCF has
the media of the session enabled. -/
@[req "REQ-23228-5.7.1-007" "REQ-23228-5.7.1-008"]
def mt1Completion (userAnswers : Option Bool) : List String :=
  match userAnswers with
  | some false => []
  | _ => ["P-CSCF: enable media", "200 OK"]

theorem rejected_user_no_media : mt1Completion (some false) = [] := rfl

/-- MT#2, mobile termination at home. -/
@[req "REQ-23228-5.7.2-001" "REQ-23228-5.7.2-002" "REQ-23228-5.7.2-003"
  "REQ-23228-5.7.2-004"]
def mt2 := mo1

@[req "REQ-23228-5.7.2-005" "REQ-23228-5.7.2-006"]
def mt2Completion := mt1Completion

/-- The S-CSCF invokes the service control for the attempt, which may re-route it to a messaging
service or to the CS domain number of the user. -/
@[req "REQ-23228-5.7.2-007"]
def terminatingControl (route : Option String) (user : String) : String := route.getD user

/-! ### PSTN, external and Application Server termination -/

/-- PSTN termination happens in the network of the originating S-CSCF or, by agreement, in another
one, for example to avoid long distance or international tariffs. -/
@[req "REQ-23228-5.7.3-001" "REQ-23228-5.7.3-002" "REQ-23228-5.7.3-003"]
def terminationNetwork (cheaperPartner : Option String) (home : String) : String :=
  cheaperPartner.getD home

theorem no_agreement_stays_home (h : String) : terminationNetwork none h = h := rfl

@[req "REQ-23228-5.7.3-004" "REQ-23228-5.7.3-005" "REQ-23228-5.7.3-006"]
def pstnTermination (media : Sdp) (mode : BearerMode) (accept : String → Bool)
    (narrow : Option (String → Bool)) (alert : Bool) : Establishment :=
  { mo1 media mode accept narrow with alerts := alert }

theorem pstn_wellFormed (m : Sdp) (b : BearerMode) (a : String → Bool)
    (n : Option (String → Bool)) (al : Bool) : (pstnTermination m b a n al).wellFormed = true := by
  simpa [pstnTermination, Establishment.wellFormed] using mo1_wellFormed m b a n

/-- Termination to an external SIP client: the P-CSCF may have the negotiated resources
authorized, the UE or IP-CAN reserves them, and the P-CSCF may then enable the media. -/
@[req "REQ-23228-5.7.4-001" "REQ-23228-5.7.4-002" "REQ-23228-5.7.4-003"]
structure ExternalTermination where
  authorizeEarly : Bool
  mode : BearerMode
  enableEarly : Bool
  deriving DecidableEq, Repr

def ExternalTermination.steps (e : ExternalTermination) : List String :=
  (if e.authorizeEarly then ["authorize"] else []) ++ ["reserve"] ++
  (if e.enableEarly then ["enable"] else [])

theorem always_reserves (e : ExternalTermination) : "reserve" ∈ e.steps :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

/-- For PSI based AS termination by DNS routing the I-CSCF knows the supported domains or asks a
local DNS server. -/
@[req "REQ-23228-5.7.7-001"]
def icscfPsiRoute (domains : List (String × String)) (dns : String → Option String)
    (domain : String) : Option String :=
  (domains.lookup domain).or (dns domain)

/-- Termination at an AS from service logic: the offer may have several media, and an offer
without preconditions means the offerer may get media for any of them as soon as the offer is
received. -/
@[req "REQ-23228-5.7.8-001" "REQ-23228-5.7.8-002"]
def mayReceiveEarly (preconditions : Bool) (offer : Sdp) : Sdp :=
  if preconditions then [] else offer

theorem early_media_without_preconditions (o : Sdp) : mayReceiveEarly false o = o := rfl

/-- Each S-CSCF validates the service profile and may invoke service logic, which may route the
INVITE to an AS. -/
@[req "REQ-23228-5.7.8-003" "REQ-23228-5.7.8-004" "REQ-23228-5.7.8-005"
  "REQ-23228-5.7.8-006"]
def scscfInviteLogic (policyInvokes : Bool) (asName : Option String) : List String :=
  "validate profile" :: (if policyInvokes then asName.toList else [])

theorem profile_always_validated (p : Bool) (a : Option String) :
    "validate profile" ∈ scscfInviteLogic p a := List.mem_cons_self

/-- Ringing is optional, resources are reserved by UE or IP-CAN, and each UE may set up a
dedicated bearer for the media of the offer or answer. -/
@[req "REQ-23228-5.7.8-007" "REQ-23228-5.7.8-008" "REQ-23228-5.7.8-009"
  "REQ-23228-5.7.8-013"]
structure AsTerminationOptions where
  ringing : Bool := false
  mode : BearerMode := .ueInitiated
  dedicatedBearer : Bool := false
  deriving DecidableEq, Repr

/-- Either P-CSCF may have the resources authorized by operator policy. -/
@[req "REQ-23228-5.7.8-010" "REQ-23228-5.7.8-011" "REQ-23228-5.7.8-012"]
def policyAuthorize (mode : BearerMode) (policy : Bool) : Bool × String :=
  (policy, (Establishment.invite [] mode).reserver)

/-! ## 5.8: routing of mobile terminated sessions -/

/-- Mobile terminated sessions reach a S-CSCF; the I-CSCF retrieves routing information from the
HSS over Cx. -/
@[req "REQ-23228-5.8.0-001" "REQ-23228-5.8.0-002"]
def routeTerminating (h : HssRecord) (resolve : String → Option String) : Option String :=
  reregisterTarget h resolve

/-- With several HSS the I-CSCF finds the right one through the SLF (supported by default), may
pass its name to the S-CSCF, which uses it, and an AS may keep it for later Sh operations. -/
@[req "REQ-23228-5.8.1-001" "REQ-23228-5.8.1-002" "REQ-23228-5.8.1-003"
  "REQ-23228-5.8.1-004"]
def findHss (slf : List (String × List String)) (identity : String) : Option String :=
  (slf.find? (·.2.contains identity)).map (·.1)

theorem found_hss_has_identity (slf : List (String × List String)) (i n : String)
    (h : findHss slf i = some n) : ∃ e ∈ slf, e.1 = n ∧ i ∈ e.2 := by
  simp only [findHss, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some he
  have hp := List.find?_some (p := fun x : String × List String => x.2.contains i) he
  exact ⟨e, hm, rfl, List.contains_iff_mem.1 hp⟩

/-- An E.164 number given as a SIP URI with `user=phone` is turned into a TEL URI before the SLF
query. -/
@[req "REQ-23228-5.8.3-001"]
def slfQueryIdentity (userPhone : Bool) (sipUser : String) : String :=
  if userPhone then "tel:" ++ sipUser else sipUser

theorem phone_queried_as_tel (n : String) : slfQueryIdentity true n = "tel:" ++ n := rfl

end FiveGLean.TS23228
