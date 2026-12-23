/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeSession

/-!
# TS 24.229 clause 5.1.2A: generic procedures for all requests and responses of the UE

Applies to every method except REGISTER: protection and ports, proxy authentication, public
user identity selection and privacy, GRUU in Contact, ICSI/IARI, preloaded Route, signalling
logging, 3xx and 504 handling, failure of the P-CSCF, and the terminating side.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Contact, ports and protection (clause 5.1.2A.1.1) -/

/-- A re-used registered contact loses the parameters dedicated to registration. -/
@[req "REQ-24229-5.1.2A.1.1-001"]
def stripRegistrationParams (ps : List Param) : List Param :=
  ps.filter fun p => !["expires", "reg-id", "+sip.instance"].contains p.name

theorem stripRegistrationParams_no_expires (ps : List Param) :
    ∀ p ∈ stripRegistrationParams ps, p.name ≠ "expires" := by
  intro p hp h
  simp [stripRegistrationParams, h] at hp

/-- The ports of a UE after registration. -/
structure UePorts where
  protectedServer : Nat := 0
  unprotected : Nat := 0
  /-- Port used for the initial registration. -/
  registration : Nat := 0
  deriving DecidableEq, Repr

/-- The port a non-REGISTER request is sent from and received on, per mechanism: the protected
server port with IPsec or TLS, an unprotected port with SIP digest without TLS, and the
registration port with the bundled mechanisms, which give the UE no other. -/
@[req "REQ-24229-5.1.2A.1.1-002" "REQ-24229-5.1.2A.1.1-003" "REQ-24229-5.1.2A.1.1-004"
  "REQ-24229-5.1.2A.1.1-005"]
def requestPort (s : SecurityScheme) (p : UePorts) : Nat :=
  match s with
  | .imsAka | .sipDigestTls => p.protectedServer
  | .sipDigestNoTls => p.unprotected
  | .nassBundled | .gprsBundled => p.registration

@[req "REQ-24229-5.1.2A.1.1-006" "REQ-24229-5.1.2A.1.1-007"]
theorem bundled_port (p : UePorts) :
    requestPort .nassBundled p = p.registration ∧ requestPort .gprsBundled p = p.registration :=
  ⟨rfl, rfl⟩

/-- Without TLS, no RFC 3329 header fields. -/
@[req "REQ-24229-5.1.2A.1.1-008"]
def stripSecurityAgreement (s : SecurityScheme) (m : Msg) : Msg :=
  if s = .sipDigestNoTls then
    ((m.remove "Security-Client").remove "Security-Verify").remove "Security-Server"
  else m

/-- The nonce for proxy authentication stored for a registration. -/
structure ProxyNonce where
  realm : String
  stored : Option String := none
  deriving DecidableEq, Repr

/-- On a 407 the nonce is stored if it belongs to the realm of the REGISTER authentication,
replacing any previous one. -/
@[req "REQ-24229-5.1.2A.1.1-009" "REQ-24229-5.1.2A.1.1-010" "REQ-24229-5.1.2A.1.1-011"]
def onProxyChallenge (n : ProxyNonce) (realm nonce : String) : ProxyNonce :=
  if realm = n.realm then { n with stored := some nonce } else n

/-- The request resent after a 407 carries the digest response computed with the stored
nonce. -/
@[req "REQ-24229-5.1.2A.1.1-012" "REQ-24229-5.1.2A.1.1-013"]
def proxyAuthorization (n : ProxyNonce) (compute : String → String) : Option Header :=
  n.stored.map fun x =>
    { name := "Proxy-Authorization", value := "Digest",
      params := [pv "nonce" x, pv "response" (compute x)] }

/-- With an association or TLS session, an unprotected response or request outside the
registration procedures is discarded. -/
@[req "REQ-24229-5.1.2A.1.1-014" "REQ-24229-5.1.2A.2-001"]
def discardUnprotected (hasSecurity isProtected inRegistration : Bool) : Bool :=
  hasSecurity && !isProtected && !inRegistration

/-- A UE of an external attached network in static mode uses the TLS procedures of TS 33.310
and sends every request over that session. -/
@[req "REQ-24229-5.1.2A.1.1-015" "REQ-24229-5.1.2A.1.1-056"]
def staticModeScheme : SecurityScheme := .sipDigestTls

/-! ## Identity, privacy and Contact -/

/-- The identities of a registered contact. -/
structure ContactIdentities where
  registered : List String
  implicit : List String := []
  assumed : List String := []
  default_ : String
  deriving DecidableEq, Repr

/-- The values the UE may put in P-Preferred-Identity. -/
@[req "REQ-24229-5.1.2A.1.1-017" "REQ-24229-5.1.2A.1.1-018" "REQ-24229-5.1.2A.1.1-019"
  "REQ-24229-5.1.2A.1.1-020"]
def mayPrefer (c : ContactIdentities) (id : String) : Bool :=
  c.registered.contains id || c.implicit.contains id || c.assumed.contains id

@[req "REQ-24229-5.1.2A.1.1-016"]
def preferredHeader (id : Option String) : List Header :=
  id.toList.map (hdr "P-Preferred-Identity")

/-- The public user identity of a request. -/
@[req "REQ-24229-5.1.2A.1.1-022"]
def requestIdentity (c : ContactIdentities) (preferred : Option String) : String :=
  preferred.getD c.default_

/-- With privacy the From header field names the anonymous user identity of TS 23.003. -/
@[req "REQ-24229-5.1.2A.1.1-021"]
def fromHeader (privacy : Bool) (identity : String) : Header :=
  if privacy then
    { name := "From", value := "sip:anonymous@anonymous.invalid",
      params := [pv "display-name" "Anonymous"] }
  else hdr "From" identity

/-- Non-REGISTER messages do not carry "+sip.instance", unless a trusted intermediary removes
it. -/
@[req "REQ-24229-5.1.2A.1.1-023" "REQ-24229-5.1.2A.2-005"]
def contactInstance (trustedRemover : Bool) (instance_ : String) : List Param :=
  if trustedRemover then [pv "+sip.instance" instance_] else []

/-- The Contact URI of a request creating a dialog: the public GRUU without privacy, the
temporary one with privacy, else the registered contact address, with "ob" for flow reuse. -/
@[req "REQ-24229-5.1.2A.1.1-024" "REQ-24229-5.1.2A.1.1-025" "REQ-24229-5.1.2A.2-007"
  "REQ-24229-5.1.2A.2-008"]
def dialogContact (privacy : Bool) (pubGruu tempGruu : Option String) (contact : String)
    (wantOb : Bool) : String :=
  match (if privacy then tempGruu else pubGruu) with
  | some g => g
  | none => if wantOb then contact ++ ";ob" else contact

/-- In-dialog requests repeat the previously used Contact. -/
@[req "REQ-24229-5.1.2A.1.1-029" "REQ-24229-5.1.2A.2-006"]
def inDialogContact (previous : String) (fresh : String) (hasPrevious : Bool) : String :=
  if hasPrevious then previous else fresh

/-- "outbound" in Supported for a UE with multiple registrations. -/
@[req "REQ-24229-5.1.2A.1.1-030"]
def outboundSupported (multiple : Bool) : List Header :=
  if multiple then [hdr "Supported" "outbound"] else []

/-! ## IMS communication services (ICSI) and applications (IARI) -/

/-- What the UE knows of the service of a request. -/
structure ServiceInfo where
  icsi : Option String := none
  otherIcsi : List String := []
  iari : Option String := none
  /-- ICSI values the network supports, when configured (TS 24.167). -/
  networkIcsi : Option (List String) := none
  deriving DecidableEq, Repr

/-- The ICSI is included only if it is in the network list, when one was received. -/
@[req "REQ-24229-5.1.2A.1.1-031" "REQ-24229-5.1.2A.1.1-032"]
def preferredService (s : ServiceInfo) : Option Header :=
  s.icsi.bind fun i =>
    if s.networkIcsi.all (·.contains i) then some (hdr "P-Preferred-Service" i) else none

/-- Feature tags of Contact: the ICSI of the service, others the UE is prepared to use, and the
IARI of the application. -/
@[req "REQ-24229-5.1.2A.1.1-026" "REQ-24229-5.1.2A.1.1-027" "REQ-24229-5.1.2A.1.1-028"
  "REQ-24229-5.1.2A.2-009"]
def serviceFeatureTags (s : ServiceInfo) : List Param :=
  (s.icsi.toList ++ s.otherIcsi).map (pv "+g.3gpp.icsi-ref") ++
    s.iari.toList.map (pv "+g.3gpp.iari-ref")

@[req "REQ-24229-5.1.2A.2-010" "REQ-24229-5.1.2A.2-011"]
def terminatingFeatureTags (s : ServiceInfo) : List Param := serviceFeatureTags s

/-- Accept-Contact names the ICSI (possibly with subclasses removed) and the IARI. -/
@[req "REQ-24229-5.1.2A.1.1-033" "REQ-24229-5.1.2A.1.1-034" "REQ-24229-5.1.2A.1.1-035"]
def acceptContact (s : ServiceInfo) : List Header :=
  s.icsi.toList.map (fun i =>
    { name := "Accept-Contact", value := "*", params := [pv "+g.3gpp.icsi-ref" i] }) ++
  s.iari.toList.map (fun i =>
    { name := "Accept-Contact", value := "*", params := [pv "+g.3gpp.iari-ref" i] })

/-- Changing the capabilities of a dialog stays in it only if the service defines that. -/
@[req "REQ-24229-5.1.2A.1.1-036" "REQ-24229-5.1.2A.1.1-037" "REQ-24229-5.1.2A.2-012"
  "REQ-24229-5.1.2A.2-013"]
def reuseDialog (serviceAllowsChange : Bool) : Bool := serviceAllowsChange

/-- The application invoked for an incoming request: the best match of the ICSI or IARI of
Accept-Contact, otherwise of the request content. -/
@[req "REQ-24229-5.1.2A.2-002" "REQ-24229-5.1.2A.2-003" "REQ-24229-5.1.2A.2-004"]
def chooseApp (byTag byContent : String → Option String) (icsi iari : Option String)
    (content : String) : Option String :=
  match icsi.bind byTag, iari.bind byTag with
  | some a, _ => some a
  | none, some a => some a
  | none, none => byContent content

/-! ## Routing and headers of all requests -/

/-- Resource priority is repeated on all requests of the dialog. -/
@[req "REQ-24229-5.1.2A.1.1-038" "REQ-24229-5.1.2A.2-016"]
def resourcePriority (dialogPriority : Option String) : List Header :=
  dialogPriority.toList.map (hdr "Resource-Priority")

/-- P-Access-Network-Info goes in requests and responses of dialogs and standalone methods when
available, never in CANCEL, optionally in ACK. -/
@[req "REQ-24229-5.1.2A.1.1-039" "REQ-24229-5.1.2A.2-017"]
def accessNetworkInfo (method : String) (info : Option String) : List Header :=
  if method = "CANCEL" then [] else info.toList.map (hdr "P-Access-Network-Info")

/-- The port of the P-CSCF route entry: the protected port with IPsec or TLS, otherwise the
unprotected port used in registration. -/
def pcscfRoutePort (s : SecurityScheme) (protectedPort unprotectedPort : Nat) : Nat :=
  match s with
  | .imsAka | .sipDigestTls => protectedPort
  | _ => unprotectedPort

/-- The preloaded Route: the P-CSCF used for the registration with its port, then the
Service-Route values of the last registration. -/
@[req "REQ-24229-5.1.2A.1.1-040" "REQ-24229-5.1.2A.1.1-041" "REQ-24229-5.1.2A.1.1-042"]
def preloadedRoute (s : SecurityScheme) (address : String) (protectedPort unprotectedPort : Nat)
    (serviceRoute : List String) : List Header :=
  (("sip:" ++ address ++ ":" ++ toString (pcscfRoutePort s protectedPort unprotectedPort)) ::
    serviceRoute).map (hdr "Route")

/-- The route starts at the P-CSCF and follows the Service-Route order. -/
theorem preloadedRoute_values (s : SecurityScheme) (a : String) (p u : Nat)
    (sr : List String) :
    (preloadedRoute s a p u sr).map (·.value) =
      ("sip:" ++ a ++ ":" ++ toString (pcscfRoutePort s p u)) :: sr := by
  simp [preloadedRoute, hdr, Function.comp_def]

@[req "REQ-24229-5.1.2A.1.1-043"]
def noFork (wanted : Bool) : List Header :=
  if wanted then [hdr "Request-Disposition" "no-fork"] else []

/-! ## Logging of SIP signalling (RFC 8497) -/

/-- Logging state of a dialog after one message: `start` and `stop` are the triggers of the
trace management object. -/
@[req "REQ-24229-5.1.2A.1.1-044" "REQ-24229-5.1.2A.1.1-045" "REQ-24229-5.1.2A.1.1-047"
  "REQ-24229-5.1.2A.1.1-048"]
def nextLogging (logging newDialog start stop : Bool) : Bool :=
  if logging then !stop else newDialog && start

/-- A logged message carries "logme" in Session-ID and is logged. -/
@[req "REQ-24229-5.1.2A.1.1-046" "REQ-24229-5.1.2A.1.1-049" "REQ-24229-5.1.2A.1.1-050"
  "REQ-24229-5.1.2A.1.1-051"]
def markLogged (logging : Bool) (m : Msg) : Msg :=
  if logging then
    m.add [{ name := "Session-ID", params := [flag "logme"] }]
  else m

@[req "REQ-24229-5.1.2A.2-019" "REQ-24229-5.1.2A.2-020" "REQ-24229-5.1.2A.2-021"
  "REQ-24229-5.1.2A.2-022"]
theorem stop_ends_logging (s : Bool) : nextLogging true false s true = false := rfl

@[req "REQ-24229-5.1.2A.2-023"]
theorem logging_continues (s : Bool) : nextLogging true false s false = true := rfl

/-! ## 3xx, 422, 504 and P-CSCF failures -/

/-- A 3xx is followed without authorisation of the user only if it is the emergency 380, which
leads to domain selection and, in the IMS, to clause 5.1.6. -/
inductive Redirection where
  | emergencySelection
  /-- Do not recurse before the served user has authorised it. -/
  | askUser
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.2A.1.1-052" "REQ-24229-5.1.2A.1.1-053" "REQ-24229-5.1.2A.1.1-054"
  "REQ-24229-5.1.2A.1.1-055"]
def onRedirect (code : Nat) (assertedId lastPath : String) (emergencyBody : Bool) :
    Redirection :=
  if emergencyRedirect code assertedId lastPath emergencyBody then .emergencySelection
  else .askUser

/-- A 422 with Min-SE: retry with a session interval of at least that value. -/
@[req "REQ-24229-5.1.2A.1.1-057"]
def retrySessionInterval (current minSe : Nat) : Nat := max current minSe

/-- A 504 asking for S-CSCF restoration, from a trusted asserted identity, triggers an initial
registration. -/
@[req "REQ-24229-5.1.2A.1.6-001" "REQ-24229-5.1.2A.1.6-002"]
def restorationRequired (assertedId : String) (serviceRoute path : List String)
    (contentType : String) (restoration initialRegistration : Bool) : Bool :=
  (serviceRoute.contains assertedId || path.contains assertedId) &&
    contentType == "application/3gpp-ims+xml" && restoration && initialRegistration

/-- What the UE does when the P-CSCF does not answer: timer F or B, a transport error, or a 503
without Retry-After (`retryAfter = none`), or with a Retry-After longer than the timer. -/
structure PcscfFailure where
  /-- The contact is no longer bound to any identity (no multiple registration). -/
  unbound : Bool
  /-- The flow is declared dead (multiple registration). -/
  flowDead : Bool
  list : PcscfList
  next : NextStep
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.2A.1.6-005" "REQ-24229-5.1.2A.1.6-009" "REQ-24229-5.1.2A.1.6-012"
  "REQ-24229-5.1.2A.1.6-013"]
def onPcscfFailure (multiple : Bool) (l : PcscfList) (now : Nat) (current : String)
    (retryAfter : Option Nat) : PcscfFailure :=
  let l' := l.markUnavailable current (retryAfter.elim (now + unavailableMargin) (now + ·))
  { unbound := !multiple, flowDead := multiple, list := l', next := nextPcscf l' now current }

/-- Without multiple registration the contact is unbound and the P-CSCF marked unavailable,
whichever of the failures occurred. -/
@[req "REQ-24229-5.1.2A.1.6-003" "REQ-24229-5.1.2A.1.6-004" "REQ-24229-5.1.2A.1.6-006"
  "REQ-24229-5.1.2A.1.6-007"]
theorem onPcscfFailure_single (l : PcscfList) (now : Nat) (cur : String) (r : Option Nat) :
    (onPcscfFailure false l now cur r).unbound = true ∧
      (onPcscfFailure false l now cur r).flowDead = false := ⟨rfl, rfl⟩

@[req "REQ-24229-5.1.2A.1.6-008" "REQ-24229-5.1.2A.1.6-010" "REQ-24229-5.1.2A.1.6-011"]
theorem onPcscfFailure_multiple (l : PcscfList) (now : Nat) (cur : String) (r : Option Nat) :
    (onPcscfFailure true l now cur r).flowDead = true ∧
      (onPcscfFailure true l now cur r).unbound = false := ⟨rfl, rfl⟩

/-- A 503 with Retry-After only counts when it is longer than timer F (non-INVITE) or timer B
(INVITE). -/
@[req "REQ-24229-5.1.2A.1.6-014" "REQ-24229-5.1.2A.1.6-015" "REQ-24229-5.1.2A.1.6-016"
  "REQ-24229-5.1.2A.1.6-017"]
def longRetryAfter (invite : Bool) (retryAfter timerB timerF : Nat) : Bool :=
  decide ((if invite then timerB else timerF) < retryAfter)

/-- Whichever way, a failed P-CSCF is not chosen again. -/
theorem onPcscfFailure_next (m : Bool) (l : PcscfList) (now : Nat) (cur a : String)
    (r : Option Nat) (h : (onPcscfFailure m l now cur r).next = .registerWith a) : a ≠ cur :=
  nextPcscf_ne_current _ _ _ _ h

/-! ## Request-URI and dial strings (clauses 5.1.2A.1.2 to 5.1.2A.1.5A) -/

/-- URI schemes the UE may use in a Request-URI. -/
@[req "REQ-24229-5.1.2A.1.2-001"]
def requestUriSchemes : List String :=
  ["sip", "tel", "pres", "im", "mailto", "urn:service:test.sos.ecall"]

/-- How a number typed by the user is classified. -/
inductive NumberKind where
  | global | homeLocal | geoLocal | otherLocal
  deriving DecidableEq, Repr

/-- The "phone-context" parameter of a local number: the home domain for home-local numbers,
the access information (or "geo-local." and the home domain) for geo-local ones, and a
different value for other local numbers. -/
@[req "REQ-24229-5.1.2A.1.5-001" "REQ-24229-5.1.2A.1.5-002" "REQ-24229-5.1.2A.1.5-003"
  "REQ-24229-5.1.2A.1.5-004"]
def phoneContext (homeDomain privateDomain : String) (accessInfo : Option String) :
    NumberKind → Option String
  | .global => none
  | .homeLocal => some homeDomain
  | .geoLocal => some (accessInfo.getD ("geo-local." ++ homeDomain))
  | .otherLocal => some privateDomain

/-- The dial string processing of the UE: recognised service URNs take priority, identifiable
global numbers are sent in E.164 form without their local prefix, the rest keep a
"phone-context". -/
@[req "REQ-24229-5.1.2A.1.2-002" "REQ-24229-5.1.2A.1.4-001" "REQ-24229-5.1.2A.1.4-004"
  "REQ-24229-5.1.2A.1.4-005"]
def dialledUri (serviceUrn globalNumber : Option String) (dial context : String) : String :=
  match serviceUrn, globalNumber with
  | some u, _ => u
  | none, some g => "tel:" ++ g
  | none, none => "tel:" ++ dial ++ ";phone-context=" ++ context

@[req "REQ-24229-5.1.2A.1.4-002" "REQ-24229-5.1.2A.1.4-003" "REQ-24229-5.1.2A.1.3-001"]
theorem dialledUri_local (dial context : String) :
    dialledUri none none dial context = "tel:" ++ dial ++ ";phone-context=" ++ context := rfl

/-- A part of the policy on local numbers. -/
structure LocalNumberPart where
  icsi : String
  kind : NumberKind
  deriving DecidableEq, Repr

/-- The kind the policy gives to a number without "phone-context". -/
@[req "REQ-24229-5.1.2A.1.5A-001" "REQ-24229-5.1.2A.1.5A-002" "REQ-24229-5.1.2A.1.5A-003"]
def localKind (policy : List LocalNumberPart) (icsi : String) : Option NumberKind :=
  (policy.find? (·.icsi == icsi)).map (·.kind)

/-- The ISIM file of the policy takes precedence over the management object. -/
@[req "REQ-24229-5.1.2A.1.5A-004" "REQ-24229-5.1.2A.1.5A-005" "REQ-24229-5.1.2A.1.5A-006"
  "REQ-24229-5.1.2A.1.5A-007"]
def localNumberPolicy (isimFile managed : Option (List LocalNumberPart)) :
    List LocalNumberPart := (isimFile.or managed).getD []

@[req "REQ-24229-5.1.2A.1.5A-008"]
theorem localNumberPolicy_precedence (p q : List LocalNumberPart) :
    localNumberPolicy (some p) (some q) = p := rfl

/-! ## Terminating responses (clause 5.1.2A.2) -/

/-- Without a GRUU the Contact of a response carries the registered address without
registration parameters and the port of the mechanism. -/
@[req "REQ-24229-5.1.2A.2-014" "REQ-24229-5.1.2A.2-015"]
def responsePort (s : SecurityScheme) (p : UePorts) : Nat := requestPort s p

/-- The terminating UE sends no P-Early-Media, unless it is an external attached network
allowed to send early media. -/
@[req "REQ-24229-5.1.2A.2-018"]
def maySendEarlyMedia (externalNetwork allowed : Bool) : Bool := externalNetwork && allowed

/-- Calling number verification: the "verstat" value if it can be interpreted, otherwise the
parameter is ignored. -/
@[req "REQ-24229-5.1.2A.2-025" "REQ-24229-5.1.2A.2-026"]
def callingVerification (supported homeSupports : Bool) (verstat : Option String) :
    Option String :=
  if supported && homeSupports then
    verstat.filter ["TN-Validation-Passed", "TN-Validation-Failed", "No-TN-Validation"].contains
  else none

/-- A UE without MSD transfer for PSAP callback does not support RFC 7090 and treats Priority
as RFC 3261 does. -/
@[req "REQ-24229-5.1.2A.2-024"]
def supportsPsapCallback (msdTransfer : Bool) : Bool := msdTransfer

/-! ## Session modification and precondition policy (clauses 5.1.4A, 5.1.5A) -/

/-- Precondition support is indicated in a session modification exactly when the mechanism was
used during establishment, and never in Require. -/
@[req "REQ-24229-5.1.4A.1-001" "REQ-24229-5.1.4A.1-002" "REQ-24229-5.1.4A.1-003"
  "REQ-24229-5.1.4A.1-004"]
def modificationHeaders (used reInvite : Bool) : List Header :=
  if used then
    hdr "Supported" "precondition" :: (if reInvite then [hdr "Supported" "100rel"] else [])
  else []

@[req "REQ-24229-5.1.4A.1-005"]
theorem modification_never_requires (used reInvite : Bool) :
    (modificationHeaders used reInvite).all (·.name != "Require") = true := by
  cases used <;> cases reInvite <;> decide

/-- Handling a received session modification that names preconditions. -/
@[req "REQ-24229-5.1.4A.2-001"]
def receiveModification (used : Bool) (required : Bool) : PreconditionUse :=
  if used then .use else if required then .reject420 else .dontUse

/-- Responses with SDP to a modification that uses the mechanism carry it in Require. -/
@[req "REQ-24229-5.1.4A.2-002"]
def modificationResponseRequire (used hasSdp : Bool) : Bool := used && hasSdp

/-- The precondition disabling policy: absent or unsupported means allowed. -/
structure DisablingPolicy where
  /-- Whether the UE supports the policy. -/
  supported : Bool
  isimFile : Option Bool := none
  managed : Option Bool := none
  deriving DecidableEq, Repr

/-- `true` means preconditions are enabled; the file of the ISIM or USIM takes precedence. -/
@[req "REQ-24229-5.1.5A-001" "REQ-24229-5.1.5A-002" "REQ-24229-5.1.5A-003"
  "REQ-24229-5.1.5A-004"]
def preconditionsEnabled (p : DisablingPolicy) : Bool :=
  !p.supported || (p.isimFile.or p.managed).getD true

@[req "REQ-24229-5.1.5A-005" "REQ-24229-5.1.5A-006"]
theorem isim_disabling_precedence (s : Bool) (a b : Bool) :
    preconditionsEnabled ⟨s, some a, some b⟩ = (!s || a) := rfl

/-! ## P-CSCF address management (clause 5.1.9) -/

/-- The addresses from discovery are stored locally, unmarked. -/
@[req "REQ-24229-5.1.9-001"]
def storePcscf (discovered : List String) : PcscfList := { addresses := discovered }

/-- Only addresses not marked unavailable are used for an initial registration. -/
@[req "REQ-24229-5.1.9-002"]
def initialCandidates (l : PcscfList) (now : Nat) : List String :=
  l.addresses.filter (l.available now)

/-- A new discovery or a power cycle clears all marks. -/
@[req "REQ-24229-5.1.9-003"]
def clearMarks (l : PcscfList) : PcscfList := { l with unavailableUntil := [] }

theorem clearMarks_all_available (l : PcscfList) (now : Nat) :
    initialCandidates (clearMarks l) now = l.addresses := by
  simp [initialCandidates, clearMarks, PcscfList.available]

#guard preconditionsEnabled ⟨true, none, some false⟩ = false
#guard preconditionsEnabled ⟨false, some false, none⟩
#guard phoneContext "h" "p" none .geoLocal = some "geo-local.h"

/-! ## When a redirection is not an emergency redirection -/

/-- The saved Service-Route values follow the P-CSCF entry. -/
@[req "REQ-24229-5.1.2A.1.1-058"]
theorem preloadedRoute_serviceRoute (s : SecurityScheme) (a : String) (p u : Nat)
    (sr : List String) : sr.map (hdr "Route") <:+ preloadedRoute s a p u sr :=
  ⟨[hdr "Route" ("sip:" ++ a ++ ":" ++ toString (pcscfRoutePort s p u))], rfl⟩

/-- A 380 without the "emergency" XML body is handled as any redirection. -/
@[req "REQ-24229-5.1.2A.1.1-059" "REQ-24229-5.1.2A.1.1-060"]
theorem onRedirect_needs_emergency_body (code : Nat) (a l : String) :
    onRedirect code a l false = .askUser ∧
      ∀ b, onRedirect code a l b = .emergencySelection → b = true := by
  refine ⟨by simp [onRedirect, emergencyRedirect], fun b h => ?_⟩
  cases b
  · simp [onRedirect, emergencyRedirect] at h
  · rfl

/-- Nor is one whose P-Asserted-Identity is missing or differs from the last Path value. -/
@[req "REQ-24229-5.1.2A.1.1-061" "REQ-24229-5.1.2A.1.1-062"]
theorem onRedirect_needs_asserted (code : Nat) (pai : Option String) (lastPath : String)
    (b : Bool) (hl : lastPath ≠ "") (h : pai ≠ some lastPath) :
    onRedirect code (pai.getD "") lastPath b = .askUser := by
  have : pai.getD "" ≠ lastPath := by
    cases pai with
    | none => simpa using Ne.symm hl
    | some x => simpa using h
  simp [onRedirect, emergencyRedirect, this]

end FiveGLean.TS24229
