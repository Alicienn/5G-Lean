/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeNotify

/-!
# TS 24.229 clauses 5.1.3 to 5.1.5: session set-up and release at the UE

The initial INVITE request on the originating and terminating sides, including the use of the
precondition mechanism (RFC 3312, RFC 4032), session timers (RFC 4028), the reliable 18x
policy and call release.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Originating side -/

/-- The configuration of the originating UE relevant to the initial INVITE. -/
structure OriginatingConfig where
  /-- Whether the precondition mechanism is enabled (clause 5.1.5A). -/
  preconditionsEnabled : Bool := true
  preconditionsSupported : Bool := true
  localReservationNeeded : Bool := true
  earlyMedia : Bool := false
  sessionTimer : Bool := false
  /-- Locally configured session timer interval. -/
  localInterval : Option Nat := none
  /-- Session_Timer_Initial_Interval of the management object (TS 24.167). -/
  managedInterval : Option Nat := none
  mediaTags : List String := []
  acceptTypes : List String := []
  cic : Option String := none
  deriving DecidableEq, Repr

/-- Whether the UE uses the precondition mechanism: never when disabled, and it should be used
whenever supported and enabled, even without local resource reservation. -/
@[req "REQ-24229-5.1.3.1-003" "REQ-24229-5.1.3.1-004" "REQ-24229-5.1.3.1-005"
  "REQ-24229-5.1.3.1-006"]
def usesPreconditions (c : OriginatingConfig) : Bool :=
  c.preconditionsEnabled && c.preconditionsSupported

/-- The session timer interval: the local configuration takes precedence over the managed
value. -/
@[req "REQ-24229-5.1.3.1-022" "REQ-24229-5.1.3.1-023"]
def sessionInterval (c : OriginatingConfig) : Option Nat := c.localInterval.or c.managedInterval

/-- The Accept header field values of an initial INVITE request. -/
@[req "REQ-24229-5.1.3.1-002"]
def acceptHeaders (c : OriginatingConfig) : List Header :=
  (["application/sdp", "application/3gpp-ims+xml"] ++ c.acceptTypes).map (hdr "Accept")

/-- Supported header fields: reliable provisional responses and preconditions when the latter
are used (never in Require), "timer" with session timers. -/
@[req "REQ-24229-5.1.3.1-007" "REQ-24229-5.1.3.1-008" "REQ-24229-5.1.3.1-009"
  "REQ-24229-5.1.3.1-010"]
def supportedHeaders (c : OriginatingConfig) : List Header :=
  (if usesPreconditions c then [hdr "Supported" "100rel", hdr "Supported" "precondition"]
   else []) ++
  (if c.sessionTimer then [hdr "Supported" "timer"] else [])

@[req "REQ-24229-5.1.3.1-019"]
def earlyMediaHeaders (c : OriginatingConfig) : List Header :=
  if c.earlyMedia then [hdr "P-Early-Media" "supported"] else []

/-- With session timers, a Session-Expires header field with the configured interval, optionally
asking to be the refresher; without a configured value the header field is left out. -/
@[req "REQ-24229-5.1.3.1-020" "REQ-24229-5.1.3.1-021" "REQ-24229-5.1.3.1-024"]
def sessionExpiresHeader (c : OriginatingConfig) (refresherUac : Bool) : List Header :=
  if c.sessionTimer then
    match sessionInterval c with
    | some v =>
      [{ name := "Session-Expires", value := toString v,
         params := if refresherUac then [pv "refresher" "uac"] else [] }]
    | none => []
  else []

/-- The Request-URI may carry a "cic" parameter naming a dialled carrier (RFC 4694). -/
@[req "REQ-24229-5.1.3.1-034"]
def requestUri (c : OriginatingConfig) (target : String) : String :=
  match c.cic with
  | some k => target ++ ";cic=" ++ k
  | none => target

/-- The initial INVITE request. -/
@[req "REQ-24229-5.1.3.1-038"]
def buildInitialInvite (c : OriginatingConfig) (target : String) (refresherUac : Bool) : Msg :=
  { start := .request "INVITE" (requestUri c target)
    headers := acceptHeaders c ++ supportedHeaders c ++ earlyMediaHeaders c ++
      sessionExpiresHeader c refresherUac ++
      [{ name := "Contact", params := c.mediaTags.map flag }] }

/-- Access domain selection happens before the initial INVITE when several domains exist. -/
@[req "REQ-24229-5.1.3.1-001"]
def mustSelectAccessDomain (domains : Nat) : Bool := decide (1 < domains)

/-- Whether an in-dialog message with SDP carries "precondition" in Require: it follows what
the first response with SDP required; in a response it is also required when the request it
answers asked for it. `peerAsks` says whether that request had "precondition" in Supported or
Require. -/
@[req "REQ-24229-5.1.3.1-011" "REQ-24229-5.1.3.1-012" "REQ-24229-5.1.3.1-013"]
def requireInDialog (firstSdpResponseRequired : Bool) (isResponse peerAsks : Bool) : Bool :=
  if isResponse then peerAsks else firstSdpResponseRequired

/-- When the first response with SDP did not require the mechanism, neither Require nor
Supported name it in requests; in responses only Require follows the request. -/
@[req "REQ-24229-5.1.3.1-014" "REQ-24229-5.1.3.1-015" "REQ-24229-5.1.3.1-016"
  "REQ-24229-5.1.3.1-017"]
def preconditionTags (firstSdpResponseRequired isResponse peerAsks : Bool) : List Header :=
  if requireInDialog firstSdpResponseRequired isResponse peerAsks then
    [hdr "Require" "precondition"]
  else []

/-- Once local resources are reserved, the reservation is confirmed in the next request. -/
@[req "REQ-24229-5.1.3.1-018"]
def confirmsReservation (used reserved : Bool) : Bool := used && reserved

/-- A final 200 (OK) of another early dialog is acknowledged and the dialog closed with BYE. -/
@[req "REQ-24229-5.1.3.1-025" "REQ-24229-5.1.3.1-026" "REQ-24229-5.1.3.1-027"
  "REQ-24229-5.1.3.1-028"]
def onForkedOk (established : Option Nat) (dialog : Nat) : List String :=
  match established with
  | none => ["ACK"]
  | some d => if d = dialog then ["ACK"] else ["ACK", "BYE"]

/-- What the originating UE does on a failure response to the initial INVITE. -/
inductive InviteRetry where
  /-- A new INVITE with a changed SDP offer. -/
  | newOffer
  /-- A new INVITE using preconditions, then UPDATE once resources are available and the
  first PRACK has been answered. -/
  | withPreconditions
  /-- Not through this P-CSCF before this time. -/
  | wait (until_ : Nat)
  | none
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.3.1-029" "REQ-24229-5.1.3.1-030" "REQ-24229-5.1.3.1-031"
  "REQ-24229-5.1.3.1-033"]
def onInviteFailure (c : OriginatingConfig) (code now : Nat) (requiresPrecondition : Bool)
    (retryAfter : Option Nat) : InviteRetry :=
  if code = 488 then .newOffer
  else if code = 421 ∧ requiresPrecondition ∧ usesPreconditions c then .withPreconditions
  else if code = 503 then retryAfter.elim .none (fun r => .wait (now + r))
  else .none

@[req "REQ-24229-5.1.3.1-032"]
def mayUpdate (resourcesAvailable prackAnswered : Bool) : Bool :=
  resourcesAvailable && prackAnswered

/-- The CANCEL of an initial INVITE and the BYE carry a Reason header field with the release
cause of clause 7.2A.18.11.2, optionally with a text. -/
@[req "REQ-24229-5.1.3.1-039" "REQ-24229-5.1.3.1-040" "REQ-24229-5.1.5-001"
  "REQ-24229-5.1.5-002"]
def releaseReason (cause : Nat) (text : Option String) : Header :=
  { name := "Reason", value := "RELEASE_CAUSE",
    params := [pv "cause" (toString cause)] ++ (text.map (pv "text")).toList }

/-- A BYE for an unwanted call uses the SIP cause 607 (RFC 8197) if the registration announced
support for it. -/
@[req "REQ-24229-5.1.5-003" "REQ-24229-5.1.5-004"]
def unwantedReason (announced607 : Bool) (text : Option String) : Option Header :=
  if announced607 then
    some { name := "Reason", value := "SIP",
           params := [pv "cause" "607"] ++ (text.map (pv "text")).toList }
  else none

/-- A 380 (Alternative Service) with a matching P-Asserted-Identity and an IM CN XML body
asking for "emergency" leads to domain selection, then clause 5.1.6 in the IMS. -/
@[req "REQ-24229-5.1.3.1-035" "REQ-24229-5.1.3.1-036"]
def emergencyRedirect (code : Nat) (assertedId lastPath : String) (emergencyBody : Bool) :
    Bool :=
  code == 380 && assertedId == lastPath && emergencyBody

/-- A 199 (Early Dialog Terminated) releases the resources of that early dialog only. -/
@[req "REQ-24229-5.1.3.1-037"]
def onEarlyDialogTerminated (resources : List (Nat × String)) (dialog : Nat) :
    List (Nat × String) :=
  resources.filter (·.1 != dialog)

/-! ## Terminating side -/

/-- What an incoming INVITE says about preconditions. -/
inductive PreconditionRequest where
  | absent | supported | required
  deriving DecidableEq, Repr

/-- What the terminating UE does about preconditions. -/
inductive PreconditionUse where
  | use
  | dontUse
  /-- Either is allowed. -/
  | optional
  /-- Reject with 420 (Bad Extension). -/
  | reject420
  deriving DecidableEq, Repr

/-- The terminating side of the precondition mechanism. It applies when the terminating UE
supports it (or the request requires it and it is disabled). -/
@[req "REQ-24229-5.1.4.1-001" "REQ-24229-5.1.4.1-002" "REQ-24229-5.1.4.1-003"
  "REQ-24229-5.1.4.1-007"]
def terminatingPreconditions (enabled localReservationNeeded originatingReserved : Bool) :
    PreconditionRequest → PreconditionUse
  | .absent => .dontUse
  | .supported =>
    if !enabled then .dontUse
    else if localReservationNeeded then .use
    else if !originatingReserved then .use
    else .optional
  | .required => if enabled then .use else .reject420

@[req "REQ-24229-5.1.4.1-008" "REQ-24229-5.1.4.1-018"]
theorem required_disabled_rejected (n r : Bool) :
    terminatingPreconditions false n r .required = .reject420 := rfl

@[req "REQ-24229-5.1.4.1-009" "REQ-24229-5.1.4.1-015" "REQ-24229-5.1.4.1-016"]
theorem disabled_or_absent_not_used (e n r : Bool) (q : PreconditionRequest)
    (h : q = .absent ∨ (e = false ∧ q = .supported)) :
    terminatingPreconditions e n r q = .dontUse := by
  rcases h with rfl | ⟨rfl, rfl⟩ <;> rfl

@[req "REQ-24229-5.1.4.1-010" "REQ-24229-5.1.4.1-014" "REQ-24229-5.1.4.1-017"]
theorem used_when_needed (n r : Bool) :
    terminatingPreconditions true n r .required = .use ∧
      terminatingPreconditions true false false .supported = .use ∧
      terminatingPreconditions true false true .supported = .optional := by
  exact ⟨rfl, rfl, rfl⟩

/-- When the mechanism is used, Require carries "precondition" in the responses with SDP to the
INVITE, in responses to later requests that name it, and in later requests with SDP. -/
@[req "REQ-24229-5.1.4.1-011" "REQ-24229-5.1.4.1-012" "REQ-24229-5.1.4.1-013"
  "REQ-24229-5.1.4.1-005"]
def terminatingRequire (hasSdp isResponseToLaterRequest peerAsks : Bool) : Bool :=
  hasSdp && (!isResponseToLaterRequest || peerAsks)

/-- A response with SDP to the INVITE, and a later request with SDP, require it. -/
@[req "REQ-24229-5.1.4.1-004" "REQ-24229-5.1.4.1-006"]
theorem terminatingRequire_own (p : Bool) : terminatingRequire true false p = true := rfl

/-- One part of the reliable 18x policy: send reliably or not, for an ICSI or for any. -/
structure PolicyPart where
  reliably : Bool
  icsi : Option String
  deriving DecidableEq, Repr

def PolicyPart.applies (p : PolicyPart) (icsi : Option String) : Bool :=
  p.icsi.all fun i => icsi == some i

/-- The inputs deciding whether a 18x response (other than 183) goes reliably. -/
structure Reliable18x where
  peerSupports : Bool
  peerRequires : Bool
  ueSupports : Bool
  alertingNeeded : Bool := false
  needsReliableContent : Bool := false
  policy : List PolicyPart := []
  icsi : Option String := none
  deriving DecidableEq, Repr

/-- `some true`: reliably, `some false`: unreliably, `none`: left to the service or the
implementation. A request requiring reliability always gets it. -/
@[req "REQ-24229-5.1.4.1-019" "REQ-24229-5.1.4.1-020" "REQ-24229-5.1.4.2-001"]
def reliable18x (r : Reliable18x) : Option Bool :=
  if r.peerRequires then some true
  else if !(r.peerSupports && r.ueSupports) then some false
  else if r.alertingNeeded || r.needsReliableContent ||
      r.policy.any (fun p => p.reliably && p.applies r.icsi) then some true
  else if r.policy.any (fun p => !p.reliably && p.applies r.icsi) then some false
  else none

/-- The reliable 18x policy configured in the ISIM file (TS 31.102 or 31.103) takes
precedence over the one of the management object. -/
@[req "REQ-24229-5.1.4.2-002" "REQ-24229-5.1.4.2-003" "REQ-24229-5.1.4.2-004"
  "REQ-24229-5.1.4.2-005"]
def configuredPolicy (isimFile managed : Option (List PolicyPart)) : List PolicyPart :=
  (isimFile.or managed).getD []

@[req "REQ-24229-5.1.4.2-006"]
theorem isimPolicy_precedence (p q : List PolicyPart) :
    configuredPolicy (some p) (some q) = p := rfl

/-- After reserving resources the UE confirms with UPDATE only if the originating side asked. -/
@[req "REQ-24229-5.1.4.1-021" "REQ-24229-5.1.4.1-022"]
def confirmWithUpdate (used confirmationRequested : Bool) : Bool := used && confirmationRequested

/-- How a media stream is removed or refused before the final response. -/
inductive MediaChange where
  /-- UPDATE with a new offer, delaying the 200 (OK) to the INVITE until it is answered. -/
  | updateBeforeOk
  /-- Modify the session after the ACK. -/
  | modifyAfterAck
  | none
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.4.1-023" "REQ-24229-5.1.4.1-024"]
def removeStreams (remove bothUpdate offeredInProvisional : Bool) : MediaChange :=
  if !remove then .none
  else if !bothUpdate then .modifyAfterAck
  else if offeredInProvisional then .updateBeforeOk
  else .none

/-- Feature tags in responses other than 100, and whether 607 may be sent. -/
@[req "REQ-24229-5.1.4.1-025"]
def responseMediaTags (code : Nat) (tags : List String) : List Param :=
  if code = 100 then [] else tags.map flag

@[req "REQ-24229-5.1.4.1-026"]
def maySend607 (announced607 : Bool) : Bool := announced607

/-! ## Session timers on the terminating side -/

/-- The terminating configuration of session timers. -/
structure TerminatingTimer where
  localInterval : Option Nat := none
  managedInterval : Option Nat := none
  localRefresher : Option String := none
  managedRefresher : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.4.1-029" "REQ-24229-5.1.4.1-030" "REQ-24229-5.1.4.1-031"
  "REQ-24229-5.1.4.1-032"]
def TerminatingTimer.configured (t : TerminatingTimer) : Nat × String :=
  ((t.localInterval.or t.managedInterval).getD 0,
    (t.localRefresher.or t.managedRefresher).getD "uas")

/-- The Session-Expires of the 200 (OK) to an INVITE with "timer" in Supported. `offered` is
its Session-Expires (value and refresher), `minSe` its Min-SE. -/
@[req "REQ-24229-5.1.4.1-027" "REQ-24229-5.1.4.1-028" "REQ-24229-5.1.4.1-033"
  "REQ-24229-5.1.4.1-036"]
def answerSessionExpires (t : TerminatingTimer) (offered : Option (Nat × Option String))
    (minSe : Option Nat) : Nat × String :=
  match offered with
  | none => (max t.configured.1 (minSe.getD 0), t.configured.2)
  | some (v, none) => (v, t.configured.2)
  | some (v, some r) => (v, r)

@[req "REQ-24229-5.1.4.1-034" "REQ-24229-5.1.4.1-035"]
theorem refresher_local_precedence (t : TerminatingTimer) (r : String)
    (h : t.localRefresher = some r) : t.configured.2 = r := by
  simp [TerminatingTimer.configured, h]

/-- The value of an offered Session-Expires is never changed. -/
theorem answer_keeps_offered (t : TerminatingTimer) (v : Nat) (r : Option String)
    (m : Option Nat) : (answerSessionExpires t (some (v, r)) m).1 = v := by
  cases r <;> rfl

/-- The initial INVITE never requires the precondition mechanism: it has no Require header
field at all. -/
theorem invite_has_no_require (c : OriginatingConfig) (t : String) (b : Bool) :
    (buildInitialInvite c t b).headers.all (·.name != "Require") = true := by
  have h1 : (acceptHeaders c).all (·.name != "Require") = true := by
    simp [acceptHeaders, hdr]
  have h2 : (supportedHeaders c).all (·.name != "Require") = true := by
    unfold supportedHeaders
    split <;> split <;> simp [hdr]
  have h3 : (earlyMediaHeaders c).all (·.name != "Require") = true := by
    unfold earlyMediaHeaders
    split <;> simp [hdr]
  have h4 : (sessionExpiresHeader c b).all (·.name != "Require") = true := by
    unfold sessionExpiresHeader
    split
    · split <;> simp
    · rfl
  simp only [buildInitialInvite, List.all_append, h1, h2, h3, h4, Bool.true_and]
  rfl

#guard answerSessionExpires { localInterval := some 1800 } none (some 2400) = (2400, "uas")
#guard reliable18x (Reliable18x.mk true false true false false [⟨false, none⟩] none)
  = some false

end FiveGLean.TS24229
