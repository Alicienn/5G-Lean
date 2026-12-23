/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29212.Avp

/-!
# TS 29.273: the 3GPP AAA Diameter interfaces (common part)

Applications, commands, result codes (clause 10), session handling, the protocol extensions of
each reference point, redirection and the stateful AAA proxy. Numeric values of the Diameter base
protocol come from IETF RFC 6733 and RFC 5778.
-/

namespace FiveGLean.TS29273

open FiveGLean.Spec FiveGLean.TS29212

/-! ## Reference points and applications -/

/-- The reference points of this specification. -/
inductive Iface where
  | swa | sta | swd | swm | swx | s6b | eir
  deriving DecidableEq, Repr

/-- The Diameter Application-Id of each reference point; SWd carries the application of the
interface it proxies. -/
def Iface.appId : Iface → Option Nat
  | .swa => some 16777250
  | .sta => some 16777250
  | .swm => some 16777264
  | .swx => some 16777265
  | .s6b => some 16777272
  | .eir => some 16777252
  | .swd => none

/-- SWa uses the same Diameter application as STa, which is also used by the session
termination commands. -/
@[req "REQ-29273-4.2.1-001" "REQ-29273-5.1.2.2.1-001"]
theorem swa_sta_appId : Iface.swa.appId = Iface.sta.appId ∧ Iface.sta.appId = some 16777250 :=
  ⟨rfl, rfl⟩

/-- SWx and SWm are Diameter applications with their own identifiers. -/
@[req "REQ-29273-8.2.1-001" "REQ-29273-8.2.1-002" "REQ-29273-7.2.1-007"]
theorem swx_swm_appId : Iface.swx.appId = some 16777265 ∧ Iface.swm.appId = some 16777264 :=
  ⟨rfl, rfl⟩

/-- The interfaces with their own application identifier have pairwise different ones. -/
theorem appId_injective (a b : Iface) (h : a.appId = b.appId) (ha : a ≠ .swa) (hb : b ≠ .swa) :
    a = b := by
  revert h ha hb
  cases a <;> cases b <;> decide

/-- The documents each reference point is built on, in addition to RFC 6733. -/
def Iface.extensions : Iface → List String
  | .sta => ["RFC 6733", "RFC 4005", "RFC 4072", "RFC 5779", "RFC 5447"]
  | .swm => ["RFC 6733", "RFC 4005", "RFC 4072", "RFC 5779", "RFC 5447"]
  | .swd => ["RFC 6733", "RFC 4005", "RFC 4072", "RFC 5779", "RFC 5447"]
  | .swa => ["RFC 6733", "RFC 4005", "RFC 4072", "RFC 5779", "RFC 5447"]
  | .s6b => ["RFC 6733", "RFC 4005", "RFC 5779", "RFC 5777", "RFC 5778"]
  | .swx => ["RFC 6733"]
  | .eir => ["RFC 6733"]

/-- STa: Diameter base, NASREQ, EAP, the PMIPv6 MAG/LMA extensions and the MIPv6 extensions. -/
@[req "REQ-29273-5.2.1-001" "REQ-29273-5.2.1-002" "REQ-29273-5.2.1-003" "REQ-29273-5.2.1-004"]
theorem sta_extensions : "RFC 6733" ∈ Iface.sta.extensions ∧ "RFC 4005" ∈ Iface.sta.extensions ∧
    "RFC 4072" ∈ Iface.sta.extensions ∧ "RFC 5779" ∈ Iface.sta.extensions := by decide

@[req "REQ-29273-5.2.1-005" "REQ-29273-5.2.1-006"]
theorem sta_mag_aaa : "RFC 5447" ∈ Iface.sta.extensions ∧ "RFC 5779" ∈ Iface.sta.extensions := by
  decide

@[req "REQ-29273-7.2.1-001" "REQ-29273-7.2.1-002" "REQ-29273-7.2.1-003" "REQ-29273-7.2.1-004"]
theorem swm_extensions : "RFC 6733" ∈ Iface.swm.extensions ∧ "RFC 4005" ∈ Iface.swm.extensions ∧
    "RFC 4072" ∈ Iface.swm.extensions ∧ "RFC 5779" ∈ Iface.swm.extensions := by decide

@[req "REQ-29273-7.2.1-005" "REQ-29273-7.2.1-006"]
theorem swm_mag_aaa : "RFC 5447" ∈ Iface.swm.extensions ∧ "RFC 5779" ∈ Iface.swm.extensions := by
  decide

@[req "REQ-29273-6.2.1-001" "REQ-29273-6.2.1-002" "REQ-29273-6.2.1-003" "REQ-29273-6.2.1-004"]
theorem swd_extensions : "RFC 6733" ∈ Iface.swd.extensions ∧ "RFC 4005" ∈ Iface.swd.extensions ∧
    "RFC 4072" ∈ Iface.swd.extensions ∧ "RFC 5779" ∈ Iface.swd.extensions := by decide

@[req "REQ-29273-6.2.1-005"]
theorem swd_mip6 : "RFC 5447" ∈ Iface.swd.extensions := by decide

@[req "REQ-29273-9.2.1-001" "REQ-29273-9.2.1-002" "REQ-29273-9.2.1-003" "REQ-29273-9.2.1-004"]
theorem s6b_extensions : "RFC 6733" ∈ Iface.s6b.extensions ∧ "RFC 4005" ∈ Iface.s6b.extensions ∧
    "RFC 5779" ∈ Iface.s6b.extensions ∧ "RFC 5777" ∈ Iface.s6b.extensions := by decide

/-- The mobility protocol in use on the access side of the PDN GW. -/
inductive S6bMobility where
  | pmipOrGtp | dsmip | mip4
  deriving DecidableEq, Repr

/-- How the PDN GW talks to the AAA infrastructure for a mobility protocol. -/
def s6bProfile : S6bMobility → String
  | .pmipOrGtp => "RFC 5779 (LMA to AAA)"
  | .dsmip => "RFC 5778 (HA) with the behaviour of TS 33.402"
  | .mip4 => "RFC 4005"

/-- With PMIPv6 or GTPv2 the LMA-to-AAA functionality updates the PDN GW identity and protocol;
with the S2c reference point the PDN GW acts as the home agent of RFC 5778 and follows
TS 33.402. -/
@[req "REQ-29273-9.2.1-005" "REQ-29273-9.2.1-006"]
theorem s6bProfile_values : s6bProfile .pmipOrGtp = "RFC 5779 (LMA to AAA)" ∧
    s6bProfile .dsmip = "RFC 5778 (HA) with the behaviour of TS 33.402" := ⟨rfl, rfl⟩

/-- The 3GPP AAA Server/Proxy to EIR reference point reuses the S13 application, an IETF vendor
specific application of the vendor 3GPP. -/
@[req "REQ-29273-11.2.1-001" "REQ-29273-11.2.1-002"]
theorem eir_application : Iface.eir.appId = some 16777252 ∧ vendor3gpp = 10415 := ⟨rfl, rfl⟩

/-! ## Commands -/

/-- The Diameter commands used by these applications. -/
inductive Cmd where
  | der | aar | str | asr | rar | mar | sar | rtr | ppr | ecr
  deriving DecidableEq, Repr

/-- Command-Code values (request and answer share the code; the R bit tells them apart). -/
def Cmd.code : Cmd → Nat
  | .der => 268 | .aar => 265 | .str => 275 | .asr => 274 | .rar => 258 | .mar => 303
  | .sar => 301 | .rtr => 304 | .ppr => 305 | .ecr => 324

theorem Cmd.code_injective (a b : Cmd) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The nodes that exchange these messages. -/
inductive Node where
  | ue | access | twan | epdg | pgw | aaaProxy | aaaServer | hss | eirNode
  deriving DecidableEq, Repr

/-- A command header on a reference point. -/
structure Header where
  cmd : Cmd
  request : Bool
  sender : Node
  receiver : Node
  deriving DecidableEq, Repr

/-- The answer to a request swaps the ends and clears the R bit. -/
def Header.answer (h : Header) : Header :=
  { h with request := false, sender := h.receiver, receiver := h.sender }

theorem Header.answer_cmd (h : Header) : h.answer.cmd.code = h.cmd.code := rfl

/-! ## Result codes (clause 10) -/

/-- Where a result value is carried. -/
inductive Family where
  | base | experimental
  deriving DecidableEq, Repr

/-- The result values used in these interfaces. -/
inductive Result where
  | success | multiRoundAuth | redirect | unknownSessionId | authorizationRejected
  | invalidAvpValue | unableToComply | unableToDeliver | successRelocateHa
  | userUnknown | identityNotRegistered | roamingNotAllowed | identityAlreadyRegistered
  | noNon3gppSubscription | noApnSubscription | ratTypeNotAllowed | lateOverlapping
  | timedOutRequest | illegalEquipment | trustedNotAllowed | untrustedNotAllowed
  deriving DecidableEq, Repr

/-- The numeric value. -/
def Result.code : Result → Nat
  | .success => 2001 | .multiRoundAuth => 1001 | .redirect => 3006 | .unknownSessionId => 5002
  | .authorizationRejected => 5003 | .invalidAvpValue => 5004 | .unableToComply => 5012
  | .unableToDeliver => 3002 | .successRelocateHa => 2009
  | .userUnknown => 5001 | .identityNotRegistered => 5003 | .roamingNotAllowed => 5004
  | .identityAlreadyRegistered => 5005 | .noNon3gppSubscription => 5450
  | .noApnSubscription => 5451 | .ratTypeNotAllowed => 5452 | .lateOverlapping => 5453
  | .timedOutRequest => 5454 | .illegalEquipment => 5554 | .trustedNotAllowed => 5455
  | .untrustedNotAllowed => 5456

/-- Values defined by 3GPP are carried as Experimental-Result, those of the base protocol as
Result-Code. -/
def Result.family : Result → Family
  | .success | .multiRoundAuth | .redirect | .unknownSessionId | .authorizationRejected
  | .invalidAvpValue | .unableToComply | .unableToDeliver | .successRelocateHa => .base
  | _ => .experimental

/-- Success, permanent and transient categories. -/
def Result.permanent (r : Result) : Bool := 5000 ≤ r.code && r.code < 6000

def Result.transient (r : Result) : Bool := 4000 ≤ r.code && r.code < 5000

def Result.isSuccess (r : Result) : Bool := 2000 ≤ r.code && r.code < 3000

/-- Every 3GPP value of this specification is a permanent failure. -/
theorem experimental_permanent (r : Result) (h : r.family = .experimental) :
    r.permanent = true := by
  cases r <;> first | rfl | exact absurd h (by decide)

/-- The result part of an answer: at most one of the two AVPs, as a conforming sender builds
it. -/
structure ResultAvps where
  resultCode : Option Nat
  /-- Vendor-Id and Experimental-Result-Code of the grouped Experimental-Result AVP. -/
  experimental : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The AVPs an answer carries for a result. -/
def Result.avps (r : Result) : ResultAvps :=
  match r.family with
  | .base => ⟨some r.code, none⟩
  | .experimental => ⟨none, some (vendor3gpp, r.code)⟩

/-- A base result goes in Result-Code, a 3GPP one in Experimental-Result with the 3GPP
Vendor-Id. -/
theorem Result.avps_by_family (r : Result) :
    (r.family = .base → r.avps = ⟨some r.code, none⟩) ∧
      (r.family = .experimental → r.avps = ⟨none, some (vendor3gpp, r.code)⟩) := by
  constructor <;> intro h <;> simp [Result.avps, h]

/-- Exactly one of Result-Code and Experimental-Result is present. -/
theorem avps_exactly_one (r : Result) :
    r.avps.resultCode.isSome = !r.avps.experimental.isSome := by
  cases r <;> rfl

/-- Result codes of clause 10 are supported by every implementation. -/
def supportedResults : List Result :=
  [.success, .multiRoundAuth, .redirect, .unknownSessionId, .authorizationRejected,
    .invalidAvpValue, .unableToComply, .unableToDeliver, .successRelocateHa, .userUnknown,
    .identityNotRegistered, .roamingNotAllowed, .identityAlreadyRegistered,
    .noNon3gppSubscription, .noApnSubscription, .ratTypeNotAllowed, .lateOverlapping,
    .timedOutRequest, .illegalEquipment, .trustedNotAllowed, .untrustedNotAllowed]

/-- Clause 10.1. -/
@[req "REQ-29273-10.1-001"]
theorem supported_all (r : Result) : r ∈ supportedResults := by
  cases r <;> decide

/-- A success result completes the request successfully; the base protocol values apply. -/
@[req "REQ-29273-10.2-001" "REQ-29273-10.2-002"]
theorem success_category : Result.success.isSuccess = true ∧
    Result.success.avps.resultCode = some 2001 := ⟨rfl, rfl⟩

/-- A permanent failure must not be retried. -/
def mayRetry (r : Result) : Bool := r.transient

@[req "REQ-29273-10.3.1-001" "REQ-29273-10.3.1-002"]
theorem permanent_no_retry (r : Result) (h : r.permanent = true) : mayRetry r = false := by
  cases r <;> first | rfl | exact absurd h (by decide)

/-- A 3GPP value is inside Experimental-Result and Result-Code is then absent. -/
@[req "REQ-29273-10.3.1-003" "REQ-29273-10.4.1-003"]
theorem experimental_encoding (r : Result) (h : r.family = .experimental) :
    r.avps.resultCode = none ∧ r.avps.experimental = some (10415, r.code) := by
  cases r <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

/-- Transient failures may be retried, and the base protocol values apply. -/
@[req "REQ-29273-10.4.1-001"]
theorem transient_retry (r : Result) : mayRetry r = r.transient := rfl

/-- The node that originates a 3GPP result, per the sub-clauses of 10.3. -/
def Result.originator : Result → List Node
  | .userUnknown | .identityNotRegistered | .roamingNotAllowed | .identityAlreadyRegistered
  | .noNon3gppSubscription | .ratTypeNotAllowed | .trustedNotAllowed
  | .untrustedNotAllowed => [.hss]
  | .noApnSubscription | .lateOverlapping | .timedOutRequest => [.aaaServer]
  | .illegalEquipment => [.aaaServer, .aaaProxy]
  | _ => []

@[req "REQ-29273-10.3.2-001" "REQ-29273-10.3.3-001" "REQ-29273-10.3.4-001" "REQ-29273-10.3.5-001"]
theorem hss_values_1 : Result.userUnknown.originator = [.hss] ∧
    Result.identityNotRegistered.originator = [.hss] ∧
    Result.roamingNotAllowed.originator = [.hss] ∧
    Result.identityAlreadyRegistered.originator = [.hss] := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-10.3.6-001" "REQ-29273-10.3.8-001" "REQ-29273-10.3.12-001" "REQ-29273-10.3.13-001"]
theorem hss_values_2 : Result.noNon3gppSubscription.originator = [.hss] ∧
    Result.ratTypeNotAllowed.originator = [.hss] ∧ Result.trustedNotAllowed.code = 5455 ∧
    Result.untrustedNotAllowed.code = 5456 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-10.3.7-001" "REQ-29273-10.3.9-001" "REQ-29273-10.3.10-001" "REQ-29273-10.3.11-001"]
theorem aaa_values : Result.noApnSubscription.originator = [.aaaServer] ∧
    Result.lateOverlapping.code = 5453 ∧ Result.timedOutRequest.code = 5454 ∧
    Result.illegalEquipment.originator = [.aaaServer, .aaaProxy] := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Session handling -/

/-- The value of Auth-Session-State NO_STATE_MAINTAINED (RFC 6733). -/
def noStateMaintained : Nat := 1

/-- The value STATE_MAINTAINED (RFC 6733). -/
def stateMaintained : Nat := 0

/-- What a session of a reference point keeps and carries. -/
structure SessionRules where
  keepsState : Bool
  /-- Auth-Session-State in requests and answers, absent when state is kept. -/
  authSessionState : Option Nat
  lifetimeAvps : Bool
  /-- The same Session-Id is used for the whole lifetime of the session. -/
  stableSessionId : Bool
  deriving DecidableEq, Repr

/-- Session handling of clauses 5.2.4, 7.2.4, 8.2.4, 9.2.4 and 11.2.4 (the EIR sessions follow
TS 29.272 clause 7.1.4). -/
def Iface.session : Iface → SessionRules
  | .swa | .sta | .swm | .s6b | .swd => ⟨true, none, true, true⟩
  | .swx | .eir => ⟨false, some noStateMaintained, false, false⟩

/-- The STa sessions keep state, use one Session-Id and omit Auth-Session-State. -/
@[req "REQ-29273-5.2.4-001" "REQ-29273-5.2.4-003"]
theorem sta_session : Iface.sta.session.keepsState = true ∧
    Iface.sta.session.stableSessionId = true ∧ Iface.sta.session.authSessionState = none :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-7.2.4-001" "REQ-29273-7.2.4-003"]
theorem swm_session : Iface.swm.session.keepsState = true ∧
    Iface.swm.session.stableSessionId = true ∧ Iface.swm.session.authSessionState = none :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-9.2.4-001" "REQ-29273-9.2.4-004"]
theorem s6b_session : Iface.s6b.session.keepsState = true ∧
    Iface.s6b.session.stableSessionId = true ∧ Iface.s6b.session.authSessionState = none :=
  ⟨rfl, rfl, rfl⟩

/-- SWx keeps no state: NO_STATE_MAINTAINED, no lifetime AVP, no session termination. -/
@[req "REQ-29273-8.2.4-001" "REQ-29273-8.2.4-002" "REQ-29273-8.2.4-004"]
theorem swx_session : Iface.swx.session.keepsState = false ∧
    Iface.swx.session.authSessionState = some 1 ∧ Iface.swx.session.lifetimeAvps = false :=
  ⟨rfl, rfl, rfl⟩

/-- The session termination requests a client may send on a reference point: none without
session state. -/
def Iface.sendsStr (i : Iface) : Bool := i.session.keepsState

@[req "REQ-29273-8.2.4-003"]
theorem swx_no_str : Iface.swx.sendsStr = false := rfl

/-- The EIR sessions are handled like those between MME and EIR. -/
@[req "REQ-29273-11.2.4-001"]
theorem eir_session : Iface.eir.session = Iface.swx.session := rfl

/-! ### Identity of a session -/

/-- A session identifies a user; on S6b also the APN (one PDN connection). -/
structure SessionKey where
  sessionId : Nat
  user : String
  apn : Option String := none
  deriving DecidableEq, Repr

/-- Two keys of an interface denote the same session. -/
def sameSession (a b : SessionKey) : Bool := a.sessionId == b.sessionId

/-- A table of sessions keyed by Session-Id. -/
def openSession (tbl : List SessionKey) (k : SessionKey) : List SessionKey :=
  if tbl.any (sameSession k) then tbl else k :: tbl

/-- A Diameter session identifies one user (and on STa/SWm). -/
@[req "REQ-29273-5.2.4-002" "REQ-29273-7.2.4-002"]
theorem open_fresh (tbl : List SessionKey) (k : SessionKey)
    (h : tbl.any (sameSession k) = false) : openSession tbl k = k :: tbl := by
  simp [openSession, h]

theorem open_existing (tbl : List SessionKey) (k : SessionKey)
    (h : tbl.any (sameSession k) = true) : openSession tbl k = tbl := by
  simp [openSession, h]

/-- An S6b session stands for one PDN connection of a user and an APN while it is alive; it is
terminated on disconnection and on handover to 3GPP access. -/
inductive PdnEvent where
  | disconnected | movedTo3gpp | movedBetweenNon3gpp
  deriving DecidableEq, Repr

def s6bTerminates : PdnEvent → Bool
  | .disconnected | .movedTo3gpp => true
  | .movedBetweenNon3gpp => false

@[req "REQ-29273-9.2.4-002" "REQ-29273-9.2.4-003"]
theorem s6b_terminates_iff (e : PdnEvent) :
    s6bTerminates e = true ↔ e = .disconnected ∨ e = .movedTo3gpp := by
  cases e <;> simp [s6bTerminates]

/-! ## Redirection to the serving 3GPP AAA Server -/

/-- An answer that redirects. -/
structure RedirectAnswer where
  result : Result
  redirectHosts : List String
  deriving DecidableEq, Repr

/-- The answer of an AAA Server when another server is registered for the user. -/
def redirectAnswer (serving : String) : RedirectAnswer := ⟨.redirect, ["aaa://" ++ serving]⟩

/-- A redirect answer exists exactly for the redirect result, and carries the Diameter URI of
the server currently serving the user. -/
@[req "REQ-29273-4.1.2.1.1-034" "REQ-29273-4.1.2.1.1-035"]
theorem redirect_uri (s : String) : (redirectAnswer s).result = .redirect ∧
    (redirectAnswer s).redirectHosts = ["aaa://" ++ s] := ⟨rfl, rfl⟩

@[req "REQ-29273-5.1.2.1.1-111" "REQ-29273-5.1.2.1.1-112" "REQ-29273-5.1.2.1.1-113"]
theorem redirect_uri_sta (s : String) : (redirectAnswer s).result.code = 3006 ∧
    (redirectAnswer s).redirectHosts.length = 1 := ⟨rfl, rfl⟩

/-- The receiver of a redirect tries the hosts of the ordered list, one after the other, until
one answers successfully (base protocol, RFC 6733). -/
def tryHosts (ok : String → Bool) (hosts : List String) : Option String := hosts.find? ok

/-- The chosen host answered and every host before it in the list failed. -/
@[req "REQ-29273-4.1.2.1.1-036" "REQ-29273-4.1.2.1.1-038"
  "REQ-29273-4.1.2.1.1-039" "REQ-29273-4.1.2.1.1-040"]
theorem tryHosts_first (ok : String → Bool) (hs : List String) (h : String)
    (e : tryHosts ok hs = some h) :
    ok h = true ∧ ∃ pre post, hs = pre ++ h :: post ∧ ∀ x ∈ pre, ok x = false := by
  obtain ⟨hp, as, bs, rfl, hf⟩ := List.find?_eq_some_iff_append.mp e
  exact ⟨hp, as, bs, rfl, fun x hx => by simpa using hf x hx⟩

/-- Every host is tried before giving up. -/
@[req "REQ-29273-4.1.2.1.1-037" "REQ-29273-5.1.2.1.1-114" "REQ-29273-5.1.2.1.1-115"]
theorem tryHosts_none (ok : String → Bool) (hs : List String) :
    tryHosts ok hs = none ↔ ∀ x ∈ hs, ok x = false := by
  simp [tryHosts, List.find?_eq_none]

/-- The same information element applies on SWm and S6b. -/
@[req "REQ-29273-5.1.2.1.1-116" "REQ-29273-5.1.2.1.1-117"]
theorem tryHosts_exhausted (ok : String → Bool) (hosts : List String) :
    tryHosts ok hosts = none ↔ ∀ h ∈ hosts, ok h = false := by
  simp [tryHosts]

@[req "REQ-29273-7.1.2.1.1-057" "REQ-29273-7.1.2.1.1-058"
  "REQ-29273-7.1.2.1.1-059" "REQ-29273-7.1.2.1.1-060"]
theorem redirect_uri_swm (s : String) (ok : String → Bool)
    (h : ok ("aaa://" ++ s) = true) :
    tryHosts ok (redirectAnswer s).redirectHosts = some ("aaa://" ++ s) := by
  simp [tryHosts, redirectAnswer, h]

@[req "REQ-29273-9.1.2.1.1-055" "REQ-29273-9.1.2.1.1-056"]
theorem redirect_swm_s6b (s : String) : (redirectAnswer s).redirectHosts.length = 1 ∧
    (redirectAnswer s).result = .redirect := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.1.1-057" "REQ-29273-9.1.2.1.1-058"
  "REQ-29273-9.1.2.1.1-059" "REQ-29273-9.1.2.1.1-060"]
theorem redirect_s6b (s : String) (ok : String → Bool) (h : ok ("aaa://" ++ s) = false) :
    tryHosts ok (redirectAnswer s).redirectHosts = none := by
  simp [tryHosts, redirectAnswer, h]

@[req "REQ-29273-9.1.2.2.1-041" "REQ-29273-9.1.2.2.1-042"]
theorem redirect_s6b_auth (s : String) : (redirectAnswer s).redirectHosts.length = 1 := rfl

@[req "REQ-29273-9.1.2.2.1-044" "REQ-29273-9.1.2.2.1-045"
  "REQ-29273-9.1.2.2.1-046" "REQ-29273-9.1.2.2.1-047"]
theorem redirect_s6b_auth_first (s : String) (ok : String → Bool)
    (h : ok ("aaa://" ++ s) = true) :
    tryHosts ok (redirectAnswer s).redirectHosts = some ("aaa://" ++ s) :=
  redirect_uri_swm s ok h

@[req "REQ-29273-9.1.2.6.1-030" "REQ-29273-9.1.2.6.1-031"]
theorem redirect_mip4 (s : String) : (redirectAnswer s).result = .redirect ∧
    (redirectAnswer s).redirectHosts = ["aaa://" ++ s] := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.6.1-034" "REQ-29273-9.1.2.6.1-035" "REQ-29273-9.1.2.6.1-036"]
theorem redirect_mip4_order (ok : String → Bool) (hs : List String) :
    tryHosts ok hs = none ↔ ∀ x ∈ hs, ok x = false := tryHosts_none ok hs

/-! ## The stateful 3GPP AAA Proxy and session termination commands -/

/-- A node releases the local resources of a session only on a successful answer. -/
def releasesOnResult (r : Result) : Bool := r == .success

/-- State of a stateful proxy: the authentication or authorization state it records. -/
structure ProxyState where
  sessions : List (Nat × String) := []
  deriving DecidableEq, Repr

/-- Record the state of a connection after a successful exchange. -/
def ProxyState.record (p : ProxyState) (sid : Nat) (what : String) (r : Result) : ProxyState :=
  if r = .success then { sessions := (sid, what) :: p.sessions.filter (·.1 ≠ sid) } else p

/-- Release the session if the answer is successful. -/
def ProxyState.release (p : ProxyState) (sid : Nat) (r : Result) : ProxyState :=
  if releasesOnResult r then { sessions := p.sessions.filter (·.1 ≠ sid) } else p

/-- The recorded state of a session. -/
def ProxyState.lookup (p : ProxyState) (sid : Nat) : Option String :=
  (p.sessions.find? (·.1 == sid)).map (·.2)

theorem record_lookup (p : ProxyState) (sid : Nat) (w : String) :
    (p.record sid w .success).lookup sid = some w := by
  simp [ProxyState.record, ProxyState.lookup]

theorem release_fail (p : ProxyState) (sid : Nat) (r : Result) (h : r ≠ .success) :
    p.release sid r = p := by
  simp [ProxyState.release, releasesOnResult, h]

theorem release_success (p : ProxyState) (sid : Nat) :
    (p.release sid .success).lookup sid = none := by
  unfold ProxyState.lookup
  simp only [ProxyState.release, releasesOnResult, beq_self_eq_true, ite_true,
    Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-- Where a proxy sends a message it received from an end. -/
def proxyRoute (from_ : Node) (accessNode : Node) : Node :=
  if from_ = .aaaServer then accessNode else .aaaServer

theorem route_to_server (a : Node) (h : a ≠ .aaaServer) : proxyRoute a a = .aaaServer := by
  simp [proxyRoute, h]

theorem route_to_access (a : Node) : proxyRoute .aaaServer a = a := by simp [proxyRoute]

/-- The Auth-Session-State AVP of an ASR: the server either omits it or states
STATE_MAINTAINED when it wants an STR, and states NO_STATE_MAINTAINED otherwise. -/
def asrAuthSessionState (needsStr explicit : Bool) : Option Nat :=
  if needsStr then (if explicit then some stateMaintained else none) else some noStateMaintained

/-- An STR is expected unless the ASR said NO_STATE_MAINTAINED. -/
def strExpected (s : Option Nat) : Bool := s != some noStateMaintained

theorem strExpected_asr (n e : Bool) : strExpected (asrAuthSessionState n e) = n := by
  cases n <;> cases e <;> rfl

/-- The proxy overrides the value only when it needs an STR and the server does not. -/
def proxyAsrState (proxyNeedsStr : Bool) (fromServer : Option Nat) : Option Nat :=
  if proxyNeedsStr && !strExpected fromServer then some stateMaintained else fromServer

@[req "REQ-29273-7.1.2.4.3-004"]
theorem proxy_override_iff (p : Bool) (s : Option Nat) (h : proxyAsrState p s ≠ s) :
    p = true ∧ strExpected s = false := by
  unfold proxyAsrState at h
  split at h
  · next c => simpa using c
  · exact absurd rfl h

/-- Outcome of the STR at the proxy: absorbed and answered with success when the proxy
overrode, forwarded to the server otherwise. -/
structure StrAtProxy where
  forwarded : Bool
  localAnswer : Option Result
  deriving DecidableEq, Repr

def proxyOnStr (overrode : Bool) : StrAtProxy :=
  if overrode then ⟨false, some .success⟩ else ⟨true, none⟩

theorem proxy_str_overridden : (proxyOnStr true).forwarded = false ∧
    (proxyOnStr true).localAnswer = some .success := ⟨rfl, rfl⟩

/-! ### Proxy requirements per reference point -/

@[req "REQ-29273-5.1.2.2.3-001" "REQ-29273-5.1.2.2.3-005"
  "REQ-29273-5.1.2.2.3-006" "REQ-29273-5.1.2.2.3-007"]
theorem sta_proxy_asr (a : Node) :
    proxyRoute .aaaServer a = a ∧ releasesOnResult .success = true := ⟨route_to_access a, rfl⟩

@[req "REQ-29273-5.1.2.2.3-002" "REQ-29273-5.1.2.2.3-003" "REQ-29273-5.1.2.2.3-004"]
theorem sta_proxy_state (p : Bool) (s : Option Nat) (h : proxyAsrState p s ≠ s) :
    p = true ∧ strExpected s = false ∧ (proxyOnStr true).forwarded = false :=
  ⟨(proxy_override_iff p s h).1, (proxy_override_iff p s h).2, rfl⟩

@[req "REQ-29273-5.1.2.4.3-001" "REQ-29273-5.1.2.4.3-002" "REQ-29273-5.1.2.4.3-003"]
theorem sta_proxy_str (r : Result) :
    proxyRoute .twan .twan = .aaaServer ∧ proxyRoute .aaaServer .twan = .twan ∧
      (releasesOnResult r = true ↔ r = .success) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [releasesOnResult]

@[req "REQ-29273-7.1.2.3.3-001" "REQ-29273-7.1.2.3.3-002" "REQ-29273-7.1.2.3.3-003"]
theorem swm_proxy_str (p : ProxyState) (sid : Nat) (r : Result) (h : r ≠ .success) :
    proxyRoute .epdg .epdg = .aaaServer ∧ p.release sid r = p :=
  ⟨rfl, release_fail p sid r h⟩

@[req "REQ-29273-7.1.2.4.3-001" "REQ-29273-7.1.2.4.3-005"
  "REQ-29273-7.1.2.4.3-006" "REQ-29273-7.1.2.4.3-007"]
theorem swm_proxy_asr (p : ProxyState) (sid : Nat) :
    proxyRoute .aaaServer .epdg = .epdg ∧ (p.release sid .success).lookup sid = none :=
  ⟨rfl, release_success p sid⟩

@[req "REQ-29273-7.1.2.4.3-002" "REQ-29273-7.1.2.4.3-003"]
theorem swm_proxy_override :
    proxyAsrState true (some noStateMaintained) = some stateMaintained ∧
      (proxyOnStr true).forwarded = false ∧ (proxyOnStr true).localAnswer = some .success :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-9.1.2.3.4-001" "REQ-29273-9.1.2.3.4-002" "REQ-29273-9.1.2.3.4-003"]
theorem s6b_proxy_str (p : ProxyState) (sid : Nat) (r : Result) (h : r ≠ .success) :
    proxyRoute .pgw .pgw = .aaaServer ∧ p.release sid r = p := ⟨rfl, release_fail p sid r h⟩

@[req "REQ-29273-9.1.2.4.4-001" "REQ-29273-9.1.2.4.4-002" "REQ-29273-9.1.2.4.4-006"]
theorem s6b_proxy_asr (p : ProxyState) (sid : Nat) :
    proxyRoute .aaaServer .pgw = .pgw ∧ (p.release sid .success).lookup sid = none :=
  ⟨rfl, release_success p sid⟩

@[req "REQ-29273-9.1.2.4.4-003" "REQ-29273-9.1.2.4.4-004" "REQ-29273-9.1.2.4.4-005"]
theorem s6b_proxy_override (s : Option Nat) (h : proxyAsrState true s ≠ s) :
    strExpected s = false ∧ (proxyOnStr true).forwarded = false :=
  ⟨(proxy_override_iff true s h).2, rfl⟩

@[req "REQ-29273-9.1.2.4.4-007" "REQ-29273-9.1.2.4.4-008"]
theorem s6b_proxy_routes : proxyRoute .pgw .pgw = .aaaServer ∧
    proxyRoute .aaaServer .pgw = .pgw := ⟨rfl, rfl⟩

/-! ## Abort-Session on the server side -/

/-- The ASR/ASA/STR/STA exchange initiated by the AAA Server. -/
structure AbortRequest where
  sessionId : Nat
  user : String
  needsStr : Bool
  deriving DecidableEq, Repr

/-- The node answering an ASR: success if the session is its own, otherwise unknown. -/
def abortAnswer (sessions : List SessionKey) (r : AbortRequest) : Result :=
  if sessions.any (fun s => s.sessionId == r.sessionId && s.user == r.user) then .success
  else .unknownSessionId

theorem abortAnswer_success_iff (l : List SessionKey) (r : AbortRequest) :
    abortAnswer l r = .success ↔ ∃ s ∈ l, s.sessionId = r.sessionId ∧ s.user = r.user := by
  unfold abortAnswer
  split
  · next h =>
    simp only [true_iff]
    simpa using h
  · next h =>
    simp only [reduceCtorEq, false_iff]
    simpa using h

/-- The Termination-Cause of an STR that answers an ASR. -/
def terminationAdministrative : Nat := 4

/-- What the node sends after an ASR: nothing more if no STR is required, otherwise an STR with
Termination-Cause DIAMETER_ADMINISTRATIVE. -/
def strAfterAbort (r : AbortRequest) (answer : Result) : Option Nat :=
  if r.needsStr && answer == .success then some terminationAdministrative else none

theorem strAfterAbort_iff (r : AbortRequest) (a : Result) :
    strAfterAbort r a = some 4 ↔ r.needsStr = true ∧ a = .success := by
  simp [strAfterAbort, terminationAdministrative]

end FiveGLean.TS29273
