/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Avp
import FiveGLean.TS29272.Flags

/-!
# TS 29.272 clauses 7.1, 7.2.2, 7.4 and 8: the Diameter applications

Application identifiers, command codes, the implicit session model, routing, application
advertising, the result codes and the resolution of a user identity to an HSS. The AVP codec is
the one of TS 29.212 (same 3GPP vendor specific header).
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec FiveGLean.TS29212

/-! ## Applications and commands -/

/-- The three Diameter applications of this specification. -/
inductive App where | s6a | s13 | s7a
  deriving DecidableEq, Repr

/-- The vendor of the applications and of their AVPs: 3GPP. -/
@[req "REQ-29272-7.1.8-001" "REQ-29272-7.1.8-002" "REQ-29272-7.1.8-003"]
def appVendor (_ : App) : Nat := vendor3gpp

/-- The Application-ID field of each application. -/
@[req "REQ-29272-7.2.2-004" "REQ-29272-7.2.2-005" "REQ-29272-7.2.2-006"]
def App.id : App → Nat | .s6a => 16777251 | .s13 => 16777252 | .s7a => 16777308

theorem App.id_injective (a b : App) (h : a.id = b.id) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The commands of clause 7.2. -/
inductive Command where
  | updateLocation | cancelLocation | authenticationInfo | insertData | deleteData | purgeUe
  | reset | notify | meIdentityCheck | updateVcsg | cancelVcsg
  deriving DecidableEq, Repr

/-- Command-Code of each command (request and answer share it; the R bit tells them apart). -/
def Command.code : Command → Nat
  | .updateLocation => 316 | .cancelLocation => 317 | .authenticationInfo => 318
  | .insertData => 319 | .deleteData => 320 | .purgeUe => 321 | .reset => 322 | .notify => 323
  | .meIdentityCheck => 324 | .updateVcsg => 8388638 | .cancelVcsg => 8388642

/-- Command codes are pairwise distinct, so a code and an R bit identify a message. -/
theorem Command.code_injective (a b : Command) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The Diameter header fields that select a message. -/
structure Header where
  command : Command
  app : App
  request : Bool
  /-- The P bit: every command here is proxiable. -/
  proxiable : Bool := true
  deriving DecidableEq, Repr

/-- The answer to a request: same command and application, R bit cleared. -/
def Header.answer (h : Header) : Header := { h with request := false }

theorem Header.answer_code (h : Header) : h.answer.command.code = h.command.code := rfl

/-- The Vendor-Specific-Application-Id AVP is not included in any command of these applications
and is ignored, never used for routing, when received. -/
@[req "REQ-29272-7.1.6-009" "REQ-29272-7.2.2-002" "REQ-29272-7.2.2-003"]
def vendorSpecificAppIdIncluded : Bool := false

/-- Routing information of a received message; the Vendor-Specific-Application-Id is not part
of it. -/
structure RoutingInfo where
  destinationHost : Option String
  destinationRealm : String
  vendorSpecificAppId : Option Nat
  deriving Repr

/-- The routing key used by a receiver. -/
def RoutingInfo.key (r : RoutingInfo) : Option String × String :=
  (r.destinationHost, r.destinationRealm)

theorem routing_ignores_vsai (r : RoutingInfo) (v : Option Nat) :
    ({ r with vendorSpecificAppId := v } : RoutingInfo).key = r.key := rfl

/-- An AVP not specified here follows the guidelines of IETF RFC 6733, and the base protocol
applies, error and unrecognised information handling included, except where modified. -/
@[req "REQ-29272-7.1.1-001" "REQ-29272-7.1.1-002" "REQ-29272-7.2.2-001"]
def baseProtocolApplies (modifiedByThisSpec : Bool) : String :=
  if modifiedByThisSpec then "TS 29.272" else "IETF RFC 6733"

/-- Accounting is not used on S6a, S6d, S13 and S13'. -/
@[req "REQ-29272-7.1.3-001"]
def accountingUsed : App → Bool
  | .s6a | .s13 => false
  | .s7a => true

/-! ## Sessions and transport -/

/-- The Auth-Session-State value used by client and server. -/
def noStateMaintained : Nat := 1

/-- A Diameter session AVP set, as sent in a request or a response. -/
structure SessionAvps where
  authSessionState : Nat := noStateMaintained
  authorizationLifetime : Option Nat := none
  sessionTimeout : Option Nat := none
  deriving DecidableEq, Repr

/-- A conforming message keeps no state: NO_STATE_MAINTAINED, and neither lifetime AVP. -/
@[req "REQ-29272-7.1.4-001" "REQ-29272-7.1.4-003" "REQ-29272-7.1.4-005"]
def SessionAvps.conforming (s : SessionAvps) : Bool :=
  s.authSessionState == noStateMaintained && s.authorizationLifetime.isNone &&
    s.sessionTimeout.isNone

/-- The server keeps no session state and the client sends neither re-authorization nor
session termination requests. -/
@[req "REQ-29272-7.1.4-002" "REQ-29272-7.1.4-004"]
def serverSessionState : List (Command × String) := []

/-- The default AVP set conforms. -/
theorem SessionAvps.default_conforming : SessionAvps.conforming {} = true := rfl

/-- The transport of S6a, S6d, S13, S13', S7a and S7d is SCTP. -/
@[req "REQ-29272-7.1.5-001"]
def transport : App → String := fun _ => "SCTP"

/-! ## Routing (clause 7.1.6) -/

/-- What an MME or SGSN knows about the HSS of a user. -/
structure HssKnowledge where
  host : Option String
  realm : Option String
  imsiRealm : String
  deriving Repr

/-- The Destination-Host and Destination-Realm of a request towards the HSS: both when the node
knows the HSS, the realm alone when only the home domain is known (the message is then routed to
the next Diameter node), and the realm derived from the IMSI (MCC and MNC) when only the user
identity is known. -/
@[req "REQ-29272-7.1.6-001" "REQ-29272-7.1.6-002" "REQ-29272-7.1.6-003"]
def hssDestination (k : HssKnowledge) : Option String × String :=
  match k.host, k.realm with
  | some h, some r => (some h, r)
  | none, some r => (none, r)
  | _, none => (none, k.imsiRealm)

theorem hssDestination_known (h r i : String) :
    hssDestination ⟨some h, some r, i⟩ = (some h, r) := rfl

theorem hssDestination_imsiOnly (i : String) : hssDestination ⟨none, none, i⟩ = (none, i) := rfl

/-- The EIR address is configured in the MME. -/
@[req "REQ-29272-7.1.6-004"]
def eirDestination (configured : String) : String := configured

/-- A request from the HSS names both the destination host and realm. -/
@[req "REQ-29272-7.1.6-005"]
def hssRequestRouting (r : RoutingInfo) : Bool := r.destinationHost.isSome && !r.destinationRealm.isEmpty

/-- Origin-Host of the MME or SGSN may carry the Diameter identity of TS 23.003 clauses
19.4.2.4 and 19.4.2.6; the Origin-Realm of a roaming request should be the realm of the serving
network (clause 19.2). -/
@[req "REQ-29272-7.1.6-006" "REQ-29272-7.1.6-007" "REQ-29272-7.1.6-008"]
def originIdentityClause (n : NodeKind) : String :=
  match n with
  | .mme => "TS 23.003 19.4.2.4"
  | .sgsn => "TS 23.003 19.4.2.6"
  | .combined => "TS 23.003 19.2"

/-! ## Advertising application support (clause 7.1.7) -/

/-- The contents of a Capabilities-Exchange message relevant here. -/
structure CapabilitiesExchange where
  supportedVendorIds : List Nat
  vendorSpecificAuthAppIds : List (Nat × Nat)
  vendorId : Nat
  deriving Repr

/-- The CER or CEA advertising `apps`, sent by a node manufactured by `manufacturer`: each
application is a Vendor-Specific-Application-Id (Vendor-Id 3GPP, Auth-Application-Id),
3GPP is in Supported-Vendor-Id, and the plain Vendor-Id names the manufacturer. -/
@[req "REQ-29272-7.1.7-001" "REQ-29272-7.1.7-002" "REQ-29272-7.1.7-003"]
def capabilities (apps : List App) (manufacturer : Nat) : CapabilitiesExchange :=
  { supportedVendorIds := [vendor3gpp]
    vendorSpecificAuthAppIds := apps.map fun a => (vendor3gpp, a.id)
    vendorId := manufacturer }

/-- Every advertised application carries the 3GPP vendor identifier. -/
theorem capabilities_vendor (apps : List App) (m : Nat) :
    ∀ p ∈ (capabilities apps m).vendorSpecificAuthAppIds, p.1 = 10415 := by
  intro p hp
  simp only [capabilities, List.mem_map] at hp
  obtain ⟨a, _, rfl⟩ := hp
  rfl

/-! ## New functionality (clause 7.1.9) -/

/-- How a new function is introduced: optional when possible, else as a new feature advertised
with Supported-Features; its AVPs have the M bit cleared and are not mandatory in the command
ABNF. -/
structure NewFunction where
  backwardsCompatible : Bool
  announcedAsFeature : Bool
  avpMandatoryBit : Bool
  mandatoryInAbnf : Bool
  deriving DecidableEq, Repr

/-- The design rules a new function must follow. -/
@[req "REQ-29272-7.1.9-001" "REQ-29272-7.1.9-002" "REQ-29272-7.1.9-003"]
def NewFunction.wellFormed (f : NewFunction) : Bool :=
  (f.backwardsCompatible || f.announcedAsFeature) && !f.avpMandatoryBit && !f.mandatoryInAbnf

theorem NewFunction.incompatible_needs_feature (f : NewFunction) (h : f.wellFormed = true)
    (hc : f.backwardsCompatible = false) : f.announcedAsFeature = true := by
  simp [NewFunction.wellFormed, hc] at h
  exact h.1.1

/-- Supported-Features of features defined here carry the 3GPP Vendor-Id, and Feature-List-ID
tells the feature lists of an application apart. -/
@[req "REQ-29272-7.1.9-004" "REQ-29272-7.1.9-005"]
def supportedFeaturesHeader (listId : Nat) : Nat × Nat := (vendor3gpp, listId)

theorem supportedFeatures_listId_distinct (a b : Nat) (h : a ≠ b) :
    supportedFeaturesHeader a ≠ supportedFeaturesHeader b := by
  intro e; exact h (Prod.mk.inj e).2

/-! ## Result codes (clause 7.4) -/

/-- The result codes of this specification and the base ones it names. -/
inductive ResultCode where
  | success | authorizationRejected | unableToDeliver | realmNotServed | unableToComply
  | invalidAvpValue | avpUnsupported | missingAvp | resourcesExceeded | avpOccursTooMany
  | userUnknown | unknownEpsSubscription | ratNotAllowed | roamingNotAllowed | equipmentUnknown
  | unknownServingNode | authenticationDataUnavailable | camelSubscriptionPresent
  | subsDataAbsent | scefReferenceIdUnknown
  deriving DecidableEq, Repr

/-- Whether a code is sent in Experimental-Result (3GPP codes) rather than Result-Code. -/
def ResultCode.experimental : ResultCode → Bool
  | .userUnknown | .unknownEpsSubscription | .ratNotAllowed | .roamingNotAllowed
  | .equipmentUnknown | .unknownServingNode | .authenticationDataUnavailable
  | .camelSubscriptionPresent | .subsDataAbsent | .scefReferenceIdUnknown => true
  | _ => false

/-- The numeric value. -/
def ResultCode.value : ResultCode → Nat
  | .success => 2001 | .authorizationRejected => 5003 | .unableToDeliver => 3002
  | .realmNotServed => 3003 | .unableToComply => 5012 | .invalidAvpValue => 5004
  | .avpUnsupported => 5001 | .missingAvp => 5005 | .resourcesExceeded => 5006
  | .avpOccursTooMany => 5009 | .userUnknown => 5001 | .unknownEpsSubscription => 5420
  | .ratNotAllowed => 5421 | .roamingNotAllowed => 5004 | .equipmentUnknown => 5422
  | .unknownServingNode => 5423 | .authenticationDataUnavailable => 4181
  | .camelSubscriptionPresent => 4182 | .subsDataAbsent => 5106
  | .scefReferenceIdUnknown => 5515

/-- A code is identified by its value together with the AVP that carries it (5001 and 5004
are reused by base and 3GPP codes). -/
theorem ResultCode.value_carrier_injective (a b : ResultCode) (h : a.value = b.value)
    (e : a.experimental = b.experimental) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide) | exact absurd e (by decide)

/-- The result AVPs of an answer: exactly one of Result-Code and Experimental-Result. -/
structure ResultAvps where
  resultCode : Option Nat
  experimental : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The AVPs carrying `c`: a 3GPP code goes in Experimental-Result (with the 3GPP Vendor-Id)
and Result-Code is absent; success and base protocol codes go in Result-Code. -/
@[req "REQ-29272-7.4.3-002" "REQ-29272-7.4.3-003" "REQ-29272-7.4.4-002" "REQ-29272-7.4.4-003"]
def ResultCode.avps (c : ResultCode) : ResultAvps :=
  if c.experimental then ⟨none, some (vendor3gpp, c.value)⟩ else ⟨some c.value, none⟩

theorem ResultCode.avps_exclusive (c : ResultCode) :
    (c.avps.resultCode.isSome = !c.avps.experimental.isSome) := by
  unfold ResultCode.avps; cases c.experimental <;> rfl

/-- Success uses the base Result-Code values, and these codes are supported by every
implementation of this specification. -/
@[req "REQ-29272-7.4.1-001" "REQ-29272-7.4.2-001" "REQ-29272-7.4.2-002"]
def successAvps : ResultAvps := ResultCode.success.avps

/-- Permanent failures are not to be retried; transient failures may succeed later. -/
@[req "REQ-29272-7.4.3-001" "REQ-29272-7.4.4-001"]
def mayRetryResult (c : ResultCode) : Bool := 4000 ≤ c.value && c.value < 5000

theorem roamingNotAllowed_permanent : mayRetryResult .roamingNotAllowed = false := by decide

theorem authenticationUnavailable_transient :
    mayRetryResult .authenticationDataUnavailable = true := by decide

/-- Meaning of the permanent failures sent by the HSS about the IMSI. -/
@[req "REQ-29272-7.4.3.1-001" "REQ-29272-7.4.3.2-001" "REQ-29272-7.4.3.3-001"
  "REQ-29272-7.4.3.4-001"]
def hssFailureMeaning : ResultCode → String
  | .userUnknown => "the IMSI is unknown"
  | .unknownEpsSubscription => "no EPS subscription for the IMSI"
  | .ratNotAllowed => "the RAT type is not allowed for the IMSI"
  | .roamingNotAllowed => "no roaming in the MME or SGSN area"
  | _ => ""

/-- Meaning of the other codes of clause 7.4. -/
@[req "REQ-29272-7.4.3.5-001" "REQ-29272-7.4.3.6-001" "REQ-29272-7.4.4.1-001"
  "REQ-29272-7.4.4.2-001"]
def otherFailureMeaning : ResultCode → String
  | .equipmentUnknown => "the EIR does not know the equipment"
  | .unknownServingNode => "notify from a node that does not serve the user"
  | .authenticationDataUnavailable => "unexpected transient failure"
  | .camelSubscriptionPresent => "the subscriber has SGSN CAMEL subscription data"
  | _ => ""

/-! ## User identity to HSS resolution (clause 8) -/

/-- Who is configured with the Diameter agent implementing the resolution: in non-roaming
networks with several HSSs, every MME and SGSN; for roaming, the home agents that receive the
visited signalling. -/
@[req "REQ-29272-8-003" "REQ-29272-8-004"]
def resolutionConfiguredIn (roaming : Bool) : String :=
  if roaming then "home Diameter relay or proxy agents" else "MME and SGSN"

/-- The first identity, in the redirect agent's order, whose request succeeds. -/
@[req "REQ-29272-8-006" "REQ-29272-8-007" "REQ-29272-8-008" "REQ-29272-8-009"]
def resolveHss (respond : String → Bool) : List String → Option String
  | [] => none
  | h :: hs => if respond h then some h else resolveHss respond hs

/-- The result answered successfully and is one of the listed identities. -/
theorem resolveHss_some (respond : String → Bool) (l : List String) (h : String)
    (e : resolveHss respond l = some h) : h ∈ l ∧ respond h = true := by
  induction l with
  | nil => simp [resolveHss] at e
  | cons x xs ih =>
    unfold resolveHss at e
    split at e
    · cases e; exact ⟨by simp, by assumption⟩
    · obtain ⟨m, r⟩ := ih e; exact ⟨List.mem_cons_of_mem _ m, r⟩

/-- Every identity before the chosen one failed, and if none is chosen every one failed. -/
@[req "REQ-29272-8-010"]
theorem resolveHss_none (respond : String → Bool) (l : List String)
    (e : resolveHss respond l = none) : ∀ h ∈ l, respond h = false := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    unfold resolveHss at e
    split at e
    · simp at e
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | hh
      · simp_all
      · exact ih e h hh

/-- The request normally sent to the HSS goes to the pre-configured agent, which redirects it or
proxies it to the HSS it determined from the user identity (and, with RFC 8583, the load). -/
inductive Agent where | redirect | proxy
  deriving DecidableEq, Repr

/-- The behaviour of an agent implementing the resolution: the answer is a redirection list, or
the request is forwarded to the chosen HSS. -/
@[req "REQ-29272-8-001" "REQ-29272-8-002" "REQ-29272-8-005" "REQ-29272-8-012"]
def agentOutput (a : Agent) (identities : List String) : List String × Option String :=
  match a with
  | .redirect => (identities, none)
  | .proxy => ([], identities.head?)

/-- The proxy forwards directly to the determined HSS. -/
@[req "REQ-29272-8-013"]
theorem proxy_forwards (ids : List String) : agentOutput .proxy ids = ([], ids.head?) := rfl

/-- The stored HSS identity of a user: the MME or SGSN must store it after redirection, may
after a proxy, and a stateful home proxy may store it too. -/
@[req "REQ-29272-8-011" "REQ-29272-8-014" "REQ-29272-8-015"]
def storeHss (stored : List (String × String)) (user hss : String) : List (String × String) :=
  (user, hss) :: stored.filter (·.1 != user)

theorem storeHss_lookup (s : List (String × String)) (u h : String) :
    (storeHss s u h).lookup u = some h := by simp [storeHss]

/-! ## Priority (annex E) is in `Causes.lean`; clause 6.1 -/

/-- S13 lets the MME, and S13' the SGSN, check the mobile equipment identity with the EIR. -/
@[req "REQ-29272-6.1-001" "REQ-29272-6.1-002"]
def meIdentityInterface : NodeKind → String
  | .mme => "S13" | .sgsn => "S13'" | .combined => "S13 or S13'"

end FiveGLean.TS29272
