/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 6.1 and 6.2: ESM general rules and PDN type

Computable model of the restrictions on ESM procedures, the parameters needed when moving to
A/Gb or Iu mode, ISR deactivation, address release, the choice of the PDN type by the UE and the
network, and header compression. Every `@[req]` declaration cites at most four requirements, all
of which it encodes.
-/

namespace FiveGLean.TS24301.PdnTypes

open FiveGLean.Spec

/-! ## General rules -/

/-- The PDN type of a connection or request. -/
inductive PdnType where
  | ipv4
  | ipv6
  | ipv4v6
  | nonIp
  | ethernet
  deriving DecidableEq, Repr

/-- No dedicated bearer for a "non IP" PDN connection. -/
@[req "REQ-24301-6.1.1-001"]
def mayActivateDedicated (t : PdnType) : Bool := t ≠ .nonIp

/-- The kind of ESM procedure in progress. -/
inductive Ongoing where
  | bearerContext
  | transaction
  | remoteUeReport
  | esmInformation
  | none
  deriving DecidableEq, Repr

/-- No user data over the control plane until the ongoing procedure completes, except during the
remote UE report and ESM information procedures. -/
@[req "REQ-24301-6.1.2-001", req "REQ-24301-6.1.2-002"]
def mayStartUserData : Ongoing → Bool
  | .bearerContext | .transaction => false
  | _ => true

/-- The parameters of an EPS bearer context that A/Gb or Iu mode needs. -/
structure Params where
  llcSapi : Bool
  radioPriority : Bool
  transactionId : Bool
  r99Qos : Bool
  deriving DecidableEq, Repr

/-- Toward A/Gb mode a PDP context activates only with all four parameters. -/
@[req "REQ-24301-6.1.4-001", req "REQ-24301-6.1.4-002", req "REQ-24301-6.1.4-003",
  req "REQ-24301-6.1.4-004"]
def mayActivateGb (p : Params) : Bool :=
  p.llcSapi && p.radioPriority && p.transactionId && p.r99Qos

/-- R99 QoS is one of the four. -/
@[req "REQ-24301-6.1.4-005"]
theorem gb_needs_qos (p : Params) (h : p.r99Qos = false) : mayActivateGb p = false := by
  simp [mayActivateGb, h]

/-- Toward Iu mode the transaction identifier and R99 QoS are needed. -/
@[req "REQ-24301-6.1.4-006", req "REQ-24301-6.1.4-007", req "REQ-24301-6.1.4-008"]
def mayActivateIu (p : Params) : Bool := p.transactionId && p.r99Qos

/-- The events at which the UE deactivates ISR locally. -/
inductive IsrEvent where
  | bearerModified (activatedBeforeIsr : Bool)
  | leftS1ForGbOrIu (psHandover bearerActivatedAfterIsr : Bool)
  | lastNonEmergencyDeactivated (onlyEmergencyRemains : Bool)
  deriving DecidableEq, Repr

/-- What deactivating ISR locally does. -/
structure IsrDeactivation where
  changesTinToGuti : Bool
  stopsPeriodicRauTimer : Bool
  deriving DecidableEq, Repr

/-- With TIN "RAT-related TMSI" and ISR activated, a modification of a bearer from before ISR, a
change to A/Gb or Iu mode not by PS handover with a bearer from after ISR, or the deactivation of
the last non-emergency bearer set the TIN to GUTI and stop T3312 or T3323. -/
@[req "REQ-24301-6.1.5-001", req "REQ-24301-6.1.5-002"]
def deactivatesIsr (tinRatTmsi isrActive : Bool) (e : IsrEvent) : Option IsrDeactivation :=
  let applies := match e with
    | .bearerModified before => before
    | .leftS1ForGbOrIu psHandover after => !psHandover && after
    | .lastNonEmergencyDeactivated onlyEmergency => onlyEmergency
  if tinRatTmsi && isrActive && applies then
    some { changesTinToGuti := true, stopsPeriodicRauTimer := true }
  else none

/-- Deactivating the default bearer releases the addresses of the PDN connection. -/
@[req "REQ-24301-6.2.1-001"]
def releaseAddresses (deactivated : Bool) (addresses : List Nat) : List Nat :=
  if deactivated then [] else addresses

/-! ## The PDN type requested by the UE -/

/-- The UE's IP capability and allocations for the APN. -/
structure Stack where
  ipv4 : Bool
  ipv6 : Bool
  unknown : Bool
  allocated4 : Bool
  allocated6 : Bool
  singleAddressOnly : Bool
  deriving DecidableEq, Repr

/-- IP connectivity: single version UEs, unknown capability, the other version after cause #52,
otherwise both. -/
@[req "REQ-24301-6.2.2-002", req "REQ-24301-6.2.2-003", req "REQ-24301-6.2.2-004",
  req "REQ-24301-6.2.2-007"]
def requestIpType (s : Stack) (wants4 : Bool) : PdnType :=
  if s.unknown then .ipv4v6
  else if s.singleAddressOnly && s.allocated4 && !wants4 then .ipv6
  else if s.singleAddressOnly && s.allocated6 && wants4 then .ipv4
  else .ipv4v6

/-- A single stack UE requests its version. -/
@[req "REQ-24301-6.2.2-001", req "REQ-24301-6.2.2-005", req "REQ-24301-6.2.2-006"]
def requestPdnType (s : Stack) (wants4 : Bool) : PdnType :=
  if s.ipv4 && !s.ipv6 && !s.unknown then .ipv4
  else if s.ipv6 && !s.ipv4 && !s.unknown then .ipv6
  else requestIpType s wants4

/-- Non IP and Ethernet connectivity have their own types; DHCPv4 is asked for in the protocol
configuration options. -/
structure Request where
  type : PdnType
  dhcpv4 : Bool
  deriving DecidableEq, Repr

/-- The request for the wanted connectivity. -/
@[req "REQ-24301-6.2.2-008", req "REQ-24301-6.2.2-009", req "REQ-24301-6.2.2-010"]
def requestFor (nonIp ethernet dhcpv4 : Bool) (ip : PdnType) : Request :=
  if nonIp then ⟨.nonIp, false⟩ else if ethernet then ⟨.ethernet, false⟩ else ⟨ip, dhcpv4⟩

/-! ## The PDN type set by the network -/

/-- What restricts a dual stack request. -/
inductive Limit where
  | none
  | subscriptionV4
  | subscriptionV6
  | gatewayV4
  | gatewayV6
  | singleBearerV4
  | singleBearerV6
  deriving DecidableEq, Repr

/-- The type granted and the ESM cause: #50, #51 or #52. -/
structure Grant where
  type : PdnType
  cause : Option Nat
  deriving DecidableEq, Repr

/-- Subscription and gateway limits override IPv4v6 with cause #50 or #51. -/
@[req "REQ-24301-6.2.2-012", req "REQ-24301-6.2.2-013", req "REQ-24301-6.2.2-019",
  req "REQ-24301-6.2.2-020"]
def grantLimited : Limit → Grant
  | .subscriptionV4 | .gatewayV4 => ⟨.ipv4, some 50⟩
  | .subscriptionV6 | .gatewayV6 => ⟨.ipv6, some 51⟩
  | .singleBearerV4 => ⟨.ipv4, some 52⟩
  | .singleBearerV6 => ⟨.ipv6, some 52⟩
  | .none => ⟨.ipv4v6, none⟩

/-- Single addressing per bearer gives cause #52 and the policies decide otherwise. -/
@[req "REQ-24301-6.2.2-011", req "REQ-24301-6.2.2-026", req "REQ-24301-6.2.2-027"]
def grant (requested : PdnType) (limit : Limit) : Grant :=
  if requested = .ipv4v6 then grantLimited limit else ⟨requested, none⟩

/-- Events that lift the ban on asking for another type on the same APN. -/
inductive Lift where
  | newPlmn
  | switchOff
  | usimRemoved
  deriving DecidableEq, Repr

/-- After cause #50 or #51 the UE asks no other type for the APN until a new PLMN, switch off or
USIM removal. -/
@[req "REQ-24301-6.2.2-014", req "REQ-24301-6.2.2-015", req "REQ-24301-6.2.2-017",
  req "REQ-24301-6.2.2-018"]
def stillBanned (banned : Bool) (events : List Lift) : Bool := banned && events.isEmpty

/-- The same ban after a gateway configuration override. -/
@[req "REQ-24301-6.2.2-021", req "REQ-24301-6.2.2-022", req "REQ-24301-6.2.2-024",
  req "REQ-24301-6.2.2-025"]
def mayRequestOtherType (cause : Option Nat) (events : List Lift) : Bool :=
  !stillBanned (cause = some 50 || cause = some 51) events

/-- After cause #52 the UE should ask for the other version on another PDN connection. -/
@[req "REQ-24301-6.2.2-028"]
def secondRequest (g : Grant) : Option PdnType :=
  match g with
  | ⟨.ipv4, some 52⟩ => some .ipv6
  | ⟨.ipv6, some 52⟩ => some .ipv4
  | _ => none

/-- The PDN address information. -/
structure Address where
  type : PdnType
  ipv4 : Option Nat
  interfaceId : Option Nat
  deriving DecidableEq, Repr

/-- IPv4 address for IPv4 or IPv4v6 (0.0.0.0 with DHCPv4), interface identifier for IPv6 or
IPv4v6, both inside the PDN address IE with the type. -/
@[req "REQ-24301-6.2.2-029", req "REQ-24301-6.2.2-030", req "REQ-24301-6.2.2-031",
  req "REQ-24301-6.2.2-032"]
def pdnAddress (t : PdnType) (address : Nat) (dhcp : Bool) (iid : Nat) : Address :=
  { type := t
    ipv4 := if t = .ipv4 || t = .ipv4v6 then some (if dhcp then 0 else address) else none
    interfaceId := if t = .ipv6 || t = .ipv4v6 then some iid else none }

/-! ## Header compression -/

/-- ROHC is possible with control plane optimization on IP connections, with the profiles of
TS 36.323. -/
@[req "REQ-24301-6.2A-001", req "REQ-24301-6.2A-002"]
def rohcPossible (ueSupports mmeSupports cpOptimization : Bool) (t : PdnType) : Bool :=
  ueSupports && mmeSupports && cpOptimization && (t = .ipv4 || t = .ipv6 || t = .ipv4v6)

/-- Ethernet PDN type support is optional on both sides. -/
@[req "REQ-24301-6.3.12-001", req "REQ-24301-6.3.12-002"]
def ethernetUsable (ue net : Bool) : Bool := ue && net

end FiveGLean.TS24301.PdnTypes
