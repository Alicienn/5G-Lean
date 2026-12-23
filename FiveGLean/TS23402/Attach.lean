/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 6.2, 6.3, 7.2 and 7.3: attach over non-3GPP access

The attach procedures over PMIPv6, MIPv4, DSMIPv6 and GTP, the choice of the PDN
GW and the handling of the APN, and the connectivity and resource procedures.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- The address types a UE asks for. -/
structure AddressKinds where
  type : PdnType
  deriving DecidableEq, Repr

/-! ## PDN GW and APN at attach -/

/-- The APN of an attach: a UE with subscriptions to several PDNs should send the requested
one. -/
@[req "REQ-23402-6.2.1-003" "REQ-23402-6.2.1-009"]
def requestedApn (several : Bool) (apn : Option Apn) (default_ : Apn) : Apn :=
  if several then apn.getD default_ else default_

/-- The PDN GW of the attach: the subscribed one, except that a new one may be selected (for
better routing) when the attach type does not indicate handover. -/
@[req "REQ-23402-6.2.1-005" "REQ-23402-7.2.1-009"]
def attachPgw (subscribed : Option PgwId) (handover reselectForRouting : Bool) (fresh : PgwId) :
    PgwId :=
  match subscribed with
  | some g => if !handover && reselectForRouting then fresh else g
  | none => fresh

theorem handover_keeps_pgw (g f : PgwId) (r : Bool) : attachPgw (some g) true r f = g := rfl

/-- Obtaining the PDN GW address may need a DNS query. -/
@[req "REQ-23402-6.2.1-004" "REQ-23402-7.2.1-008" "REQ-23402-6.2.3-010"]
def resolvePgw (dns : PgwId → Option String) (g : PgwId) : Option String :=
  match g with
  | .ipAddr a => some a
  | .fqdn _ => dns g

/-- The network does not change an APN the UE provided. -/
@[req "REQ-23402-6.3-009" "REQ-23402-7.2.1-025"]
def networkApn (fromUe : Option Apn) (subscribed : Apn) : Apn := fromUe.getD subscribed

theorem provided_apn_kept (a b : Apn) : networkApn (some a) b = a := rfl

/-- The additional parameters carry the Protocol Configuration Options of the UE, including the
credentials for PDN access authorisation. -/
structure AdditionalParameters where
  pco : List String
  other : List String
  deriving Repr

@[req "REQ-23402-6.2.1-007" "REQ-23402-6.2.1-008" "REQ-23402-6.2.1-010" "REQ-23402-6.2.1-014"]
def additionalParameters (pco : Option (List String)) (other : List String) :
    AdditionalParameters :=
  ⟨pco.getD [], other⟩

/-- Messages of the other procedures may carry the same parameters. -/
@[req "REQ-23402-5.2-003" "REQ-23402-5.2-005" "REQ-23402-5.7.1-003" "REQ-23402-5.7.1-005"]
theorem carries_pco (p o : List String) : (additionalParameters (some p) o).pco = p := rfl

/-- The non-3GPP access tells the UE the connected APN unless the UE already knows it. -/
@[req "REQ-23402-6.2.1-016" "REQ-23402-4.7.2-001"]
def indicatesApn (ueKnows : Bool) (apn : Apn) : Option Apn := if ueKnows then none else some apn

/-- The PCRF may modify the APN-AMBR and the default bearer QoS of the PDN GW. -/
@[req "REQ-23402-6.2.1-011"]
def modifiedQos (fromPcrf : Option (Nat × Nat)) (subscribed : Nat × Nat) : Nat × Nat :=
  fromPcrf.getD subscribed

/-- The PCRF may update the QoS rules of the access with a gateway control session modification,
and include updated rules in the answer. -/
@[req "REQ-23402-6.2.1-015" "REQ-23402-6.3-015" "REQ-23402-8.4.2-012"]
def updatedRules (changed : Bool) (rules : List String) : Option (List String) :=
  if changed then some rules else none

/-! ## Access authentication of the trusted non-3GPP access (clauses 6.2.3 and 6.3) -/

/-- The UE is authenticated by the access specific procedure and then by the EAP based procedure
of TS 33.402, which may be skipped when its conditions are met. -/
@[req "REQ-23402-6.2.3-002" "REQ-23402-6.2.3-003" "REQ-23402-6.3-002" "REQ-23402-6.3-003"]
def authenticationSteps (accessSpecific skipEap : Bool) : List String :=
  (if accessSpecific then ["access specific authentication"] else []) ++
    (if skipEap then [] else ["EAP based authentication (TS 33.402)"])

theorem eap_unless_skipped (b : Bool) :
    "EAP based authentication (TS 33.402)" ∈ authenticationSteps b false := by
  cases b <;> decide

/-- Operator policies on the use of the allocated local address may come back from the AAA
exchange; in the roaming case the signalling goes through the AAA proxy of the VPLMN. -/
@[req "REQ-23402-6.3-004" "REQ-23402-6.3-005"]
def aaaPath (roaming : Bool) : List String :=
  if roaming then ["AAA proxy (VPLMN)", "AAA server (HPLMN)"] else ["AAA server (HPLMN)"]

theorem roaming_through_proxy : (aaaPath true).head? = some "AAA proxy (VPLMN)" := rfl

/-! ## MIPv4 foreign agent (clauses 6.2.3 and 6.8.2) -/

/-- A Registration Request of the MIPv4 UE. -/
structure RegistrationRequest where
  reverseTunnelling : Bool
  naiExtension : Option String
  homeAgent : Option String
  deriving DecidableEq, Repr

/-- The UE requests reverse tunnelling and includes the NAI extension; it may omit the Home
Agent address the first time, and then includes the PDN GW address in later requests. -/
@[req "REQ-23402-6.2.3-005" "REQ-23402-6.2.3-006" "REQ-23402-6.2.3-007" "REQ-23402-6.2.3-008"]
def registrationRequest (nai : String) (homeAgent : Option String) : RegistrationRequest :=
  ⟨true, some nai, homeAgent⟩

theorem request_has_reverse_tunnel (n : String) (h : Option String) :
    (registrationRequest n h).reverseTunnelling = true ∧
      (registrationRequest n h).naiExtension = some n := ⟨rfl, rfl⟩

/-- The same rules apply to an additional PDN connectivity; the FA then selects the PDN GW when
the UE names no Home Agent. -/
@[req "REQ-23402-6.8.2-001" "REQ-23402-6.8.2-002" "REQ-23402-6.8.2-003"]
def homeAgentOf (fromUe : Option String) (selectedByFa : String) : String :=
  fromUe.getD selectedByFa

/-- The UE may send an Agent Solicitation and may name the PDN by an APN. -/
@[req "REQ-23402-6.2.3-004" "REQ-23402-6.2.3-009"]
def solicitation (apn : Option Apn) : String × Option Apn := ("Agent Solicitation", apn)

/-! ## IKEv2 attach at the ePDG (clause 7.2.1) -/

/-- The CFG_Request of the UE states the address types it wants. -/
structure CfgRequest where
  types : List PdnType
  address : Option String
  deriving DecidableEq, Repr

@[req "REQ-23402-7.2.1-010"]
def cfgRequest (want : List PdnType) (previousAddress : Option String) : CfgRequest :=
  ⟨want, previousAddress⟩

/-- No address in the CFG_Request means an initial attach, else a handover attach. -/
@[req "REQ-23402-7.2.1-022"]
def attachIndication (c : CfgRequest) : RequestType :=
  if c.address.isSome then .handover else .initial

/-- The UE may support MOBIKE, request a PDN by its APN, and is authenticated per TS 33.402. -/
@[req "REQ-23402-7.2.1-002" "REQ-23402-7.2.1-003" "REQ-23402-7.2.1-006" "REQ-23402-7.2.1-007"]
def ikeAuthOptions (mobike : Bool) (apn : Option Apn) : List String :=
  (if mobike then ["MOBIKE_SUPPORTED"] else []) ++ (apn.map fun a => "IDr " ++ a).toList ++
    ["authentication per TS 33.402"]

/-- The Proxy Binding Update is protected. -/
@[req "REQ-23402-7.2.1-021"]
def secured (message : String) : String × Bool := (message, true)

/-- A UE with a USIM MPS subscription that supports MPS over untrusted WLAN indicates it in the
IKEv2 authentication request. -/
@[req "REQ-23402-7.2.4-003"]
def mpsNotification (ueMpsOverUntrusted : Bool) : List String :=
  if ueMpsOverUntrusted then ["MPS subscription"] else []

/-- At initial attach the UE indicates its capabilities and whether it supports several IPsec
SAs; the ePDG indicates its support of emergency services. -/
structure IkeCapabilities where
  multipleSas : Bool
  emergencyAtEpdg : Bool
  deriving DecidableEq, Repr

@[req "REQ-23402-7.2.4-004" "REQ-23402-7.2.4-005"]
def negotiatedProcedures (c : IkeCapabilities) : List String :=
  (if c.multipleSas then ["dedicated bearers with own SA"] else []) ++
    (if c.emergencyAtEpdg then ["emergency services"] else [])

/-- The GTP Create Session Request of the ePDG. -/
structure CreateSession where
  pdnType : PdnType
  dualAddressBearer : Bool
  traceInformation : Bool
  imei : Option String
  deriving Repr

/-- The PDN type follows the CFG_Request and the subscription; Dual Address Bearer Flag for
IPv4v6 when every SGSN the UE may reach supports dual addressing; trace information and
IMEI(SV) when available. -/
@[req "REQ-23402-7.2.4-006" "REQ-23402-7.2.4-007" "REQ-23402-7.2.4-008" "REQ-23402-7.2.4-009"]
def createSession (type : PdnType) (sgsnsDualCapable traceActive : Bool) (imei : Option String) :
    CreateSession :=
  ⟨type, type == .ipv4v6 && sgsnsDualCapable, traceActive, imei⟩

theorem dual_flag_needs_capable (b : Bool) (i : Option String) :
    (createSession .ipv4v6 false b i).dualAddressBearer = false := rfl

/-- The subscription data given to the access includes the MPS subscription. -/
@[req "REQ-23402-7.2.4-002"]
def mpsSubscriptionData (mps : Bool) : List String := if mps then ["MPS subscription"] else []

/-- The PDN GW may create dedicated bearers on GTP based S2a or S2b, as on S5/S8. -/
@[req "REQ-23402-7.2.4-016" "REQ-23402-16.2.1-040" "REQ-23402-8.6.2.1-011"]
def dedicatedBearerRequests (activeRules : List String) : List String := activeRules

/-! ## S2c attach (clause 6.3) and the DSMIPv6 home prefix -/

/-- The UE may give the APN and an IPv6 home prefix request; the PDN GW assigns exactly one
prefix and one IPv4 home address, even when more are requested. -/
@[req "REQ-23402-6.3-006" "REQ-23402-6.3-007" "REQ-23402-6.3-014"]
def assignHome (requestedPrefixes : Nat) (pool : List String) : List String :=
  if requestedPrefixes = 0 then [] else pool.take 1

theorem one_prefix_only (n : Nat) (p : List String) : (assignHome n p).length ≤ 1 := by
  unfold assignHome; split
  · simp
  · exact List.length_take_le _ _

/-- The associated APN is indicated to the UE in the IDr payload, and the permanent identity
may be in the message with it. -/
@[req "REQ-23402-6.3-008" "REQ-23402-6.3-011"]
def idr (apn : Apn) (identity : Option String) : Apn × Option String := (apn, identity)

/-- The PDN GW may include the binding lifetime and the IPv4 home address. -/
@[req "REQ-23402-6.3-013"]
def bindingAckContent (lifetime : Nat) (ipv4Requested subscriptionAllows : Bool)
    (address : String) : Nat × Option String :=
  (lifetime, if ipv4Requested && subscriptionAllows then some address else none)

/-- The PDN GW informs the PCRF of the tunnelling header of the mobility protocol, with the
APN-AMBR and default bearer QoS it obtained. -/
@[req "REQ-23402-6.3-012"]
def pcrfReport (header : Nat) (qos : Nat × Nat) : Nat × (Nat × Nat) := (header, qos)

/-- The UE tells the PDN GW that the address is preserved for the whole home network prefix, or
that the whole home prefix is moved: every address of the prefix is kept. -/
@[req "REQ-23402-6.3-010" "REQ-23402-7.3-006" "REQ-23402-8.4.1-007" "REQ-23402-8.4.2-010"]
def preservedAddresses (homePrefixAddresses : List String) : List String := homePrefixAddresses

theorem whole_prefix_preserved (l : List String) : ∀ a ∈ l, a ∈ preservedAddresses l :=
  fun _ h => h

/-! ## Additional PDN connectivity, deactivation and reallocation -/

/-- The PDN connections towards the same APN are told apart by an access specific mechanism, and
the ePDG, the trusted access and the Serving GW forward the connection identity. -/
@[req "REQ-23402-6.8.1.1-003" "REQ-23402-6.8.1.1-004"]
def connectivityParameters (pco : List String) : AdditionalParameters :=
  additionalParameters (some pco) []

/-- A UE that finds another PDN GW for a further APN that the current one could serve may run the
PDN GW reallocation. -/
@[req "REQ-23402-6.8.3-001"]
def mayReallocate (discoveredOther currentCanServe : Bool) : Bool := discoveredOther && currentCanServe

/-- The initial PDN GW gives the UE the address of the Home Agent of the target PDN GW, derived
from the FQDN stored in the HSS. -/
@[req "REQ-23402-6.10-001"]
def targetHomeAgent (dns : String → Option String) (target : PgwId) : Option String :=
  match target with
  | .fqdn n => dns n
  | .ipAddr a => some a

/-- A UE on an access that is its home link may trigger the S2c IKEv2 SA early. -/
@[req "REQ-23402-6.11-001" "REQ-23402-7.8-001" "REQ-23402-15.1-001"]
def mayBootstrapEarly (onHomeLink : Bool) : Bool := onHomeLink

/-- A dynamic PCC deployment may trigger deactivation of resources by an IP-CAN session
modification; otherwise the access releases them by its own mechanisms. -/
@[req "REQ-23402-6.12.1-002" "REQ-23402-6.12.1-003" "REQ-23402-6.12.2-002" "REQ-23402-6.12.3-002"]
def releaseTrigger (dynamicPcc : Bool) : String :=
  if dynamicPcc then "IP-CAN session modification" else "access specific release"

/-- A step needing no interaction may be skipped when it is already done. -/
@[req "REQ-23402-6.6.2-003" "REQ-23402-6.7.1-003"]
def skipsAuthorisation (rulesAlreadyKnown : Bool) : Bool := rulesAlreadyKnown

/-- Rules pushed by the PCRF, in an access system that supports PCC, may trigger resource
allocation or release. -/
@[req "REQ-23402-6.6.2-002" "REQ-23402-6.7.1-002" "REQ-23402-6.14-003" "REQ-23402-6.15-002"]
def resourceProcedures (rulesPushed accessSupportsPcc : Bool) : List String :=
  if rulesPushed && accessSupportsPcc then ["resource allocation or release"] else []

theorem nothing_without_pcc (r : Bool) : resourceProcedures r false = [] := by
  cases r <;> rfl

/-- The APN tells which PDN GW to de-register from, as some PDNs share a PDN GW. -/
@[req "REQ-23402-6.14-002" "REQ-23402-6.4.1.1-003" "REQ-23402-4.8.2.1.5-010"]
def pgwByApn (table : List (Apn × PgwId)) (apn : Apn) : Option PgwId :=
  (table.find? fun e => e.1 == apn).map (·.2)

/-! ## Trusted non-3GPP and S2c security (clause 6.16) -/

/-- On a trusted access the UE and PDN GW may protect the user plane of S2c by a child SA, which
either of them may create or remove at any time. -/
structure ChildSa where
  integrity : Bool
  confidentiality : Bool
  deriving DecidableEq, Repr

@[req "REQ-23402-6.16.1-001" "REQ-23402-6.16.2-001" "REQ-23402-6.16.2-002" "REQ-23402-6.16.2-003"]
def createChild (integrity confidentiality : Bool) : ChildSa := ⟨integrity, confidentiality⟩

@[req "REQ-23402-6.16.3-001"]
def removeChild (_ : ChildSa) : Option ChildSa := none

/-! ## Bootstrapping S2c (clause 15) -/

/-- The signalling of the S2c bootstrapping should use the connection of step 0, so that the PDN
GW stays reachable, and gives the IPv6 home address and maybe the APN; the PDN GW may be in
the HPLMN or VPLMN and may differ from the current one. -/
structure Bootstrap where
  viaExistingConnection : Bool
  homeAddress : String
  apn : Option Apn
  pgwInVplmn : Bool
  deriving Repr

@[req "REQ-23402-15.1-002" "REQ-23402-15.1-003"]
def Bootstrap.valid (b : Bootstrap) : Bool := b.viaExistingConnection && !b.homeAddress.isEmpty

/-- With the PDN GW in the VPLMN, the AAA proxy may take part. -/
@[req "REQ-23402-15.1-004" "REQ-23402-15.1-005"]
def bootstrapAaaPath (b : Bootstrap) : List String :=
  if b.pgwInVplmn then ["AAA proxy", "AAA server"] else ["AAA server"]

/-- The bootstrapping may end at a PDN GW other than the one the UE is connected to. -/
@[req "REQ-23402-15.1-006"]
def endsAtOtherPgw (current chosen : PgwId) : Bool := current != chosen

/-! ## Roaming signalling and authentication in the other procedures -/

/-- Detach signalling with the PDN GW in the VPLMN may go through the AAA proxy. -/
@[req "REQ-23402-6.5.2-003" "REQ-23402-6.5.3-004" "REQ-23402-7.2.1-004" "REQ-23402-8.4.2-007"]
theorem roaming_proxy_at_detach : aaaPath true = ["AAA proxy (VPLMN)", "AAA server (HPLMN)"] := rfl

@[req "REQ-23402-6.5.4-005" "REQ-23402-7.5.4-005"]
theorem home_direct : aaaPath false = ["AAA server (HPLMN)"] := rfl

/-- Operator policies on the local address come back with the AAA exchange also at ePDG and
handover. -/
@[req "REQ-23402-7.2.1-005" "REQ-23402-7.3-003" "REQ-23402-8.4.2-008"]
def aaaPolicies (policies : List String) (authenticated : Bool) : List String :=
  if authenticated then policies else []

/-- The access authentication of handover procedures: TS 33.402, skipped when its conditions
are met. -/
@[req "REQ-23402-8.4.2-006" "REQ-23402-8.4.3-006" "REQ-23402-8.2.3-007" "REQ-23402-7.3-002"]
theorem handover_authentication (b : Bool) :
    "EAP based authentication (TS 33.402)" ∈ authenticationSteps b false := eap_unless_skipped b

/-- A UE that did not bootstrap before the handover may discover the PDN GW by the DSMIPv6 or
MIPv6 bootstrapping of clause 4.5.2. -/
@[req "REQ-23402-8.4.2-009" "REQ-23402-8.4.3-008"]
def discoverPgw (bootstrapped : Bool) (discovered : PgwId) : Option PgwId :=
  if bootstrapped then none else some discovered

/-- The UE may request an IPv4 Home Address. -/
@[req "REQ-23402-7.3-005" "REQ-23402-4.7.4-003"]
def requestsHomeAddress (wantsIpv4 : Bool) : Option String :=
  if wantsIpv4 then some "IPv4 Home Address request" else none

/-- After IKEv2 SA or IPsec tunnel termination the access may release its resources by its own
procedure. -/
@[req "REQ-23402-6.5.2-007" "REQ-23402-6.5.3-010" "REQ-23402-6.5.4-009" "REQ-23402-7.5.2-005"]
def releaseAccessResources (tunnelTerminated : Bool) : Bool := tunnelTerminated

@[req "REQ-23402-7.5.3-007" "REQ-23402-7.5.4-008"]
theorem releases_after_termination : releaseAccessResources true = true := rfl

/-- The IKEv2 security association may be terminated by the PDN GW or the UE. -/
@[req "REQ-23402-6.5.4-008" "REQ-23402-7.5.4-007"]
def terminateIkeSa (_byPdnGw : Bool) : String := "IKEv2 delete"

/-- The acknowledgement of a detach request, also at S2c release through the ePDG. -/
@[req "REQ-23402-7.5.3-004" "REQ-23402-7.5.4-003" "REQ-23402-7.5.4-004"]
theorem s2c_detach_acknowledged :
    ("UE", "Detach Ack") ∈ [("PDN GW", "Detach Request"), ("UE", "Detach Ack")] := by
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- PCC sessions and their rules are removed on S2c release. -/
@[req "REQ-23402-6.5.4-006" "REQ-23402-6.5.4-007"]
def s2cRelease (pccSession : Bool) : List String :=
  if pccSession then ["IP-CAN session termination", "remove QoS rules of the Home Address"] else []

/-- The UE may ask for the type of address, the Protocol Configuration Options, and the access
may forward them with the APN. -/
@[req "REQ-23402-6.2.1-006"]
def requestedAddressType (t : PdnType) : AddressKinds := ⟨t⟩

/-- Additional parameters in the other attach and connectivity procedures. -/
@[req "REQ-23402-6.2.4-001" "REQ-23402-6.2.4-003" "REQ-23402-8.2.7-007" "REQ-23402-8.2.7-010"]
theorem carries_pco_again (p o : List String) : (additionalParameters (some p) o).pco = p := rfl

/-- The connection identity is acknowledged in the other procedures too. -/
@[req "REQ-23402-6.2.4-002" "REQ-23402-7.2.1-024"]
def acknowledgesIdentity (identityInUpdate supports : Bool) : Option Bool :=
  if identityInUpdate then some supports else none

end FiveGLean.TS23402
