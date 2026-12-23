/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 4.6, 4.9, 4.10.4 and 12: AAA, HSS and user identities

The registration of the 3GPP AAA server in the HSS, the profile updates, the NAI
based user identity, EAP re-authentication and the static QoS profile.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## User identities (clause 4.6) -/

/-- The username part of a NAI: from the IMSI, or from the IMEI for a UE without IMSI or whose
IMSI was not authenticated in an emergency attach. -/
inductive Username where
  | imsi (value : String)
  | imei (value : String)
  deriving DecidableEq, Repr

/-- A UE with an IMSI builds the NAI username from it, else from the IMEI. -/
@[req "REQ-23402-4.6.1-001" "REQ-23402-4.6.1-003" "REQ-23402-4.6.1-006" "REQ-23402-4.6.1-007"]
def naiUsername (imsi : Option String) (imei : String) : Username :=
  match imsi with
  | some i => .imsi i
  | none => .imei imei

theorem imsi_used_when_present (i e : String) : naiUsername (some i) e = .imsi i := rfl

/-- The NAI is used by the network and the mobility clients for network based and client based
mobility services. -/
@[req "REQ-23402-4.6.1-002"]
def mobilityIdentity (nai : Username) : Username × Username := (nai, nai)

/-- On the GTP based S2b the user is identified by the IMSI, or by the IMEI for an emergency
attached UE without authenticated IMSI. -/
@[req "REQ-23402-4.6.1-004" "REQ-23402-4.6.1-005"]
def s2bIdentity (emergencyUnauthenticated : Bool) (imsi imei : String) : Username :=
  if emergencyUnauthenticated then .imei imei else .imsi imsi

theorem imsi_on_s2b (i e : String) : s2bIdentity false i e = .imsi i := rfl

/-! ## EAP authentication (clause 4.9) -/

/-- The authentication signalling is independent of the access technology and uses IETF
protocols such as EAP. -/
@[req "REQ-23402-4.9.1-002" "REQ-23402-4.9.1-003" "REQ-23402-4.9.1-004"]
def authenticationProtocol (_accessTechnology : String) : String := "EAP"

theorem same_for_every_access (a b : String) : authenticationProtocol a = authenticationProtocol b :=
  rfl

/-- EAP re-authentication support in the network and in the UE. -/
structure Reauthentication where
  network : Bool
  ue : Bool
  /-- The re-authentication server in the access network. -/
  serverInAccess : Bool
  /-- The re-authentication server in the EPC. -/
  serverInEpc : Bool
  deriving DecidableEq, Repr

/-- A network supporting EAP re-authentication has its server in the access network, in the
EPC, or both, and in the EPC it is collocated with the AAA server or proxy. -/
@[req "REQ-23402-4.9.3-008" "REQ-23402-4.9.3-009" "REQ-23402-4.9.3-010" "REQ-23402-4.9.3-011"]
def Reauthentication.wellFormed (r : Reauthentication) : Bool :=
  !r.network || r.serverInAccess || r.serverInEpc

/-- Re-authentication happens only when both the network and the UE support it, with the AAA
functions and the UE enhanced accordingly. -/
@[req "REQ-23402-4.9.3-006" "REQ-23402-4.9.3-007"]
def Reauthentication.usable (r : Reauthentication) : Bool := r.network && r.ue && r.wellFormed

theorem needs_both (r : Reauthentication) (h : r.usable = true) : r.network ∧ r.ue := by
  simp only [Reauthentication.usable, Bool.and_eq_true] at h
  exact h.1

/-! ## Registration of the AAA server in the HSS (clause 12) -/

/-- What the HSS knows of one user's AAA registration. -/
structure AaaRecord where
  server : Option String
  registered : Bool
  deriving DecidableEq, Repr

/-- The HSS stores the address of the registered AAA server and marks the user registered. -/
@[req "REQ-23402-12.1.1-001"]
def registerAaa (server : String) (_ : AaaRecord) : AaaRecord := ⟨some server, true⟩

/-- At de-registration the HSS deletes the AAA server address. -/
@[req "REQ-23402-12.1.2-001"]
def deregisterAaa (_ : AaaRecord) : AaaRecord := ⟨none, false⟩

theorem deregister_after_register (s : String) (r : AaaRecord) :
    deregisterAaa (registerAaa s r) = ⟨none, false⟩ := rfl

/-- The MPS subscription is part of the subscription data. -/
@[req "REQ-23402-12.1.1-002"]
def withMps (mps : Bool) (data : List String) : List String := if mps then "MPS" :: data else data

/-- The reasons the AAA server de-registers on its own. -/
inductive AaaTrigger where
  | ueLeftCoverage | otherEntityDisconnect | reauthenticationFailure
  deriving DecidableEq, Repr

/-- The actions of an AAA initiated de-registration: it de-registers its address, purges the user
data and deactivates tunnels or detaches the UE. A UE that moved to 3GPP access keeps its
PDN GW and APN in the HSS. -/
@[req "REQ-23402-12.1-001" "REQ-23402-12.1-002"]
def aaaDeregistration (_ : AaaTrigger) (movedTo3gpp : Bool) (stored : List (Apn × PgwId)) :
    List String × List (Apn × PgwId) :=
  (["de-register address", "purge user data", "deactivate tunnels or detach"],
    if movedTo3gpp then stored else [])

theorem pgw_kept_for_3gpp (t : AaaTrigger) (s : List (Apn × PgwId)) :
    (aaaDeregistration t true s).2 = s := rfl

/-- An HSS initiated de-registration: purge the user data, mark the user not registered and
detach or deactivate, and the AAA server starts the detach of the UE or of its resources. -/
@[req "REQ-23402-12.1.3-001" "REQ-23402-12.1.3-003"]
def hssDeregistration : List String :=
  ["purge user data", "set not registered", "detach UE or deactivate resources"]

theorem hss_deregistration_detaches : "detach UE or deactivate resources" ∈ hssDeregistration := by
  decide

/-- Cause values of the de-registration from the AAA server. -/
@[req "REQ-23402-12.1.2-002"]
inductive AaaCause where
  | authenticationFailure | ueDetached | chargingSystemRequest
  deriving DecidableEq, Repr

/-- Cause values of the de-registration from the HSS. -/
@[req "REQ-23402-12.1.3-002"]
inductive HssCause where
  | subscriptionWithdrawn | administrativeReason
  deriving DecidableEq, Repr

/-- The AAA server then keeps the HSS informed of the PDN GW of emergency services, as it does
for every change. -/
@[req "REQ-23402-12.1.4-002"]
def updateEmergencyPgw (_old : Option PgwId) (new : PgwId) : Option PgwId := some new

/-! ## Profile updates (clause 12.2) -/

/-- The HSS may send the profile when it changes, restricted to the data of the non-3GPP access
if it knows the access type, and the AAA server may request it. -/
@[req "REQ-23402-12.2-001" "REQ-23402-12.2-002" "REQ-23402-12.2.1-001" "REQ-23402-12.2.1-002"]
def profileUpdate (changed knowsNon3gpp : Bool) (profile non3gppPart : List String) :
    Option (List String) :=
  if changed then some (if knowsNon3gpp then non3gppPart else profile) else none

theorem no_change_no_update (b : Bool) (p n : List String) : profileUpdate false b p n = none := rfl

/-- The AAA server may then update the access network and the PDN GW with the new authorisation
and QoS data. -/
@[req "REQ-23402-12.2.1-003"]
def propagate (update : Option (List String)) : List String :=
  if update.isSome then ["non-3GPP access network", "PDN GW"] else []

/-- A lost or corrupt profile is asked from the HSS again. -/
@[req "REQ-23402-12.2.2-001" "REQ-23402-12.2.2-002"]
def requestProfile (lost knowsNon3gpp : Bool) : Option Bool :=
  if lost then some knowsNon3gpp else none

/-! ## Static QoS and policy without PCC (clause 4.10.4) -/

/-- Where an access without Gxa, Gxb or S9 gets its static QoS from: the AAA infrastructure. -/
@[req "REQ-23402-4.10.4-001"]
def staticQosForAccess (hasPolicyInterface : Bool) (subscribed : Nat) : Option Nat :=
  if hasPolicyInterface then none else some subscribed

/-- The sources of the PDN GW's QoS parameters for default connectivity: the PCRF, else the
static profile of the AAA server over S6b, or of the ePDG for GTP based S2b. -/
inductive QosSource where
  | pcrf | aaaOverS6b | epdgOverS2b
  deriving DecidableEq, Repr

@[req "REQ-23402-4.10.4-002" "REQ-23402-4.10.4-003" "REQ-23402-4.10.4-004" "REQ-23402-4.10.4-005"]
def qosSource (pcrfAvailable gtpS2b : Bool) : QosSource :=
  if pcrfAvailable then .pcrf else if gtpS2b then .epdgOverS2b else .aaaOverS6b

theorem pcrf_first (g : Bool) : qosSource true g = .pcrf := rfl

/-- The APN-AMBR and default bearer QoS of the AAA server are used only when they were not
received earlier. -/
@[req "REQ-23402-6.2.1-012" "REQ-23402-7.2.1-023"]
def defaultQos (earlier fromAaa : Option (Nat × Nat)) : Option (Nat × Nat) :=
  earlier.orElse fun _ => fromAaa

theorem earlier_wins (a b : Nat × Nat) : defaultQos (some a) (some b) = some a := rfl

/-- A UE able to use several bearer control modes signals them to the gateway policy function,
which signals the selected mode back. -/
@[req "REQ-23402-4.10.4-006" "REQ-23402-4.10.4-007"]
def selectBcm (ue gateway : List String) : Option String := ue.find? gateway.contains

theorem bcm_supported (u g : List String) (m : String) (h : selectBcm u g = some m) : m ∈ u ∧ m ∈ g :=
  ⟨List.mem_of_find?_eq_some h, List.contains_iff_mem.1 (List.find?_some h)⟩

/-! ## Trust and roaming policy (clause 4.3) -/

/-- The HSS or AAA server takes the VPLMN policy, returned by the proxy or in the roaming
agreement, into account. -/
@[req "REQ-23402-4.3.1.2-001"]
def allowedByRoaming (hplmnAllows vplmnAllows : Bool) : Bool := hplmnAllows && vplmnAllows

/-- Trust is a property of the access network, the same for all the PDNs the UE reaches through
it. -/
@[req "REQ-23402-4.3.1.2-002"]
def trustOfConnection (networkTrusted : String → Bool) (network : String) (_pdn : Apn) : Bool :=
  networkTrusted network

theorem same_trust_for_all_pdns (t : String → Bool) (n : String) (a b : Apn) :
    trustOfConnection t n a = trustOfConnection t n b := rfl

/-! ## WLAN location and ANDSF privacy -/

/-- The AAA server may hold the location for a later request of the ePDG. -/
@[req "REQ-23402-7.2.5-001"]
def storeAtAuthorization (location : Option String) : Option String := location

end FiveGLean.TS23402
