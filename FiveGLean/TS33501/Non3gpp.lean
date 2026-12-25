/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.SecondaryAuth
import FiveGLean.TS33501.NasProtection

/-!
# TS 33.501 clauses 7, 7A and 7B: security of non-3GPP access

Untrusted access through the N3IWF, trusted access through the TNGF, devices without 5G NAS
behind a TWIF, and wireline access through the W-AGF. Each registration procedure is an
executable list of messages; the theorems state the requirements as properties of that list.
In the converted text the requirements of all these procedures are numbered under clause
7.2.1. IKEv2, IPsec and EAP contents are not modelled byte by byte.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf FiveGLean.TS24501.Security

/-! ## Trust decision (clause 7.1) -/

/-- The home operator treats a non-3GPP access as trusted only when every
security feature group is sufficient, and may also decide on other grounds. -/
def accessTrusted (groupsSufficient : List Bool) (otherReasons : Bool) : Bool :=
  groupsSufficient.all id && !otherReasons

theorem insufficient_group_untrusted (g : List Bool) (o : Bool) (h : false ∈ g) :
    accessTrusted g o = false := by
  have : g.all id = false := by simpa using h
  simp [accessTrusted, this]

/-- The decision of the home operator: it may keep trusting an access whose security feature
groups are not all sufficient, and may refuse trust for other reasons. -/
def operatorTrusts (groupsSufficient : List Bool) (toleratesInsufficient otherReasons : Bool) :
    Bool :=
  (groupsSufficient.all id || toleratesInsufficient) && !otherReasons

/-- With an insufficient group the operator may identify the access as untrusted, and it is
not forced to; reasons unrelated to the groups may also decide. -/
@[req "REQ-33501-7.1-001"]
theorem insufficient_may_be_untrusted (g : List Bool) (h : false ∈ g) :
    operatorTrusts g false false = false ∧ operatorTrusts g true false = true ∧
      operatorTrusts g true true = false := by
  have : g.all id = false := by simpa using h
  simp [operatorTrusts, this]

/-- Reasons that have nothing to do with the security feature groups are enough to make the
access untrusted, whatever the groups are and whatever the operator tolerates. -/
@[req "REQ-33501-7.1-002" "REQ-33501-7.2.1-045"]
theorem other_reasons_may_decide (g : List Bool) (tolerates : Bool) :
    operatorTrusts g (toleratesInsufficient := tolerates) (otherReasons := true) = false := by
  simp [operatorTrusts]

@[req "REQ-33501-7.2.1-044"]
theorem sufficient_groups_may_be_trusted (g : List Bool) (h : ∀ b ∈ g, b = true) :
    accessTrusted g false = true ∧ accessTrusted g true = false := by
  have : g.all id = true := by simpa using h
  simp [accessTrusted, this]

/-- One trust relationship per access network, for all data networks. -/
def trustForDn (trust : Bool) (_dn : String) : Bool := trust

theorem trust_same_for_all_dns (t : Bool) (a b : String) : trustForDn t a = trustForDn t b := rfl

/-- One rule of a trust policy: the access network, the data network, and whether the access
is trusted for it. -/
structure TrustRule where
  access : String
  dn : String
  trusted : Bool
  deriving DecidableEq, Repr

/-- A policy is admissible only if no access network is trusted for one data network and
untrusted for another. -/
def trustPolicyConsistent (rules : List TrustRule) : Bool :=
  rules.all fun a => rules.all fun b => a.access != b.access || a.trusted == b.trusted

#guard trustPolicyConsistent [⟨"a", "internet", true⟩, ⟨"a", "ims", true⟩, ⟨"b", "ims", false⟩]
#guard !trustPolicyConsistent [⟨"a", "internet", true⟩, ⟨"a", "ims", false⟩]

/-- A trust policy is taken into use only when it is consistent over the data networks. -/
def acceptTrustPolicy (rules : List TrustRule) : Option (List TrustRule) :=
  if trustPolicyConsistent rules then some rules else none

/-- In a policy that is taken into use, two rules for the same access network give the same
trust, whatever their data networks: no data network is reached over it as trusted and another
one as untrusted. -/
@[req "REQ-33501-7.1-004"]
theorem accepted_policy_same_trust_for_all_dns (rules policy : List TrustRule)
    (h : acceptTrustPolicy rules = some policy) :
    ∀ a ∈ policy, ∀ b ∈ policy, a.access = b.access → a.trusted = b.trusted := by
  unfold acceptTrustPolicy at h
  split at h
  · rename_i hc
    cases h
    intro a ha b hb hab
    have := List.all_eq_true.mp (List.all_eq_true.mp hc a ha) b hb
    simpa [hab] using this
  · cases h

/-- The USIM list of trusted access networks takes precedence over the list
pre-configured in the ME. -/
@[req "REQ-33501-7.1-006"]
def trustedList (usim me : Option (List String)) : List String := (usim.or me).getD []

/-! ## Nodes and messages -/

inductive Node where
  | ue | n3iwf | tngf | tnap | n5cw | twap | twif | rg | wagf | fnRg | aun3
  | amf | seaf | ausf | udm | sidf
  deriving DecidableEq, Repr

inductive Via where
  | ikev2 | eap5g | l2 | aaa | n2 | ipsec | wcp | n1 | sba | internal
  deriving DecidableEq, Repr

/-- The identity a device presents. -/
inductive UeId where
  | guti (g : Nat)
  | suci (scheme value : Nat)
  | nai (value : Nat)
  deriving DecidableEq, Repr

structure RegRequest where
  identity : UeId
  protected_ : Bool
  capabilities : Nat
  initial : Bool := true
  aun3 : Bool := false
  deriving DecidableEq, Repr

inductive Msg where
  | ikeAuthRequest (authPayload : Bool) (randomId : Nat) (certReq : Bool)
  | ikeAuthResponse (identity : String) (cert : Bool) (start5g : Bool)
  | ikeInit
  | ikeAuth (identity : UeId)
  | registration (r : RegRequest)
  | authentication
  | anchorKey (kseaf : Octets) (eapSuccess : Bool)
  | kamfTransfer (kamf : Octets)
  | smc (connection : Nat) (eapSuccess : Bool) (nullAlgorithms : Bool)
  | smcComplete
  | contextSetupRequest (key : Option Octets)
  | contextSetupResponse
  | eapSuccess
  | eapFailure
  | registrationAccept (guti : Option Nat)
  | registrationReject (ciphered integrity : Bool)
  | registrationComplete
  | notificationRequest (tngfAddress : Nat)
  | notificationResponse
  | tnapKey (key : Octets)
  | nai (identity : UeId)
  | identityRequest
  | identityResponse (identity : UeId)
  | authenticateRequest (identity : UeId) (authenticated aun3 : Bool)
  | udmGet (identity : UeId) (indication : Bool)
  | udmResponse (authRequired msk : Bool) (vector : Option (Octets × Octets))
  | authResponse (authRequired : Bool)
  | challenge
  | challengeResponse
  | success (msk : Bool) (key : Octets)
  deriving DecidableEq, Repr

structure Step where
  src : Node
  dst : Node
  via : Via
  msg : Msg
  deriving DecidableEq, Repr

/-! ## Authentication decision and security mode -/

/-- What the AMF does with the registration. -/
inductive An3Auth where
  | reuse
  | activateNewer
  | authenticate
  deriving DecidableEq, Repr

/-- The AMF verifies a request only when it carries a 5G-GUTI and is integrity protected. -/
def amfVerifies (r : RegRequest) (macOk : Bool) : Bool :=
  r.protected_ && (match r.identity with | .guti _ => true | _ => false) && macOk

theorem amf_verifies_protected_guti (r : RegRequest) (m : Bool) (h : amfVerifies r m = true) :
    r.protected_ = true ∧ (∃ g, r.identity = .guti g) ∧ m = true := by
  unfold amfVerifies at h
  cases hid : r.identity <;> simp [hid] at h
  exact ⟨h.1, ⟨_, rfl⟩, h.2⟩

/-- On a registration with a 5G-GUTI that is integrity protected, the AMF verifies the
message with the security context it keeps for that 5G-GUTI. `none`: no such message or no
context, so nothing is verified. -/
@[req "REQ-33501-7.2.1-015" "REQ-33501-7.2.1-092"]
def amfVerifyWithContext (A : Algorithms) (contexts : Nat → Option SecCtx) (bearer : Fin 32)
    (guaranteed : Bool) (choice : Estimate) (identity : UeId) (message : Pdu) : Option Bool :=
  match identity, message with
  | .guti g, .sealed s =>
    (contexts g).map fun ctx =>
      match check A ctx bearer .uplink guaranteed choice s with
      | .ok .. => true
      | .fail => false
  | _, _ => none

def amfOnAn3Registration (verified newerOn3gpp decides : Bool) : An3Auth :=
  if !verified || decides then .authenticate
  else if newerOn3gpp then .activateNewer else .reuse

/-- The Registration Request of a UE: the 5G-GUTI and integrity protection with a security
context, else the SUCI. -/
def an3Request (suci : Nat) (guti : Option Nat) (capabilities : Nat) : RegRequest :=
  match guti with
  | some g => ⟨.guti g, true, capabilities, true, false⟩
  | none => ⟨.suci 1 suci, false, capabilities, true, false⟩

/-- The primary authentication of clause 6.1.3 between `device` and the AUSF, relayed by
`relay`, ending with K_SEAF at the SEAF and K_AMF at the AMF. -/
def primaryAuthSteps (device relay : Node) (up down : Via) (method : AuthMethod)
    (kseaf supi abba : Octets) : List Step :=
  [⟨.amf, .ausf, .sba, .authentication⟩, ⟨.amf, relay, .n2, .authentication⟩,
   ⟨relay, device, down, .authentication⟩, ⟨device, relay, up, .authentication⟩,
   ⟨relay, .amf, .n2, .authentication⟩,
   ⟨.ausf, .seaf, .sba, .anchorKey kseaf (method == .eapAkaPrime)⟩,
   ⟨.seaf, .amf, .internal, .kamfTransfer (kamf kseaf supi abba)⟩]

/-- The NAS SMC for NAS connection identifier 0x02, relayed to the device. -/
def securityModeSteps (device relay : Node) (up down : Via) (eapSuccess : Bool) : List Step :=
  [⟨.amf, relay, .n2, .smc 2 eapSuccess false⟩, ⟨relay, device, down, .smc 2 eapSuccess false⟩,
   ⟨device, relay, up, .smcComplete⟩, ⟨relay, .amf, .n2, .smcComplete⟩]

def authAndSmc (device relay : Node) (up down : Via) (auth : An3Auth) (method : AuthMethod)
    (kseaf supi abba : Octets) : List Step :=
  match auth with
  | .reuse => []
  | .activateNewer => securityModeSteps device relay up down false
  | .authenticate =>
    primaryAuthSteps device relay up down method kseaf supi abba ++
      securityModeSteps device relay up down (method == .eapAkaPrime)

/-- Once the AMF decides to authenticate the device, the UE or the 5G-RG, the first thing it
sends is the key request to the AUSF, over the service based interface. -/
@[req "REQ-33501-7.2.1-020" "REQ-33501-7.2.1-097"]
theorem authentication_starts_with_key_request (device relay : Node) (up down : Via)
    (method : AuthMethod) (kseaf supi abba : Octets) :
    (authAndSmc device relay up down .authenticate method kseaf supi abba).head? =
      some ⟨.amf, .ausf, .sba, .authentication⟩ := rfl

/-- A verified registration with no newer context reuses the existing one: neither primary
authentication nor a NAS SMC follows. -/
theorem verified_current_context_reused (device relay : Node) (up down : Via)
    (method : AuthMethod) (kseaf supi abba : Octets) :
    authAndSmc device relay up down (amfOnAn3Registration true false false) method kseaf supi
      abba = [] := rfl

/-- When the integrity of the registration is verified and no newer context was activated over
3GPP access, the AMF reuses the context: no authentication and no NAS SMC follows. It may still
decide to authenticate. -/
@[req "REQ-33501-7.2.1-001" "REQ-33501-7.2.1-016" "REQ-33501-7.2.1-093"]
theorem verified_registration_may_skip_authentication (device relay : Node) (up down : Via)
    (method : AuthMethod) (kseaf supi abba : Octets) :
    authAndSmc device relay up down
        (amfOnAn3Registration (verified := true) (newerOn3gpp := false) (decides := false))
        method kseaf supi abba = [] ∧
      amfOnAn3Registration (verified := true) (newerOn3gpp := false) (decides := true) =
        .authenticate :=
  ⟨rfl, rfl⟩

/-- A verified registration with a newer context activated on the other access: the NAS SMC
follows, without primary authentication. -/
theorem verified_newer_context_activated (device relay : Node) (up down : Via)
    (method : AuthMethod) (kseaf supi abba : Octets) :
    authAndSmc device relay up down (amfOnAn3Registration true true false) method kseaf supi
      abba = securityModeSteps device relay up down false := rfl

/-- A registration that is not verified leads to primary authentication, then the NAS SMC. -/
theorem unverified_authenticates (newer decides : Bool) (device relay : Node) (up down : Via)
    (method : AuthMethod) (kseaf supi abba : Octets) :
    authAndSmc device relay up down (amfOnAn3Registration false newer decides) method kseaf
      supi abba = primaryAuthSteps device relay up down method kseaf supi abba ++
        securityModeSteps device relay up down (method == .eapAkaPrime) := rfl

/-- With the integrity verified and a newer context activated over 3GPP access, authentication
is skipped and the AMF activates the newer context with a NAS SMC. -/
@[req "REQ-33501-7.2.1-017" "REQ-33501-7.2.1-094"]
theorem newer_context_taken_into_use (device relay : Node) (up down : Via)
    (method : AuthMethod) (kseaf supi abba : Octets) :
    amfOnAn3Registration (verified := true) (newerOn3gpp := true) (decides := false) =
        .activateNewer ∧
      authAndSmc device relay up down .activateNewer method kseaf supi abba =
        securityModeSteps device relay up down (eapSuccess := false) :=
  ⟨rfl, rfl⟩

/-- A registration whose integrity is not verified is authenticated. -/
@[req "REQ-33501-7.2.1-018" "REQ-33501-7.2.1-095"]
theorem failed_verification_authenticates (newer decides : Bool) :
    amfOnAn3Registration (verified := false) (newerOn3gpp := newer) (decides := decides) =
      .authenticate :=
  rfl

/-! ## Untrusted access through the N3IWF (clause 7.2.1) -/

/-- The first IKE_AUTH request: no AUTH payload (EAP is used), a random key id as
identity, and a certificate request when the root certificate is provisioned. -/
def ueIkeAuthInit (random : Nat) (hasRootCert : Bool) : Msg :=
  .ikeAuthRequest false random hasRootCert

/-- The UE confirms that the N3IWF identity of the response is the one it selected, whether or
not it asked for the certificate. If it asked, the certificate must also be there, validate and
name the selected N3IWF. Otherwise the connection fails. -/
def ueChecksN3iwf (requested : Bool) (cert : Option (Bool × String))
    (identity selected : String) : Bool :=
  identity == selected && (!requested || match cert with
    | some (valid, name) => valid && name == selected
    | none => false)

/-- A connection on which the UE asked for the certificate goes on only when the certificate
of the N3IWF validates and the N3IWF identity is the one the UE selected. -/
@[req "REQ-33501-7.2.1-008"]
theorem accepted_certificate_valid_and_for_selected (certificateValidates : Bool)
    (certificateName identity selected : String)
    (h : ueChecksN3iwf (requested := true) (cert := some (certificateValidates, certificateName))
      identity selected = true) :
    certificateValidates = true ∧ certificateName = selected ∧ identity = selected := by
  simp [ueChecksN3iwf] at h
  exact ⟨h.2.1, h.2.2, h.1⟩

structure UntrustedCase where
  randomId : Nat
  rootCert : Bool
  n3iwfName : String
  n3iwfCert : Option (Bool × String)
  selected : String
  suci : Nat
  guti : Option Nat
  capabilities : Nat
  macOk : Bool
  newerOn3gpp : Bool
  amfAuthenticatesAnyway : Bool
  method : AuthMethod
  kseaf : Octets
  supi : Octets
  abba : Octets
  ulCount : UInt32
  keyDelivered : Bool
  sliceAppropriate : Bool

def UntrustedCase.request (c : UntrustedCase) : RegRequest :=
  an3Request c.suci c.guti c.capabilities

def UntrustedCase.auth (c : UntrustedCase) : An3Auth :=
  amfOnAn3Registration (amfVerifies c.request c.macOk) c.newerOn3gpp c.amfAuthenticatesAnyway

def UntrustedCase.kn3iwfKey (c : UntrustedCase) : Octets :=
  kgnb (kamf c.kseaf c.supi c.abba) c.ulCount .nonThreeGpp

/-- IKE_AUTH and the certificate exchange of steps 3 and 4. -/
def n3iwfOpening (c : UntrustedCase) : List Step :=
  [⟨.ue, .n3iwf, .ikev2, ueIkeAuthInit c.randomId c.rootCert⟩,
   ⟨.n3iwf, .ue, .ikev2, .ikeAuthResponse c.n3iwfName c.rootCert true⟩]

/-- A NAS message between the UE and the N3IWF: over the IPsec SA once it is established, in
EAP-5G before. -/
def ueN3iwfNas (saEstablished toUe : Bool) (msg : Msg) : Step :=
  ⟨if toUe then .n3iwf else .ue, if toUe then .ue else .n3iwf,
    if saEstablished then .ipsec else .eap5g, msg⟩

/-- What follows the IPsec SA: Registration Accept, or Reject for an unsuited slice. -/
def n3iwfOutcome (c : UntrustedCase) : List Step :=
  if c.sliceAppropriate then
    [⟨.amf, .n3iwf, .n2, .registrationAccept none⟩,
     ueN3iwfNas (saEstablished := true) (toUe := true) (.registrationAccept none)]
  else
    [⟨.amf, .n3iwf, .n2, .registrationReject true true⟩,
     ueN3iwfNas (saEstablished := true) (toUe := true) (.registrationReject true true)]

/-- Steps 12 to 17: K_N3IWF, the IPsec SA and the outcome. -/
def n3iwfKeySteps (c : UntrustedCase) : List Step :=
  if c.keyDelivered then
    [⟨.amf, .n3iwf, .n2, .contextSetupRequest (some c.kn3iwfKey)⟩, ⟨.n3iwf, .ue, .eap5g, .eapSuccess⟩,
     ⟨.ue, .n3iwf, .ikev2, .ikeAuth c.request.identity⟩,
     ⟨.n3iwf, .amf, .n2, .contextSetupResponse⟩] ++ n3iwfOutcome c
  else
    [⟨.amf, .n3iwf, .n2, .contextSetupRequest none⟩, ⟨.n3iwf, .ue, .eap5g, .eapFailure⟩]

/-- Registration through the N3IWF (Figure 7.2.1-1). -/
def untrustedTrace (c : UntrustedCase) : List Step :=
  n3iwfOpening c ++
    if ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected then
      [⟨.ue, .n3iwf, .eap5g, .registration c.request⟩, ⟨.n3iwf, .amf, .n2, .registration c.request⟩]
        ++ authAndSmc .ue .n3iwf .eap5g .eap5g c.auth c.method c.kseaf c.supi c.abba
        ++ n3iwfKeySteps c
    else []

/-- A UE that asked for the certificate and gets none, and a UE whose confirmation of the
identity fails (the certificate it asked for names another N3IWF, or the identity of the
response is not the selected one), fails the connection: nothing follows the IKE_AUTH
response. -/
@[req "REQ-33501-7.2.1-009"]
theorem missing_or_wrong_cert_fails (c : UntrustedCase)
    (h : (c.rootCert = true ∧
        (c.n3iwfCert = none ∨ ∃ v n, c.n3iwfCert = some (v, n) ∧ n ≠ c.selected)) ∨
      c.n3iwfName ≠ c.selected) :
    untrustedTrace c = n3iwfOpening c := by
  have : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = false := by
    rcases h with ⟨hr, h | ⟨v, n, h, hn⟩⟩ | h
    · simp [ueChecksN3iwf, hr, h]
    · simp [ueChecksN3iwf, hr, h, hn]
    · simp [ueChecksN3iwf, h]
  simp [untrustedTrace, this]

/-- The IDi payload of IKEv2: its ID type and its value. -/
structure IkeId where
  idType : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- ID_KEY_ID of RFC 7296. -/
def idKeyId : Nat := 11

/-- The UE sets IDi to the type ID_KEY_ID with a random number as value. -/
@[req "REQ-33501-7.2.1-004"]
def ueIdi (random : Nat) : IkeId := ⟨idKeyId, random⟩

@[req "REQ-33501-7.2.1-002" "REQ-33501-7.2.1-005"]
theorem first_ike_auth (c : UntrustedCase) :
    (untrustedTrace c).head? =
      some ⟨.ue, .n3iwf, .ikev2, .ikeAuthRequest false c.randomId c.rootCert⟩ := rfl

/-- The first IKE_AUTH request of the UE has no AUTH payload, so that EAP is used. -/
@[req "REQ-33501-7.2.1-003"]
theorem first_ike_auth_without_auth_payload (c : UntrustedCase) :
    (untrustedTrace c).head? =
      some ⟨.ue, .n3iwf, .ikev2, .ikeAuthRequest (authPayload := false)
        (randomId := c.randomId) (certReq := c.rootCert)⟩ :=
  rfl

theorem cert_requested_and_sent (c : UntrustedCase) (h : c.rootCert = true) :
    ⟨.ue, .n3iwf, .ikev2, .ikeAuthRequest false c.randomId true⟩ ∈ untrustedTrace c ∧
      ⟨.n3iwf, .ue, .ikev2, .ikeAuthResponse c.n3iwfName true true⟩ ∈ untrustedTrace c := by
  simp [untrustedTrace, n3iwfOpening, ueIkeAuthInit, h]

/-- A UE provisioned with the N3IWF root certificate includes CERTREQ in its IKE_AUTH request,
and the N3IWF then includes the CERT payload in its response. -/
@[req "REQ-33501-7.2.1-006" "REQ-33501-7.2.1-007"]
theorem certreq_answered_with_cert (c : UntrustedCase) (provisioned : c.rootCert = true) :
    ⟨.ue, .n3iwf, .ikev2, .ikeAuthRequest (authPayload := false) (randomId := c.randomId)
        (certReq := true)⟩ ∈ untrustedTrace c ∧
      ⟨.n3iwf, .ue, .ikev2, .ikeAuthResponse (identity := c.n3iwfName) (cert := true)
        (start5g := true)⟩ ∈ untrustedTrace c :=
  cert_requested_and_sent c provisioned

@[req "REQ-33501-7.2.1-010"]
theorem request_with_suci (c : UntrustedCase) (hg : c.guti = none)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    ⟨.ue, .n3iwf, .eap5g, .registration ⟨.suci 1 c.suci, false, c.capabilities, true, false⟩⟩
      ∈ untrustedTrace c := by
  simp [untrustedTrace, h, UntrustedCase.request, an3Request, hg]

/-- A UE that holds a 5G-GUTI and a security context from 3GPP access integrity protects the
Registration Request and identifies itself with the 5G-GUTI instead of the SUCI. -/
@[req "REQ-33501-7.2.1-011"]
theorem request_with_context_protected_with_guti (suci guti capabilities : Nat) :
    let request := an3Request suci (guti := some guti) capabilities
    request.protected_ = true ∧ request.identity = .guti guti :=
  ⟨rfl, rfl⟩

/-- The N3IWF asks for no EAP identity. -/
@[req "REQ-33501-7.2.1-012"]
theorem no_identity_request (c : UntrustedCase) :
    ∀ s ∈ untrustedTrace c, s.msg ≠ .identityRequest := by
  have h : (untrustedTrace c).all (fun s => s.msg != .identityRequest) = true := by
    unfold untrustedTrace n3iwfOpening ueIkeAuthInit n3iwfKeySteps n3iwfOutcome ueN3iwfNas authAndSmc
    cases c.auth <;> cases ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected <;>
      cases c.keyDelivered <;> cases c.sliceAppropriate <;>
      simp [primaryAuthSteps, securityModeSteps]
  intro s hs
  simpa using List.all_eq_true.mp h s hs

/-- A UE that gets an EAP Identity request anyway ignores it or repeats its SUCI. -/
def ueOnIdentityRequest (ignore : Bool) (sent : RegRequest) : Option Msg :=
  match sent.identity with
  | .suci .. => if ignore then none else some (.identityResponse sent.identity)
  | _ => none

/-- The only identity a UE answers with is the SUCI of its Registration Request. -/
theorem identity_reply_is_sent_suci (i : Bool) (sent : RegRequest) (v : UeId)
    (h : ueOnIdentityRequest i sent = some (.identityResponse v)) :
    v = sent.identity ∧ ∃ scheme value, v = .suci scheme value := by
  unfold ueOnIdentityRequest at h
  split at h
  · rename_i hs
    cases i <;> simp at h
    subst h
    exact ⟨rfl, _, _, hs⟩
  · cases h

/-- A UE that gets an EAP Identity request may ignore it, and otherwise answers with the SUCI
that it sent in the Registration Request. -/
@[req "REQ-33501-7.2.1-013"]
theorem ue_may_ignore_or_repeat_suci (sent : RegRequest) (scheme value : Nat)
    (h : sent.identity = .suci scheme value) :
    ueOnIdentityRequest (ignore := true) sent = none ∧
      ueOnIdentityRequest (ignore := false) sent = some (.identityResponse sent.identity) := by
  simp [ueOnIdentityRequest, h]

theorem authentication_delivers_anchor_key (c : UntrustedCase) (ha : c.auth = .authenticate)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    ⟨.amf, .ausf, .sba, .authentication⟩ ∈ untrustedTrace c ∧
      ⟨.ausf, .seaf, .sba, .anchorKey c.kseaf (c.method == .eapAkaPrime)⟩ ∈ untrustedTrace c := by
  simp [untrustedTrace, h, ha, authAndSmc, primaryAuthSteps]

/-- With EAP-AKA' the message in which the AUSF gives the SEAF the anchor key includes the
EAP-Success. -/
@[req "REQ-33501-7.2.1-024"]
theorem eap_aka_prime_anchor_key_with_success (c : UntrustedCase) (ha : c.auth = .authenticate)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true)
    (aka : c.method = .eapAkaPrime) :
    ⟨.ausf, .seaf, .sba, .anchorKey (kseaf := c.kseaf) (eapSuccess := true)⟩ ∈
      untrustedTrace c := by
  have := (authentication_delivers_anchor_key c ha h).2
  simpa [aka] using this

/-- The final authentication message from the home network: the AUSF sends the SEAF the
K_SEAF it derived from K_AUSF and the serving network name. -/
@[req "REQ-33501-7.2.1-022" "REQ-33501-7.2.1-099"]
def ausfFinalMessage (kausf snn : Octets) (method : AuthMethod) : Step :=
  ⟨.ausf, .seaf, .sba, .anchorKey (FiveGLean.Crypto.Kdf.kseaf kausf snn)
    (method == .eapAkaPrime)⟩

/-- Authentication yields K_SEAF, from which the SEAF derives K_AMF for the AMF. -/
@[req "REQ-33501-7.2.1-023" "REQ-33501-7.2.1-100"]
theorem seaf_sends_kamf (c : UntrustedCase) (ha : c.auth = .authenticate)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    ⟨.seaf, .amf, .internal, .kamfTransfer (kamf c.kseaf c.supi c.abba)⟩ ∈ untrustedTrace c := by
  simp [untrustedTrace, h, ha, authAndSmc, primaryAuthSteps]

/-- The SMC for connection 0x02 goes to the N3IWF, carrying EAP-Success after EAP-AKA';
the N3IWF forwards it in an EAP-Request/5G-NAS, and the answer goes back the same way. -/
@[req "REQ-33501-7.2.1-025" "REQ-33501-7.2.1-027"]
theorem smc_for_non3gpp_connection (c : UntrustedCase) (ha : c.auth ≠ .reuse)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    let eapSuccess := c.auth == .authenticate && c.method == .eapAkaPrime
    ⟨.amf, .n3iwf, .n2, .smc 2 eapSuccess false⟩ ∈ untrustedTrace c ∧
      ⟨.n3iwf, .ue, .eap5g, .smc 2 eapSuccess false⟩ ∈ untrustedTrace c := by
  revert ha
  cases ha' : c.auth <;> simp [untrustedTrace, h, ha', authAndSmc, securityModeSteps]

/-- With EAP-AKA' the AMF puts the EAP-Success received from the AUSF into the NAS SMC. -/
@[req "REQ-33501-7.2.1-026"]
theorem eap_aka_prime_smc_with_success (c : UntrustedCase) (ha : c.auth = .authenticate)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true)
    (aka : c.method = .eapAkaPrime) :
    ⟨.amf, .n3iwf, .n2, .smc (connection := 2) (eapSuccess := true)
      (nullAlgorithms := false)⟩ ∈ untrustedTrace c := by
  have := (smc_for_non3gpp_connection c (by simp [ha]) h).1
  simpa [ha, aka] using this

@[req "REQ-33501-7.2.1-029" "REQ-33501-7.2.1-030"]
theorem smc_complete_relayed (c : UntrustedCase) (ha : c.auth ≠ .reuse)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    ⟨.ue, .n3iwf, .eap5g, .smcComplete⟩ ∈ untrustedTrace c ∧
      ⟨.n3iwf, .amf, .n2, .smcComplete⟩ ∈ untrustedTrace c := by
  revert ha
  cases ha' : c.auth <;> simp [untrustedTrace, h, ha', authAndSmc, securityModeSteps]

/-- The AMF computes K_N3IWF with the uplink NAS COUNT of connection 0x02 and sends it in the
Initial Context Setup Request. -/
@[req "REQ-33501-7.2.1-031"]
theorem kn3iwf_in_context_setup (c : UntrustedCase) (hk : c.keyDelivered = true)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    ⟨.amf, .n3iwf, .n2, .contextSetupRequest (some (kgnb (kamf c.kseaf c.supi c.abba) c.ulCount
      .nonThreeGpp))⟩ ∈ untrustedTrace c := by
  simp [untrustedTrace, h, n3iwfKeySteps, hk, UntrustedCase.kn3iwfKey]

/-- K_N3IWF, K_TNGF and K_WAGF: from K_AMF with the uplink NAS COUNT of the
connection and the non-3GPP access type. -/
def kn3iwf (kamfKey : Octets) (uplinkCount : UInt32) : Octets := kgnb kamfKey uplinkCount .nonThreeGpp

/-- The AMF computes K_WAGF as K_N3IWF of Annex A.9, with the uplink NAS COUNT that belongs
to NAS connection identifier 0x02. -/
@[req "REQ-33501-7.2.1-106"]
def amfComputeKwagf (kamfKey : Octets) (uplinkNasCountOfConnection : Nat → UInt32) : Octets :=
  kgnb kamfKey (uplinkNasCountOfConnection 0x02) (accessType := .nonThreeGpp)

/-- Freshness: two different uplink NAS COUNT values give two different KDF input strings
for K_N3IWF from the same K_AMF, so a new connection never reuses the input of an old one. -/
theorem kn3iwf_input_fresh (c d : UInt32) (h : c ≠ d) :
    inputString [fcKgnb] [natBE 4 c.toNat, [AccessType.nonThreeGpp.code]] ≠
    inputString [fcKgnb] [natBE 4 d.toNat, [AccessType.nonThreeGpp.code]] := by
  intro e
  have := inputString_injective _ _ _ (by simp [natBE]) (by simp [natBE]) e
  have h1 : natBE 4 c.toNat = natBE 4 d.toNat := (List.cons.inj this).1
  have hc : c.toNat < 2 ^ 32 := by
    exact c.toBitVec.isLt
  have hd : d.toNat < 2 ^ 32 := by
    exact d.toBitVec.isLt
  have h2 := natBE4_injective hc hd h1
  exact h (UInt32.toNat_inj.mp h2)

/-- Separation from the 3GPP access key: K_N3IWF and K_gNB derived from the same K_AMF and
the same COUNT have different input strings, thanks to the access type distinguisher. -/
theorem kn3iwf_input_ne_kgnb (c : UInt32) :
    inputString [fcKgnb] [natBE 4 c.toNat, [AccessType.nonThreeGpp.code]] ≠
    inputString [fcKgnb] [natBE 4 c.toNat, [AccessType.threeGpp.code]] :=
  (kgnb_input_separation c).symm

/-- Without the key there is no IPsec SA: EAP-Failure. With it the SA is set up with the key
as the MSK of IKEv2. -/
inductive N3iwfStep where
  | eapFailure
  /-- IKEv2 goes on with `msk` as its key. -/
  | ipsecEstablished (msk : Octets)
  deriving DecidableEq, Repr

def n3iwfOnKey (key : Option Octets) : N3iwfStep :=
  match key with
  | some k => .ipsecEstablished k
  | none => .eapFailure

@[req "REQ-33501-7.2.1-032"]
theorem no_key_eap_failure (c : UntrustedCase) (hk : c.keyDelivered = false)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    n3iwfOnKey none = .eapFailure ∧ ⟨.n3iwf, .ue, .eap5g, .eapFailure⟩ ∈ untrustedTrace c := by
  simp [n3iwfOnKey, untrustedTrace, h, n3iwfKeySteps, hk]

@[req "REQ-33501-7.2.1-033"]
theorem context_setup_answered (c : UntrustedCase) (hk : c.keyDelivered = true)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    [⟨.ue, .n3iwf, .ikev2, .ikeAuth c.request.identity⟩,
     ⟨.n3iwf, .amf, .n2, .contextSetupResponse⟩] <:+: untrustedTrace c := by
  refine ⟨n3iwfOpening c ++
    [⟨.ue, .n3iwf, .eap5g, .registration c.request⟩, ⟨.n3iwf, .amf, .n2, .registration c.request⟩]
    ++ authAndSmc .ue .n3iwf .eap5g .eap5g c.auth c.method c.kseaf c.supi c.abba
    ++ [⟨.amf, .n3iwf, .n2, .contextSetupRequest (some c.kn3iwfKey)⟩,
      ⟨.n3iwf, .ue, .eap5g, .eapSuccess⟩], n3iwfOutcome c, ?_⟩
  simp [untrustedTrace, h, n3iwfKeySteps, hk]

/-- Where the AMF got the K_AMF of the UE. -/
inductive KamfFrom where
  | seaf
  | otherAmf
  deriving DecidableEq, Repr

/-- On receiving K_AMF, from the SEAF or as K_AMF' from another AMF, the AMF derives
K_N3IWF and sends it to the N3IWF. -/
def amfKn3iwfOnKamf (_ : KamfFrom) (kamfKey : Octets) (uplinkCount : UInt32) : Option Octets :=
  some (kn3iwf kamfKey uplinkCount)

/-- In both cases the N3IWF receives K_N3IWF and uses it as the MSK of IKEv2. -/
@[req "REQ-33501-6.2.2.1-021" "REQ-33501-6.2.2.1-023"]
theorem n3iwf_uses_kn3iwf_as_msk (f : KamfFrom) (kamfKey : Octets) (n : UInt32) :
    n3iwfOnKey (amfKn3iwfOnKamf f kamfKey n) = .ipsecEstablished (kn3iwf kamfKey n) := rfl

/-- A suited N3IWF gets the Registration Accept, which it forwards over the IPsec SA. -/
@[req "REQ-33501-7.2.1-036" "REQ-33501-7.2.1-037"]
theorem accept_forwarded_over_ipsec (c : UntrustedCase) (hk : c.keyDelivered = true)
    (hs : c.sliceAppropriate = true)
    (h : ueChecksN3iwf c.rootCert c.n3iwfCert c.n3iwfName c.selected = true) :
    [⟨.n3iwf, .amf, .n2, .contextSetupResponse⟩,
     ⟨.amf, .n3iwf, .n2, .registrationAccept none⟩,
     ⟨.n3iwf, .ue, .ipsec, .registrationAccept none⟩] <:+: untrustedTrace c := by
  refine ⟨n3iwfOpening c ++
    [⟨.ue, .n3iwf, .eap5g, .registration c.request⟩, ⟨.n3iwf, .amf, .n2, .registration c.request⟩]
    ++ authAndSmc .ue .n3iwf .eap5g .eap5g c.auth c.method c.kseaf c.supi c.abba
    ++ [⟨.amf, .n3iwf, .n2, .contextSetupRequest (some c.kn3iwfKey)⟩,
      ⟨.n3iwf, .ue, .eap5g, .eapSuccess⟩, ⟨.ue, .n3iwf, .ikev2, .ikeAuth c.request.identity⟩],
    [], ?_⟩
  simp [untrustedTrace, h, n3iwfKeySteps, n3iwfOutcome, ueN3iwfNas, hk, hs]

/-- An unsuited one leads to a protected Registration Reject instead. -/
@[req "REQ-33501-7.2.1-035" "REQ-33501-7.2.1-040"]
theorem reject_for_unsuited_slice (c : UntrustedCase) (hk : c.keyDelivered = true)
    (hs : c.sliceAppropriate = false) :
    n3iwfOutcome c = [⟨.amf, .n3iwf, .n2, .registrationReject true true⟩,
      ⟨.n3iwf, .ue, .ipsec, .registrationReject true true⟩] ∧
    ∀ s ∈ n3iwfKeySteps c, ∀ g, s.msg ≠ .registrationAccept g := by
  refine ⟨by simp [n3iwfOutcome, ueN3iwfNas, hs], ?_⟩
  simp [n3iwfKeySteps, n3iwfOutcome, ueN3iwfNas, hk, hs]

/-- Once the IPsec SA is established, every NAS message between the UE and the N3IWF, in
either direction, is sent over it. -/
@[req "REQ-33501-7.2.1-038"]
theorem nas_over_ipsec_afterwards (toUe : Bool) (msg : Msg) :
    (ueN3iwfNas (saEstablished := true) toUe msg).via = .ipsec := rfl

theorem outcome_over_ipsec (c : UntrustedCase) :
    ∀ s ∈ n3iwfOutcome c, (s.src = .ue ∨ s.dst = .ue) → s.via = .ipsec := by
  intro s hs
  unfold n3iwfOutcome ueN3iwfNas at hs
  split at hs <;> simp at hs <;> rcases hs with rfl | rfl <;> simp

/-- The UE takes a Registration Reject only if it is ciphered and passes the integrity check,
which also deciphers it. -/
@[req "REQ-33501-7.2.1-041" "REQ-33501-7.2.1-061"]
def ueOnReject (A : Algorithms) (ctx : SecCtx) (bearer : Fin 32) (guaranteed : Bool)
    (choice : Estimate) (s : Sealed) : Option Octets :=
  if s.sht.ciphered then
    match check A ctx bearer .downlink guaranteed choice s with
    | .ok plain .. => some plain
    | .fail => none
  else none

/-- On the key request the AUSF may initiate the authentication procedure of clause 6.1.3
(`initiates` is its choice): the steps that then follow the key request, or none. -/
@[req "REQ-33501-7.2.1-021" "REQ-33501-7.2.1-098"]
def ausfOnKeyRequest (initiates : Bool) (device relay : Node) (up down : Via)
    (method : AuthMethod) (kseaf supi abba : Octets) : List Step :=
  if initiates then (primaryAuthSteps device relay up down method kseaf supi abba).tail else []

/-- What the UDM may base its choice of an authentication method on. -/
inductive MethodBasis where
  | realm
  | deviceIndicator
  | realmAndIndicator
  | localPolicy
  deriving DecidableEq, Repr

/-- The UDM may select the authentication method from the realm part of the SUPI, the device
indicator, both, or its local policy; `basis` is its choice. -/
@[req "REQ-33501-7.2.1-076"]
def udmSelectMethodBy (basis : MethodBasis) (byRealm : String → AuthMethod)
    (byIndicator : Bool → AuthMethod) (byBoth : String → Bool → AuthMethod)
    (localPolicy : AuthMethod) (realm : String) (deviceIndicator : Bool) : AuthMethod :=
  match basis with
  | .realm => byRealm realm
  | .deviceIndicator => byIndicator deviceIndicator
  | .realmAndIndicator => byBoth realm deviceIndicator
  | .localPolicy => localPolicy

/-! ## Trusted access through the TNGF (clause 7A.2) -/

structure TrustedCase where
  suci : Nat
  guti : Option Nat
  capabilities : Nat
  macOk : Bool
  newerOn3gpp : Bool
  amfAuthenticatesAnyway : Bool
  method : AuthMethod
  kseaf : Octets
  supi : Octets
  abba : Octets
  ulCount : UInt32
  tngfAddress : Nat
  sliceAppropriate : Bool

def TrustedCase.request (c : TrustedCase) : RegRequest := an3Request c.suci c.guti c.capabilities

def TrustedCase.auth (c : TrustedCase) : An3Auth :=
  amfOnAn3Registration (amfVerifies c.request c.macOk) c.newerOn3gpp c.amfAuthenticatesAnyway

def TrustedCase.ktngf (c : TrustedCase) : Octets := kn3iwf (kamf c.kseaf c.supi c.abba) c.ulCount

/-- Registration through a TNAN: EAP-5G directly in layer 2 frames, K_TNGF at the TNGF,
K_TNAP for the TNAP, then IKEv2 with the same identity. -/
def trustedTrace (c : TrustedCase) : List Step :=
  [⟨.ue, .tnap, .l2, .registration c.request⟩, ⟨.tnap, .tngf, .aaa, .registration c.request⟩,
   ⟨.tngf, .amf, .n2, .registration c.request⟩]
  ++ authAndSmc .ue .tngf .l2 .l2 c.auth c.method c.kseaf c.supi c.abba
  ++ [⟨.amf, .tngf, .n2, .contextSetupRequest (some c.ktngf)⟩,
      ⟨.tngf, .tnap, .aaa, .tnapKey (ktnap c.ktngf .tnap)⟩,
      ⟨.tngf, .ue, .l2, .notificationRequest c.tngfAddress⟩,
      ⟨.ue, .tngf, .l2, .notificationResponse⟩, ⟨.tngf, .ue, .l2, .eapSuccess⟩,
      ⟨.ue, .tngf, .ikev2, .ikeInit⟩, ⟨.ue, .tngf, .ikev2, .ikeAuth c.request.identity⟩,
      ⟨.tngf, .amf, .n2, .contextSetupResponse⟩]
  ++ if c.sliceAppropriate then
       [⟨.amf, .tngf, .n2, .registrationAccept none⟩, ⟨.tngf, .ue, .ipsec, .registrationAccept none⟩]
     else
       [⟨.amf, .tngf, .n2, .registrationReject true true⟩,
        ⟨.tngf, .ue, .ipsec, .registrationReject true true⟩]

/-- The AN parameters of the EAP-5G packet on trusted access: the UE Identity Id. -/
structure AnParameters where
  ueIdentity : UeId
  deriving DecidableEq, Repr

/-- The UE puts a UE Identity Id in the AN parameters: its 5G-GUTI when it has one, else its
SUCI. -/
@[req "REQ-33501-7.2.1-049"]
def ueTnanAnParameters (suci : Nat) (guti : Option Nat) : AnParameters :=
  match guti with
  | some g => { ueIdentity := .guti g }
  | none => { ueIdentity := .suci 1 suci }

/-- The first EAP exchange of a trusted access: the UE gives its NAI in a layer 2 frame, and
the TNAP, triggered by it, sends a AAA request to the TNGF. -/
def trustedEapStart (identity : UeId) : List Step :=
  [⟨.ue, .tnap, .l2, .nai identity⟩, ⟨.tnap, .tngf, .aaa, .nai identity⟩]

/-- The EAP messages of the UE on a trusted access travel in layer 2 packets: apart from IKEv2
and what goes over the IPsec SA, every message from or to the UE is a layer 2 one. It starts
with the NAI of the UE, which triggers the AAA request of the TNAP to the TNGF. -/
@[req "REQ-33501-7.2.1-047"]
theorem trusted_eap_in_layer2 (c : TrustedCase) :
    (∀ s ∈ trustedEapStart c.request.identity ++ trustedTrace c,
        (s.src = .ue ∨ s.dst = .ue) → s.via ≠ .ikev2 → s.via ≠ .ipsec → s.via = .l2) ∧
      (trustedEapStart c.request.identity).map (fun s => (s.src, s.dst, s.via)) =
        [(.ue, .tnap, .l2), (.tnap, .tngf, .aaa)] := by
  refine ⟨?_, rfl⟩
  have h : (trustedEapStart c.request.identity ++ trustedTrace c).all (fun s =>
      !(s.src == .ue || s.dst == .ue) || s.via == .ikev2 || s.via == .ipsec ||
        s.via == .l2) = true := by
    unfold trustedEapStart trustedTrace
    cases c.auth <;> cases c.sliceAppropriate <;>
      simp [authAndSmc, primaryAuthSteps, securityModeSteps]
  intro s hs hue hike hips
  have := List.all_eq_true.mp h s hs
  rcases hue with hue | hue <;> simpa [hue, hike, hips] using this

@[req "REQ-33501-7.2.1-048"]
theorem eap5g_not_in_ikev2 (c : TrustedCase) :
    ∀ s ∈ trustedTrace c, s.via = .ikev2 →
      s.msg = .ikeInit ∨ s.msg = .ikeAuth c.request.identity := by
  have h : (trustedTrace c).all (fun s => s.via != .ikev2 || s.msg == .ikeInit ||
      s.msg == .ikeAuth c.request.identity) = true := by
    unfold trustedTrace
    cases c.auth <;> cases c.sliceAppropriate <;>
      simp [authAndSmc, primaryAuthSteps, securityModeSteps]
  intro s hs hv
  have := List.all_eq_true.mp h s hs
  simpa [hv] using this

/-- The TNGF keeps the UE identity as the identifier of the key, and finds it again with
the identity of IKE_AUTH. -/
def tngfFindKey (stored : List (UeId × Octets)) (ueId : UeId) : Option Octets :=
  stored.lookup ueId

/-- The TNGF stores the UE identity of the Registration Request as the identifier of the
key. -/
@[req "REQ-33501-7.2.1-050"]
def tngfStoreKey (stored : List (UeId × Octets)) (r : RegRequest) (k : Octets) :
    List (UeId × Octets) :=
  (r.identity, k) :: stored

theorem tngf_stored_key_found (t : List (UeId × Octets)) (r : RegRequest) (k : Octets) :
    tngfFindKey (tngfStoreKey t r k) r.identity = some k := by
  simp [tngfFindKey, tngfStoreKey]

@[req "REQ-33501-7.2.1-054" "REQ-33501-7.2.1-055"]
theorem ue_ike_with_same_identity (c : TrustedCase) :
    [⟨.tngf, .ue, .l2, .notificationRequest c.tngfAddress⟩,
     ⟨.ue, .tngf, .l2, .notificationResponse⟩, ⟨.tngf, .ue, .l2, .eapSuccess⟩,
     ⟨.ue, .tngf, .ikev2, .ikeInit⟩, ⟨.ue, .tngf, .ikev2, .ikeAuth c.request.identity⟩]
      <:+: trustedTrace c ∧
      ⟨.ue, .tnap, .l2, .registration c.request⟩ ∈ trustedTrace c := by
  refine ⟨⟨[⟨.ue, .tnap, .l2, .registration c.request⟩,
    ⟨.tnap, .tngf, .aaa, .registration c.request⟩, ⟨.tngf, .amf, .n2, .registration c.request⟩]
      ++ authAndSmc .ue .tngf .l2 .l2 c.auth c.method c.kseaf c.supi c.abba
      ++ [⟨.amf, .tngf, .n2, .contextSetupRequest (some c.ktngf)⟩,
          ⟨.tngf, .tnap, .aaa, .tnapKey (ktnap c.ktngf .tnap)⟩],
    [⟨.tngf, .amf, .n2, .contextSetupResponse⟩] ++ if c.sliceAppropriate then
      [⟨.amf, .tngf, .n2, .registrationAccept none⟩, ⟨.tngf, .ue, .ipsec, .registrationAccept none⟩]
    else [⟨.amf, .tngf, .n2, .registrationReject true true⟩,
      ⟨.tngf, .ue, .ipsec, .registrationReject true true⟩], ?_⟩, ?_⟩
  · simp [trustedTrace]
  · simp [trustedTrace]

@[req "REQ-33501-7.2.1-051"]
theorem tnap_gets_ktnap (c : TrustedCase) :
    ⟨.tngf, .tnap, .aaa, .tnapKey (ktnap c.ktngf .tnap)⟩ ∈ trustedTrace c := by
  simp [trustedTrace]

@[req "REQ-33501-7.2.1-052" "REQ-33501-7.2.1-053"]
theorem tngf_notifies_then_succeeds (c : TrustedCase) :
    [⟨.amf, .tngf, .n2, .contextSetupRequest (some c.ktngf)⟩,
     ⟨.tngf, .tnap, .aaa, .tnapKey (ktnap c.ktngf .tnap)⟩,
     ⟨.tngf, .ue, .l2, .notificationRequest c.tngfAddress⟩,
     ⟨.ue, .tngf, .l2, .notificationResponse⟩, ⟨.tngf, .ue, .l2, .eapSuccess⟩]
      <:+: trustedTrace c := by
  refine ⟨[⟨.ue, .tnap, .l2, .registration c.request⟩, ⟨.tnap, .tngf, .aaa, .registration c.request⟩,
    ⟨.tngf, .amf, .n2, .registration c.request⟩]
      ++ authAndSmc .ue .tngf .l2 .l2 c.auth c.method c.kseaf c.supi c.abba,
    [⟨.ue, .tngf, .ikev2, .ikeInit⟩, ⟨.ue, .tngf, .ikev2, .ikeAuth c.request.identity⟩,
      ⟨.tngf, .amf, .n2, .contextSetupResponse⟩] ++ if c.sliceAppropriate then
        [⟨.amf, .tngf, .n2, .registrationAccept none⟩,
          ⟨.tngf, .ue, .ipsec, .registrationAccept none⟩]
      else [⟨.amf, .tngf, .n2, .registrationReject true true⟩,
        ⟨.tngf, .ue, .ipsec, .registrationReject true true⟩], ?_⟩
  simp [trustedTrace]

/-- When the TNGF does not suit the slice, the AMF sends the Registration Reject to the TNGF
and the TNGF sends it on to the UE. -/
@[req "REQ-33501-7.2.1-060"]
theorem amf_rejects_via_tngf (c : TrustedCase) (hs : c.sliceAppropriate = false) :
    [⟨.amf, .tngf, .n2, .registrationReject (ciphered := true) (integrity := true)⟩,
      ⟨.tngf, .ue, .ipsec, .registrationReject (ciphered := true) (integrity := true)⟩]
      <:+ trustedTrace c := by
  unfold trustedTrace
  rw [hs]
  exact List.suffix_append _ _

/-- The keys of the trusted access hierarchy (clause 7A.2.3, Figure 7A.2.3-1): K_TIPSec for
the IPsec SAs and K_TNAP for the WLAN access security are derived from K_TNGF with the usage
type distinguishers 0x01 and 0x02 of A.22, and K_FT (root key of IEEE 802.11 FT) with 0x03
when FT is supported. The TNGF and the UE derive the same keys. -/
@[req "REQ-33501-7.2.1-065"]
def tngfKeys (ktngf : Octets) (ft : Bool) : Octets × Octets × Option Octets :=
  (ktnap ktngf .ipsec, ktnap ktngf .tnap, if ft then some (ktnap ktngf .tnapFtRefresh) else none)

/-- Where K_FT goes at the network side: kept by a TNGF that is the R0 key holder, else sent
to it. -/
inductive KftPlace where
  | kept
  | sentToR0kh
  deriving DecidableEq, Repr

/-- When the TNAP supports FT the TNGF derives K_FT from K_TNGF, and keeps it or sends it to
the R0KH. -/
@[req "REQ-33501-7.2.1-062"]
def tngfFtKey (ktngf : Octets) (tnapSupportsFt tngfIsR0kh : Bool) :
    Option (Octets × KftPlace) :=
  if tnapSupportsFt then
    some (ktnap ktngf .tnapFtRefresh, if tngfIsR0kh then .kept else .sentToR0kh)
  else none

/-- A UE that supports FT, on a TNAN that supports it, derives K_FT from K_TNGF. -/
@[req "REQ-33501-7.2.1-063"]
def ueFtKey (ktngf : Octets) (ueSupportsFt tnanSupportsFt : Bool) : Option Octets :=
  if ueSupportsFt && tnanSupportsFt then some (ktnap ktngf .tnapFtRefresh) else none

/-- The three keys of one K_TNGF use pairwise different KDF input strings (key separation). -/
theorem usage_inputs_separated (u v : UsageType) (h : u ≠ v) :
    inputString [fcTnap] [[u.code]] ≠ inputString [fcTnap] [[v.code]] := by
  intro e
  have := inputString_injective _ _ _ (by simp) (by simp) e
  simp at this
  exact h (usageType_code_injective this)

/-! ## Devices without 5G NAS behind a TWIF (clause 7A.2.4) -/

/-- The NAI carries the 5G-GUTI of an earlier 3GPP registration, else the SUCI. -/
def n5cwNai (suci : Nat) (guti : Option Nat) : UeId :=
  match guti with
  | some g => .guti g
  | none => .suci 1 suci

/-- A device that holds no 5G-GUTI from a registration over 3GPP access puts its SUCI in the
NAI. -/
@[req "REQ-33501-7.2.1-067"]
theorem nai_without_3gpp_registration_has_suci (suci : Nat) (gutiFrom3gpp : Option Nat)
    (h : gutiFrom3gpp = none) : n5cwNai suci (guti := gutiFrom3gpp) = .suci 1 suci := by
  subst h
  rfl

/-- The default capabilities the TWIF fills in, the same for all N5CW devices. -/
def twifDefaultCapabilities : Nat := 0

/-- The Registration Request the TWIF creates on behalf of the device. -/
def twifRegistrationRequest (nai : UeId) : RegRequest :=
  ⟨nai, false, twifDefaultCapabilities, true, false⟩

@[req "REQ-33501-7.2.1-070"]
theorem twif_request_defaults (a b : UeId) :
    (twifRegistrationRequest a).capabilities = (twifRegistrationRequest b).capabilities ∧
      (twifRegistrationRequest a).initial = true := ⟨rfl, rfl⟩

/-- The N2 message the TWIF sends: the AMF it selected, the Registration Request, the user
location and the access network type. -/
structure TwifN2Message where
  amf : Nat
  request : RegRequest
  userLocation : Nat
  anType : Nat
  deriving DecidableEq, Repr

/-- The TWIF selects the AMF of the 5G-GUTI in the NAI when there is one, else another, and
sends it the Registration Request with the user location and the access network type. -/
@[req "REQ-33501-7.2.1-071"]
def twifN2Message (amfOfGuti : Nat → Option Nat) (otherAmf : Nat) (location anType : Nat)
    (nai : UeId) : TwifN2Message :=
  let amf := match nai with
    | .guti g => (amfOfGuti g).getD otherAmf
    | _ => otherAmf
  ⟨amf, twifRegistrationRequest nai, location, anType⟩

structure N5cwCase where
  nai : UeId
  amfHasContext : Bool
  method : AuthMethod := .eapAkaPrime
  kseaf : Octets
  supi : Octets
  abba : Octets
  keyDelivered : Bool

/-- K_TWIF (and K_WAGF of an AUN3 device) come from K_AMF with the uplink NAS COUNT set to 0,
because these devices have no NAS (A.9, NOTE 2 of 7A.2.4.1). The key is then a function of
K_AMF alone, so freshness rests on K_AMF being refreshed by a new primary authentication,
which the AMF always runs for N5CW devices (`n5cw_always_authenticated`). -/
def ktwif (kamfKey : Octets) : Octets := kgnb kamfKey 0 .nonThreeGpp

/-- What the TWIF does with K_TWIF: it derives K_TNAP and releases the stored EAP-Success. -/
def twifKeySteps (kamfKey : Octets) (delivered : Bool) : List Step :=
  if delivered then
    [⟨.amf, .twif, .n2, .contextSetupRequest (some (ktwif kamfKey))⟩,
     ⟨.twif, .twap, .aaa, .tnapKey (ktnap (ktwif kamfKey) .tnap)⟩,
     ⟨.twif, .twap, .aaa, .eapSuccess⟩, ⟨.twap, .n5cw, .l2, .eapSuccess⟩,
     ⟨.twif, .amf, .n2, .contextSetupResponse⟩]
  else []

/-- The identity used towards the AUSF and the UDM: the SUCI of the NAI, else, for a device
known by its 5G-GUTI, the SUPI the AMF holds for it. -/
def n5cwUdmId (c : N5cwCase) : UeId :=
  match c.nai with
  | .guti _ => .nai (c.supi.foldl (fun n b => n * 256 + b.toNat) 0)
  | x => x

/-- Registration of an N5CW device (Figure 7A.2.4-1). -/
def n5cwTrace (c : N5cwCase) : List Step :=
  [⟨.n5cw, .twap, .l2, .nai c.nai⟩, ⟨.twap, .twif, .aaa, .nai c.nai⟩,
   ⟨.twif, .amf, .n2, .registration (twifRegistrationRequest c.nai)⟩,
   ⟨.amf, .ausf, .sba, .authenticateRequest (n5cwUdmId c) false false⟩,
   ⟨.ausf, .udm, .sba, .udmGet (n5cwUdmId c) true⟩]
  ++ (match c.nai with | .suci _ _ => [⟨.udm, .sidf, .internal, .udmGet c.nai true⟩] | _ => [])
  ++ [⟨.n5cw, .twif, .l2, .authentication⟩, ⟨.twif, .amf, .n2, .authentication⟩,
      ⟨.seaf, .amf, .internal, .kamfTransfer (kamf c.kseaf c.supi c.abba)⟩,
      ⟨.amf, .twif, .n2, .smc 2 true true⟩, ⟨.twif, .amf, .n2, .smcComplete⟩]
  ++ twifKeySteps (kamf c.kseaf c.supi c.abba) c.keyDelivered

@[req "REQ-33501-7.2.1-066" "REQ-33501-7.2.1-069"]
theorem twif_registers_on_behalf (c : N5cwCase) :
    (n5cwTrace c).take 3 =
      [⟨.n5cw, .twap, .l2, .nai c.nai⟩, ⟨.twap, .twif, .aaa, .nai c.nai⟩,
       ⟨.twif, .amf, .n2, .registration (twifRegistrationRequest c.nai)⟩] := rfl

/-- Primary authentication always runs, whatever context the AMF holds. -/
@[req "REQ-33501-7.2.1-072"]
theorem n5cw_always_authenticated (c : N5cwCase) :
    ⟨.amf, .ausf, .sba, .authenticateRequest (n5cwUdmId c) false false⟩ ∈ n5cwTrace c := by
  simp [n5cwTrace]

/-- The request of the AUSF to the UDM carries the SUCI or the SUPI, never the 5G-GUTI, and
the N5CW indication. -/
theorem n5cw_udm_request (c : N5cwCase) :
    ⟨.ausf, .udm, .sba, .udmGet (n5cwUdmId c) true⟩ ∈ n5cwTrace c ∧
      ∀ g, n5cwUdmId c ≠ .guti g := by
  refine ⟨by simp [n5cwTrace], fun g h => ?_⟩
  unfold n5cwUdmId at h
  split at h
  · cases h
  · rename_i hn
    exact hn g h

/-- The request of the AUSF to the UDM has the N5CW indication set, and identifies the device by
its SUCI or SUPI. -/
@[req "REQ-33501-7.2.1-073"]
theorem n5cw_udm_request_has_indication (c : N5cwCase) :
    ⟨.ausf, .udm, .sba, .udmGet (identity := n5cwUdmId c) (indication := true)⟩ ∈
        n5cwTrace c ∧
      ∀ g, n5cwUdmId c ≠ .guti g :=
  n5cw_udm_request c

@[req "REQ-33501-7.2.1-074"]
theorem udm_invokes_sidf_for_suci (c : N5cwCase) (s v : Nat) (h : c.nai = .suci s v) :
    [⟨.ausf, .udm, .sba, .udmGet c.nai true⟩,
     ⟨.udm, .sidf, .internal, .udmGet c.nai true⟩] <:+: n5cwTrace c := by
  have hid : n5cwUdmId c = c.nai := by simp [n5cwUdmId, h]
  refine ⟨[⟨.n5cw, .twap, .l2, .nai c.nai⟩, ⟨.twap, .twif, .aaa, .nai c.nai⟩,
    ⟨.twif, .amf, .n2, .registration (twifRegistrationRequest c.nai)⟩,
    ⟨.amf, .ausf, .sba, .authenticateRequest c.nai false false⟩],
    [⟨.n5cw, .twif, .l2, .authentication⟩, ⟨.twif, .amf, .n2, .authentication⟩,
      ⟨.seaf, .amf, .internal, .kamfTransfer (kamf c.kseaf c.supi c.abba)⟩,
      ⟨.amf, .twif, .n2, .smc 2 true true⟩, ⟨.twif, .amf, .n2, .smcComplete⟩]
      ++ twifKeySteps (kamf c.kseaf c.supi c.abba) c.keyDelivered, ?_⟩
  unfold n5cwTrace
  rw [hid, h]
  simp

/-- The UDM processes a request with a SUPI only: a SUCI is first de-concealed by the SIDF,
and if that fails there is nothing to process. -/
@[req "REQ-33501-7.2.1-075" "REQ-33501-7.2.1-116"]
def udmSupiToProcess (sidf : Nat → Nat → Option Nat) (identity : UeId) : Option Nat :=
  match identity with
  | .suci scheme value => sidf scheme value
  | .nai supi => some supi
  | .guti _ => none

/-- The UDM picks the method by its local policy, from the realm and the N5CW indicator. -/
def udmN5cwMethod (realm : String) (n5cw : Bool) (policy : String → Bool → AuthMethod) :
    AuthMethod :=
  policy realm n5cw

/-- The device and the TWIF exchange EAP in layer 2 frames. -/
@[req "REQ-33501-7.2.1-077"]
theorem n5cw_eap_in_layer2 (c : N5cwCase) :
    ∀ s ∈ n5cwTrace c, s.src = .n5cw ∨ s.dst = .n5cw → s.via = .l2 := by
  have h : (n5cwTrace c).all (fun s => !(s.src == .n5cw || s.dst == .n5cw) || s.via == .l2) = true := by
    unfold n5cwTrace twifKeySteps
    cases hn : c.nai <;> cases c.keyDelivered <;> simp
  intro s hs hn
  have := List.all_eq_true.mp h s hs
  rcases hn with hn | hn <;> simpa [hn] using this

@[req "REQ-33501-7.2.1-078"]
theorem ktwif_from_kamf (c : N5cwCase) (h : c.keyDelivered = true) :
    ⟨.amf, .twif, .n2, .contextSetupRequest (some (kgnb (kamf c.kseaf c.supi c.abba) 0
      .nonThreeGpp))⟩ ∈ n5cwTrace c := by
  simp [n5cwTrace, twifKeySteps, h, ktwif]

@[req "REQ-33501-7.2.1-079" "REQ-33501-7.2.1-082"]
theorem twif_smc_null_with_success (c : N5cwCase) :
    ⟨.amf, .twif, .n2, .smc 2 true true⟩ ∈ n5cwTrace c ∧
      ⟨.twif, .amf, .n2, .smcComplete⟩ ∈ n5cwTrace c := by
  simp [n5cwTrace]

/-- The NAS Security Mode Command to the TWIF contains the EAP-Success and selects the NULL
algorithms. -/
@[req "REQ-33501-7.2.1-080"]
theorem twif_smc_has_success_and_null_algorithms (c : N5cwCase) :
    ⟨.amf, .twif, .n2, .smc (connection := 2) (eapSuccess := true)
      (nullAlgorithms := true)⟩ ∈ n5cwTrace c :=
  (twif_smc_null_with_success c).1

/-- The TWIF never sends the EAP-Success to the device itself, and while it does not have
K_TWIF no EAP-Success is sent at all: it keeps it and waits for the key. -/
@[req "REQ-33501-7.2.1-081"]
theorem no_success_before_ktwif (c : N5cwCase) :
    (∀ s ∈ n5cwTrace c, s.msg = .eapSuccess → s.src = .twif → s.dst ≠ .n5cw) ∧
      (c.keyDelivered = false → ∀ s ∈ n5cwTrace c, s.msg ≠ .eapSuccess) := by
  constructor
  · have hall : (n5cwTrace c).all (fun s =>
        !(s.msg == .eapSuccess && s.src == .twif && s.dst == .n5cw)) = true := by
      unfold n5cwTrace twifKeySteps
      cases hn : c.nai <;> cases c.keyDelivered <;> simp
    intro s hs hm hsrc hdst
    have := List.all_eq_true.mp hall s hs
    simp [hm, hsrc, hdst] at this
  · intro h
    have hall : (n5cwTrace c).all (fun s => s.msg != .eapSuccess) = true := by
      unfold n5cwTrace twifKeySteps
      cases hn : c.nai <;> simp [h]
    intro s hs
    simpa using List.all_eq_true.mp hall s hs

@[req "REQ-33501-7.2.1-084"]
theorem twif_delivers_ktnap (c : N5cwCase) (h : c.keyDelivered = true) :
    ⟨.twif, .twap, .aaa, .tnapKey (ktnap (ktwif (kamf c.kseaf c.supi c.abba)) .tnap)⟩ ∈ n5cwTrace c ∧
      ⟨.twap, .n5cw, .l2, .eapSuccess⟩ ∈ n5cwTrace c ∧
      ⟨.twif, .amf, .n2, .contextSetupResponse⟩ ∈ n5cwTrace c := by
  simp [n5cwTrace, twifKeySteps, h]

/-- With K_TWIF, the TWIF sends the Trusted WLAN Access Point the K_TNAP derived from it and the
EAP-Success, and the access point forwards the EAP-Success to the N5CW device. -/
@[req "REQ-33501-7.2.1-083"]
theorem twif_sends_ktnap_and_success (c : N5cwCase) (h : c.keyDelivered = true) :
    ⟨.twif, .twap, .aaa, .tnapKey (ktnap (ktwif (kamf c.kseaf c.supi c.abba)) .tnap)⟩ ∈
        n5cwTrace c ∧
      ⟨.twif, .twap, .aaa, .eapSuccess⟩ ∈ n5cwTrace c ∧
      ⟨.twap, .n5cw, .l2, .eapSuccess⟩ ∈ n5cwTrace c := by
  simp [n5cwTrace, twifKeySteps, h]

/-! ## Wireline access for a 5G-RG (clause 7B.2) -/

structure RgCase where
  suci : Nat
  guti : Option Nat
  capabilities : Nat
  macOk : Bool
  newerOnNgRan : Bool
  amfAuthenticatesAnyway : Bool
  method : AuthMethod
  kseaf : Octets
  supi : Octets
  abba : Octets
  ulCount : UInt32

def RgCase.request (c : RgCase) : RegRequest := an3Request c.suci c.guti c.capabilities

def RgCase.auth (c : RgCase) : An3Auth :=
  amfOnAn3Registration (amfVerifies c.request c.macOk) c.newerOnNgRan c.amfAuthenticatesAnyway

/-- K_WAGF, the equivalent of K_N3IWF. -/
def RgCase.kwagf (c : RgCase) : Octets := kn3iwf (kamf c.kseaf c.supi c.abba) c.ulCount

/-- Registration of a 5G-RG over W-5GAN: NAS inside W-CP. -/
def rgTrace (c : RgCase) : List Step :=
  [⟨.rg, .wagf, .wcp, .registration c.request⟩, ⟨.wagf, .amf, .n2, .registration c.request⟩]
  ++ authAndSmc .rg .wagf .wcp .wcp c.auth c.method c.kseaf c.supi c.abba
  ++ [⟨.amf, .wagf, .n2, .contextSetupRequest (some c.kwagf)⟩,
      ⟨.amf, .wagf, .n2, .registrationAccept none⟩, ⟨.wagf, .rg, .wcp, .registrationAccept none⟩]

/-- The 5G-RG runs both 5G-AKA and EAP-AKA' with the AUSF of the home network: with either
method the AUSF delivers K_SEAF and the registration is accepted. -/
@[req "REQ-33501-7.2.1-085"]
theorem rg_runs_5g_aka_and_eap_aka_prime (c : RgCase) (h : c.auth = .authenticate) :
    let with5gAka := rgTrace { c with method := .fiveGAka }
    let withEapAkaPrime := rgTrace { c with method := .eapAkaPrime }
    (⟨.ausf, .seaf, .sba, .anchorKey c.kseaf (eapSuccess := false)⟩ ∈ with5gAka ∧
        ⟨.wagf, .rg, .wcp, .registrationAccept none⟩ ∈ with5gAka) ∧
      ⟨.ausf, .seaf, .sba, .anchorKey c.kseaf (eapSuccess := true)⟩ ∈ withEapAkaPrime ∧
        ⟨.wagf, .rg, .wcp, .registrationAccept none⟩ ∈ withEapAkaPrime := by
  have h5 : ({ c with method := AuthMethod.fiveGAka } : RgCase).auth = .authenticate := h
  have he : ({ c with method := AuthMethod.eapAkaPrime } : RgCase).auth = .authenticate := h
  simp [rgTrace, h5, he, authAndSmc, primaryAuthSteps]

/-- The 5G-RG is authenticated with the primary authentication framework of clause 6.1.3,
relayed by the W-AGF over W-CP. -/
@[req "REQ-33501-7.2.1-086"]
theorem rg_uses_primary_authentication (c : RgCase) (h : c.auth = .authenticate) :
    primaryAuthSteps (device := .rg) (relay := .wagf) .wcp .wcp c.method c.kseaf c.supi c.abba
      <:+: rgTrace c := by
  refine ⟨[⟨.rg, .wagf, .wcp, .registration c.request⟩,
      ⟨.wagf, .amf, .n2, .registration c.request⟩],
    securityModeSteps .rg .wagf .wcp .wcp (c.method == .eapAkaPrime) ++
      [⟨.amf, .wagf, .n2, .contextSetupRequest (some c.kwagf)⟩,
        ⟨.amf, .wagf, .n2, .registrationAccept none⟩,
        ⟨.wagf, .rg, .wcp, .registrationAccept none⟩], ?_⟩
  simp [rgTrace, h, authAndSmc]

/-- When the AMF authenticates the 5G-RG it uses 5G-AKA or EAP-AKA', the methods of clause
6.1.3, and the run holds the primary authentication with that method. -/
@[req "REQ-33501-7.2.1-096"]
theorem rg_authentication_uses_a_method_of_6_1_3 (c : RgCase) (h : c.auth = .authenticate) :
    ∃ method : AuthMethod, (method = .fiveGAka ∨ method = .eapAkaPrime) ∧
      primaryAuthSteps (device := .rg) (relay := .wagf) .wcp .wcp method c.kseaf c.supi c.abba
        <:+: rgTrace c := by
  refine ⟨c.method, ?_, rg_uses_primary_authentication c h⟩
  cases c.method <;> simp

/-- Everything between the 5G-RG and the W-AGF is carried by W-CP. -/
@[req "REQ-33501-7.2.1-087" "REQ-33501-7.2.1-109"]
theorem rg_messages_over_wcp (c : RgCase) :
    ∀ s ∈ rgTrace c, s.src = .rg ∨ s.dst = .rg → s.via = .wcp := by
  have h : (rgTrace c).all (fun s => !(s.src == .rg || s.dst == .rg) || s.via == .wcp) = true := by
    unfold rgTrace
    cases c.auth <;> simp [authAndSmc, primaryAuthSteps, securityModeSteps]
  intro s hs hn
  have := List.all_eq_true.mp h s hs
  rcases hn with hn | hn <;> simpa [hn] using this

@[req "REQ-33501-7.2.1-091"]
theorem rg_registration_forwarded (c : RgCase) :
    (rgTrace c).take 2 =
      [⟨.rg, .wagf, .wcp, .registration c.request⟩, ⟨.wagf, .amf, .n2, .registration c.request⟩]
      := rfl

/-- A 5G-RG without a 5G-GUTI first sends, over W-CP, a Registration message with its
security capabilities and its SUCI. -/
@[req "REQ-33501-7.2.1-088"]
theorem rg_first_message_has_capabilities_and_suci (c : RgCase) (h : c.guti = none) :
    (rgTrace c).head? = some ⟨.rg, .wagf, .wcp, .registration c.request⟩ ∧
      c.request.capabilities = c.capabilities ∧ c.request.identity = .suci 1 c.suci := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [RgCase.request, an3Request, h]

/-- A 5G-RG with a 5G-GUTI and security context integrity protects the Registration Request
and sends the 5G-GUTI instead of the SUCI. -/
@[req "REQ-33501-7.2.1-089"]
theorem rg_with_context_protected_with_guti (c : RgCase) (guti : Nat)
    (h : c.guti = some guti) :
    c.request.protected_ = true ∧ c.request.identity = .guti guti := by
  simp [RgCase.request, an3Request, h]

/-- With EAP-AKA' the AUSF includes the EAP-Success with the anchor key it sends. -/
@[req "REQ-33501-7.2.1-101"]
theorem ausf_includes_eap_success_with_eap_aka_prime (c : RgCase) (h : c.auth = .authenticate)
    (hm : c.method = .eapAkaPrime) :
    ⟨.ausf, .seaf, .sba, .anchorKey c.kseaf (eapSuccess := true)⟩ ∈ rgTrace c := by
  simp [rgTrace, h, hm, authAndSmc, primaryAuthSteps]

/-- With EAP-AKA' the AMF puts the EAP-Success in the NAS SMC for the NAS connection
identifier 0x02. -/
@[req "REQ-33501-7.2.1-103"]
theorem amf_smc_encapsulates_eap_success (c : RgCase) (h : c.auth = .authenticate)
    (hm : c.method = .eapAkaPrime) :
    ⟨.amf, .wagf, .n2,
      .smc (connection := 2) (eapSuccess := true) (nullAlgorithms := false)⟩ ∈ rgTrace c := by
  simp [rgTrace, h, hm, authAndSmc, securityModeSteps]

@[req "REQ-33501-7.2.1-102" "REQ-33501-7.2.1-104" "REQ-33501-7.2.1-105"]
theorem rg_smc (c : RgCase) (h : c.auth ≠ .reuse) :
    let eapSuccess := c.auth == .authenticate && c.method == .eapAkaPrime
    ⟨.amf, .wagf, .n2, .smc 2 eapSuccess false⟩ ∈ rgTrace c ∧
      ⟨.wagf, .rg, .wcp, .smc 2 eapSuccess false⟩ ∈ rgTrace c ∧
      ⟨.wagf, .amf, .n2, .smcComplete⟩ ∈ rgTrace c := by
  revert h
  cases h' : c.auth <;> simp [rgTrace, h', authAndSmc, securityModeSteps]

@[req "REQ-33501-7.2.1-107"]
theorem rg_context_setup_and_accept (c : RgCase) (ha : c.auth ≠ .reuse) :
    [⟨.wagf, .amf, .n2, .smcComplete⟩,
     ⟨.amf, .wagf, .n2, .contextSetupRequest (some c.kwagf)⟩] <:+: rgTrace c ∧
      [⟨.amf, .wagf, .n2, .registrationAccept none⟩,
        ⟨.wagf, .rg, .wcp, .registrationAccept none⟩] <:+: rgTrace c := by
  have hsmc : ∃ pre, authAndSmc .rg .wagf .wcp .wcp c.auth c.method c.kseaf c.supi c.abba =
      pre ++ [⟨.wagf, .amf, .n2, .smcComplete⟩] := by
    cases h : c.auth with
    | reuse => exact absurd h ha
    | activateNewer =>
      exact ⟨[⟨.amf, .wagf, .n2, .smc 2 false false⟩, ⟨.wagf, .rg, .wcp, .smc 2 false false⟩,
        ⟨.rg, .wagf, .wcp, .smcComplete⟩], rfl⟩
    | authenticate =>
      exact ⟨primaryAuthSteps .rg .wagf .wcp .wcp c.method c.kseaf c.supi c.abba ++
        [⟨.amf, .wagf, .n2, .smc 2 (c.method == .eapAkaPrime) false⟩,
          ⟨.wagf, .rg, .wcp, .smc 2 (c.method == .eapAkaPrime) false⟩,
          ⟨.rg, .wagf, .wcp, .smcComplete⟩], by simp [authAndSmc, securityModeSteps]⟩
  obtain ⟨pre, hp⟩ := hsmc
  constructor
  · refine ⟨[⟨.rg, .wagf, .wcp, .registration c.request⟩,
      ⟨.wagf, .amf, .n2, .registration c.request⟩] ++ pre,
      [⟨.amf, .wagf, .n2, .registrationAccept none⟩,
        ⟨.wagf, .rg, .wcp, .registrationAccept none⟩], ?_⟩
    simp [rgTrace, hp]
  · refine ⟨[⟨.rg, .wagf, .wcp, .registration c.request⟩,
      ⟨.wagf, .amf, .n2, .registration c.request⟩] ++ pre ++
        [⟨.wagf, .amf, .n2, .smcComplete⟩,
          ⟨.amf, .wagf, .n2, .contextSetupRequest (some c.kwagf)⟩], [], ?_⟩
    simp [rgTrace, hp]

/-- The Registration Accept that the W-AGF gets from the AMF goes on to the 5G-RG over W-CP,
whether the AMF authenticated the 5G-RG, activated a newer context or reused the current one. -/
@[req "REQ-33501-7.2.1-108"]
theorem rg_accept_forwarded_over_wcp (c : RgCase) :
    [⟨.amf, .wagf, .n2, .registrationAccept none⟩,
      ⟨.wagf, .rg, .wcp, .registrationAccept none⟩] <:+: rgTrace c := by
  refine ⟨[⟨.rg, .wagf, .wcp, .registration c.request⟩, ⟨.wagf, .amf, .n2, .registration c.request⟩]
    ++ authAndSmc .rg .wagf .wcp .wcp c.auth c.method c.kseaf c.supi c.abba
    ++ [⟨.amf, .wagf, .n2, .contextSetupRequest (some c.kwagf)⟩], [], ?_⟩
  simp [rgTrace]

/-! ## Wireline access for an FN-RG (clause 7B.3) -/

structure FnRgCase where
  supi : Nat
  /-- local policy: the W-AGF authenticates the FN-RG -/
  wagfAuthenticates : Bool
  subscribedFnRg : Bool
  guti : Nat
  /-- the AMF's choice of AUSF from the SUCI -/
  selectAusf : UeId → Node

/-- The W-AGF uses the null scheme for the SUCI of an FN-RG. -/
def fnRgSuci (supi : Nat) : UeId := .suci 0 supi

/-- The W-AGF representing an FN-RG builds the SUCI with the null scheme, identifier 0. -/
@[req "REQ-33501-7.2.1-123"]
theorem fnrg_suci_uses_null_scheme (supi : Nat) :
    fnRgSuci supi = .suci (scheme := 0) (value := supi) := rfl

/-- The UDM requires no home network authentication for an authenticated FN-RG with such a
subscription. -/
def udmNeedsNoAuth (subscribedFnRg authenticated : Bool) : Bool := subscribedFnRg && authenticated

def FnRgCase.noAuth (c : FnRgCase) : Bool := udmNeedsNoAuth c.subscribedFnRg c.wagfAuthenticates

/-- Registration of an FN-RG by the W-AGF (Figure 7B.c). -/
def fnRgTrace (c : FnRgCase) : List Step :=
  let suci := fnRgSuci c.supi
  let au := c.selectAusf suci
  [⟨.wagf, .amf, .n2, .registration ⟨suci, false, 0, true, false⟩⟩,
   ⟨.amf, au, .sba, .authenticateRequest suci c.wagfAuthenticates false⟩,
   ⟨au, .udm, .sba, .udmGet suci c.wagfAuthenticates⟩,
   ⟨.udm, .sidf, .internal, .udmGet suci c.wagfAuthenticates⟩,
   ⟨.udm, au, .sba, .udmResponse (!c.noAuth) false none⟩,
   ⟨au, .amf, .sba, .authResponse (!c.noAuth)⟩]
  ++ if c.noAuth then
       [⟨.amf, .wagf, .n2, .smc 2 false true⟩, ⟨.wagf, .amf, .n2, .smcComplete⟩,
        ⟨.amf, .wagf, .n2, .registrationAccept (some c.guti)⟩,
        ⟨.wagf, .amf, .n2, .registrationComplete⟩]
     else []

@[req "REQ-33501-7.2.1-111" "REQ-33501-7.2.1-112"]
theorem wagf_registers_fnrg (c : FnRgCase) :
    ∃ request : RegRequest,
      (fnRgTrace c).head? = some ⟨.wagf, .amf, .n2, .registration request⟩ ∧
        request.identity = fnRgSuci c.supi ∧ request.initial = true :=
  ⟨_, rfl, rfl, rfl⟩

@[req "REQ-33501-7.2.1-113" "REQ-33501-7.2.1-114" "REQ-33501-7.2.1-115"]
theorem fnrg_auth_request_path (c : FnRgCase) :
    ⟨.amf, c.selectAusf (fnRgSuci c.supi), .sba,
        .authenticateRequest (fnRgSuci c.supi) c.wagfAuthenticates false⟩ ∈ fnRgTrace c ∧
      ⟨c.selectAusf (fnRgSuci c.supi), .udm, .sba, .udmGet (fnRgSuci c.supi) c.wagfAuthenticates⟩
        ∈ fnRgTrace c ∧
      ⟨.udm, .sidf, .internal, .udmGet (fnRgSuci c.supi) c.wagfAuthenticates⟩ ∈ fnRgTrace c := by
  simp [fnRgTrace]

/-- With the indication set, the AUSF does not authenticate and the AMF uses NULL
ciphering and integrity. -/
@[req "REQ-33501-7.2.1-117" "REQ-33501-7.2.1-118"]
theorem fnrg_no_home_authentication (c : FnRgCase) (h : c.noAuth = true) :
    ⟨.udm, c.selectAusf (fnRgSuci c.supi), .sba, .udmResponse false false none⟩ ∈ fnRgTrace c ∧
      ⟨c.selectAusf (fnRgSuci c.supi), .amf, .sba, .authResponse false⟩ ∈ fnRgTrace c ∧
      ⟨.amf, .wagf, .n2, .smc 2 false true⟩ ∈ fnRgTrace c ∧
      ∀ s ∈ fnRgTrace c, s.msg ≠ .authentication := by
  refine ⟨by simp [fnRgTrace, h], by simp [fnRgTrace, h], by simp [fnRgTrace, h], ?_⟩
  simp [fnRgTrace, h]

/-- Without home authentication, the Security Mode Command between the AMF and the W-AGF selects
NULL encryption and NULL integrity protection. -/
@[req "REQ-33501-7.2.1-119"]
theorem fnrg_smc_null_algorithms (c : FnRgCase) (h : c.noAuth = true) :
    ⟨.amf, .wagf, .n2, .smc (connection := 2) (eapSuccess := false) (nullAlgorithms := true)⟩ ∈
      fnRgTrace c := by
  simp [fnRgTrace, h]

/-- The 5G-GUTI the W-AGF keeps from the Registration Accept. -/
def wagfGuti (t : List Step) : Option Nat :=
  t.findSome? fun s => match s.msg with
    | .registrationAccept g => g
    | _ => none

@[req "REQ-33501-7.2.1-120" "REQ-33501-7.2.1-121"]
theorem fnrg_completes (c : FnRgCase) (h : c.noAuth = true) :
    ⟨.amf, .wagf, .n2, .registrationAccept (some c.guti)⟩ ∈ fnRgTrace c ∧
      ⟨.wagf, .amf, .n2, .registrationComplete⟩ ∈ fnRgTrace c ∧
      wagfGuti (fnRgTrace c) = some c.guti := by
  refine ⟨by simp [fnRgTrace, h], by simp [fnRgTrace, h], ?_⟩
  simp [wagfGuti, fnRgTrace, h]

/-- The W-AGF stores the 5G-GUTI of a Registration Accept for the FN-RG. -/
@[req "REQ-33501-7.2.1-122"]
def wagfStore (stored : Option Nat) (m : Msg) : Option Nat :=
  match m with
  | .registrationAccept (some g) => some g
  | _ => stored

/-- The identity of a later NAS procedure: the stored 5G-GUTI, else the SUCI. -/
def wagfNextIdentity (stored : Option Nat) (supi : Nat) : UeId :=
  match stored with
  | some g => .guti g
  | none => fnRgSuci supi

/-! ## AUN3 devices behind a 5G-RG (clause 7B.7) -/

/-- What the AUSF produces after a successful challenge: without 5G key hierarchy
support an MSK and no K_AUSF, so the AMF derives no K_AMF; otherwise K_AUSF and
the anchor key. -/
structure Aun3Keys where
  msk : Bool
  kausf : Bool
  kamfDerived : Bool
  deriving DecidableEq, Repr

def aun3Keys (mskIndicator : Bool) : Aun3Keys := ⟨mskIndicator, !mskIndicator, !mskIndicator⟩

/-- The AUSF checks an EAP-Response/AKA'-Challenge as in RFC 5448: AT_MAC is the MAC of the
packet (with a zeroed AT_MAC) under K_aut, and RES equals XRES. -/
@[req "REQ-33501-7.2.1-144" "REQ-33501-7.2.1-151"]
def ausfVerifiesAkaPrimeResponse (mac : Octets → Octets → Octets)
    (kAut packet atMac res xres : Octets) : Bool :=
  atMac == mac kAut packet && res == xres

/-- With the MSK indicator the AUSF takes the MSK out of the master key MK of RFC 5448 (bits
640 to 1151) and no K_AUSF; without it, K_AUSF from the EMSK (bits 1152 to 1663) and no
MSK is kept. -/
def aun3AusfKeys (mskIndicator : Bool) (mk : Octets) : Option Octets × Option Octets :=
  if mskIndicator then (some ((mk.drop 80).take 64), none)
  else (none, some (((mk.drop 144).take 64).take 32))

/-- If the authentication is successful and the UDM sent the MSK indicator, the AUSF generates the
MSK (bits 640 to 1151 of the RFC 5448 master key) and no K_AUSF. The pair is (MSK, K_AUSF). -/
@[req "REQ-33501-7.2.1-145"]
def aun3MskOnSuccess (successful mskIndicator : Bool) (mk : Octets) :
    Option (Octets × Option Octets) :=
  if successful && mskIndicator then some ((mk.drop 80).take 64, none) else none

/-- The final Nausf_UEAuthentication_Authenticate Response for an AUN3 device. -/
structure AusfFinalResponse where
  eapSuccess : Bool
  msk : Option Octets
  anchorKey : Option Octets
  supi : Octets
  deriving DecidableEq, Repr

/-- The AUSF sends EAP-Success and the SUPI, with the MSK for a device without 5G key
hierarchy, else with the anchor key. -/
def ausfAun3Final (mskIndicator : Bool) (msk kseaf supi : Octets) : AusfFinalResponse :=
  if mskIndicator then ⟨true, some msk, none, supi⟩ else ⟨true, none, some kseaf, supi⟩

/-- The final response carries EAP-Success and the SUPI, with the MSK when the MSK indicator is set
and with the anchor key otherwise. -/
@[req "REQ-33501-7.2.1-146" "REQ-33501-7.2.1-153"]
theorem aun3_final_response_contents (msk kseaf supi : Octets) :
    ausfAun3Final true msk kseaf supi =
        { eapSuccess := true, msk := some msk, anchorKey := none, supi := supi } ∧
      ausfAun3Final false msk kseaf supi =
        { eapSuccess := true, msk := none, anchorKey := some kseaf, supi := supi } :=
  ⟨rfl, rfl⟩

/-- When the authentication succeeds, the AUSF takes K_AUSF from the EMSK as in clause
6.1.3.1: its most significant 256 bits. -/
@[req "REQ-33501-7.2.1-152"]
def aun3Kausf (mac : Octets → Octets → Octets) (kAut packet atMac res xres emsk : Octets) :
    Option Octets :=
  if ausfVerifiesAkaPrimeResponse mac kAut packet atMac res xres then some (emsk.take 32)
  else none

theorem msk_excludes_hierarchy (b : Bool) : (aun3Keys b).msk = !(aun3Keys b).kamfDerived := by
  cases b <;> rfl

theorem hierarchy_device_gets_kausf : (aun3Keys false).kausf = true := rfl

structure Aun3Case where
  nai : Nat
  privacy : Bool
  /-- the SUCI of a device that protects its SUPI itself -/
  ownSuci : Nat
  /-- subscription: the device has no 5G key hierarchy -/
  mskIndicator : Bool
  ani : Octets
  ck : Octets
  ik : Octets
  sqnAk : Octets
  verified : Bool
  msk : Octets
  kseaf : Octets
  supi : Octets
  abba : Octets
  selectAusf : UeId → Node

/-- The device's EAP response: its SUCI with SUPI privacy, else its NAI. -/
def aun3Response (supportsPrivacy : Bool) (nai suci : Nat) : UeId :=
  if supportsPrivacy then .suci 1 suci else .nai nai

/-- The 5G-RG builds a null scheme SUCI from a NAI. -/
def rgSuciFor : UeId → UeId
  | .nai n => .suci 0 n
  | i => i

def Aun3Case.identity (c : Aun3Case) : UeId := aun3Response c.privacy c.nai c.ownSuci

def Aun3Case.suci (c : Aun3Case) : UeId := rgSuciFor c.identity

/-- The UDM/ARPF derives CK', IK' with the access network identity as input. -/
def Aun3Case.vector (c : Aun3Case) : Octets × Octets := ckIkPrime c.ck c.ik c.ani c.sqnAk

def Aun3Case.kamfKey (c : Aun3Case) : Octets := kamf c.kseaf c.supi c.abba

/-- The end of the procedure, after a verified challenge. -/
def aun3Outcome (c : Aun3Case) : List Step :=
  let au := c.selectAusf c.suci
  if c.mskIndicator then
    [⟨au, .amf, .sba, .success true c.msk⟩, ⟨.amf, .rg, .n1, .success true c.msk⟩]
  else
    [⟨au, .amf, .sba, .anchorKey c.kseaf true⟩,
     ⟨.seaf, .amf, .internal, .kamfTransfer c.kamfKey⟩,
     ⟨.amf, .rg, .n1, .success false (ktwif c.kamfKey)⟩]

/-- Registration of an AUN3 device by the 5G-RG with EAP-AKA' (Figures 7B.7-1 and
7B.7.3-1). -/
def aun3Trace (c : Aun3Case) : List Step :=
  let au := c.selectAusf c.suci
  [⟨.rg, .aun3, .l2, .identityRequest⟩, ⟨.aun3, .rg, .l2, .identityResponse c.identity⟩,
   ⟨.rg, .amf, .n1, .registration ⟨c.suci, false, 0, true, true⟩⟩,
   ⟨.amf, au, .sba, .authenticateRequest c.suci false true⟩,
   ⟨au, .udm, .sba, .udmGet c.suci true⟩, ⟨.udm, .sidf, .internal, .udmGet c.suci true⟩,
   ⟨.udm, au, .sba, .udmResponse true c.mskIndicator (some c.vector)⟩,
   ⟨au, .amf, .sba, .challenge⟩, ⟨.amf, .rg, .n1, .challenge⟩, ⟨.rg, .aun3, .l2, .challenge⟩,
   ⟨.aun3, .rg, .l2, .challengeResponse⟩, ⟨.rg, .amf, .n1, .challengeResponse⟩,
   ⟨.amf, au, .sba, .challengeResponse⟩]
  ++ if c.verified then aun3Outcome c else []

@[req "REQ-33501-7.2.1-126"]
theorem aun3_identity_exchange (c : Aun3Case) (h : c.privacy = false) :
    (aun3Trace c).take 2 =
      [⟨.rg, .aun3, .l2, .identityRequest⟩, ⟨.aun3, .rg, .l2, .identityResponse (.nai c.nai)⟩] := by
  simp [aun3Trace, Aun3Case.identity, aun3Response, h]

/-- The 5G-RG starts the EAP authentication with an EAP Request/Identity to the AUN3 device
in a layer 2 frame, whatever the device supports. -/
@[req "REQ-33501-7.2.1-125"]
theorem rg_starts_eap_with_identity_request (c : Aun3Case) :
    (aun3Trace c).head? = some ⟨.rg, .aun3, .l2, .identityRequest⟩ := rfl

/-- An AUN3 device that supports SUPI privacy answers with its SUCI. -/
@[req "REQ-33501-7.2.1-127"]
theorem aun3_with_supi_privacy_sends_suci (supportsSupiPrivacy : Bool) (nai ownSuci : Nat)
    (h : supportsSupiPrivacy = true) :
    aun3Response (supportsPrivacy := supportsSupiPrivacy) nai ownSuci =
      .suci (scheme := 1) (value := ownSuci) := by
  subst h
  rfl

/-- From a NAI-based SUPI received from the AUN3 device, the 5G-RG constructs the SUCI with
the null scheme, identifier 0. -/
@[req "REQ-33501-7.2.1-128"]
theorem rg_suci_from_nai_uses_null_scheme (nai : Nat) :
    rgSuciFor (.nai nai) = .suci (scheme := 0) (value := nai) := rfl

@[req "REQ-33501-7.2.1-129" "REQ-33501-7.2.1-130" "REQ-33501-7.2.1-131"]
theorem aun3_registration_and_requests_carry_indicator (c : Aun3Case) :
    ⟨.rg, .amf, .n1, .registration
        { identity := c.suci, protected_ := false, capabilities := 0, aun3 := true }⟩
          ∈ aun3Trace c ∧
      ⟨.amf, c.selectAusf c.suci, .sba,
        .authenticateRequest (identity := c.suci) (authenticated := false) (aun3 := true)⟩
          ∈ aun3Trace c ∧
      ⟨c.selectAusf c.suci, .udm, .sba, .udmGet (identity := c.suci) (indication := true)⟩
        ∈ aun3Trace c := by
  simp [aun3Trace]

@[req "REQ-33501-7.2.1-133"]
theorem udm_vector_with_ani (c : Aun3Case) :
    ⟨.udm, .sidf, .internal, .udmGet c.suci true⟩ ∈ aun3Trace c ∧
      ⟨.udm, c.selectAusf c.suci, .sba,
        .udmResponse true c.mskIndicator (some (ckIkPrime c.ck c.ik c.ani c.sqnAk))⟩
        ∈ aun3Trace c := by
  simp [aun3Trace, Aun3Case.vector]

/-- The AUN3 device is registered by the 5G-RG, and the home network authenticates it with
an EAP-AKA' vector (CK', IK'). -/
@[req "REQ-33501-7.2.1-124"]
theorem aun3_registered_and_authenticated (c : Aun3Case) :
    ⟨.rg, .amf, .n1, .registration ⟨c.suci, false, 0, true, true⟩⟩ ∈ aun3Trace c ∧
      ⟨.udm, c.selectAusf c.suci, .sba,
        .udmResponse true c.mskIndicator (some (ckIkPrime c.ck c.ik c.ani c.sqnAk))⟩
        ∈ aun3Trace c := by
  simp [aun3Trace, Aun3Case.vector]

@[req "REQ-33501-7.2.1-135"]
theorem msk_indicator_follows_subscription (c : Aun3Case) :
    ⟨.udm, c.selectAusf c.suci, .sba, .udmResponse true c.mskIndicator (some c.vector)⟩
      ∈ aun3Trace c := by
  simp [aun3Trace]

@[req "REQ-33501-7.2.1-137" "REQ-33501-7.2.1-138" "REQ-33501-7.2.1-139"]
theorem challenge_to_device (c : Aun3Case) :
    [⟨c.selectAusf c.suci, .amf, .sba, .challenge⟩, ⟨.amf, .rg, .n1, .challenge⟩,
     ⟨.rg, .aun3, .l2, .challenge⟩] <:+: aun3Trace c :=
  ⟨(aun3Trace c).take 7, (aun3Trace c).drop 10, rfl⟩

@[req "REQ-33501-7.2.1-141" "REQ-33501-7.2.1-142" "REQ-33501-7.2.1-143"]
theorem response_to_ausf (c : Aun3Case) :
    [⟨.aun3, .rg, .l2, .challengeResponse⟩, ⟨.rg, .amf, .n1, .challengeResponse⟩,
     ⟨.amf, c.selectAusf c.suci, .sba, .challengeResponse⟩] <:+: aun3Trace c :=
  ⟨(aun3Trace c).take 10, (aun3Trace c).drop 13, rfl⟩

theorem unverified_challenge_stops (c : Aun3Case) (h : c.verified = false) :
    ∀ s ∈ aun3Trace c, (∀ m k, s.msg ≠ .success m k) ∧ ∀ k b, s.msg ≠ .anchorKey k b := by
  simp [aun3Trace, h]

@[req "REQ-33501-7.2.1-147" "REQ-33501-7.2.1-148"]
theorem msk_path (c : Aun3Case) (hv : c.verified = true) (hm : c.mskIndicator = true) :
    ⟨c.selectAusf c.suci, .amf, .sba, .success true c.msk⟩ ∈ aun3Trace c ∧
      ⟨.amf, .rg, .n1, .success true c.msk⟩ ∈ aun3Trace c ∧
      (aun3Keys c.mskIndicator).kausf = false ∧
      ∀ s ∈ aun3Trace c, ∀ k, s.msg ≠ .kamfTransfer k := by
  refine ⟨by simp [aun3Trace, aun3Outcome, hv, hm], by simp [aun3Trace, aun3Outcome, hv, hm],
    by simp [aun3Keys, hm], ?_⟩
  simp [aun3Trace, aun3Outcome, hv, hm]

@[req "REQ-33501-7.2.1-154"]
theorem hierarchy_path (c : Aun3Case) (hv : c.verified = true) (hm : c.mskIndicator = false) :
    ⟨.udm, c.selectAusf c.suci, .sba, .udmResponse true false (some c.vector)⟩ ∈ aun3Trace c ∧
      ⟨c.selectAusf c.suci, .amf, .sba, .anchorKey c.kseaf true⟩ ∈ aun3Trace c ∧
      ⟨.seaf, .amf, .internal, .kamfTransfer (kamf c.kseaf c.supi c.abba)⟩ ∈ aun3Trace c := by
  refine ⟨by simp [aun3Trace, hm], by simp [aun3Trace, aun3Outcome, hv, hm], ?_⟩
  simp [aun3Trace, aun3Outcome, hv, hm, Aun3Case.kamfKey]

@[req "REQ-33501-7.2.1-155" "REQ-33501-7.2.1-156"]
theorem hierarchy_device_gets_kwagf (c : Aun3Case) (hv : c.verified = true)
    (hm : c.mskIndicator = false) :
    ⟨.amf, .rg, .n1, .success false (kgnb (kamf c.kseaf c.supi c.abba) 0 .nonThreeGpp)⟩
      ∈ aun3Trace c := by
  simp [aun3Trace, aun3Outcome, hv, hm, ktwif, Aun3Case.kamfKey]

end FiveGLean.TS33501
