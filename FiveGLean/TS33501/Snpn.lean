/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AnnexCtoL
import FiveGLean.TS33501.SecondaryAuth

/-!
# TS 33.501 annex I: security of non-public networks

Primary authentication with key generating EAP methods and a credentials holder, identity
privacy, onboarding, and non-3GPP access to a standalone non-public network. The
authentication with a credentials holder is an executable list of messages.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## Authentication methods (clauses I.2 and I.6) -/

inductive SnpnMethod where
  | fiveGAka
  | eapAkaPrime
  | keyGeneratingEap
  deriving DecidableEq, Repr

/-- The parts of clause 6.1. -/
inductive Part61 where
  | general
  | akaSpecific
  deriving DecidableEq, Repr

/-- AKA based methods follow all of clause 6.1; others only its non AKA specific parts. -/
def partsOf61 : SnpnMethod → List Part61
  | .fiveGAka | .eapAkaPrime => [.general, .akaSpecific]
  | .keyGeneratingEap => [.general]

@[req "REQ-33501-I.2.1-002" "REQ-33501-I.2.1-003"]
theorem clause61_parts (m : SnpnMethod) :
    .general ∈ partsOf61 m ∧ (.akaSpecific ∈ partsOf61 m ↔ m = .fiveGAka ∨ m = .eapAkaPrime) := by
  cases m <;> simp [partsOf61]

/-- Who runs the primary authentication of a UE of a non-public network. -/
inductive PrimaryNetwork where
  | publicNetwork
  | snpn
  deriving DecidableEq, Repr

def primaryNetwork (publicNetworkIntegrated : Bool) : PrimaryNetwork :=
  if publicNetworkIntegrated then .publicNetwork else .snpn

/-- A UE of a public network integrated NPN authenticates with the public network. -/
@[req "REQ-33501-I.6-001"]
theorem public_network_integrated_npn_authenticates_with_public_network :
    primaryNetwork (publicNetworkIntegrated := true) = .publicNetwork := rfl

/-! ## K_AUSF with key generating EAP methods (clause I.2.3) -/

/-- Without a credentials holder, K_AUSF comes from the EMSK; with one, from the MSK. -/
inductive KausfSource where
  | emsk
  | msk
  deriving DecidableEq, Repr

/-- The most significant 256 bits of the EMSK without a credentials holder (clause I.2.3.1,
as for EAP-AKA' in 6.1.3.1), of the MSK with one (clause I.2.3.2). -/
def kausfFromEap : KausfSource → (msk emsk : Octets) → Octets
  | .emsk, _, emsk => emsk.take 32
  | .msk, msk, _ => msk.take 32

theorem kausfFromEap_length (src : KausfSource) (msk emsk : Octets) (hm : 32 ≤ msk.length)
    (he : 32 ≤ emsk.length) : (kausfFromEap src msk emsk).length = 32 := by
  cases src <;> simp [kausfFromEap] <;> omega

@[req "REQ-33501-I.2.3.1-001" "REQ-33501-I.2.3.1-002"]
theorem kausfFromEap_emsk_only (msk msk' emsk : Octets) :
    kausfFromEap .emsk msk emsk = emsk.take 32 ∧
      kausfFromEap .emsk msk emsk = kausfFromEap .emsk msk' emsk := ⟨rfl, rfl⟩

@[req "REQ-33501-I.2.3.2-001" "REQ-33501-I.2.3.2-002" "REQ-33501-I.2.2.2.2-022"]
theorem kausfFromEap_msk_only (msk emsk emsk' : Octets) :
    kausfFromEap .msk msk emsk = msk.take 32 ∧
      kausfFromEap .msk msk emsk = kausfFromEap .msk msk emsk' := ⟨rfl, rfl⟩

/-! ## Identity privacy (clauses I.2.2 and I.5) -/

/-- The identity the UE sends: an anonymous one only when the method protects the SUPI and
the UE is configured for it, else the SUCI. -/
def snpnSuci (methodProtects configured : Bool) (suci anonymous : String) : String :=
  if methodProtects && configured then anonymous else suci

theorem snpnSuci_anonymous_only_if (m c : Bool) (suci anonymous : String)
    (hne : anonymous ≠ suci) :
    snpnSuci m c suci anonymous = anonymous ↔ m = true ∧ c = true := by
  cases m <;> cases c <;> simp [snpnSuci, Ne.symm hne]

/-- The UE sends an anonymous SUCI exactly when the EAP method supports SUPI privacy and the UE
is configured to do so. -/
@[req "REQ-33501-I.2.2.2.2-004" "REQ-33501-I.5-002"]
theorem anonymous_suci_needs_method_privacy_and_configuration
    (methodSupportsSupiPrivacy configuredForAnonymousSuci : Bool) (suci anonymousSuci : String)
    (different : anonymousSuci ≠ suci) :
    snpnSuci methodSupportsSupiPrivacy configuredForAnonymousSuci suci anonymousSuci =
        anonymousSuci ↔
      methodSupportsSupiPrivacy = true ∧ configuredForAnonymousSuci = true :=
  snpnSuci_anonymous_only_if _ _ _ _ different

/-- Over non-3GPP access, the anonymous identity replaces a SUCI that cannot be built. -/
def holderIdentity (suciPossible methodProtects configured : Bool) (suci anonymous : String) :
    String :=
  if suciPossible then suci else snpnSuci methodProtects configured suci anonymous

theorem holderIdentity_anonymous (suci anonymous : String) :
    holderIdentity false true true suci anonymous = anonymous ∧
      ∀ m c, holderIdentity true m c suci anonymous = suci := ⟨rfl, fun _ _ => rfl⟩

/-- A UE that cannot construct a SUCI, whose EAP method supports SUPI privacy and that is
configured to do so sends the anonymous identity; otherwise, when the SUCI can be constructed,
it sends the SUCI. -/
@[req "REQ-33501-I.10.2.2-002" "REQ-33501-I.10.3.2-002" "REQ-33501-I.10.4.2-002"]
theorem anonymous_supi_to_credentials_holder_when_no_suci (suci anonymousSupi : String)
    (methodSupportsSupiPrivacy configuredForAnonymousSupi : Bool) :
    holderIdentity (suciPossible := false) (methodProtects := true) (configured := true)
        (suci := suci) (anonymous := anonymousSupi) = anonymousSupi ∧
      holderIdentity (suciPossible := true) methodSupportsSupiPrivacy configuredForAnonymousSupi
        (suci := suci) (anonymous := anonymousSupi) = suci :=
  ⟨rfl, rfl⟩

/-- For trusted access the anonymous username carries a 64-bit random number as
key identifier. -/
@[req "REQ-33501-I.10.3.1-001"]
def trustedAnonymousUser (random : UInt64) : String := "anonymous" ++ toString random

/-- The anonymous SUPI, in NAI format. -/
def anonymousSupi (user realm : String) : String := user ++ "@" ++ realm

/-- The anonymous SUPI that is used, only if it has the NAI format. -/
@[req "REQ-33501-I.2.2.2.2-011"]
def anonymousSupiNai (user realm : String) : Option String :=
  if isNai (anonymousSupi user realm) then some (anonymousSupi user realm) else none

#guard anonymousSupiNai "" "example.com" = some "@example.com"
#guard anonymousSupiNai "anonymous" "" = none

theorem anonymousSupi_is_nai (u r : String) : ∃ a b, anonymousSupi u r = a ++ "@" ++ b :=
  ⟨u, r, rfl⟩

/-! ## Credentials holder with an AAA server (clause I.2.2.2) -/

structure ChUeConfig where
  supi : String
  useMskForKausf : Bool
  privacy : Bool
  deriving DecidableEq, Repr

/-- What the UDM receives. -/
inductive ChIdentity where
  | suci (concealed : Nat)
  | anonymous (username : String) (realm : Option String)
  deriving DecidableEq, Repr

/-- The UDM answer: the (possibly anonymous) SUPI, always to be authenticated with the
AAA server of the credentials holder; nothing on an anonymous SUCI without realm. -/
def udmChAnswer (deconceal : Nat → String) : ChIdentity → Option String
  | .suci c => some (deconceal c)
  | .anonymous u realm => realm.map (anonymousSupi u)

theorem udm_resolves_suci (d : Nat → String) (c : Nat) :
    udmChAnswer d (.suci c) = some (d c) := rfl

theorem udm_aborts_without_realm (d : Nat → String) (u : String) :
    udmChAnswer d (.anonymous u none) = none := rfl

/-- What the UDM does with an anonymous SUCI. -/
inductive AnonymousSuciOutcome where
  | authorize (supi : String)
  | abortProcedure
  deriving DecidableEq, Repr

def udmOnAnonymousSuci (username : String) (realm : Option String) : AnonymousSuciOutcome :=
  match realm with
  | some r => .authorize (anonymousSupi username r)
  | none => .abortProcedure

/-- An anonymous SUCI that does not contain the realm part aborts the procedure. -/
@[req "REQ-33501-I.2.2.2.2-010"]
theorem anonymous_suci_without_realm_aborts_procedure (username : String) :
    udmOnAnonymousSuci username (realm := none) = .abortProcedure := rfl

/-- The UDM first resolves the SUCI to the SUPI, and only then looks up the authentication
method that applies to that SUPI. -/
@[req "REQ-33501-I.2.2.2.2-009"]
def udmResolveThenSelect (deconceal : Nat → String) (methodOf : String → SnpnMethod)
    (concealed : Nat) : String × SnpnMethod :=
  let supi := deconceal concealed
  (supi, methodOf supi)

/-- The NSSAAF chooses the AAA server by the realm of the SUPI. -/
def aaaFor (servers : List (String × Nat)) (realm : String) : Option Nat :=
  servers.lookup realm

theorem aaaFor_uses_realm (r : String) (s : Nat) (t : List (String × Nat)) :
    aaaFor ((r, s) :: t) r = some s := by
  simp [aaaFor]

/-- The NSSAAF selects the AAA server by the domain name in the realm part of the SUPI. -/
@[req "REQ-33501-I.2.2.2.2-014"]
def aaaServerForSupi (servers : List (String × Nat)) (supi : String) : Option Nat :=
  ((supi.splitOn "@")[1]?).bind (aaaFor servers)

#guard aaaServerForSupi [("a.org", 1), ("b.org", 2)] "user@b.org" = some 2

/-- The UDM stores the authentication state of a SUPI that has a subscription, and answers an
error (`none`) for one that has none. -/
@[req "REQ-33501-I.2.2.2.2-021"]
def udmStoreAuthState (subscribers : List String) (states : List (String × Bool))
    (supi : String) (succeeded : Bool) : Option (List (String × Bool)) :=
  if subscribers.contains supi then some ((supi, succeeded) :: states) else none

#guard udmStoreAuthState ["a"] [] "a" true = some [("a", true)]
#guard udmStoreAuthState ["a"] [] "b" true = none

/-- The UDM confirms the authentication result of an actual SUPI only with a
subscription. -/
def udmConfirmSupi (subscribers : List String) (supi : String) : Option (String × Bool) :=
  if subscribers.contains supi then some (supi, true) else none

theorem udm_refuses_unsubscribed (subs : List String) (supi : String) (h : supi ∉ subs) :
    udmConfirmSupi subs supi = none := by
  simp [udmConfirmSupi, h]

inductive ChNode where
  | ue | amf | ausf | udm | nssaaf | aaa
  deriving DecidableEq, Repr

inductive ChMsg where
  | registration
  | authenticate
  | udmGet
  | udmAnswer (supi : String) (runWithAaa : Bool)
  | aiwfAuthenticate (supi : String)
  | eap
  | mskAndSupi (msk : Octets) (supi : String)
  | resultConfirmation (supi : String)
  | success (supi : String) (kseaf : Octets)
  | eapSuccess
  deriving DecidableEq, Repr

structure ChStep where
  src : ChNode
  dst : ChNode
  msg : ChMsg
  deriving DecidableEq, Repr

structure ChCase where
  ue : ChUeConfig
  onboarding : Bool
  /-- the UDM answer of `udmChAnswer` -/
  udmSupi : String
  anonymousSuci : Bool
  /-- UE and AAA server each verified the other -/
  ueVerifiedAaa : Bool
  aaaVerifiedUe : Bool
  msk : Octets
  /-- the identifier of the successful EAP authentication -/
  aaaSupi : String
  subscribers : List String
  snn : Octets

def ChCase.kausfKey (c : ChCase) : Octets := kausfFromEap .msk c.msk []

/-- Steps 3 to 5, omitted for onboarding: the AUSF asks the UDM, which answers with the SUPI
and the indication to run primary authentication with the AAA server. -/
@[req "REQ-33501-I.2.2.2.2-007"]
def chUdmSteps (c : ChCase) : List ChStep :=
  if c.onboarding then []
  else [⟨.ausf, .udm, .udmGet⟩, ⟨.udm, .ausf, .udmAnswer c.udmSupi true⟩]

/-- Steps 11 to 13 run for an anonymous SUCI outside onboarding. -/
def chConfirmNeeded (c : ChCase) : Bool := !c.onboarding && c.anonymousSuci

@[req "REQ-33501-I.2.2.2.2-023" "REQ-33501-I.2.2.2.2-024" "REQ-33501-I.2.2.2.2-025"]
def chFinalSteps (c : ChCase) : List ChStep :=
  [⟨.ausf, .amf, .success c.aaaSupi (kseaf c.kausfKey c.snn)⟩, ⟨.amf, .ue, .eapSuccess⟩]

/-- Primary authentication with the AAA server of a credentials holder (Figure
I.2.2.2.2-1). The EAP messages between the UE and the AAA server cross the NSSAAF, the AUSF
and the AMF. -/
@[req "REQ-33501-I.2.2.2.2-019"]
def chTrace (c : ChCase) : List ChStep :=
  [⟨.ue, .amf, .registration⟩, ⟨.amf, .ausf, .authenticate⟩]
  ++ chUdmSteps c
  ++ [⟨.ausf, .nssaaf, .aiwfAuthenticate c.udmSupi⟩, ⟨.nssaaf, .aaa, .eap⟩,
      ⟨.aaa, .nssaaf, .eap⟩, ⟨.nssaaf, .ausf, .eap⟩, ⟨.ausf, .amf, .eap⟩, ⟨.amf, .ue, .eap⟩,
      ⟨.ue, .amf, .eap⟩, ⟨.amf, .ausf, .eap⟩, ⟨.ausf, .nssaaf, .eap⟩, ⟨.nssaaf, .aaa, .eap⟩]
  ++ if c.ueVerifiedAaa && c.aaaVerifiedUe then
       [⟨.aaa, .nssaaf, .mskAndSupi c.msk c.aaaSupi⟩, ⟨.nssaaf, .ausf, .mskAndSupi c.msk c.aaaSupi⟩]
       ++ (if chConfirmNeeded c then
             ⟨.ausf, .udm, .resultConfirmation c.aaaSupi⟩ ::
               (if (udmConfirmSupi c.subscribers c.aaaSupi).isSome then chFinalSteps c else [])
           else chFinalSteps c)
     else []

@[req "REQ-33501-I.2.2.2.2-005"]
theorem registration_starts_authentication (c : ChCase) :
    (chTrace c).take 2 = [⟨.ue, .amf, .registration⟩, ⟨.amf, .ausf, .authenticate⟩] := rfl

@[req "REQ-33501-I.9.2.3-002"]
theorem udm_steps_unless_onboarding (c : ChCase) :
    chUdmSteps c = [] ↔ c.onboarding = true := by
  cases h : c.onboarding <;> simp [chUdmSteps, h]

@[req "REQ-33501-I.2.2.2.2-013"]
theorem eap_relayed_to_aaa (c : ChCase) :
    ⟨.ausf, .nssaaf, .aiwfAuthenticate c.udmSupi⟩ ∈ chTrace c ∧
      ⟨.nssaaf, .aaa, .eap⟩ ∈ chTrace c ∧ ⟨.aaa, .nssaaf, .eap⟩ ∈ chTrace c := by
  simp [chTrace]

@[req "REQ-33501-I.2.2.2.2-016"]
theorem msk_only_after_mutual_authentication (c : ChCase) (m : Octets) (s : String)
    (h : ⟨.aaa, .nssaaf, .mskAndSupi m s⟩ ∈ chTrace c) :
    c.ueVerifiedAaa = true ∧ c.aaaVerifiedUe = true ∧ m = c.msk ∧ s = c.aaaSupi := by
  unfold chTrace chUdmSteps chFinalSteps at h
  cases hv : (c.ueVerifiedAaa && c.aaaVerifiedUe)
  · cases c.onboarding <;> simp [hv] at h
  · rw [Bool.and_eq_true] at hv
    refine ⟨hv.1, hv.2, ?_⟩
    cases c.onboarding <;> cases hn : chConfirmNeeded c <;>
      cases hu : (udmConfirmSupi c.subscribers c.aaaSupi).isSome <;> simp [hv, hn, hu] at h <;>
      exact h

/-- The AMF and UE derive further keys with the SUPI that the AAA server returned, not the
one of the UDM. -/
@[req "REQ-33501-I.2.2.2.2-020"]
def chKamf (c : ChCase) (abba : Octets) : Octets :=
  kamf (kseaf c.kausfKey c.snn) c.aaaSupi.toUTF8.toList abba

theorem chKamf_ignores_udm_supi (c : ChCase) (abba : Octets) (s : String) :
    chKamf { c with udmSupi := s } abba = chKamf c abba := rfl

theorem success_carries_supi_and_kseaf (c : ChCase) (hu : c.ueVerifiedAaa = true)
    (ha : c.aaaVerifiedUe = true) (hn : chConfirmNeeded c = false) :
    ⟨.ausf, .amf, .success c.aaaSupi (kseaf (c.msk.take 32) c.snn)⟩ ∈ chTrace c ∧
      ⟨.amf, .ue, .eapSuccess⟩ ∈ chTrace c := by
  simp [chTrace, hu, ha, hn, chFinalSteps, ChCase.kausfKey, kausfFromEap]

/-- The run of clause I.2.2.2 by an AUSF that got (`onboardingIndication`) an onboarding
indication: it leaves out the UDM steps 3 to 5 and the result confirmation of steps 11 to 13. -/
def ausfRunWithIndication (c : ChCase) (onboardingIndication : Bool) : List ChStep :=
  chTrace { c with onboarding := onboardingIndication }

/-- The UE selects the SNPN among those it found and starts its registration with the AMF
there. -/
@[req "REQ-33501-I.2.2.2.2-003"]
def ueSelectsAndRegisters (found : List Nat) (configured : Nat → Bool) :
    Option (Nat × ChStep) :=
  (found.find? configured).map fun snpn => (snpn, ⟨.ue, .amf, .registration⟩)

#guard ueSelectsAndRegisters [1, 2] (· == 2) = some (2, ⟨.ue, .amf, .registration⟩)

/-- A message of the Nnssaaf_AIWF service and a message of the AAA protocol, both carrying an
EAP packet. -/
structure AiwfMessage where
  eap : Octets
  deriving DecidableEq, Repr

structure AaaMessage where
  eap : Octets
  deriving DecidableEq, Repr

/-- The NSSAAF converts between the two protocols and relays the EAP packet unchanged, towards
the AAA server and back. -/
@[req "REQ-33501-I.2.2.2.2-015"]
def nssaafToAaa (m : AiwfMessage) : AaaMessage := ⟨m.eap⟩

def nssaafFromAaa (m : AaaMessage) : AiwfMessage := ⟨m.eap⟩

theorem nssaaf_relay_roundtrip (m : AiwfMessage) : nssaafFromAaa (nssaafToAaa m) = m := rfl

/-- The EAP roles of the primary authentication with a credentials holder. -/
structure ChEapRoles where
  server : ChNode
  peer : ChNode
  passThrough : List ChNode
  deriving DecidableEq, Repr

/-- The AAA server is the EAP server; the UE is the peer and the nodes between pass the EAP
packets on. -/
def chEapRoles : ChEapRoles := ⟨.aaa, .ue, [.amf, .ausf, .nssaaf]⟩

/-- The configuration of the UE with credentials of a credentials holder: it includes the
indication to derive K_AUSF from the MSK after a successful primary authentication. -/
def chProvisionUe (supi : String) (privacy : Bool) : ChUeConfig := ⟨supi, true, privacy⟩

/-- The UE derives K_AUSF from the MSK when configured to. -/
def ueKausfFromMsk (c : ChUeConfig) (msk : Octets) : Option Octets :=
  if c.useMskForKausf then some (msk.take 32) else none

@[req "REQ-33501-I.2.2.2.2-026"]
theorem ch_keys_agree (c : ChCase) (h : c.ue.useMskForKausf = true) :
    ueKausfFromMsk c.ue c.msk = some c.kausfKey := by
  simp [ueKausfFromMsk, h, ChCase.kausfKey, kausfFromEap]

/-! ## CAG list (clause I.4) -/

/-- The AMF sends a NAS message modifying the CAG list only under NAS security. -/
def amfCagUpdate (nasSecurity : Bool) (cags : List Nat) : Option (List Nat) :=
  if nasSecurity then some cags else none

/-- The AMF sends the CAG list only once NAS security has been established. -/
@[req "REQ-33501-I.4-001"]
theorem cag_list_is_sent_only_under_nas_security (cags : List Nat) :
    amfCagUpdate (nasSecurity := false) (cags := cags) = none ∧
      amfCagUpdate (nasSecurity := true) (cags := cags) = some cags :=
  ⟨rfl, rfl⟩

/-- The UE replaces its list only after the integrity of the message is verified. -/
def ueApplyCagUpdate (old new : List Nat) (integrityVerified : Bool) : List Nat :=
  if integrityVerified then new else old

/-- The UE keeps its list unless the integrity of the message that modifies it is verified. -/
@[req "REQ-33501-I.4-002"]
theorem cag_list_changes_only_after_integrity_verification (old new : List Nat) :
    ueApplyCagUpdate old new (integrityVerified := false) = old ∧
      ueApplyCagUpdate old new (integrityVerified := true) = new :=
  ⟨rfl, rfl⟩

/-! ## Onboarding (clause I.9) -/

/-- Where the Default UE credentials are checked. -/
inductive OnboardingAuth where
  | onSnpn
  | defaultCredentialsServer
  deriving DecidableEq, Repr

inductive OnboardingStep where
  | primaryAuthentication
  | onboardingPduSession
  deriving DecidableEq, Repr

/-- Onboarding proceeds only after a successful primary authentication. -/
def onboardingRun (primaryOk : Bool) : List OnboardingStep :=
  if primaryOk then [.primaryAuthentication, .onboardingPduSession] else [.primaryAuthentication]

@[req "REQ-33501-I.9.2.1-001"]
theorem onboarding_needs_authentication (ok : Bool) (h : .onboardingPduSession ∈ onboardingRun ok) :
    ok = true ∧ (onboardingRun ok).head? = some .primaryAuthentication := by
  cases ok <;> simp [onboardingRun] at h ⊢

inductive UeCredentialSet where
  | default
  | snpn
  deriving DecidableEq, Repr

/-- The credentials, SUPI and SUCI the UE uses for a registration. -/
structure SnpnRegistration where
  credentials : UeCredentialSet
  onboardingSupiAndSuci : Bool
  deriving DecidableEq, Repr

def ueSnpnRegistrationIdentity (onboarding : Bool) : SnpnRegistration :=
  if onboarding then ⟨.default, true⟩ else ⟨.snpn, false⟩

/-- Which kind of SUPI, and of SUCI, a registration carries. -/
inductive SnpnIdentityKind where
  | onboarding
  | subscribed
  deriving DecidableEq, Repr

/-- The SUPI and SUCI of an SNPN registration: the Onboarding SUPI and Onboarding SUCI during
Onboarding Registration. -/
@[req "REQ-33501-I.9.2.1-004"]
def registrationIdentityKinds (onboardingRegistration : Bool) :
    SnpnIdentityKind × SnpnIdentityKind :=
  if onboardingRegistration then (.onboarding, .onboarding) else (.subscribed, .subscribed)

#guard registrationIdentityKinds true = (.onboarding, .onboarding)

/-- For the primary authentication of onboarding the UE uses its Default UE credentials. -/
@[req "REQ-33501-I.9.2.1-002"]
theorem onboarding_authentication_uses_default_ue_credentials :
    ueSnpnRegistrationIdentity (onboarding := true) =
      { credentials := .default, onboardingSupiAndSuci := true } := rfl

/-- The node that runs the authentication towards a DCS: it takes the place of the
credentials holder, as AUSF and UDM for AKA and as AAA server otherwise. -/
def dcsRole (m : SnpnMethod) : List ChNode :=
  match m with
  | .fiveGAka | .eapAkaPrime => [.ausf, .udm]
  | .keyGeneratingEap => [.aaa]

theorem dcs_roles (m : SnpnMethod) :
    dcsRole m = if m = .keyGeneratingEap then [.aaa] else [.ausf, .udm] := by
  cases m <;> rfl

/-- With 5G AKA and with EAP-AKA' the DCS acts as AUSF and UDM. -/
@[req "REQ-33501-I.9.2.3-003"]
theorem dcs_acts_as_ausf_udm_for_aka_methods :
    dcsRole .fiveGAka = [.ausf, .udm] ∧ dcsRole .eapAkaPrime = [.ausf, .udm] :=
  ⟨rfl, rfl⟩

/-- The secondary authentication the ON-SNPN may trigger at the onboarding PDU session,
with the DCS only when the primary one did not use it. -/
def secondaryAllowed (server : OnboardingAuth) (dcsAsAaa primaryOk pduSession : Bool) : Bool :=
  primaryOk && pduSession && (!dcsAsAaa || server == .onSnpn)

theorem secondary_with_dcs (s : OnboardingAuth) (ok pdu : Bool)
    (h : secondaryAllowed s true ok pdu = true) : s = .onSnpn ∧ ok = true ∧ pdu = true := by
  simp [secondaryAllowed] at h
  exact ⟨h.2, h.1.1, h.1.2⟩

theorem secondary_with_dn_aaa (s : OnboardingAuth) (ok pdu : Bool) :
    secondaryAllowed s false ok pdu = (ok && pdu) := by
  simp [secondaryAllowed]

/-- The server of a secondary authentication at the onboarding PDU session. -/
inductive OnboardingSecondaryServer where
  | dcs
  | dnAaa
  deriving DecidableEq, Repr

/-- After a successful primary authentication, once the Onboarding PDU Session is established,
the ON-SNPN may trigger (`triggers`) secondary authentication with a DN-AAA server, or with the
DCS if the primary authentication did not use it. The UE uses its Default UE credentials for
secondary authentication. -/
@[req "REQ-33501-I.9.2.4.1-001" "REQ-33501-I.9.2.4.2-001"]
def onboardingSecondaryAuth (primary : OnboardingAuth) (server : OnboardingSecondaryServer)
    (primaryOk onboardingSessionUp triggers : Bool) :
    Option (OnboardingSecondaryServer × UeCredentialSet) :=
  if primaryOk && onboardingSessionUp && triggers && (server == .dnAaa || primary == .onSnpn) then
    some (server, .default)
  else none

#guard onboardingSecondaryAuth .onSnpn .dcs true true true = some (.dcs, .default)
#guard onboardingSecondaryAuth .defaultCredentialsServer .dcs true true true = none
#guard onboardingSecondaryAuth .defaultCredentialsServer .dnAaa true true true =
  some (.dnAaa, .default)
#guard onboardingSecondaryAuth .onSnpn .dnAaa true true false = none

/-! ## Non-3GPP access and NSWO (clause I.10) -/

/-- Which steps of clause I.2.2.2 the AUSF runs. -/
inductive ChSteps where
  | onboarding
  | informAfterwards
  | none
  deriving DecidableEq, Repr

def ausfSteps (onboarding anonymousSuci : Bool) : ChSteps :=
  if onboarding then .onboarding else if anonymousSuci then .informAfterwards else .none

theorem ausfSteps_onboarding (a : Bool) : ausfSteps true a = .onboarding := rfl

theorem ausfSteps_anonymous : ausfSteps false true = .informAfterwards := rfl

/-- The SMC of the SNPN non-3GPP procedure carries EAP-Success after an EAP method. -/
def snpnSmcEapSuccess (m : SnpnMethod) : Bool := m != .fiveGAka

theorem smc_carries_eap_success (m : SnpnMethod) (h : m ≠ .fiveGAka) :
    ⟨.amf, .n3iwf, .n2, .smc 2 true false⟩ ∈
      securityModeSteps .ue .n3iwf .eap5g .eap5g (snpnSmcEapSuccess m) := by
  cases m <;> simp [snpnSmcEapSuccess, securityModeSteps] at h ⊢

/-- With an EAP primary authentication the AMF puts the EAP-Success of the AUSF in the Security
Mode Command that it sends to the N3IWF. -/
@[req "REQ-33501-I.10.2.1-004"]
theorem security_mode_command_encapsulates_eap_success_for_eap_methods (method : SnpnMethod)
    (eapMethodUsed : method ≠ .fiveGAka) :
    ⟨.amf, .n3iwf, .n2,
        .smc (connection := 2) (eapSuccess := true) (nullAlgorithms := false)⟩ ∈
      securityModeSteps .ue .n3iwf .eap5g .eap5g (snpnSmcEapSuccess method) :=
  smc_carries_eap_success method eapMethodUsed

/-- With an anonymous or omitted username the UDM may select the method from the realm part of
the SUPI (`useRealm`) or from its local policy; otherwise the subscription decides. -/
@[req "REQ-33501-I.10.2.1-002" "REQ-33501-I.10.4.1-001" "REQ-33501-I.10.3.1-004"]
def udmMethodChoice (username : String) (useRealm : Bool)
    (byRealm byLocalPolicy subscribed : SnpnMethod) : SnpnMethod :=
  if username = "anonymous" ∨ username = "" then
    if useRealm then byRealm else byLocalPolicy
  else subscribed

#guard udmMethodChoice "" false .eapAkaPrime .keyGeneratingEap .fiveGAka = .keyGeneratingEap
#guard udmMethodChoice "anonymous" true .eapAkaPrime .keyGeneratingEap .fiveGAka = .eapAkaPrime

/-- With an anonymous or omitted username, the realm if it names a method, else the local
policy. -/
def udmSnpnMethod (username realm : String) (byRealm : String → Option SnpnMethod)
    (localPolicy subscribed : SnpnMethod) : SnpnMethod :=
  if username = "anonymous" ∨ username = "" then (byRealm realm).getD localPolicy else subscribed

theorem udm_method_for_anonymous (u realm : String) (b : String → Option SnpnMethod)
    (l s : SnpnMethod) (h : u = "anonymous" ∨ u = "") :
    udmSnpnMethod u realm b l s = (b realm).getD l := by
  simp [udmSnpnMethod, h]

/-- NSWO with a credentials holder through AAA proxies: the EAP identity of the method is
sent, not a SUCI, and no 5GC function takes part. -/
def nswoIdentity (throughAaaProxies : Bool) (suci eapIdentity : String) : String :=
  if throughAaaProxies then eapIdentity else suci

/-- NSWO through AAA proxies carries the EAP identity: no SUCI is constructed. -/
@[req "REQ-33501-I.10.5.1.1-003"]
theorem nswo_through_aaa_proxies_uses_no_suci (suci eapIdentity : String) :
    nswoIdentity (throughAaaProxies := true) (suci := suci) (eapIdentity := eapIdentity) =
      eapIdentity := rfl

/-- With AAA proxies the EAP authentication runs between the UE and the AAA server of the
credentials holder only: no NSWOF, AUSF or UDM is on the way. -/
@[req "REQ-33501-I.10.5.1.1-002"]
def nswoProxyPath : List ChNode := [.ue, .aaa]

theorem nswo_proxy_without_5gc : .ausf ∉ nswoProxyPath ∧ .udm ∉ nswoProxyPath := by decide

/-- The AUSF marks NSWO in the result confirmation, and the UDM then links no increased
home control to it. -/
structure NswoConfirmation where
  supi : String
  nswo : Bool
  deriving DecidableEq, Repr

def ausfMarksNswo (supi : String) : NswoConfirmation := ⟨supi, true⟩

def udmLinksNswoHomeControl (r : NswoConfirmation) : Bool := !r.nswo

theorem nswo_no_home_control (supi : String) :
    udmLinksNswoHomeControl (ausfMarksNswo supi) = false := rfl

/-- The AUSF includes the NSWO indicator in its confirmation to the UDM. -/
@[req "REQ-33501-I.10.5.1.2-001"]
theorem ausf_confirmation_includes_nswo_indicator (supi : String) :
    ausfMarksNswo supi = { supi := supi, nswo := true } := rfl

/-- A confirmation with the NSWO indicator gets no linking of increased home control. -/
@[req "REQ-33501-I.10.5.1.2-002"]
theorem udm_skips_home_control_linking_on_nswo_indicator (confirmation : NswoConfirmation)
    (indicator : confirmation.nswo = true) :
    udmLinksNswoHomeControl confirmation = false := by
  simp [udmLinksNswoHomeControl, indicator]

/-- The NSWO methods are EAP-AKA' and the other key generating EAP methods. -/
def nswoMethodAllowed (m : SnpnMethod) : Bool := m != .fiveGAka

/-- NSWO may use EAP-AKA' or another key generating EAP method. -/
@[req "REQ-33501-I.10.5.2-001"]
theorem nswo_allows_eap_aka_prime_and_key_generating_methods :
    nswoMethodAllowed .eapAkaPrime = true ∧ nswoMethodAllowed .keyGeneratingEap = true :=
  ⟨rfl, rfl⟩

/-- The UE is configured with the indication to use the MSK for the derivation of K_AUSF. -/
@[req "REQ-33501-I.2.2.2.2-002"]
theorem ch_ue_configured_to_use_msk (supi : String) (privacy : Bool) :
    (chProvisionUe supi privacy).useMskForKausf = true ∧
      (chProvisionUe supi privacy).supi = supi := ⟨rfl, rfl⟩

/-- Outside onboarding the UDM gives the AUSF the SUPI and indicates that primary authentication
runs with the AAA server. -/
@[req "REQ-33501-I.2.2.2.2-012"]
theorem udm_gives_supi_and_indicates_aaa (c : ChCase) (h : c.onboarding = false) :
    ⟨.udm, .ausf, .udmAnswer (supi := c.udmSupi) (runWithAaa := true)⟩ ∈ chUdmSteps c := by
  simp [chUdmSteps, h]

/-- The AAA server is the EAP server and the UE is the EAP peer. -/
@[req "REQ-33501-I.2.2.2.2-017"]
theorem aaa_server_is_eap_server : chEapRoles.server = .aaa ∧ chEapRoles.peer = .ue :=
  ⟨rfl, rfl⟩

/-- With an onboarding indication the run has the registration, the EAP exchange through the
NSSAAF, the MSK and the final success messages: no UDM request and no result confirmation. -/
@[req "REQ-33501-I.10.2.1-001" "REQ-33501-I.10.3.1-003"]
theorem ausf_onboarding_run_steps (c : ChCase) :
    ausfRunWithIndication c true =
      [⟨.ue, .amf, .registration⟩, ⟨.amf, .ausf, .authenticate⟩]
      ++ [⟨.ausf, .nssaaf, .aiwfAuthenticate c.udmSupi⟩, ⟨.nssaaf, .aaa, .eap⟩,
          ⟨.aaa, .nssaaf, .eap⟩, ⟨.nssaaf, .ausf, .eap⟩, ⟨.ausf, .amf, .eap⟩,
          ⟨.amf, .ue, .eap⟩, ⟨.ue, .amf, .eap⟩, ⟨.amf, .ausf, .eap⟩, ⟨.ausf, .nssaaf, .eap⟩,
          ⟨.nssaaf, .aaa, .eap⟩]
      ++ (if c.ueVerifiedAaa && c.aaaVerifiedUe then
            [⟨.aaa, .nssaaf, .mskAndSupi c.msk c.aaaSupi⟩,
              ⟨.nssaaf, .ausf, .mskAndSupi c.msk c.aaaSupi⟩] ++ chFinalSteps c
          else []) := rfl

/-- For an anonymous SUCI without an onboarding indication (a N5CW device sends none), after a
successful authentication the AUSF informs the UDM of the actual SUPI. -/
@[req "REQ-33501-I.10.2.1-003" "REQ-33501-I.10.3.1-005" "REQ-33501-I.10.4.1-002"]
theorem anonymous_suci_informs_udm (c : ChCase) (hanonymous : c.anonymousSuci = true)
    (hindication : c.onboarding = false) (hue : c.ueVerifiedAaa = true)
    (haaa : c.aaaVerifiedUe = true) :
    ⟨.ausf, .udm, .resultConfirmation c.aaaSupi⟩ ∈ chTrace c := by
  simp [chTrace, chConfirmNeeded, hanonymous, hindication, hue, haaa]

end FiveGLean.TS33501
