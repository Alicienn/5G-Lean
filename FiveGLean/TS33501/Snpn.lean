/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AnnexCtoL

/-!
# TS 33.501 annex I: security of non-public networks

Primary authentication with key generating EAP methods and a credentials
holder, onboarding, and non-3GPP access to a standalone non-public network.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## Authentication methods (clauses I.2 and I.6) -/

inductive SnpnMethod where
  | fiveGAka
  | eapAkaPrime
  | keyGeneratingEap
  deriving DecidableEq, Repr

/-- AKA based methods follow clause 6.1; others only its non AKA specific
parts. -/
@[req "REQ-33501-I.2.1-001" "REQ-33501-I.2.1-002" "REQ-33501-I.2.1-003"]
def followsAllOf61 : SnpnMethod → Bool
  | .fiveGAka | .eapAkaPrime => true
  | .keyGeneratingEap => false

@[req "REQ-33501-I.2.2.1-001" "REQ-33501-I.2.2.1-002"]
def snpnMethods : List SnpnMethod := [.fiveGAka, .eapAkaPrime, .keyGeneratingEap]

@[req "REQ-33501-I.6-001"]
def pniNpnAuthenticatesWith : String := "public network, clause 6.1"

/-! ## Credentials holder with an AAA server (clause I.2.2.2) -/

structure ChUeConfig where
  supi : String
  useMskForKausf : Bool
  privacy : Bool
  deriving DecidableEq, Repr

/-- The UE sends an anonymous SUCI when configured and the method protects the
SUPI. -/
@[req "REQ-33501-I.2.2.2.2-001" "REQ-33501-I.2.2.2.2-002" "REQ-33501-I.2.2.2.2-003" "REQ-33501-I.2.2.2.2-004"]
def chIdentity (c : ChUeConfig) (suci anonymous : String) : String :=
  if c.privacy then anonymous else suci

@[req "REQ-33501-I.2.2.2.2-005" "REQ-33501-I.2.2.2.2-006" "REQ-33501-I.2.2.2.2-007" "REQ-33501-I.2.2.2.2-008"]
def chAuthPath : List String := ["AMF", "AUSF", "UDM"]

/-- The UDM resolves a SUCI first and aborts on an anonymous one without
realm. -/
structure ChIdentityAtUdm where
  username : String
  realm : Option String
  deriving DecidableEq, Repr

@[req "REQ-33501-I.2.2.2.2-009" "REQ-33501-I.2.2.2.2-010" "REQ-33501-I.2.2.2.2-011" "REQ-33501-I.2.2.2.2-012"]
def udmOnAnonymous (s : ChIdentityAtUdm) : Option (String × String) :=
  s.realm.map fun realm => (s.username, realm)

theorem no_realm_aborts (u : String) : udmOnAnonymous ⟨u, none⟩ = none := rfl

/-- The NSSAAF is chosen by the AUSF, picks the AAA server from the realm and
relays EAP; the AAA server is the EAP server. -/
@[req "REQ-33501-I.2.2.2.2-013" "REQ-33501-I.2.2.2.2-014" "REQ-33501-I.2.2.2.2-015" "REQ-33501-I.2.2.2.2-016"]
def aaaFor (servers : List (String × String)) (realm : String) : Option String :=
  servers.lookup realm

@[req "REQ-33501-I.2.2.2.2-017" "REQ-33501-I.2.2.2.2-018" "REQ-33501-I.2.2.2.2-019" "REQ-33501-I.2.2.2.2-020"]
def supiForKeys (fromAaa _fromUdm : String) : String := fromAaa

/-- The UDM refuses a SUPI without a subscription; K_AUSF is the most
significant 256 bits of the MSK. -/
@[req "REQ-33501-I.2.2.2.2-021" "REQ-33501-I.2.2.2.2-022" "REQ-33501-I.2.2.2.2-023"]
def chKausf (subscribed : Bool) (msk : Octets) : Option Octets :=
  if subscribed then some (msk.take 32) else none

theorem chKausf_length (msk k : Octets) (h : chKausf true msk = some k) (hm : 32 ≤ msk.length) :
    k.length = 32 := by
  simp [chKausf] at h
  subst h
  simp
  omega

@[req "REQ-33501-I.2.2.2.2-024" "REQ-33501-I.2.2.2.2-025" "REQ-33501-I.2.2.2.2-026"]
def ueKausfFromMsk (c : ChUeConfig) (msk : Octets) : Option Octets :=
  if c.useMskForKausf then some (msk.take 32) else none

theorem ch_keys_agree (c : ChUeConfig) (h : c.useMskForKausf = true) (msk : Octets) :
    ueKausfFromMsk c msk = chKausf true msk := by simp [ueKausfFromMsk, chKausf, h]

/-- Without a credentials holder, K_AUSF comes from the EMSK; with one, from the
MSK. -/
inductive KausfSource where
  | emsk
  | msk
  deriving DecidableEq, Repr

@[req "REQ-33501-I.2.3.1-001" "REQ-33501-I.2.3.1-002"]
def kausfSourceLocal : KausfSource := .emsk

@[req "REQ-33501-I.2.3.2-001" "REQ-33501-I.2.3.2-002"]
def kausfSourceHolder : KausfSource := .msk

/-- K_AUSF in an SNPN with key generating EAP methods: the most significant 256 bits of the
EMSK without a credentials holder (clause I.2.3.1, as for EAP-AKA' in 6.1.3.1), of the MSK
with one (clause I.2.3.2). -/
def kausfFromEap : KausfSource → (msk emsk : Octets) → Octets
  | .emsk, _, emsk => emsk.take 32
  | .msk, msk, _ => msk.take 32

theorem kausfFromEap_length (src : KausfSource) (msk emsk : Octets) (hm : 32 ≤ msk.length)
    (he : 32 ≤ emsk.length) : (kausfFromEap src msk emsk).length = 32 := by
  cases src <;> simp [kausfFromEap] <;> omega

/-- The two sources never mix: with a credentials holder the EMSK plays no role, and
without one the MSK plays none. -/
theorem kausfFromEap_msk_only (msk emsk emsk' : Octets) :
    kausfFromEap .msk msk emsk = kausfFromEap .msk msk emsk' := rfl

theorem kausfFromEap_emsk_only (msk msk' emsk : Octets) :
    kausfFromEap .emsk msk emsk = kausfFromEap .emsk msk' emsk := rfl

/-! ## CAG list and privacy (clauses I.4 and I.5) -/

@[req "REQ-33501-I.4-001" "REQ-33501-I.4-002"]
def ueModifiesCagList (nasSecurity integrityVerified : Bool) : Bool :=
  nasSecurity && integrityVerified

/-- When the method protects the SUPI and the UE is configured for it, the identity sent is
the anonymous one, never the SUCI. -/
@[req "REQ-33501-I.5-001" "REQ-33501-I.5-002" "REQ-33501-I.5-003"]
def snpnSuci (methodProtects configured : Bool) (suci anonymous : String) : String :=
  if methodProtects && configured then anonymous else suci

theorem snpnSuci_anonymous (suci anonymous : String) :
    snpnSuci true true suci anonymous = anonymous := rfl

theorem snpnSuci_otherwise (m c : Bool) (suci anonymous : String) (h : ¬(m = true ∧ c = true)) :
    snpnSuci m c suci anonymous = suci := by
  cases m <;> cases c <;> simp_all [snpnSuci]

/-- Credential rule of I.4: the UE changes its CAG list only through integrity verified NAS
security, so an unprotected message never modifies it. -/
theorem cagList_needs_integrity (n : Bool) : ueModifiesCagList n false = false := by
  simp [ueModifiesCagList]

/-! ## Onboarding (clause I.9) -/

/-- Where the Default UE credentials are checked. -/
inductive OnboardingAuth where
  | onSnpn
  | defaultCredentialsServer
  deriving DecidableEq, Repr

@[req "REQ-33501-I.9.2.1-001" "REQ-33501-I.9.2.1-002" "REQ-33501-I.9.2.1-003" "REQ-33501-I.9.2.1-004"]
def mayOnboard (primaryAuthenticated : Bool) : Bool := primaryAuthenticated

@[req "REQ-33501-I.9.2.2-001"]
def onboardingMethods : List SnpnMethod := snpnMethods

/-- With a DCS holding the credentials the clause I.2 procedure applies without
the UDM; for AKA the DCS acts as AUSF and UDM. -/
@[req "REQ-33501-I.9.2.3-001" "REQ-33501-I.9.2.3-002" "REQ-33501-I.9.2.3-003"]
def udmInvolved : OnboardingAuth → Bool
  | .onSnpn => true
  | .defaultCredentialsServer => false

@[req "REQ-33501-I.9.2.4.1-001"]
def secondaryWithDcs (onSnpnAuthOk trigger : Bool) : Bool := onSnpnAuthOk && trigger

@[req "REQ-33501-I.9.2.4.2-001"]
def secondaryWithDnAaa (primaryOk trigger : Bool) : Bool := primaryOk && trigger

/-! ## Non-3GPP access and NSWO (clause I.10) -/

/-- Which steps of clause I.2.2.2 the AUSF runs. -/
inductive ChSteps where
  | onboarding
  | informAfterwards
  | none
  deriving DecidableEq, Repr

@[req "REQ-33501-I.10.2.1-001" "REQ-33501-I.10.2.1-003" "REQ-33501-I.10.2.1-004"]
def ausfSteps (onboarding anonymousSuci : Bool) : ChSteps :=
  if onboarding then .onboarding else if anonymousSuci then .informAfterwards else .none

/-- With an anonymous or missing username the UDM picks the method from the
realm or local policy. -/
@[req "REQ-33501-I.10.2.1-002"]
def udmMethodByRealm (byRealm : String → SnpnMethod) (realm : String) : SnpnMethod := byRealm realm

@[req "REQ-33501-I.10.2.2-001" "REQ-33501-I.10.2.2-002"]
def untrustedWithHolder (suciPossible methodProtects : Bool) (suci anonymous : String) : String :=
  if !suciPossible && methodProtects then anonymous else suci

/-- For trusted access the anonymous username carries a 64-bit random number as
key identifier. -/
@[req "REQ-33501-I.10.3.1-001" "REQ-33501-I.10.3.1-002" "REQ-33501-I.10.3.1-003" "REQ-33501-I.10.3.1-004"]
def trustedAnonymousUser (random : UInt64) : String := "anonymous" ++ toString random

@[req "REQ-33501-I.10.3.1-005"]
def trustedAusfSteps (onboarding anonymousSuci : Bool) : ChSteps :=
  ausfSteps onboarding anonymousSuci

@[req "REQ-33501-I.10.3.2-001" "REQ-33501-I.10.3.2-002"]
def trustedWithHolder (suciPossible methodProtects : Bool) (suci anonymous : String) : String :=
  untrustedWithHolder suciPossible methodProtects suci anonymous

@[req "REQ-33501-I.10.4.1-001" "REQ-33501-I.10.4.1-002"]
def n5cwSteps (anonymousSuci : Bool) : ChSteps := ausfSteps false anonymousSuci

@[req "REQ-33501-I.10.4.2-001" "REQ-33501-I.10.4.2-002"]
def n5cwWithHolder (suciPossible methodProtects : Bool) (suci anonymous : String) : String :=
  untrustedWithHolder suciPossible methodProtects suci anonymous

/-- NSWO with a holder through AAA proxies involves no 5GC function and no SUCI
construction. -/
@[req "REQ-33501-I.10.5.1.1-001" "REQ-33501-I.10.5.1.1-002" "REQ-33501-I.10.5.1.1-003"]
def nswoViaProxies : List String := ["UE", "WLAN AN", "AAA proxy", "CH AAA"]

/-- Through the 5GC the AUSF marks NSWO and the UDM does not link increased home
control to it. -/
@[req "REQ-33501-I.10.5.1.2-001" "REQ-33501-I.10.5.1.2-002"]
def udmLinksHomeControl (nswoIndicator : Bool) : Bool := !nswoIndicator

@[req "REQ-33501-I.10.5.2-001"]
def nswoMethodAllowed (m : SnpnMethod) : Bool := m != .fiveGAka

end FiveGLean.TS33501
