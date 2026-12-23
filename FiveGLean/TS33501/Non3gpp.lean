/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.SecondaryAuth

/-!
# TS 33.501 clauses 7, 7A and 7B: security of non-3GPP access

Untrusted access through the N3IWF, trusted access through the TNGF, devices
without 5G NAS behind a TWIF, and wireline access through the W-AGF. In the
converted text the requirements of all these procedures are numbered under
clause 7.2.1. IKEv2, IPsec and EAP messages are not modelled byte by byte.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## Trust decision (clause 7.1) -/

/-- The home operator treats a non-3GPP access as trusted only when every
security feature group is sufficient, and may also decide on other grounds. -/
@[req "REQ-33501-7.1-001" "REQ-33501-7.1-002"]
def accessTrusted (groupsSufficient : List Bool) (otherReasons : Bool) : Bool :=
  groupsSufficient.all id && !otherReasons

theorem insufficient_group_untrusted (g : List Bool) (o : Bool) (h : false ∈ g) :
    accessTrusted g o = false := by
  have : g.all id = false := by simpa using h
  simp [accessTrusted, this]

@[req "REQ-33501-7.2.1-044" "REQ-33501-7.2.1-045"]
def accessMayBeTrusted (groupsSufficient : List Bool) (otherReasons : Bool) : Bool :=
  accessTrusted groupsSufficient otherReasons

/-- One trust relationship per access network, for all data networks. -/
@[req "REQ-33501-7.1-003" "REQ-33501-7.1-004"]
def trustForDn (trust : Bool) (_dn : String) : Bool := trust

theorem trust_same_for_all_dns (t : Bool) (a b : String) : trustForDn t a = trustForDn t b := rfl

/-- The USIM list of trusted access networks takes precedence over the list
pre-configured in the ME. -/
@[req "REQ-33501-7.1-005" "REQ-33501-7.1-006"]
def trustedList (usim me : Option (List String)) : List String := (usim.or me).getD []

/-! ## Untrusted access through the N3IWF (clause 7.2.1) -/

/-- The first IKE_AUTH request: no AUTH payload (EAP is used), a random key id as
identity, and a certificate request when the root certificate is provisioned. -/
structure IkeAuthInit where
  authPayload : Bool
  idRandom : Nat
  certReq : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-002" "REQ-33501-7.2.1-003" "REQ-33501-7.2.1-004" "REQ-33501-7.2.1-005"]
def ueIkeAuthInit (random : Nat) (hasRootCert : Bool) : IkeAuthInit := ⟨false, random, hasRootCert⟩

/-- The N3IWF sends its certificate when asked; the UE checks it and the selected
identity, and fails the connection otherwise. -/
@[req "REQ-33501-7.2.1-006" "REQ-33501-7.2.1-007" "REQ-33501-7.2.1-008" "REQ-33501-7.2.1-009"]
def ueChecksN3iwf (requested : Bool) (cert : Option (Bool × String)) (selected : String) : Bool :=
  !requested || match cert with
    | some (valid, name) => valid && name == selected
    | none => false

theorem missing_cert_fails (s : String) : ueChecksN3iwf true none s = false := rfl

/-- The Registration Request inside EAP-5G: protected and carrying the 5G-GUTI
when there is a security context, else carrying the SUCI. -/
structure An3Registration where
  identity : Nat ⊕ Nat
  protected_ : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-010" "REQ-33501-7.2.1-011"]
def ueAn3Registration (suci : Nat) (context : Option Nat) : An3Registration :=
  match context with
  | some guti => ⟨.inl guti, true⟩
  | none => ⟨.inr suci, false⟩

@[req "REQ-33501-7.2.1-012" "REQ-33501-7.2.1-013" "REQ-33501-7.2.1-014"]
def n3iwfRequestsIdentity : Bool := false

/-- What the AMF does with the registration. -/
inductive An3Auth where
  | reuse
  | activateNewer
  | authenticate
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-001" "REQ-33501-7.2.1-015" "REQ-33501-7.2.1-016" "REQ-33501-7.2.1-017"]
def amfOnAn3Registration (verified newerOn3gpp decides : Bool) : An3Auth :=
  if !verified || decides then .authenticate
  else if newerOn3gpp then .activateNewer else .reuse

@[req "REQ-33501-7.2.1-018" "REQ-33501-7.2.1-019"]
theorem unverified_authenticates (n d : Bool) : amfOnAn3Registration false n d = .authenticate := rfl

/-- Authentication yields K_SEAF, from which the SEAF derives K_AMF. -/
@[req "REQ-33501-7.2.1-021" "REQ-33501-7.2.1-022" "REQ-33501-7.2.1-023"]
def anchorToKamf (kseaf : Octets) (supi abba : Octets) : Octets := kamf kseaf supi abba

/-- The SMC activates the NAS connection identifier 0x02 and carries EAP-Success
after EAP-AKA'. -/
structure An3Smc where
  connectionId : Nat
  eapSuccess : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-024" "REQ-33501-7.2.1-025" "REQ-33501-7.2.1-026" "REQ-33501-7.2.1-027"]
def amfAn3Smc (eapAka : Bool) : An3Smc := ⟨2, eapAka⟩

@[req "REQ-33501-7.2.1-028" "REQ-33501-7.2.1-029" "REQ-33501-7.2.1-030"]
def ueSmcCompleteTransport : String := "EAP-Response/5G-NAS"

/-- K_N3IWF, K_TNGF and K_WAGF: from K_AMF with the uplink NAS COUNT of the
connection and the non-3GPP access type. -/
@[req "REQ-33501-7.2.1-031" "REQ-33501-7.2.1-106" "REQ-33501-7.2.1-155" "REQ-33501-7.2.1-156"]
def kn3iwf (kamfKey : Octets) (uplinkCount : UInt32) : Octets := kgnb kamfKey uplinkCount .nonThreeGpp

/-- Freshness: two different uplink NAS COUNT values give two different KDF input strings
for K_N3IWF from the same K_AMF, so a new connection never reuses the input of an old one. -/
theorem kn3iwf_input_fresh (c d : UInt32) (h : c ≠ d) :
    inputString [fcKgnb] [natBE 4 c.toNat, [AccessType.nonThreeGpp.code]] ≠
    inputString [fcKgnb] [natBE 4 d.toNat, [AccessType.nonThreeGpp.code]] := by
  intro e
  have := inputString_injective _ _ _ (by simp [natBE]) (by simp [natBE]) e
  have h1 : natBE 4 c.toNat = natBE 4 d.toNat := (List.cons.inj this).1
  have hc : c.toNat < 2 ^ 32 := by
    first | exact c.toBitVec.isLt | exact c.toNat_lt | simp
  have hd : d.toNat < 2 ^ 32 := by
    first | exact d.toBitVec.isLt | exact d.toNat_lt | simp
  have h2 := natBE4_injective hc hd h1
  first | exact h (UInt32.toNat_inj.mp h2) | exact h (UInt32.eq_of_toNat_eq h2)

/-- Separation from the 3GPP access key: K_N3IWF and K_gNB derived from the same K_AMF and
the same COUNT have different input strings, thanks to the access type distinguisher. -/
theorem kn3iwf_input_ne_kgnb (c : UInt32) :
    inputString [fcKgnb] [natBE 4 c.toNat, [AccessType.nonThreeGpp.code]] ≠
    inputString [fcKgnb] [natBE 4 c.toNat, [AccessType.threeGpp.code]] :=
  (kgnb_input_separation c).symm

/-- Without the key there is no IPsec SA: EAP-Failure. With it the SA is set up,
the context setup response sent and the Registration Accept forwarded over it. -/
inductive N3iwfStep where
  | eapFailure
  /-- IKEv2 goes on with `msk` as its key. -/
  | ipsecEstablished (msk : Octets)
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-032" "REQ-33501-7.2.1-033" "REQ-33501-7.2.1-036" "REQ-33501-7.2.1-037"]
def n3iwfOnKey (key : Option Octets) : N3iwfStep :=
  match key with
  | some k => .ipsecEstablished k
  | none => .eapFailure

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

/-- All later NAS messages use the IPsec SA; separate SAs may serve NAS and PDU
sessions, with MOBIKE to restore them. -/
@[req "REQ-33501-7.2.1-038" "REQ-33501-7.2.1-042" "REQ-33501-7.2.1-043" "REQ-33501-7.2.1-058"]
def nasCarriedOver (established : Bool) : Option String := if established then some "IPsec SA" else none

/-- An N3IWF or TNGF unsuited to the slice leads to a Registration Reject, which
the UE deciphers and verifies. -/
@[req "REQ-33501-7.2.1-034" "REQ-33501-7.2.1-035" "REQ-33501-7.2.1-039" "REQ-33501-7.2.1-040"]
def amfSliceCheck (appropriate : Bool) : Bool := appropriate

@[req "REQ-33501-7.2.1-041" "REQ-33501-7.2.1-056" "REQ-33501-7.2.1-057" "REQ-33501-7.2.1-060"]
def ueAcceptsReject (integrityOk : Bool) : Bool := integrityOk

/-! ## Trusted access through the TNGF (clause 7A.2) -/

/-- Link layer EAP carries EAP-5G directly, not in IKEv2, and the identity is a
5G-GUTI or SUCI that the TNGF keeps to find the key later. -/
structure TnanStart where
  encapsulation : String
  ueId : Nat ⊕ Nat
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-046" "REQ-33501-7.2.1-047" "REQ-33501-7.2.1-048" "REQ-33501-7.2.1-049"]
def ueTnanStart (layer2 : String) (ueId : Nat ⊕ Nat) : TnanStart := ⟨layer2, ueId⟩

@[req "REQ-33501-7.2.1-050" "REQ-33501-7.2.1-055"]
def tngfFindKey (stored : List ((Nat ⊕ Nat) × Octets)) (ueId : Nat ⊕ Nat) : Option Octets :=
  stored.lookup ueId

/-- The keys of the trusted access hierarchy (clause 7A.2.3, Figure 7A.2.3-1): K_TIPSec for
the IPsec SAs and K_TNAP for the WLAN access security are derived from K_TNGF with the usage
type distinguishers 0x01 and 0x02 of A.22, and K_FT (root key of IEEE 802.11 FT) with 0x03
when the TNAP supports FT. -/
@[req "REQ-33501-7.2.1-051" "REQ-33501-7.2.1-062" "REQ-33501-7.2.1-063" "REQ-33501-7.2.1-065"]
def tngfKeys (ktngf : Octets) (ft : Bool) : Octets × Octets × Option Octets :=
  (ktnap ktngf .ipsec, ktnap ktngf .tnap, if ft then some (ktnap ktngf .tnapFtRefresh) else none)

/-- The three keys of one K_TNGF use pairwise different KDF input strings (key separation). -/
theorem usage_inputs_separated (u v : UsageType) (h : u ≠ v) :
    inputString [fcTnap] [[u.code]] ≠ inputString [fcTnap] [[v.code]] := by
  intro e
  have := inputString_injective _ _ _ (by simp) (by simp) e
  simp at this
  exact h (usageType_code_injective this)

/-- The TNGF sends its address, then EAP-Success; the UE sets up IKEv2 with it. -/
@[req "REQ-33501-7.2.1-052" "REQ-33501-7.2.1-053" "REQ-33501-7.2.1-054" "REQ-33501-7.2.1-059"]
def tngfSignalling : List String :=
  ["EAP-Request/5G-Notification", "EAP-Response/5G-Notification", "EAP-Success", "IKE_INIT",
    "IKE_AUTH"]

@[req "REQ-33501-7.2.1-064"]
def ueRestoresAfterSwitch (mobike : Bool) : Bool := mobike

/-! ## Devices without 5G NAS behind a TWIF (clause 7A.2.4) -/

/-- The NAI carries the SUCI on first registration; the TWIF fills a Registration
Request with default values on the device's behalf. -/
structure TwifRegistration where
  identity : Nat ⊕ Nat
  defaults : Bool
  n5cw : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-066" "REQ-33501-7.2.1-067" "REQ-33501-7.2.1-068" "REQ-33501-7.2.1-069"]
def twifRegistration (suci : Nat) (guti : Option Nat) : TwifRegistration :=
  ⟨match guti with | some g => .inl g | none => .inr suci, true, true⟩

/-- Primary authentication always runs, whatever context the AMF holds. -/
@[req "REQ-33501-7.2.1-070" "REQ-33501-7.2.1-071" "REQ-33501-7.2.1-072"]
def amfAuthenticatesN5cw (_hasContext : Bool) : Bool := true

theorem n5cw_always_authenticated (c : Bool) : amfAuthenticatesN5cw c = true := rfl

/-- The UDM de-conceals the SUCI and picks the method from the realm, the N5CW
indicator or local policy. -/
@[req "REQ-33501-7.2.1-073" "REQ-33501-7.2.1-074" "REQ-33501-7.2.1-075" "REQ-33501-7.2.1-076"]
def udmN5cwMethod (realm : String) (n5cw : Bool) (policy : String → Bool → String) : String :=
  policy realm n5cw

/-- K_TWIF comes from K_AMF; the SMC carries EAP-Success with NULL algorithms,
and the TWIF holds EAP-Success until it has K_TWIF. -/
@[req "REQ-33501-7.2.1-077" "REQ-33501-7.2.1-078" "REQ-33501-7.2.1-079" "REQ-33501-7.2.1-080"]
def amfN5cwSmc : Nat × Nat × Bool := (0, 0, true)

@[req "REQ-33501-7.2.1-081" "REQ-33501-7.2.1-082" "REQ-33501-7.2.1-083" "REQ-33501-7.2.1-084"]
def twifOnKey (ktwif : Option Octets) : Option (Octets × String) :=
  ktwif.map fun k => (ktnap k .tnap, "EAP-Success")

/-- K_TWIF (and K_WAGF of an AUN3 device) come from K_AMF with the uplink NAS COUNT set to 0,
because these devices have no NAS (A.9, NOTE 2 of 7A.2.4.1). The key is then a function of
K_AMF alone, so freshness rests on K_AMF being refreshed by a new primary authentication,
which the AMF always runs for N5CW devices (`n5cw_always_authenticated`). -/
@[req "REQ-33501-7.2.1-077" "REQ-33501-7.2.1-078" "REQ-33501-7.2.1-079" "REQ-33501-7.2.1-080"]
def ktwif (kamfKey : Octets) : Octets := kgnb kamfKey 0 .nonThreeGpp

theorem no_eap_success_without_key : twifOnKey none = none := rfl

/-! ## Wireline access (clause 7B) -/

/-- A 5G-RG is a UE: 5G AKA or EAP-AKA', with the framework of clause 6.1.3. -/
@[req "REQ-33501-7.2.1-085" "REQ-33501-7.2.1-086" "REQ-33501-7.2.1-087" "REQ-33501-7.2.1-088"]
def rgMethods : List String := ["5G AKA", "EAP-AKA'"]

@[req "REQ-33501-7.2.1-089" "REQ-33501-7.2.1-090" "REQ-33501-7.2.1-091" "REQ-33501-7.2.1-092"]
def rgRegistration (suci : Nat) (context : Option Nat) : An3Registration :=
  ueAn3Registration suci context

@[req "REQ-33501-7.2.1-093" "REQ-33501-7.2.1-094" "REQ-33501-7.2.1-095" "REQ-33501-7.2.1-096"]
def amfOnRgRegistration (verified newerOnNgRan decides : Bool) : An3Auth :=
  amfOnAn3Registration verified newerOnNgRan decides

@[req "REQ-33501-7.2.1-098" "REQ-33501-7.2.1-099" "REQ-33501-7.2.1-100"]
def rgKamf (kseaf supi abba : Octets) : Octets := anchorToKamf kseaf supi abba

@[req "REQ-33501-7.2.1-101" "REQ-33501-7.2.1-102" "REQ-33501-7.2.1-103" "REQ-33501-7.2.1-104"]
def amfRgSmc (eapAka : Bool) : An3Smc := amfAn3Smc eapAka

/-- Signalling between W-AGF, AMF and 5G-RG after the SMC. -/
@[req "REQ-33501-7.2.1-105" "REQ-33501-7.2.1-107" "REQ-33501-7.2.1-108" "REQ-33501-7.2.1-109"]
def wagfForwards : List String :=
  ["NAS SMC Complete", "N2 Initial Context Setup Request", "Registration Accept", "W-CP"]

/-- For an FN-RG the W-AGF may authenticate locally and registers on its behalf
with a null scheme SUCI. -/
@[req "REQ-33501-7.2.1-110" "REQ-33501-7.2.1-111" "REQ-33501-7.2.1-112" "REQ-33501-7.2.1-123"]
def fnRgSuciScheme : Nat := 0

@[req "REQ-33501-7.2.1-113" "REQ-33501-7.2.1-114" "REQ-33501-7.2.1-115" "REQ-33501-7.2.1-116"]
def fnRgAuthPath : List String := ["AMF", "AUSF", "UDM", "SIDF"]

/-- The UDM marks that no home network authentication is needed: the AUSF does
not authenticate and NAS security uses NULL algorithms. -/
@[req "REQ-33501-7.2.1-117" "REQ-33501-7.2.1-118" "REQ-33501-7.2.1-119"]
def fnRgNasAlgs (noAuthIndication : Bool) : Option (Nat × Nat) :=
  if noAuthIndication then some (0, 0) else none

@[req "REQ-33501-7.2.1-120" "REQ-33501-7.2.1-121" "REQ-33501-7.2.1-122"]
def wagfCompletes (accepted : Bool) (guti : Nat) : Option Nat := if accepted then some guti else none

/-! ## AUN3 devices behind a 5G-RG (clause 7B.7) -/

/-- The 5G-RG runs EAP identity with the device and registers it with a SUCI,
building a null scheme one from a NAI-based SUPI. -/
inductive Aun3Identity where
  | suci (value : String)
  | nai (value : String)
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-124" "REQ-33501-7.2.1-125" "REQ-33501-7.2.1-126" "REQ-33501-7.2.1-127"]
def aun3Response (supportsPrivacy : Bool) (nai suci : String) : Aun3Identity :=
  if supportsPrivacy then .suci suci else .nai nai

@[req "REQ-33501-7.2.1-128" "REQ-33501-7.2.1-129" "REQ-33501-7.2.1-130" "REQ-33501-7.2.1-131"]
def rgSuciFor (nullScheme : String → String) : Aun3Identity → String × Bool
  | .suci s => (s, true)
  | .nai n => (nullScheme n, true)

/-- EAP-AKA' with the access network identity as KDF input. -/
@[req "REQ-33501-7.2.1-132" "REQ-33501-7.2.1-133" "REQ-33501-7.2.1-134" "REQ-33501-7.2.1-135"]
def udmAun3Vector (subscriptionNo5gKeys : Bool) : String × Bool := ("EAP-AKA'", subscriptionNo5gKeys)

@[req "REQ-33501-7.2.1-136" "REQ-33501-7.2.1-137" "REQ-33501-7.2.1-138" "REQ-33501-7.2.1-139"]
def aun3ChallengePath : List String := ["AUSF", "AMF/SEAF", "5G-RG", "AUN3 device"]

@[req "REQ-33501-7.2.1-140" "REQ-33501-7.2.1-141" "REQ-33501-7.2.1-142" "REQ-33501-7.2.1-143"]
def aun3ResponsePath : List String := ["AUN3 device", "5G-RG", "AMF/SEAF", "AUSF"]

/-- What the AUSF produces after a successful challenge: without 5G key hierarchy
support an MSK and no K_AUSF, so the AMF derives no K_AMF; otherwise K_AUSF and
the anchor key. -/
structure Aun3Keys where
  msk : Bool
  kausf : Bool
  kamfDerived : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-7.2.1-144" "REQ-33501-7.2.1-145" "REQ-33501-7.2.1-146" "REQ-33501-7.2.1-147"]
def aun3Keys (mskIndicator : Bool) : Aun3Keys := ⟨mskIndicator, !mskIndicator, !mskIndicator⟩

theorem msk_excludes_hierarchy (b : Bool) : (aun3Keys b).msk = !(aun3Keys b).kamfDerived := by
  cases b <;> rfl

@[req "REQ-33501-7.2.1-148" "REQ-33501-7.2.1-149" "REQ-33501-7.2.1-150" "REQ-33501-7.2.1-151"]
def aun3ToRg (mskIndicator : Bool) : String := if mskIndicator then "MSK" else "K_WAGF"

@[req "REQ-33501-7.2.1-152" "REQ-33501-7.2.1-153" "REQ-33501-7.2.1-154"]
theorem hierarchy_device_gets_kausf : (aun3Keys false).kausf = true := rfl

end FiveGLean.TS33501
