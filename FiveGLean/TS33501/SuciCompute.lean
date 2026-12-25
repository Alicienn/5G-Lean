/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Privacy
import FiveGLean.TS33501.SchemeData
import FiveGLean.Crypto.Ecies

/-!
# TS 33.501 clauses 6.12.2 to 6.12.5: computing and de-concealing the SUCI

Executable SUCI computation with the ECIES profiles of Annex C (`FiveGLean.Crypto.Ecies`)
and the null scheme, the scheme decision of the ME, and the SIDF. The theorems state what
the SUCI reveals: under a non-null scheme the scheme output is the ECIES output (ephemeral
public key, ciphertext of the plaintext length, 8 octet tag) and the null scheme is only
chosen in the cases of clause 6.12.2 (plus two cases that the clause mandates elsewhere
but leaves out of its "only" list, see `docs/findings/F33501-P1-001-null-scheme-cases.md`).

Computational secrecy of ECIES is not proved; the theorems are the structural facts about
the model that the secrecy argument rests on.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS23003 FiveGLean.TS23003.Subscriber FiveGLean.Crypto

/-- Protection scheme identifier 1 is ECIES profile A, 2 is profile B (Annex C.3.4). -/
def schemeProfile (s : SchemeId) : Option Ecies.Profile :=
  match s.val with
  | 1 => some .A
  | 2 => some .B
  | _ => none

/-- Scheme output: the null scheme returns its input (Annex C.2), the ECIES profiles
conceal it, other identifiers (proprietary schemes of the HPLMN) are not modelled. -/
def schemeOutput (s : SchemeId) (hnPub ephPriv input : Octets) : Option Octets :=
  if s.val = 0 then some (nullScheme input)
  else
    match schemeProfile s with
    | some p => Ecies.conceal p hnPub ephPriv input
    | none => none

/-- The protection schemes are those of Annex C (null scheme, ECIES profiles) and those that
the HPLMN specifies (identifiers 0xC to 0xF); no other identifier gives a scheme output. -/
@[req "REQ-33501-6.12.2-002"]
def annexCOrHplmnSchemeOutput (hplmnScheme : SchemeId → Option (Octets → Octets)) (s : SchemeId)
    (hnPub ephPriv input : Octets) : Option Octets :=
  if s.val = 0 ∨ (schemeProfile s).isSome then schemeOutput s hnPub ephPriv input
  else if 12 ≤ s.val then (hplmnScheme s).map (· input)
  else none

/-- The SIDF: de-concealment with the home network private key. -/
@[req "REQ-33501-5.8.2-001"]
def sidfDeconceal (s : SchemeId) (hnPriv out : Octets) : Option Octets :=
  if s.val = 0 then some out
  else
    match schemeProfile s with
    | some p => Ecies.deconceal p hnPriv out
    | none => none

/-- The ME conceals and the SIDF de-conceals with ECIES profile A under scheme identifier 1. -/
@[req "REQ-33501-C.3.4.1-001"]
theorem me_sidf_implement_profileA (hnPub hnPriv ephPriv input out : Octets) :
    schemeOutput 1 hnPub ephPriv input = Ecies.conceal .A hnPub ephPriv input ∧
      sidfDeconceal 1 hnPriv out = Ecies.deconceal .A hnPriv out := ⟨rfl, rfl⟩

/-- The same with ECIES profile B under scheme identifier 2. -/
@[req "REQ-33501-C.3.4.2-001"]
theorem me_sidf_implement_profileB (hnPub hnPriv ephPriv input out : Octets) :
    schemeOutput 2 hnPub ephPriv input = Ecies.conceal .B hnPub ephPriv input ∧
      sidfDeconceal 2 hnPriv out = Ecies.deconceal .B hnPriv out := ⟨rfl, rfl⟩

/-- The SUPI that the SIDF resolves from a SUCI: the subscription identifier, de-concealed with
the protection scheme that the SUCI names, in the home network that the SUCI names. -/
@[req "REQ-33501-5.8.2-003"]
def sidfResolveSupi (hnPriv : Octets) (f : SuciFields) : Option (HomeNetworkId × Octets) :=
  (sidfDeconceal f.scheme hnPriv f.schemeOutput).map fun identifier => (f.homeNetwork, identifier)

/-- The SUCI of a SUPI: fields in clear, scheme output concealed. The key identifier is 0
if and only if the null scheme is used (TS 23.003 clause 2.2B). -/
@[req "REQ-33501-6.12.2-004" "REQ-33501-6.12.2-005" "REQ-33501-6.12.2-001"]
def computeSuci (st : SupiType) (hn : HomeNetworkId) (ri : RoutingIndicator) (s : SchemeId)
    (keyId : Fin 256) (hnPub ephPriv input : Octets) : Option SuciFields :=
  if s.val = 0 ∨ keyId.val ≠ 0 then
    match schemeOutput s hnPub ephPriv input with
    | some o =>
      some { supiType := st, homeNetwork := hn, routingIndicator := ri, scheme := s,
             keyId := if s.val = 0 then 0 else keyId, schemeOutput := o }
    | none => none
  else none

/-- The null scheme gives the SUPI part in clear. -/
theorem null_scheme_reveals (hnPub ephPriv input : Octets) :
    schemeOutput 0 hnPub ephPriv input = some input := by
  simp [schemeOutput, nullScheme]

/-- The null scheme is inverted by the SIDF. -/
theorem sidf_null (hnPriv out : Octets) : sidfDeconceal 0 hnPriv out = some out := by
  simp [sidfDeconceal]

/-- Under a non-null scheme the output is an ECIES scheme output: it starts with the
ephemeral public key (which depends on the ephemeral private key only), its length is the
key length, the input length and 8 octets, and the null scheme is not in use. -/
theorem nonnull_output_structure (s : SchemeId) (hnPub ephPriv input out : Octets)
    (hs : s.val ≠ 0) (h : schemeOutput s hnPub ephPriv input = some out) :
    ∃ p, schemeProfile s = some p ∧ Ecies.ephPublic p ephPriv = some (out.take p.pubLen) ∧
      out.length = p.pubLen + input.length + 8 := by
  unfold schemeOutput at h
  rw [ite_eq_right hs] at h
  cases hp : schemeProfile s with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    exact ⟨p, rfl, Ecies.conceal_prefix p hnPub ephPriv input out h,
      Ecies.conceal_length p hnPub ephPriv input out h⟩

/-- With IMSI SUPIs (fixed MSIN length) the output length is the same for every subscriber
of the same MSIN length: nothing but the length of the input is visible in the size. -/
theorem nonnull_length_depends_on_input_length (s : SchemeId) (hnPub e e' i i' o o' : Octets)
    (hs : s.val ≠ 0) (h : schemeOutput s hnPub e i = some o)
    (h' : schemeOutput s hnPub e' i' = some o') (hl : i.length = i'.length) :
    o.length = o'.length := by
  obtain ⟨p, hp, _, l⟩ := nonnull_output_structure s hnPub e i o hs h
  obtain ⟨p', hp', _, l'⟩ := nonnull_output_structure s hnPub e' i' o' hs h'
  rw [hp] at hp'
  injection hp' with hp'
  subst hp'
  omega

/-- The SIDF inverts the computation of the SUCI when the Diffie-Hellman computations
agree (profile A and B, checked on the Annex C.4 data). -/
theorem sidf_inverts (s : SchemeId) (hnPub hnPriv ephPriv input out : Octets)
    (hagree : ∀ p, schemeProfile s = some p → ∀ eph, Ecies.ephPublic p ephPriv = some eph →
      Ecies.sharedSecret p ephPriv hnPub = Ecies.sharedSecret p hnPriv eph)
    (h : schemeOutput s hnPub ephPriv input = some out) :
    sidfDeconceal s hnPriv out = some input := by
  by_cases hs : s.val = 0
  · unfold schemeOutput at h
    rw [ite_eq_left hs] at h
    unfold sidfDeconceal
    rw [ite_eq_left hs]
    simpa [nullScheme] using h.symm
  · unfold schemeOutput at h
    rw [ite_eq_right hs] at h
    unfold sidfDeconceal
    rw [ite_eq_right hs]
    cases hp : schemeProfile s with
    | none => simp [hp] at h
    | some p =>
      simp only [hp] at h ⊢
      exact Ecies.deconceal_conceal_of_agree p hnPub hnPriv ephPriv input out (hagree p hp) h

/-- A SUCI that carries the null scheme has key identifier 0; a non-null one never does. -/
theorem computeSuci_keyId (st : SupiType) (hn : HomeNetworkId) (ri : RoutingIndicator)
    (s : SchemeId) (k : Fin 256) (hnPub e i : Octets) (f : SuciFields)
    (h : computeSuci st hn ri s k hnPub e i = some f) :
    (f.scheme.val = 0 ∧ f.keyId.val = 0) ∨ (f.scheme.val ≠ 0 ∧ f.keyId.val ≠ 0) := by
  unfold computeSuci at h
  split at h
  · rename_i hc
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      by_cases hs : s.val = 0
      · left; simp [hs]
      · right
        have : k.val ≠ 0 := by
          rcases hc with hc | hc
          · exact absurd hc hs
          · exact hc
        simp [hs, this]
    · simp at h
  · simp at h

/-! ## The ME's scheme decision (clause 6.12.2) -/

/-- Everything that decides the scheme of the ME. -/
structure UePolicy where
  /-- Unauthenticated emergency session without a 5G-GUTI for the chosen PLMN. -/
  unauthEmergencyNoGuti : Bool
  /-- The home network configured the null scheme. -/
  homeConfiguredNull : Bool
  /-- What the USIM provisioned: key, priority list. -/
  info : SuciInfo
  /-- Schemes the ME implements. -/
  supported : List SchemeId

/-- The scheme chosen by the ME. -/
def UePolicy.scheme (p : UePolicy) : Option SchemeId :=
  if p.unauthEmergencyNoGuti || p.homeConfiguredNull then some 0
  else meScheme p.supported p.info

/-- A non-null scheme is chosen only with a provisioned key, an operator allowed and ME
supported scheme, and outside the emergency and null-configured cases. -/
theorem scheme_nonnull_conditions (p : UePolicy) (k : SchemeId) (hk : k.val ≠ 0)
    (h : p.scheme = some k) :
    p.unauthEmergencyNoGuti = false ∧ p.homeConfiguredNull = false ∧
      p.info.homeNetworkPublicKey.isSome = true ∧ k ∈ p.info.priority ∧ k ∈ p.supported := by
  unfold UePolicy.scheme at h
  by_cases hc : (p.unauthEmergencyNoGuti || p.homeConfiguredNull) = true
  · rw [ite_eq_left hc] at h
    injection h with h
    exact absurd (by subst h; rfl : k.val = 0) hk
  · rw [ite_eq_right hc] at h
    have h1 : p.unauthEmergencyNoGuti = false := by
      cases a : p.unauthEmergencyNoGuti <;> simp_all
    have h2 : p.homeConfiguredNull = false := by
      cases a : p.homeConfiguredNull <;> simp_all
    unfold meScheme at h
    by_cases hn : (p.info.homeNetworkPublicKey.isNone || p.info.priority.isEmpty) = true
    · rw [ite_eq_left hn] at h
      injection h with h
      exact absurd (by subst h; rfl : k.val = 0) hk
    · rw [ite_eq_right hn] at h
      have hn1 : p.info.homeNetworkPublicKey.isNone = false := by
        cases a : p.info.homeNetworkPublicKey.isNone <;> simp_all
      refine ⟨h1, h2, ?_, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
      cases a : p.info.homeNetworkPublicKey <;> simp_all

/-- The null scheme is chosen only in the three cases listed by clause 6.12.2, or because the
priority list of the USIM is empty, or because the operator itself listed the null scheme
(this last case is the operator's choice, the empty list is the gap of F33501-P1-001). -/
@[req "REQ-33501-6.12.2-019"]
theorem scheme_null_cases (p : UePolicy) (h : p.scheme = some 0) :
    nullSchemeCase p.unauthEmergencyNoGuti p.homeConfiguredNull
        p.info.homeNetworkPublicKey.isSome = true ∨
      p.info.priority = [] ∨ 0 ∈ p.info.priority := by
  unfold UePolicy.scheme at h
  by_cases hc : (p.unauthEmergencyNoGuti || p.homeConfiguredNull) = true
  · left
    unfold nullSchemeCase
    rcases Bool.or_eq_true_iff.mp hc with hc | hc <;> simp [hc]
  · rw [ite_eq_right hc] at h
    unfold meScheme at h
    by_cases hn : (p.info.homeNetworkPublicKey.isNone || p.info.priority.isEmpty) = true
    · simp only [Bool.or_eq_true] at hn
      rcases hn with hn | hn
      · left
        have : p.info.homeNetworkPublicKey.isSome = false := by
          cases a : p.info.homeNetworkPublicKey <;> simp_all
        simp [nullSchemeCase, this]
      · right; left
        cases a : p.info.priority <;> simp_all
    · rw [ite_eq_right hn] at h
      right; right
      exact List.mem_of_find?_eq_some h

/-- Gaps of the "only" list of clause 6.12.2: the null scheme is mandated for an
identity response of an emergency registration that holds a 5G-GUTI (clause 6.12.4) and for
a USIM without priority list (clause 6.12.2, last paragraph), and neither is a listed
case. -/
theorem null_scheme_list_incomplete :
    (ueIdentityResponse 0 0 true 1 {}).1 = some 0 ∧ nullSchemeCase false false true = false ∧
    (UePolicy.scheme
      { unauthEmergencyNoGuti := false, homeConfiguredNull := false,
        info := { homeNetworkPublicKey := some (1, []), priority := [], routingIndicator := defaultRi },
        supported := [0, 1, 2] }) = some 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## The SUCI computed by the ME -/

/-- The subscription identifier part of the SUPI: the MSIN of an IMSI, or the username of a
NAI. -/
inductive SubscriptionPart where
  | msin (digits : List (Fin 10))
  | username (bytes : Octets)

/-- The scheme input is built from the subscription identifier part of the SUPI: the MSIN in
BCD (Annex C.3.1) for an IMSI, or the username for a NAI. -/
@[req "REQ-33501-6.12.2-003"]
def SubscriptionPart.schemeInput : SubscriptionPart → Octets
  | .msin d => msinOctets d
  | .username b => b

/-- What the ME reads from the USIM: the SUPI with its type, and the SUCI calculation
information (routing indicator, home network public key and its identifier, priority list
of protection schemes). -/
structure UsimSuciData where
  info : SuciInfo
  supiType : SupiType
  homeNetwork : HomeNetworkId
  part : SubscriptionPart

/-- The ME takes the SUPI, its type, the routing indicator, the home network public key with
its identifier and the priority list of schemes from what the USIM holds, chooses the scheme
and conceals the scheme input with that key. -/
@[req "REQ-33501-6.12.2-025" "REQ-33501-5.2.5-003" "REQ-33501-5.2.5-005"]
def meComputeSuci (d : UsimSuciData) (supported : List SchemeId)
    (unauthEmergencyNoGuti configuredNull : Bool) (ephPriv : Octets) : Option SuciFields := do
  let s ← (UePolicy.mk unauthEmergencyNoGuti configuredNull d.info supported).scheme
  let (i, k) := d.info.homeNetworkPublicKey.getD (0, [])
  computeSuci d.supiType d.homeNetwork d.info.routingIndicator s i k ephPriv
    d.part.schemeInput

/-- The identifier of a non-null protection scheme that the ME uses is one of those stored in the
USIM. -/
@[req "REQ-33501-5.2.5-004"]
theorem me_scheme_identifier_from_usim (d : UsimSuciData) (supported : List SchemeId)
    (scheme : SchemeId) (hn : scheme ≠ 0) (h : meScheme supported d.info = some scheme) :
    scheme ∈ d.info.priority := by
  unfold meScheme at h
  split at h
  · exact absurd (Option.some.inj h).symm hn
  · exact List.mem_of_find?_eq_some h

/-- The scheme output is the protection scheme applied to the scheme input, under a non-null
scheme with the public key provisioned by the home network. -/
@[req "REQ-33501-6.12.2-001" "REQ-33501-6.12.2-004"]
theorem meComputeSuci_output (d : UsimSuciData) (sup : List SchemeId) (em cfg : Bool)
    (eph : Octets) (f : SuciFields) (h : meComputeSuci d sup em cfg eph = some f) :
    schemeOutput f.scheme (d.info.homeNetworkPublicKey.getD (0, [])).2 eph
        d.part.schemeInput = some f.schemeOutput ∧
      (f.scheme.val ≠ 0 → d.info.homeNetworkPublicKey.isSome = true) := by
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [computeSuci] at h
  split at h
  · split at h
    · rename_i o ho
      cases h
      refine ⟨ho, fun hz => ?_⟩
      exact (scheme_nonnull_conditions _ s hz hs).2.2.1
    · cases h
  · cases h

/-! ## The identity response (clause 6.12.4) -/

/-- To an Identity Request the UE answers, at a limited rate, with a SUCI computed afresh
from the SUPI; in an emergency registration with the null scheme. -/
def ueIdentityResponseSuci (minInterval now : Nat) (emergency : Bool) (d : UsimSuciData)
    (supported : List SchemeId) (configuredNull : Bool) (ephPriv : Octets)
    (s : IdentityLimiter) : Option SuciFields × IdentityLimiter :=
  let (allowed, s') := ueIdentityResponse minInterval now emergency 0 s
  (allowed.bind fun _ => meComputeSuci d supported emergency configuredNull ephPriv, s')

/-- Whenever the rate limit lets the UE answer an Identity Request, the Identity Response
carries the SUCI computed afresh from the SUPI with the provisioned data. -/
@[req "REQ-33501-6.12.4-003"]
theorem identity_response_is_fresh_suci (m n : Nat) (em cfg : Bool) (d : UsimSuciData)
    (sup : List SchemeId) (eph : Octets) (s : IdentityLimiter)
    (h : (ueIdentityResponse m n em 0 s).1.isSome = true) :
    (ueIdentityResponseSuci m n em d sup cfg eph s).1 = meComputeSuci d sup em cfg eph := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  simp [ueIdentityResponseSuci, hv]

/-! ## The SIDF (clause 6.12.5) -/

/-- The home network private keys, by key identifier. -/
structure HomeSidf where
  privateKeys : List (Fin 256 × Octets)

/-- The de-concealment of the SIDF, for a requester of the home network only. -/
def udmDeconceal (h : HomeSidf) (requesterInHomeNetwork : Bool) (f : SuciFields) :
    Option Octets :=
  if !requesterInHomeNetwork then none
  else if f.scheme.val = 0 then some f.schemeOutput
  else (h.privateKeys.lookup f.keyId).bind fun k => sidfDeconceal f.scheme k f.schemeOutput

/-- The functions of the home network on the path of a SUCI. -/
inductive HomeFunction where
  | ausf
  | udm
  | udr
  deriving DecidableEq, Repr

/-- The SIDF, with the private keys and their identifiers, is a service of the UDM: no other
function has it. -/
def sidfAt (h : HomeSidf) : HomeFunction → Option HomeSidf
  | .udm => some h
  | _ => none

/-- De-concealment at a function of the home network needs the SIDF there. -/
def deconcealAt (h : HomeSidf) (node : HomeFunction) (requesterInHomeNetwork : Bool)
    (f : SuciFields) : Option Octets :=
  (sidfAt h node).bind fun sidf => udmDeconceal sidf requesterInHomeNetwork f

@[req "REQ-33501-5.8.2-002" "REQ-33501-5.8.2-005"]
theorem sidf_is_at_udm_only (h : HomeSidf) :
    (sidfAt h .udm).map (fun sidf => sidf.privateKeys.map (·.1)) =
        some (h.privateKeys.map (·.1)) ∧
      ∀ node, node ≠ .udm → sidfAt h node = none :=
  ⟨rfl, fun node hn => by cases node <;> first | rfl | exact absurd rfl hn⟩

@[req "REQ-33501-6.12.5-002"]
theorem deconcealment_at_udm (h : HomeSidf) (r : Bool) (f : SuciFields) :
    deconcealAt h .udm r f = udmDeconceal h r f ∧
      ∀ node, node ≠ .udm → deconcealAt h node r f = none :=
  ⟨rfl, fun node hn => by cases node <;> first | rfl | exact absurd rfl hn⟩

/-- The SIDF serves a request only from a network element of the home network: any other
requester gets nothing. -/
@[req "REQ-33501-6.12.5-003"]
theorem sidf_refuses_requesters_outside_home_network (h : HomeSidf) (f : SuciFields)
    (requesterInHomeNetwork : Bool) (outside : requesterInHomeNetwork = false) :
    udmDeconceal h requesterInHomeNetwork f = none := by
  subst outside
  rfl

/-- A SUCI under a non-null scheme is decrypted with the stored home network private key
that matches its key identifier, when the Diffie-Hellman computations of the pair agree. -/
@[req "REQ-33501-6.12.5-001" "REQ-33501-C.3.3-001"]
theorem sidf_decrypts_with_private_key (h : HomeSidf) (f : SuciFields)
    (hnPub hnPriv eph input : Octets) (hk : h.privateKeys.lookup f.keyId = some hnPriv)
    (hs : f.scheme.val ≠ 0)
    (hagree : ∀ p, schemeProfile f.scheme = some p → ∀ e, Ecies.ephPublic p eph = some e →
      Ecies.sharedSecret p eph hnPub = Ecies.sharedSecret p hnPriv e)
    (hc : schemeOutput f.scheme hnPub eph input = some f.schemeOutput) :
    udmDeconceal h true f = some input := by
  have := sidf_inverts f.scheme hnPub hnPriv eph input f.schemeOutput hagree hc
  simp [udmDeconceal, hs, hk, this]

end FiveGLean.TS33501
