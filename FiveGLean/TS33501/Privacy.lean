/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Reestablishment
import FiveGLean.TS23003.Subscriber
import FiveGLean.TS23003.Nai

/-!
# TS 33.501 clause 6.12: subscription identifier privacy

Generation of the SUCI by the ME or the USIM, when the null scheme is used, the
allocation of 5G-GUTI and I-RNTI, identification and de-concealment. The
protection schemes of Annex C are parameters; the SUCI data type is the one of
TS 23.003.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS23003 FiveGLean.TS23003.Subscriber

/-- A protection scheme identifier, `0..15`; 0 is the null scheme. -/
abbrev SchemeId := Fin 16

/-- What the USIM gives the ME for the SUCI calculation. -/
structure SuciInfo where
  homeNetworkPublicKey : Option (Fin 256 × Octets)
  /-- Scheme identifiers the operator allows, highest priority first. -/
  priority : List SchemeId
  routingIndicator : RoutingIndicator

/-- The operator's decision, indicated by the USIM, on who computes the SUCI. -/
inductive SuciCalculator where
  | me (info : SuciInfo)
  | usim

/-- The data the USIM stores for SUPI privacy. -/
structure UsimPrivacyData where
  /-- the SUCI calculation indication of the home operator -/
  meCalculates : Bool
  routingIndicator : Option RoutingIndicator
  homeNetworkPublicKey : Option (Fin 256 × Octets)
  priority : List SchemeId

/-- The Routing Indicator the ME uses: the one stored in the USIM, else the default. -/
@[req "REQ-33501-5.2.5-013"]
def meRoutingIndicator (u : UsimPrivacyData) : RoutingIndicator := riOfConfig u.routingIndicator

/-- The ME reads from the USIM the calculation indication, and calculates the SUCI itself only
when the home operator says so; the USIM does it otherwise. -/
@[req "REQ-33501-5.2.5-006" "REQ-33501-5.2.5-009"]
def suciCalculatorOf (u : UsimPrivacyData) : SuciCalculator :=
  if u.meCalculates then .me ⟨u.homeNetworkPublicKey, u.priority, meRoutingIndicator u⟩ else .usim

/-- With USIM calculation the USIM gives the ME no parameter at all. -/
@[req "REQ-33501-6.12.2-020"]
def parametersToMe : SuciCalculator → Option SuciInfo
  | .me i => some i
  | .usim => none

/-- The operator that lets the ME compute the SUCI provisions the USIM with its ordered
priority list of allowed protection schemes. -/
def provisionSuciForMe (key : Option (Fin 256 × Octets)) (ordered : List SchemeId)
    (routing : RoutingIndicator) : SuciCalculator :=
  .me { homeNetworkPublicKey := key, priority := ordered, routingIndicator := routing }

/-- The ME then gets from the USIM that list, in the operator's order. -/
@[req "REQ-33501-6.12.2-023"]
theorem me_reads_provisioned_list (key : Option (Fin 256 × Octets)) (ordered : List SchemeId)
    (routing : RoutingIndicator) :
    (parametersToMe (provisionSuciForMe key ordered routing)).map (·.priority) = some ordered :=
  rfl

/-- Whether a protection scheme identifier follows the recommendation for a SUCI computed by
the USIM: a proprietary identifier, 0xC to 0xF (Annex C.1). `none` when the operator has the ME
compute the SUCI, a case the recommendation does not cover. -/
@[req "REQ-33501-6.12.2-022"]
def proprietarySchemeRecommended (u : UsimPrivacyData) (s : SchemeId) : Option Bool :=
  if u.meCalculates then none else some (12 ≤ s.val)

/-- When the ME learns the USIM computes the SUCI, it deletes what it had
cached. -/
@[req "REQ-33501-6.12.2-021"]
def meCache (who : SuciCalculator) (_cached : Option SuciInfo) : Option SuciInfo :=
  parametersToMe who

theorem usim_calculation_clears_cache (c : Option SuciInfo) : meCache .usim c = none := rfl

/-- The scheme the ME picks: the first of the operator's list that it supports;
the null scheme when the public key or the list is missing. -/
@[req "REQ-33501-6.12.2-026"]
def meScheme (supported : List SchemeId) (i : SuciInfo) : Option SchemeId :=
  if i.homeNetworkPublicKey.isNone || i.priority.isEmpty then some 0
  else i.priority.find? (supported.contains ·)

@[req "REQ-33501-6.12.2-027" "REQ-33501-5.2.5-007" "REQ-33501-5.2.5-008"]
theorem missing_key_or_list_null (s : List SchemeId) (i : SuciInfo)
    (h : i.homeNetworkPublicKey = none ∨ i.priority = []) : meScheme s i = some 0 := by
  rcases h with h | h <;> simp [meScheme, h]

/-- A scheme other than the forced null scheme is allowed by the operator and
supported by the ME. -/
theorem meScheme_allowed (s : List SchemeId) (i : SuciInfo) (k : SchemeId)
    (h : meScheme s i = some k) (hk : i.homeNetworkPublicKey.isSome) (hp : i.priority ≠ []) :
    k ∈ i.priority ∧ k ∈ s := by
  have h1 : i.homeNetworkPublicKey.isNone = false := by
    cases hh : i.homeNetworkPublicKey <;> simp_all
  have h2 : i.priority.isEmpty = false := by
    cases hh : i.priority <;> simp_all
  simp only [meScheme, h1, h2, Bool.or_self, Bool.false_eq_true, ite_false] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The only cases where the null scheme is used. -/
def nullSchemeCase (unauthenticatedEmergencyWithoutGuti configuredNull keyProvisioned : Bool) :
    Bool :=
  unauthenticatedEmergencyWithoutGuti || configuredNull || !keyProvisioned

/-- The data fields of a SUCI: only the scheme input is concealed; the home
network identifier and the routing indicator stay in clear. -/
structure SuciFields where
  supiType : SupiType
  homeNetwork : HomeNetworkId
  routingIndicator : RoutingIndicator
  scheme : SchemeId
  keyId : Fin 256
  schemeOutput : Octets

def buildSuci (conceal : Octets → Octets) (st : SupiType) (hn : HomeNetworkId)
    (ri : RoutingIndicator) (scheme : SchemeId) (keyId : Fin 256) (input : Octets) : SuciFields :=
  { supiType := st, homeNetwork := hn, routingIndicator := ri, scheme, keyId,
    schemeOutput := conceal input }

/-- The home network identifier and the routing indicator are carried as given, whatever the
concealment function. -/
@[req "REQ-33501-6.12.2-005"]
theorem routing_not_concealed (conceal : Octets → Octets) (st : SupiType) (hn : HomeNetworkId)
    (ri : RoutingIndicator) (s : SchemeId) (k : Fin 256) (i : Octets) :
    (buildSuci conceal st hn ri s k i).homeNetwork = hn ∧
      (buildSuci conceal st hn ri s k i).routingIndicator = ri := ⟨rfl, rfl⟩

/-- The NAS messages that may carry a SUCI. -/
inductive SuciMessage where
  | initialRegistrationWithoutGuti
  | deregistrationDuringInitialRegistration
  | identityResponse
  | other
  deriving DecidableEq, Repr

@[req "REQ-33501-6.12.2-016"]
def maySendSuci : SuciMessage → Bool
  | .other => false
  | _ => true

/-- The identity of an initial registration: the 5G-GUTI for this PLMN if the UE has one,
else a SUCI. -/
@[req "REQ-33501-5.2.5-001"]
def initialRegistrationIdentity (guti : Option Octets) (suci : SuciFields) :
    Sum Octets SuciFields :=
  match guti with
  | some g => .inl g
  | none => .inr suci

@[req "REQ-33501-6.12.2-017"]
theorem initial_registration_without_guti (suci : SuciFields) :
    initialRegistrationIdentity none suci = .inr suci :=
  rfl

/-- The state of an initial registration: the SUCI it carried and the 5G-GUTI of the
Registration Accept, once received. -/
structure InitialRegistration where
  sentSuci : SuciFields
  acceptedGuti : Option Octets := none

/-- The identity of a De-registration Request during that registration. -/
def deregistrationIdentity (r : InitialRegistration) : Sum Octets SuciFields :=
  initialRegistrationIdentity r.acceptedGuti r.sentSuci

@[req "REQ-33501-6.12.2-018"]
theorem deregistration_repeats_suci (suci : SuciFields) :
    deregistrationIdentity { sentSuci := suci } = .inr suci :=
  rfl

/-! ## Temporary identifiers (clause 6.12.3) -/

/-- What made the AMF handle the UE. -/
inductive GutiTrigger where
  | initialRegistration
  | mobilityRegistration
  | periodicRegistration
  | pagingServiceRequest
  | pagingResume
  deriving DecidableEq, Repr

/-- Whether a new 5G-GUTI is mandatory; `false` means recommended. -/
@[req "REQ-33501-6.12.3-002" "REQ-33501-6.12.3-003" "REQ-33501-6.12.3-004" "REQ-33501-6.12.3-006"]
def newGutiMandatory : GutiTrigger → Bool
  | .periodicRegistration => false
  | _ => true

/-- A new 5G-GUTI only goes out with NAS security active, and before the N1
connection is released or suspended. -/
@[req "REQ-33501-6.12.3-001"]
def maySendGuti (nasSecurityActive connectionStillUp : Bool) : Bool :=
  nasSecurityActive && connectionStillUp

/-- A NAS signalling connection for which a new 5G-GUTI is due is released or suspended
only after the 5G-GUTI has been sent. -/
@[req "REQ-33501-6.12.3-005" "REQ-33501-6.12.3-007"]
def mayReleaseNas (newGutiDue newGutiSent : Bool) : Bool := !newGutiDue || newGutiSent

/-- A new I-RNTI only with AS security active; the gNB assigns one when it sends
the UE back to RRC_INACTIVE. -/
@[req "REQ-33501-6.12.3-009" "REQ-33501-6.12.3-010"]
def assignIRnti (asSecurityActive : Bool) (old fresh spare : Nat) : Option Nat :=
  if asSecurityActive then some (nextIRnti old fresh spare) else none

/-- On the move to RRC_INACTIVE the gNB, whose AS security is then active, assigns an
I-RNTI different from the previous one. -/
@[req "REQ-33501-6.12.3-010"]
theorem inactive_gets_new_irnti (old fresh spare : Nat) :
    ∃ v, assignIRnti true old fresh spare = some v ∧ v ≠ old :=
  ⟨_, rfl, iRnti_changes old fresh spare⟩

/-! ## Identification and de-concealment (clauses 6.12.4 and 6.12.5) -/

/-- The serving network asks for the identity when a 5G-GUTI cannot be resolved. -/
@[req "REQ-33501-6.12.4-001" "REQ-33501-6.12.4-002"]
def mayIdentify (supiFromGuti : Option Octets) : Bool := supiFromGuti.isNone

/-- The UE answers with a fresh SUCI, limiting how often for a 5G-GUTI, and uses
the null scheme for emergency registration. -/
structure IdentityLimiter where
  lastSent : Option Nat := none
  deriving DecidableEq, Repr

def ueIdentityResponse (minInterval now : Nat) (emergency : Bool) (chosen : SchemeId)
    (s : IdentityLimiter) : Option SchemeId × IdentityLimiter :=
  let allowed : Bool := match s.lastSent with
    | some t => decide (t + minInterval ≤ now)
    | none => true
  if allowed then (some (if emergency then 0 else chosen), ⟨some now⟩) else (none, s)

@[req "REQ-33501-6.12.4-006"]
theorem emergency_uses_null (m n : Nat) (c k : SchemeId) (s : IdentityLimiter)
    (h : (ueIdentityResponse m n true c s).1 = some k) : k = 0 := by
  unfold ueIdentityResponse at h
  generalize (match s.lastSent with
    | some t => decide (t + m ≤ n)
    | none => true) = allowed at h
  cases allowed <;> simp at h
  exact h.symm

/-- Two responses for the same 5G-GUTI are at least the minimum interval apart. -/
@[req "REQ-33501-6.12.4-004"]
theorem responses_spaced (m n n' : Nat) (e e' : Bool) (c c' : SchemeId)
    (_h : (ueIdentityResponse m n e c {}).1.isSome = true)
    (h' : (ueIdentityResponse m n' e' c' (ueIdentityResponse m n e c {}).2).1.isSome = true) :
    n + m ≤ n' := by
  by_cases hn : n + m ≤ n'
  · exact hn
  · simp [ueIdentityResponse, hn] at h'

/-! ## SUCI contents and SUPI handling -/

/-- The fields of the SUCI of an IMSI: SUPI type, MCC and MNC as home network
identifier, routing indicator, scheme and key identifiers, scheme output. -/
@[req "REQ-33501-6.12.2-006" "REQ-33501-6.12.2-007" "REQ-33501-6.12.2-008" "REQ-33501-6.12.2-009"]
def imsiSuci (conceal : Octets → Octets) (plmn : HomeNetworkId) (ri : RoutingIndicator)
    (scheme : SchemeId) (keyId : Fin 256) (msin : Octets) : SuciFields :=
  buildSuci conceal .imsi plmn ri scheme keyId msin

@[req "REQ-33501-6.12.2-010" "REQ-33501-6.12.2-011" "REQ-33501-6.12.2-012"]
theorem imsiSuci_fields (c : Octets → Octets) (p : HomeNetworkId) (ri : RoutingIndicator)
    (s : SchemeId) (k : Fin 256) (m : Octets) :
    (imsiSuci c p ri s k m).scheme = s ∧ (imsiSuci c p ri s k m).keyId = k ∧
      (imsiSuci c p ri s k m).schemeOutput = c m := ⟨rfl, rfl, rfl⟩

/-- The SUCI of a network specific identifier in NAI format: the realm of the SUPI, and a
username formatted as TS 23.003 does from the SUPI type (1), the routing indicator, the
scheme identifier and the scheme output with its key identifier. -/
def nsiSuci (supi : FiveGLean.TS23003.Subscriber.Nai) (rid : RoutingIndicator)
    (schid : FiveGLean.TS23003.DigitString 1 2)
    (output : FiveGLean.TS23003.Nai.SchemeOutput) :
    FiveGLean.TS23003.Nai.UserRealm FiveGLean.TS23003.Nai.SuciUsername :=
  ⟨⟨1, rid, schid, output⟩, supi.realm⟩

@[req "REQ-33501-6.12.2-013" "REQ-33501-6.12.2-014" "REQ-33501-6.12.2-015"]
theorem nsiSuci_nai (supi : FiveGLean.TS23003.Subscriber.Nai) (rid : RoutingIndicator)
    (schid : FiveGLean.TS23003.DigitString 1 2)
    (output : FiveGLean.TS23003.Nai.SchemeOutput) :
    (nsiSuci supi rid schid output).toChars =
      (FiveGLean.TS23003.Nai.SuciUsername.mk 1 rid schid output).toChars ++ '@' :: supi.realm :=
  rfl

/-- The operator's priority list only holds schemes of Annex C: null, profile A
and profile B. -/
@[req "REQ-33501-6.12.2-024"]
def validPriorityList (l : List SchemeId) : Bool := !l.isEmpty && l.all (fun x => x.val ≤ 2)

/-- A protection scheme is one of Annex C (null, profile A, profile B) or one specified by
the HPLMN (0xC to 0xF); the other identifiers are reserved. -/
@[req "REQ-33501-6.12.2-002"]
def specifiedScheme (s : SchemeId) : Bool := s.val ≤ 2 || 12 ≤ s.val

/-- With no Routing Indicator in the USIM, the ME sets it to the default value of
TS 23.003. -/
@[req "REQ-33501-5.2.5-014"]
theorem me_sets_default_routing_indicator (u : UsimPrivacyData) (h : u.routingIndicator = none) :
    meRoutingIndicator u = FiveGLean.TS23003.Subscriber.defaultRi := by
  simp [meRoutingIndicator, h, FiveGLean.TS23003.Subscriber.riOfConfig]

end FiveGLean.TS33501
