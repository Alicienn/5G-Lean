/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Reestablishment
import FiveGLean.TS23003.Subscriber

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

/-- With USIM calculation the USIM gives the ME no parameter at all. -/
@[req "REQ-33501-6.12.2-020" "REQ-33501-6.12.2-022"]
def parametersToMe : SuciCalculator → Option SuciInfo
  | .me i => some i
  | .usim => none

/-- When the ME learns the USIM computes the SUCI, it deletes what it had
cached. -/
@[req "REQ-33501-6.12.2-021"]
def meCache (who : SuciCalculator) (_cached : Option SuciInfo) : Option SuciInfo :=
  parametersToMe who

theorem usim_calculation_clears_cache (c : Option SuciInfo) : meCache .usim c = none := rfl

/-- The scheme the ME picks: the first of the operator's list that it supports;
the null scheme when the public key or the list is missing. -/
@[req "REQ-33501-6.12.2-023" "REQ-33501-6.12.2-025" "REQ-33501-6.12.2-026" "REQ-33501-6.12.2-027"]
def meScheme (supported : List SchemeId) (i : SuciInfo) : Option SchemeId :=
  if i.homeNetworkPublicKey.isNone || i.priority.isEmpty then some 0
  else i.priority.find? (supported.contains ·)

/-- Without a provisioned public key the SUCI is not concealed. -/
theorem no_key_null (s : List SchemeId) (i : SuciInfo) (h : i.homeNetworkPublicKey = none) :
    meScheme s i = some 0 := by
  simp [meScheme, h]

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
@[req "REQ-33501-6.12.2-019"]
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

@[req "REQ-33501-6.12.2-001" "REQ-33501-6.12.2-003" "REQ-33501-6.12.2-004" "REQ-33501-6.12.2-005"]
def buildSuci (conceal : Octets → Octets) (st : SupiType) (hn : HomeNetworkId)
    (ri : RoutingIndicator) (scheme : SchemeId) (keyId : Fin 256) (input : Octets) : SuciFields :=
  { supiType := st, homeNetwork := hn, routingIndicator := ri, scheme, keyId,
    schemeOutput := conceal input }

/-- Home network identifier and routing indicator do not depend on the
concealment. -/
theorem routing_not_concealed (c c' : Octets → Octets) (st : SupiType) (hn : HomeNetworkId)
    (ri : RoutingIndicator) (s : SchemeId) (k : Fin 256) (i : Octets) :
    (buildSuci c st hn ri s k i).homeNetwork = (buildSuci c' st hn ri s k i).homeNetwork ∧
      (buildSuci c st hn ri s k i).routingIndicator = ri := ⟨rfl, rfl⟩

/-- The NAS messages that may carry a SUCI. -/
inductive SuciMessage where
  | initialRegistrationWithoutGuti
  | deregistrationDuringInitialRegistration
  | identityResponse
  | other
  deriving DecidableEq, Repr

@[req "REQ-33501-6.12.2-016" "REQ-33501-6.12.2-017" "REQ-33501-6.12.2-018"]
def maySendSuci : SuciMessage → Bool
  | .other => false
  | _ => true

/-- The De-registration Request repeats the SUCI of the pending initial
registration. -/
def deregistrationSuci (usedInRegistration : SuciFields) : SuciFields := usedInRegistration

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
@[req "REQ-33501-6.12.3-001" "REQ-33501-6.12.3-005" "REQ-33501-6.12.3-007"]
def maySendGuti (nasSecurityActive connectionStillUp : Bool) : Bool :=
  nasSecurityActive && connectionStillUp

/-- A new I-RNTI only with AS security active; the gNB assigns one when it sends
the UE back to RRC_INACTIVE. -/
@[req "REQ-33501-6.12.3-009" "REQ-33501-6.12.3-010"]
def assignIRnti (asSecurityActive : Bool) (old fresh spare : Nat) : Option Nat :=
  if asSecurityActive then some (nextIRnti old fresh spare) else none

/-- The 5G-TMSI is taken from a source of unpredictable values (a parameter). -/
@[req "REQ-33501-6.12.3-008"]
def newTmsi (entropy : Nat → UInt32) (n : Nat) : UInt32 := entropy n

/-! ## Identification and de-concealment (clauses 6.12.4 and 6.12.5) -/

/-- The serving network asks for the identity when a 5G-GUTI cannot be resolved. -/
@[req "REQ-33501-6.12.4-001" "REQ-33501-6.12.4-002"]
def mayIdentify (supiFromGuti : Option Octets) : Bool := supiFromGuti.isNone

/-- The UE answers with a fresh SUCI, limiting how often for a 5G-GUTI, and uses
the null scheme for emergency registration. -/
structure IdentityLimiter where
  lastSent : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-33501-6.12.4-003" "REQ-33501-6.12.4-004" "REQ-33501-6.12.4-006"]
def ueIdentityResponse (minInterval now : Nat) (emergency : Bool) (chosen : SchemeId)
    (s : IdentityLimiter) : Option SchemeId × IdentityLimiter :=
  let allowed : Bool := match s.lastSent with
    | some t => decide (t + minInterval ≤ now)
    | none => true
  if allowed then (some (if emergency then 0 else chosen), ⟨some now⟩) else (none, s)

theorem emergency_uses_null (m n : Nat) (c k : SchemeId) (s : IdentityLimiter)
    (h : (ueIdentityResponse m n true c s).1 = some k) : k = 0 := by
  unfold ueIdentityResponse at h
  generalize (match s.lastSent with
    | some t => decide (t + m ≤ n)
    | none => true) = allowed at h
  cases allowed <;> simp at h
  exact h.symm

/-- Two responses for the same 5G-GUTI are at least the minimum interval apart. -/
theorem responses_spaced (m n n' : Nat) (e e' : Bool) (c c' : SchemeId)
    (_h : (ueIdentityResponse m n e c {}).1.isSome = true)
    (h' : (ueIdentityResponse m n' e' c' (ueIdentityResponse m n e c {}).2).1.isSome = true) :
    n + m ≤ n' := by
  by_cases hn : n + m ≤ n'
  · exact hn
  · simp [ueIdentityResponse, hn] at h'

/-- The SIDF runs at the UDM, with the private key kept in the home network, and
only a home network element may call it. -/
structure SidfRequest where
  fromHomeNetworkElement : Bool
  suciOutput : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.12.5-001" "REQ-33501-6.12.5-002" "REQ-33501-6.12.5-003"]
def sidf (decrypt : Octets → Option Octets) (r : SidfRequest) : Option Octets :=
  if r.fromHomeNetworkElement then decrypt r.suciOutput else none

theorem sidf_refuses_outsiders (d : Octets → Option Octets) (o : Octets) :
    sidf d ⟨false, o⟩ = none := rfl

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

/-- A network specific identifier keeps its realm; the username carries SUPI
type, routing indicator, scheme, key identifier and output. -/
@[req "REQ-33501-6.12.2-013" "REQ-33501-6.12.2-014" "REQ-33501-6.12.2-015"]
def nsiSuci (conceal : Octets → Octets) (realm : HomeNetworkId) (ri : RoutingIndicator)
    (scheme : SchemeId) (keyId : Fin 256) (username : Octets) : SuciFields :=
  buildSuci conceal .nsi realm ri scheme keyId username

/-- The operator's priority list only holds schemes of Annex C: null, profile A
and profile B. -/
@[req "REQ-33501-6.12.2-024" "REQ-33501-6.12.2-002"]
def validPriorityList (l : List SchemeId) : Bool := !l.isEmpty && l.all (fun x => x.val ≤ 2)

/-- The AMF may authenticate to obtain the SUPI. -/
@[req "REQ-33501-6.12.4-005" "REQ-33501-6.12.1-001"]
def amfObtainsSupi (authenticates : Bool) (fromAusf : Option Octets) : Option Octets :=
  if authenticates then fromAusf else none

end FiveGLean.TS33501
