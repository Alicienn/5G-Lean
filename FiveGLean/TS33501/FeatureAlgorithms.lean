/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AsUpSecurity
import FiveGLean.TS33501.Features

/-!
# TS 33.501 clauses 5.2 to 5.5: algorithm support as decision functions

This module gives the algorithm requirements of the UE (5.2.2, 5.2.3), gNB (5.3.2, 5.3.3) and AMF
(5.5.1, 5.5.2) executable meaning and proves what they guarantee together with the
algorithm selection of `AlgSelection.lean`.

Algorithm identities follow Annex D: 0 is the null algorithm, 1 and 2 are the
128-bit AES and SNOW based algorithms, 3 is the optional 128-NEA3 and 128-NIA3.
-/

namespace FiveGLean.TS33501

/-- NEA0, 128-NEA1, 128-NEA2 (clauses 5.2.2, 5.3.2, 5.5.1). -/
def mandatoryCiphering : List AlgId := [0, 1, 2]

/-- NIA0, 128-NIA1, 128-NIA2 (clauses 5.2.3, 5.3.3, 5.5.2). -/
def mandatoryIntegrity : List AlgId := [0, 1, 2]

/-- 128-NEA3 and 128-NIA3 are optional ("may"). -/
def optionalAlg : AlgId := 3

/-- An entity (UE, gNB or AMF) supports the mandatory algorithms. -/
@[req "REQ-33501-5.2.2-004" "REQ-33501-5.2.3-005" "REQ-33501-5.2.3-010"]
def supportsMandatory (c : UeSecurityCapabilities) : Bool :=
  mandatoryCiphering.all c.ciphering.contains && mandatoryIntegrity.all c.integrity.contains

/-- A conforming gNB implements NEA0, 128-NEA1 and 128-NEA2. -/
@[req "REQ-33501-5.3.2-004" "REQ-33501-5.3.2-005"]
def gnbImplementsCiphering (implemented : List AlgId) : Bool :=
  mandatoryCiphering.all implemented.contains

/-- A conforming gNB supports NIA0, 128-NIA1 and 128-NIA2. -/
@[req "REQ-33501-5.3.3-004" "REQ-33501-5.3.3-005"]
def gnbSupportsIntegrity (implemented : List AlgId) : Bool :=
  mandatoryIntegrity.all implemented.contains

/-- A conforming AMF supports NEA0, 128-NEA1 and 128-NEA2. -/
@[req "REQ-33501-5.5.1-002" "REQ-33501-5.5.1-003"]
def amfSupportsCiphering (implemented : List AlgId) : Bool :=
  mandatoryCiphering.all implemented.contains

/-- A conforming AMF supports NIA0, 128-NIA1 and 128-NIA2. -/
@[req "REQ-33501-5.5.2-002" "REQ-33501-5.5.2-003"]
def amfSupportsIntegrity (implemented : List AlgId) : Bool :=
  mandatoryIntegrity.all implemented.contains

#guard gnbImplementsCiphering [0, 1, 2]
#guard !gnbImplementsCiphering [0, 2]
#guard !amfSupportsIntegrity [1, 2]

/-- Operator lists are subsets of what every conforming entity implements. -/
def listsWithinMandatory (l : AlgorithmLists) : Bool :=
  l.ciphering.all mandatoryCiphering.contains && l.integrity.all mandatoryIntegrity.contains

theorem selection_succeeds_on_common (p s : List AlgId) (hp : p ≠ [])
    (hsub : ∀ a ∈ p, a ∈ s) : (selectAlg p s).isSome = true := by
  cases h : selectAlg p s with
  | some a => rfl
  | none =>
    rw [selectAlg_none_iff] at h
    cases p with
    | nil => exact absurd rfl hp
    | cons a t => exact absurd (hsub a (by simp)) (h a (by simp))

/-- A conforming UE never leaves the network without a usable ciphering algorithm,
as long as the operator list is non-empty and within the mandatory set. -/
theorem conforming_ue_ciphering_selected (l : AlgorithmLists) (c : UeSecurityCapabilities)
    (hc : supportsMandatory c = true) (hl : listsWithinMandatory l = true)
    (hne : l.ciphering ≠ []) : (selectAlg l.ciphering c.ciphering).isSome = true := by
  simp only [supportsMandatory, listsWithinMandatory, Bool.and_eq_true, List.all_eq_true] at hc hl
  apply selection_succeeds_on_common _ _ hne
  intro a ha
  have h1 := hl.1 a ha
  simpa using hc.1 a (by simpa using h1)

theorem conforming_ue_integrity_selected (l : AlgorithmLists) (c : UeSecurityCapabilities)
    (hc : supportsMandatory c = true) (hl : listsWithinMandatory l = true)
    (hne : l.integrity ≠ []) : (selectAlg l.integrity c.integrity).isSome = true := by
  simp only [supportsMandatory, listsWithinMandatory, Bool.and_eq_true, List.all_eq_true] at hc hl
  apply selection_succeeds_on_common _ _ hne
  intro a ha
  have h1 := hl.2 a ha
  simpa using hc.2 a (by simpa using h1)

/-- Both algorithms are found, so the choice of a conforming entity pair succeeds. -/
theorem conforming_pair_chooses (l : AlgorithmLists) (c : UeSecurityCapabilities)
    (hc : supportsMandatory c = true) (hl : listsWithinMandatory l = true)
    (h1 : l.ciphering ≠ []) (h2 : l.integrity ≠ []) : (chooseAlgs l c).isSome = true := by
  have e1 := conforming_ue_ciphering_selected l c hc hl h1
  have e2 := conforming_ue_integrity_selected l c hc hl h2
  unfold chooseAlgs
  cases ha : selectAlg l.ciphering c.ciphering with
  | none => simp [ha] at e1
  | some x =>
    cases hb : selectAlg l.integrity c.integrity with
    | none => simp [hb] at e2
    | some y => simp

/-! ### The null algorithm -/

/-- NIA0 shall be disabled in a deployment without a regulatory requirement for
unauthenticated emergency sessions (5.3.3, 5.5.2). -/
def nullIntegrityPolicyOk (emergencyRequired : Bool) (l : AlgorithmLists) : Bool :=
  emergencyRequired || !l.integrity.contains 0

/-- Integrity of user data shall not use NIA0 (5.3.3); NAS and RRC signalling
shall not use it except for unauthenticated emergency sessions (5.2.3, 5.3.3,
5.5.2). -/
def integrityChoiceAllowed (userPlane unauthEmergency : Bool) (a : AlgId) : Bool :=
  a != 0 || (!userPlane && unauthEmergency)

theorem null_integrity_never_selected (l : AlgorithmLists) (c : UeSecurityCapabilities)
    (hz : l.integrity.contains 0 = false) (a : AlgId)
    (h : selectAlg l.integrity c.integrity = some a) : a ≠ 0 := by
  have hmem := (selectAlg_mem h).1
  intro ha
  rw [ha] at hmem
  have ht : l.integrity.contains 0 = true := by simpa using hmem
  rw [ht] at hz
  exact absurd hz (by simp)

/-- With the null algorithm disabled, no integrity choice of the node is NIA0,
hence no signalling is left unprotected outside emergency sessions. -/
theorem policy_ok_choice_allowed (l : AlgorithmLists) (c : UeSecurityCapabilities)
    (hp : nullIntegrityPolicyOk false l = true) (userPlane unauthEmergency : Bool) (a : AlgId)
    (h : selectAlg l.integrity c.integrity = some a) :
    integrityChoiceAllowed userPlane unauthEmergency a = true := by
  have hz : l.integrity.contains 0 = false := by simpa [nullIntegrityPolicyOk] using hp
  have hne := null_integrity_never_selected l c hz a h
  simp [integrityChoiceAllowed, hne]

theorem user_plane_null_integrity_refused (e : Bool) :
    integrityChoiceAllowed true e 0 = false := by
  simp [integrityChoiceAllowed]

theorem signalling_null_integrity_only_emergency (e : Bool)
    (h : integrityChoiceAllowed false e 0 = true) : e = true := by
  simpa [integrityChoiceAllowed] using h

/-- The activation of a gNB that has selected the AS integrity algorithm `selected`: with
NIA0 it cannot protect the integrity of user data, so a session that requires it is refused and
one that prefers it gets none. -/
def gnbAdmitUp (selected : AlgId) (p : UpPolicy) (c : UpCapability) (preferI preferC : Bool) :
    Option UpActivation :=
  admitSession p { c with integrity := c.integrity && integrityChoiceAllowed true false selected }
    preferI preferC

/-- Integrity protection of user data is optional to use, since the policy may leave it off,
and it is never activated with NIA0. -/
@[req "REQ-33501-5.3.3-008"]
theorem up_integrity_optional_never_null (selected : AlgId) (p : UpPolicy) (c : UpCapability)
    (i j : Bool) (a : UpActivation) (h : gnbAdmitUp selected p c i j = some a) :
    (p.integrity = .notNeeded → a.integrity = false) ∧ (a.integrity = true → selected ≠ 0) := by
  refine ⟨(notNeeded_is_off p _ i j a h).1, fun ha h0 => ?_⟩
  subst h0
  unfold gnbAdmitUp admitSession at h
  dsimp only at h
  cases hp : p.integrity <;> cases hc : activate p.confidentiality c.confidentiality j <;>
    rw [hp, hc] at h <;> simp [activate, integrityChoiceAllowed] at h <;> subst h <;> simp at ha

#guard gnbAdmitUp 0 ⟨.required, .notNeeded⟩ ⟨true, true⟩ true true == none
#guard gnbAdmitUp 2 ⟨.required, .notNeeded⟩ ⟨true, true⟩ true true == some ⟨true, false⟩

/-- The AS algorithm selection of a gNB: in a deployment where unauthenticated emergency
sessions are not a regulatory requirement, NIA0 is removed from its list. -/
def gnbSelectAs (emergencyRequired : Bool) (l : AlgorithmLists) (c : UeSecurityCapabilities) :
    Option ChosenAlgs :=
  chooseAlgs (l.withoutNullUnless emergencyRequired) c

/-- The NAS security mode command of an AMF in a deployment: NIA0 can be offered only where
unauthenticated emergency sessions are a regulatory requirement. -/
def amfSmcInDeployment (emergencyRequired nullAllowed : Bool) (l : AlgorithmLists)
    (caps : UeSecurityCapabilities) (ksi : FiveGLean.TS24501.Security.Ksi) (n26 : Bool)
    (eps : ChosenAlgs) (horizontalKamf : Bool) : Option NasSmcCommand :=
  amfSmcCommand l (emergencyRequired && nullAllowed) caps ksi n26 eps horizontalKamf

/-- A selection from lists without NIA0 never gives NIA0. -/
theorem chooseAlgs_without_null (l : AlgorithmLists) (c : UeSecurityCapabilities)
    (a : ChosenAlgs) (h : chooseAlgs (l.withoutNullUnless false) c = some a) :
    a.integrity ≠ 0 := by
  unfold chooseAlgs at h
  cases he : selectAlg (l.withoutNullUnless false).ciphering c.ciphering <;> simp [he] at h
  cases hi : selectAlg (l.withoutNullUnless false).integrity c.integrity <;> simp [hi] at h
  subst h
  intro h0
  have mem := (selectAlg_mem hi).1
  simp only at h0
  simp [AlgorithmLists.withoutNullUnless, h0] at mem

/-- NIA0 is disabled in the gNB without the regulatory requirement: it is never selected,
even when configured. -/
@[req "REQ-33501-5.3.3-010"]
theorem gnb_null_integrity_disabled (l : AlgorithmLists) (c : UeSecurityCapabilities)
    (a : ChosenAlgs) (h : gnbSelectAs false l c = some a) : a.integrity ≠ 0 :=
  chooseAlgs_without_null l c a h

/-- NIA0 is disabled in the AMF without the regulatory requirement: no command carries it. -/
@[req "REQ-33501-5.5.2-006"]
theorem amf_null_integrity_disabled (nullAllowed : Bool) (l : AlgorithmLists)
    (caps : UeSecurityCapabilities) (ksi : FiveGLean.TS24501.Security.Ksi) (n26 : Bool)
    (eps : ChosenAlgs) (horizontalKamf : Bool) (cmd : NasSmcCommand)
    (h : amfSmcInDeployment false nullAllowed l caps ksi n26 eps horizontalKamf = some cmd) :
    cmd.algs.integrity ≠ 0 := by
  obtain ⟨a, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Bool.false_and] at hc
  exact chooseAlgs_without_null l caps a hc

#guard (gnbSelectAs false ⟨[0], [0]⟩ ⟨[0], [0]⟩).isNone
#guard (gnbSelectAs true ⟨[0], [0]⟩ ⟨[0], [0]⟩).isSome


end FiveGLean.TS33501
