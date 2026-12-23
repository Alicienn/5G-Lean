/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.Config

/-!
# TS 24.587: when a UE may use V2X communication over PC5

The service state of the UE (served, not served, or in limited service), the authorisation
it then has, and the radio access technology and radio parameters used when it is not
served (clauses 6.1.2.2.2 and 6.1.3.2.3).
-/

namespace FiveGLean.TS24587

/-- Why the UE is in limited service (TS 23.122). -/
inductive LimitedReason where
  | noSuitableCell
  /-- REGISTRATION REJECT or SERVICE REJECT with 5GMM cause #11 "PLMN not allowed". -/
  | plmnNotAllowed
  /-- The same with 5GMM cause #7 "5GS services not allowed". -/
  | fiveGsServicesNotAllowed
  | other
  deriving Repr, DecidableEq

inductive Serving where
  /-- Served by NR or by E-UTRA. -/
  | served
  /-- Served by neither for V2X communication over PC5. -/
  | outOfCoverage
  | limited (reason : LimitedReason)
  deriving Repr, DecidableEq

/-- The UE considers that it is not served by E-UTRA and NR. In limited service for another
reason it does so only where "non-operator managed" radio parameters are provisioned for its
area. -/
@[req "REQ-24587-6.1.2.2.2-025" "REQ-24587-6.1.2.2.2-026" "REQ-24587-6.1.2.2.2-027"
  "REQ-24587-6.1.2.2.2-028"]
def notServed (s : Serving) (inNonOperatorArea : Bool) : Bool :=
  match s with
  | .served => false
  | .outOfCoverage => true
  | .limited .noSuitableCell | .limited .plmnNotAllowed
  | .limited .fiveGsServicesNotAllowed => true
  | .limited .other => inNonOperatorArea

/-- The other limited-service reasons need a non-operator managed area. -/
@[req "REQ-24587-6.1.2.2.2-029"]
theorem limited_other_needs_area (b : Bool) : notServed (.limited .other) b = b := rfl

/-- The authorisation of the UE for V2X communication over NR-PC5. -/
structure Authorisation where
  /-- The registered PLMN is in the authorised list, for the UE when served. -/
  servingPlmn : Bool := false
  /-- A valid authorisation for when not served by E-UTRA and NR. -/
  whenNotServed : Bool := false
  deriving Repr, DecidableEq

/-- Authorised in the serving PLMN when served, or with the not-served authorisation when not
served. -/
@[req "REQ-24587-6.1.2.2.2-024"]
def authorised (a : Authorisation) (s : Serving) (inNonOperatorArea : Bool) : Bool :=
  if notServed s inNonOperatorArea then a.whenNotServed else a.servingPlmn && s == .served

theorem authorised_served (a : Authorisation) (area : Bool) :
    authorised a .served area = a.servingPlmn := by
  simp [authorised, notServed]

/-! ## Provisioned radio resources (clause 6.1.3.2.3) -/

inductive Rat where
  | eutraPc5 | nrPc5
  deriving Repr, DecidableEq

/-- The RAT used: one of the authorised ones, the local policy choosing when both are. -/
@[req "REQ-24587-6.1.3.2.3-001"]
def selectRat (authorisedRats : List Rat) (preference : Rat) : Option Rat :=
  if authorisedRats.contains preference then some preference else authorisedRats.head?

theorem selectRat_authorised (l : List Rat) (p r : Rat) (h : selectRat l p = some r) : r ∈ l := by
  unfold selectRat at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simpa using ‹l.contains p = true›
  · exact List.mem_of_mem_head? h

/-- Radio parameters provisioned for a geographical area. -/
structure RadioParameters where
  area : Area
  /-- "Operator managed", else "non-operator managed". -/
  operatorManaged : Bool
  carrier : Nat
  deriving Repr, DecidableEq

/-- What may be used to locate the UE: serving PLMN, GNSS. A user-provided location is never
an input. -/
@[req "REQ-24587-6.1.3.2.3-005"]
def locate (network gnss _userProvided : Option Area) : Option Area := network <|> gnss

theorem locate_ignores_user (n g u u' : Option Area) : locate n g u = locate n g u' := rfl

/-- The parameters for the UE's area, after NR-PC5 was identified as the RAT. Elsewhere
there are none. -/
@[req "REQ-24587-6.1.3.2.3-002" "REQ-24587-6.1.3.2.3-003"]
def selectParameters (provisioned : List RadioParameters) (location : Option Area) :
    Option RadioParameters :=
  location.bind fun a => provisioned.find? (·.area == a)

theorem selectParameters_area (l : List RadioParameters) (loc : Option Area) (p : RadioParameters)
    (h : selectParameters l loc = some p) : loc = some p.area ∧ p ∈ l := by
  cases loc with
  | none => simp [selectParameters] at h
  | some a =>
    simp only [selectParameters, Option.bind_some] at h
    have h₁ := List.find?_some h
    simp only [beq_iff_eq] at h₁
    exact ⟨by rw [h₁], List.mem_of_find?_eq_some h⟩

/-- What the lower layers report about the provisioned carrier. -/
structure CarrierReport where
  /-- Using it would not cause interference. -/
  noInterference : Bool
  /-- The PLMNs found operating on the carrier. -/
  plmns : List Nat := []
  deriving Repr, DecidableEq

structure PlmnView where
  registered : Nat := 0
  equivalent : List Nat := []
  /-- Authorised PLMNs for V2X over PC5 that also provide radio resources for it. -/
  authorisedWithResources : List Nat := []
  emergencySession : Bool := false
  connected : Bool := false
  /-- In 5GMM-CONNECTED mode, deregister and select, or stay. -/
  deregisterToSelect : Bool := true
  deriving Repr, DecidableEq

inductive ResourceAction where
  | transmit
  /-- PLMN selection triggered by V2X communication over PC5 (TS 23.122). -/
  | selectPlmn
  | deregisterAndSelectPlmn
  | stay
  deriving Repr, DecidableEq

/-- PLMN selection is triggered when no reported PLMN is the registered or an equivalent one,
one of them is authorised and provides resources, and no emergency PDU session is up. -/
@[req "REQ-24587-6.1.3.2.3-015" "REQ-24587-6.1.3.2.3-016" "REQ-24587-6.1.3.2.3-017"]
def plmnSelectionDue (v : PlmnView) (plmns : List Nat) : Bool :=
  plmns.all (fun p => p != v.registered && !v.equivalent.contains p) &&
  plmns.any (v.authorisedWithResources.contains ·) && !v.emergencySession

/-- With "non-operator managed" parameters the UE starts at once; with "operator managed" ones
it first asks the lower layers about interference. -/
@[req "REQ-24587-6.1.3.2.3-006" "REQ-24587-6.1.3.2.3-007" "REQ-24587-6.1.3.2.3-008"]
def provisionedAction (v : PlmnView) (p : RadioParameters) (report : CarrierReport) :
    ResourceAction :=
  if !p.operatorManaged || report.noInterference then .transmit
  else if plmnSelectionDue v report.plmns then
    if !v.connected then .selectPlmn
    else if v.deregisterToSelect then .deregisterAndSelectPlmn else .stay
  else .stay

/-- In idle mode the UE selects a PLMN; in connected mode it may deregister first or not
transmit. -/
@[req "REQ-24587-6.1.3.2.3-018" "REQ-24587-6.1.3.2.3-019"]
theorem provisionedAction_interference (v : PlmnView) (p : RadioParameters) (r : CarrierReport)
    (hm : p.operatorManaged = true) (hi : r.noInterference = false)
    (due : plmnSelectionDue v r.plmns = true) :
    provisionedAction v p r =
      if !v.connected then .selectPlmn
      else if v.deregisterToSelect then .deregisterAndSelectPlmn else .stay := by
  simp [provisionedAction, hm, hi, due]

/-- Otherwise it does not initiate V2X communication over PC5. -/
@[req "REQ-24587-6.1.3.2.3-010" "REQ-24587-6.1.3.2.3-004"]
theorem provisionedAction_otherwise (v : PlmnView) (p : RadioParameters) (r : CarrierReport)
    (hm : p.operatorManaged = true) (hi : r.noInterference = false)
    (due : plmnSelectionDue v r.plmns = false) : provisionedAction v p r = .stay := by
  simp [provisionedAction, hm, hi, due]

/-- After a successful registration to the selected PLMN the UE proceeds with the procedure
to initiate V2X communication. -/
@[req "REQ-24587-6.1.3.2.3-011"]
def afterRegistration (successful : Bool) : ResourceAction :=
  if successful then .transmit else .stay

/-- Leaving the area of the parameters in use stops V2X communication; then either new
parameters are selected or the served procedure applies. -/
inductive MoveAction where
  | keep
  | stopThenReselect
  | stopThenUseServingCell
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.3.2.3-012" "REQ-24587-6.1.3.2.3-013" "REQ-24587-6.1.3.2.3-014"]
def onMove (leftArea served usesServingCell : Bool) : MoveAction :=
  if !leftArea then .keep
  else if served && usesServingCell then .stopThenUseServingCell
  else .stopThenReselect

end FiveGLean.TS24587
