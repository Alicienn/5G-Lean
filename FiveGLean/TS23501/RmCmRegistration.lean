/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm

/-!
# TS 23.501 clause 5.3.2: registration management, completion

Executable models of the registration management obligations that
`FiveGLean.TS23501.RmCm` left out: the UE and AMF action lists per RM state,
retention of UE context, RAT type refinement, TAI scoping for non-3GPP access, and
the rules for registering over two accesses (5G-GUTI reuse, serialization, one
registration per PLMN, AMF selection).
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-! ## UE and AMF actions per RM state (clauses 5.3.2.2.2 and 5.3.2.2.3) -/

/-- Actions a UE takes in an RM state. -/
inductive UeRmAction where
  | initialRegistration
  | mobilityRegistrationUpdate
  | periodicRegistrationUpdate
  | deregistrationProcedure
  | stayDeregistered
  | enterRegistered
  | enterDeregistered
  deriving DecidableEq, Repr

/-- Situations the UE can be in, used to derive its RM actions. -/
structure UeRmContext where
  needsRegisteredService : Bool := false
  registrationAccepted : Bool := false
  registrationRejectedAtInitial : Bool := false
  currentTaiInList : Bool := true
  periodicTimerExpired : Bool := false
  capabilityOrParameterChange : Bool := false
  wantsToDeregister : Bool := false
  rejectedOrDeregisteredByNetwork : Bool := false
  deriving DecidableEq, Repr

/-- The list of actions the UE takes, in order of the specification list. -/
@[req "REQ-23501-5.3.2.2.2-002" "REQ-23501-5.3.2.2.3-001"]
def ueRmActions : RmState → UeRmContext → List UeRmAction
  | .deregistered, c =>
    (if c.needsRegisteredService then [UeRmAction.initialRegistration] else []) ++
    (if c.registrationRejectedAtInitial then [UeRmAction.stayDeregistered] else []) ++
    (if c.registrationAccepted then [UeRmAction.enterRegistered] else [])
  | .registered, c =>
    (if c.currentTaiInList then [] else [UeRmAction.mobilityRegistrationUpdate]) ++
    (if c.periodicTimerExpired then [UeRmAction.periodicRegistrationUpdate] else []) ++
    (if c.capabilityOrParameterChange then [UeRmAction.mobilityRegistrationUpdate] else []) ++
    (if c.wantsToDeregister then [UeRmAction.deregistrationProcedure, .enterDeregistered] else []) ++
    (if c.rejectedOrDeregisteredByNetwork then [UeRmAction.enterDeregistered] else [])

/-- A UE in RM-DEREGISTERED that needs a registered service attempts initial registration. -/
@[req "REQ-23501-5.3.2.2.2-002" "REQ-23501-5.3.2.2.2-003"]
theorem ue_deregistered_attempts_registration (c : UeRmContext)
    (h : c.needsRegisteredService = true) :
    UeRmAction.initialRegistration ∈ ueRmActions .deregistered c := by
  simp [ueRmActions, h]

/-- A registered UE outside its TAI list performs a mobility registration update. -/
@[req "REQ-23501-5.3.2.2.3-001" "REQ-23501-5.3.2.2.3-002"]
theorem ue_registered_outside_tai_list_updates (c : UeRmContext)
    (h : c.currentTaiInList = false) :
    UeRmAction.mobilityRegistrationUpdate ∈ ueRmActions .registered c := by
  simp [ueRmActions, h]

/-- A registered UE whose periodic timer expired performs a periodic update. -/
@[req "REQ-23501-5.3.2.2.3-001"]
theorem ue_registered_periodic_update (c : UeRmContext)
    (h : c.periodicTimerExpired = true) :
    UeRmAction.periodicRegistrationUpdate ∈ ueRmActions .registered c := by
  simp [ueRmActions, h]

/-- A registered UE that chooses to deregister runs the deregistration procedure and
enters RM-DEREGISTERED, at any time. -/
@[req "REQ-23501-5.3.2.2.3-001"]
theorem ue_registered_may_deregister_any_time (c : UeRmContext)
    (h : c.wantsToDeregister = true) :
    UeRmAction.deregistrationProcedure ∈ ueRmActions .registered c ∧
    UeRmAction.enterDeregistered ∈ ueRmActions .registered c := by
  simp [ueRmActions, h]

/-- The UE needs authentication only when no earlier security context is stored. The
stored context may survive deregistration. -/
def needsAuthenticationOnRegistration (storedContext : Bool) : Bool := !storedContext

/-- Parts of the UE context may be retained across deregistration, so an authentication
run is not needed on every registration. -/
@[req "REQ-23501-5.3.2.2.2-001"]
theorem retained_context_avoids_authentication (s : AmfRmState) (e : RmEvent)
    (h : s.hasRetainedUeContext = true) :
    needsAuthenticationOnRegistration (amfRmStep s e).hasRetainedUeContext = false := by
  cases s with
  | mk st valid retained periodic mobile implicit =>
    simp only at h
    subst h
    cases st <;> cases e <;> simp [amfRmStep, needsAuthenticationOnRegistration]

/-- The network may deregister the UE at any time while it is registered, whatever the
state of the AMF timers. -/
@[req "REQ-23501-5.3.2.2.3-006"]
theorem network_may_deregister_any_time (s : AmfRmState) (h : s.state = .registered) :
    (amfRmStep s .networkDeregister).state = .deregistered := by
  cases s with
  | mk st valid retained periodic mobile implicit =>
    simp only at h
    subst h
    simp [amfRmStep]

/-! ## RAT type determination and TAI scoping (clause 5.3.2.3) -/

/-- Satellite access kinds that the AMF can distinguish. -/
inductive SatelliteKind where
  | geo
  | meo
  | leo
  | other
  deriving DecidableEq, Repr

/-- Kinds of non-3GPP access the AMF can recognize from the user location information. -/
inductive NonThreeGppKind where
  | ieee80211
  | wirelineCable
  | wirelineBbf
  | other
  deriving DecidableEq, Repr

/-- RAT types the AMF may derive. -/
inductive RatType where
  | nr
  | nrRedCap
  | nrUnlicensed
  | nrSatellite (kind : SatelliteKind)
  | eutra
  | lteM
  | nbIot
  | nonThreeGpp (kind : NonThreeGppKind)
  deriving DecidableEq, Repr

/-- Extra information from NG-RAN (or the N2 setup for non-3GPP access) the AMF can use. -/
structure RatHints where
  lteM : Bool := false
  unlicensedBands : Bool := false
  satellite : Option SatelliteKind := none
  redCap : Bool := false
  userLocationKind : Option NonThreeGppKind := none
  deriving DecidableEq, Repr

/-- The base RAT type reported over the access, before any refinement. -/
inductive BaseRat where
  | nr
  | eutra
  | nbIot
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- RAT type determination: the AMF starts from the reported RAT and may refine it. -/
@[req "REQ-23501-5.3.2.3-011" "REQ-23501-5.3.2.3-012"
  "REQ-23501-5.3.2.3-013" "REQ-23501-5.3.2.3-014"]
def determineRatType : BaseRat → RatHints → RatType
  | .nr, h =>
    match h.satellite with
    | some k => .nrSatellite k
    | none =>
      if h.unlicensedBands then .nrUnlicensed
      else if h.redCap then .nrRedCap else .nr
  | .eutra, h => if h.lteM then .lteM else .eutra
  | .nbIot, _ => .nbIot
  | .nonThreeGpp, h => .nonThreeGpp (h.userLocationKind.getD .other)

/-- Without hints the RAT type is the reported one. -/
@[req "REQ-23501-5.3.2.3-010"]
theorem determineRatType_default (b : BaseRat) :
    determineRatType b {} = match b with
      | .nr => .nr | .eutra => .eutra | .nbIot => .nbIot | .nonThreeGpp => .nonThreeGpp .other := by
  cases b <;> rfl

/-- LTE-M can be determined for E-UTRA. -/
@[req "REQ-23501-5.3.2.3-011"]
theorem determineRatType_lteM (h : RatHints) (hl : h.lteM = true) :
    determineRatType .eutra h = .lteM := by
  simp [determineRatType, hl]

/-- NR in unlicensed bands is recognized when no satellite hint overrides it. -/
@[req "REQ-23501-5.3.2.3-012"]
theorem determineRatType_unlicensed (h : RatHints) (hs : h.satellite = none)
    (hu : h.unlicensedBands = true) : determineRatType .nr h = .nrUnlicensed := by
  simp [determineRatType, hs, hu]

/-- Satellite access is recognized for NR. -/
@[req "REQ-23501-5.3.2.3-013"]
theorem determineRatType_satellite (h : RatHints) (k : SatelliteKind)
    (hs : h.satellite = some k) : determineRatType .nr h = .nrSatellite k := by
  simp [determineRatType, hs]

/-- NR RedCap is recognized when no more specific NR hint applies. -/
@[req "REQ-23501-5.3.2.3-014"]
theorem determineRatType_redCap (h : RatHints) (hs : h.satellite = none)
    (hu : h.unlicensedBands = false) (hr : h.redCap = true) :
    determineRatType .nr h = .nrRedCap := by
  simp [determineRatType, hs, hu, hr]

/-- The user location information refines non-3GPP RAT types. -/
@[req "REQ-23501-5.3.2.3-015"]
theorem determineRatType_nonThreeGpp (h : RatHints) (k : NonThreeGppKind)
    (hk : h.userLocationKind = some k) :
    determineRatType .nonThreeGpp h = .nonThreeGpp k := by
  simp [determineRatType, hk]

/-- A tracking area together with the PLMN in which it is defined. -/
structure PlmnTrackingArea where
  plmn : Nat
  area : TrackingArea
  deriving DecidableEq, Repr

/-- A non-3GPP TAI is defined in a PLMN and applies only within this PLMN. -/
def taiAppliesInPlmn (t : PlmnTrackingArea) (p : Nat) : Bool := t.plmn == p

/-- TAIs dedicated to non-3GPP access apply within their PLMN only. -/
@[req "REQ-23501-5.3.2.3-006"]
theorem nonThreeGpp_tai_scoped_to_plmn (t : PlmnTrackingArea) (p : Nat)
    (hp : t.plmn ≠ p) : taiAppliesInPlmn t p = false := by
  simp [taiAppliesInPlmn, hp]

/-- A non-3GPP interworking node (N3IWF, TNGF, TWIF or W-AGF) with its configured TAI. -/
structure InterworkingNode where
  nodeId : Nat
  tai : TrackingArea
  deriving DecidableEq, Repr

/-- A node configuration is acceptable when every node uses a non-3GPP TAI. The TAI values
of different nodes may be the same or different. -/
def nodeConfigValid (nodes : List InterworkingNode) : Bool :=
  nodes.all fun n => n.tai.access == Access.nonThreeGpp

/-- Distinct nodes may share one TAI value or use different ones. -/
@[req "REQ-23501-5.3.2.3-007"]
theorem nodeConfig_same_or_different_tai (a b : Nat) (t u : TrackingArea)
    (ht : t.access = .nonThreeGpp) (hu : u.access = .nonThreeGpp) :
    nodeConfigValid [⟨a, t⟩, ⟨b, t⟩] = true ∧ nodeConfigValid [⟨a, t⟩, ⟨b, u⟩] = true := by
  simp [nodeConfigValid, ht, hu]

/-! ## Registration over several accesses (clause 5.3.2.4) -/

/-- The AMF never provides a periodic registration timer over non-3GPP access. -/
@[req "REQ-23501-5.3.2.4-001"]
def periodicTimerFor : Access → Option Nat → Option Nat
  | .threeGpp, t => t
  | .nonThreeGpp, _ => none

/-- No periodic registration timer is ever provided over non-3GPP access. -/
@[req "REQ-23501-5.3.2.4-001"]
theorem periodicTimer_none_for_nonThreeGpp (t : Option Nat) :
    periodicTimerFor .nonThreeGpp t = none := rfl

/-- A 5G-GUTI, with the PLMN that issued it and whether it depends on location. -/
structure Guti where
  plmn : Nat
  amfId : Nat
  tmsi : Nat
  locationDependent : Bool := true
  deriving DecidableEq, Repr

/-- Current 5G-GUTI of each access of the UE. -/
structure DualGuti where
  threeGpp : Option Guti := none
  nonThreeGpp : Option Guti := none
  deriving DecidableEq, Repr

/-- Read the 5G-GUTI of one access. -/
def DualGuti.get (s : DualGuti) : Access → Option Guti
  | .threeGpp => s.threeGpp
  | .nonThreeGpp => s.nonThreeGpp

/-- Assign a 5G-GUTI over one access. It may be assigned over either access, and the
assignment is the same operation for both. -/
@[req "REQ-23501-5.3.2.4-002"]
def assignGuti (s : DualGuti) (a : Access) (g : Guti) : DualGuti :=
  match a with
  | .threeGpp => { s with threeGpp := some g }
  | .nonThreeGpp => { s with nonThreeGpp := some g }

/-- A 5G-GUTI can be assigned or re-assigned over any access. -/
@[req "REQ-23501-5.3.2.4-002"]
theorem assignGuti_any_access (s : DualGuti) (a : Access) (g : Guti) :
    (assignGuti s a g).get a = some g := by
  cases a <;> rfl

/-- Assigning over one access leaves the other access untouched. -/
@[req "REQ-23501-5.3.2.4-002"]
theorem assignGuti_other_access (s : DualGuti) (a b : Access) (g : Guti) (h : a ≠ b) :
    (assignGuti s a g).get b = s.get b := by
  cases a <;> cases b <;> simp_all [assignGuti, DualGuti.get]

/-- Registration progress per access. -/
abbrev RegistrationProgress := Access → Bool

/-- The other access. -/
def Access.other : Access → Access
  | .threeGpp => .nonThreeGpp
  | .nonThreeGpp => .threeGpp

/-- A UE does not start registering over the other access in the same PLMN until the
registration over the first access is complete. -/
@[req "REQ-23501-5.3.2.4-003"]
def canStartRegistration (inProgress : RegistrationProgress) (a : Access)
    (samePlmnAsOther : Bool) : Bool :=
  !(samePlmnAsOther && inProgress a.other)

/-- Registration over the second access is blocked while the first one is running in the
same PLMN. -/
@[req "REQ-23501-5.3.2.4-003"]
theorem registration_serialized (p : RegistrationProgress) (a : Access)
    (h : p a.other = true) : canStartRegistration p a true = false := by
  simp [canStartRegistration, h]

/-- Different PLMNs do not serialize. -/
@[req "REQ-23501-5.3.2.4-003"]
theorem registration_parallel_other_plmn (p : RegistrationProgress) (a : Access) :
    canStartRegistration p a false = true := by
  simp [canStartRegistration]

/-- Which 5G-GUTI the UE presents when registering over the second access.
`registeredPlmn` is the PLMN of the first access, `newPlmn` the PLMN of the second one,
`firstAccessGuti` the 5G-GUTI of the first access, and `stored` the other 5G-GUTIs held. -/
@[req "REQ-23501-5.3.2.4-004" "REQ-23501-5.3.2.4-006"]
def selectGutiForSecondAccess (registeredPlmn newPlmn : Nat)
    (firstAccessGuti : Option Guti) (stored : List Guti) : Option Guti :=
  if newPlmn = registeredPlmn then firstAccessGuti
  else stored.find? fun g => g.plmn != registeredPlmn

/-- In the same PLMN the UE reuses the 5G-GUTI of the first access. -/
@[req "REQ-23501-5.3.2.4-004"]
theorem guti_reused_same_plmn (p : Nat) (g : Option Guti) (stored : List Guti) :
    selectGutiForSecondAccess p p g stored = g := by
  simp [selectGutiForSecondAccess]

/-- In a different PLMN the UE uses only a 5G-GUTI issued by another PLMN than the one
it is registered with. -/
@[req "REQ-23501-5.3.2.4-006"]
theorem guti_other_plmn_never_registered (p q : Nat) (hne : q ≠ p)
    (g : Option Guti) (stored : List Guti) (x : Guti)
    (hx : selectGutiForSecondAccess p q g stored = some x) : x.plmn ≠ p := by
  simp only [selectGutiForSecondAccess, hne, ite_false] at hx
  have := List.find?_some hx
  simpa using this

/-- Identity used for a registration. -/
inductive RegistrationIdentity where
  | guti (g : Guti)
  | suci
  deriving DecidableEq, Repr

/-- If no 5G-GUTI is included the SUCI is used. -/
@[req "REQ-23501-5.3.2.4-007"]
def registrationIdentity : Option Guti → RegistrationIdentity
  | some g => .guti g
  | none => .suci

/-- Absence of a 5G-GUTI selects the SUCI. -/
@[req "REQ-23501-5.3.2.4-007"]
theorem suci_when_no_guti : registrationIdentity none = .suci := rfl

/-- After a successful registration over access `a` in the PLMN of the existing
registration: a 5G-GUTI in the Registration Accept is used for both accesses, and
without one the UE uses the 5G-GUTI of the existing registration also for the new one.
(Registrations to different PLMNs keep separate 5G-GUTIs, see `recordRegistration`.) -/
@[req "REQ-23501-5.3.2.4-004" "REQ-23501-5.3.2.4-005"]
def applyRegistrationAccept (s : DualGuti) (a : Access) (accepted : Option Guti) : DualGuti :=
  match accepted.or (s.get a.other) with
  | some g => { threeGpp := some g, nonThreeGpp := some g }
  | none => s

/-- The accepted 5G-GUTI serves both accesses. -/
@[req "REQ-23501-5.3.2.4-005"]
theorem accepted_guti_for_both (s : DualGuti) (a : Access) (g : Guti) :
    (applyRegistrationAccept s a (some g)).threeGpp = some g ∧
    (applyRegistrationAccept s a (some g)).nonThreeGpp = some g := by
  simp [applyRegistrationAccept]

/-- Without a 5G-GUTI in the Registration Accept the existing one serves both accesses. -/
@[req "REQ-23501-5.3.2.4-005"]
theorem no_guti_reuses_existing (s : DualGuti) (a : Access) (g : Guti)
    (h : s.get a.other = some g) :
    (applyRegistrationAccept s a none).threeGpp = some g ∧
    (applyRegistrationAccept s a none).nonThreeGpp = some g := by
  simp [applyRegistrationAccept, h]

/-- One registration of the UE, per PLMN. -/
structure PlmnRegistration where
  plmn : Nat
  guti : Option Guti
  equivalentPlmns : List Nat
  deriving DecidableEq, Repr

/-- Record a registration: a new registration replaces the one of the same PLMN and keeps
all others. -/
@[req "REQ-23501-5.3.2.4-008"]
def recordRegistration (rs : List PlmnRegistration) (r : PlmnRegistration) :
    List PlmnRegistration :=
  r :: rs.filter fun x => x.plmn != r.plmn

/-- Registrations of different PLMNs coexist, each with its own 5G-GUTI and equivalent
PLMN list. -/
@[req "REQ-23501-5.3.2.4-008"]
theorem registrations_per_plmn (rs : List PlmnRegistration) (r x : PlmnRegistration) :
    x ∈ recordRegistration rs r ↔ x = r ∨ (x ∈ rs ∧ x.plmn ≠ r.plmn) := by
  simp [recordRegistration, List.mem_filter]

/-- Two registrations to two PLMNs give two entries. -/
@[req "REQ-23501-5.3.2.4-008"]
theorem two_plmn_registrations (r₁ r₂ : PlmnRegistration) (h : r₁.plmn ≠ r₂.plmn) :
    (recordRegistration (recordRegistration [] r₁) r₂).length = 2 := by
  simp [recordRegistration, h]

/-- Whether a 5G-GUTI issued over `issuedOver` is usable for NAS over access `a`, in the
same PLMN. A GUTI assigned over 3GPP access can be re-used over non-3GPP access; one
assigned over non-3GPP access may not be location dependent and then is not valid for
NAS over 3GPP access. -/
@[req "REQ-23501-5.3.2.4-009"]
def gutiUsableOn (g : Guti) (issuedOver a : Access) : Bool :=
  issuedOver == a || issuedOver == .threeGpp || g.locationDependent

/-- A new AMF is allocated when the 5G-GUTI cannot be used over the registering access. -/
@[req "REQ-23501-5.3.2.4-009"]
def newAmfRequired (g : Guti) (issuedOver a : Access) : Bool :=
  !gutiUsableOn g issuedOver a

/-- A 5G-GUTI assigned over non-3GPP access without location dependency is not valid
for 3GPP NAS, so a new AMF is allocated. -/
@[req "REQ-23501-5.3.2.4-009"]
theorem non3gpp_guti_needs_new_amf (g : Guti) (h : g.locationDependent = false) :
    newAmfRequired g .nonThreeGpp .threeGpp = true := by
  simp [newAmfRequired, gutiUsableOn, h]

/-- AMF selection by the non-3GPP interworking node: the UE sends the GUAMI or 5G-GUTI
obtained over 3GPP access and the node selects the same AMF. -/
@[req "REQ-23501-5.3.2.4-010"]
def selectAmfForNonThreeGpp (firstAccessAmf : Option Nat) (freshAmf : Nat) : Nat :=
  firstAccessAmf.getD freshAmf

/-- The same AMF as the 3GPP access is selected when its identity is available. -/
@[req "REQ-23501-5.3.2.4-010"]
theorem same_amf_as_first_access (a fresh : Nat) :
    selectAmfForNonThreeGpp (some a) fresh = a := rfl

end FiveGLean.TS23501
