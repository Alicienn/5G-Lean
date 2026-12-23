/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Access

/-!
# TS 36.300 clauses 10.4, 10.5.1 and 10.7.0: area restrictions and CSG cells

The Handover Restriction List travels with the UE at intra E-UTRAN handovers. When an X2 handover
changes the serving PLMN to an equivalent one, the old serving PLMN moves to the equivalent
list: the set of PLMNs the UE may use stays the same.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Roaming and access restriction (10.4) -/

structure RestrictionList where
  servingPlmn : Nat
  equivalentPlmns : List Nat
  forbiddenTacs : List Nat := []
  other : List Nat := []
  deriving DecidableEq, Repr

/-- The PLMNs the list lets the UE use. -/
def RestrictionList.plmns (l : RestrictionList) : List Nat := l.servingPlmn :: l.equivalentPlmns

/-- Where the list may come from. -/
inductive RestrictionSource where | s1 | x2 | localConfig
  deriving DecidableEq, Repr

/-- The MME provides it at context setup and may update it at S1 handover and with downlink NAS;
it includes the serving PLMN and may list equivalent ones. The eNB stores it. -/
@[req "REQ-36300-10.4-001" "REQ-36300-10.4-002"]
def storeRestriction (_stored : Option RestrictionList) (received : RestrictionList) :
    Option RestrictionList := some received

/-- With a stored list the eNB applies restrictions to mobility towards a target; without one it
assumes there is none. -/
@[req "REQ-36300-10.4-003" "REQ-36300-10.4-004"]
def mobilityAllowed (l : Option RestrictionList) (targetPlmn targetTac : Nat) : Bool :=
  match l with
  | none => true
  | some r => r.plmns.contains targetPlmn && !r.forbiddenTacs.contains targetTac

theorem no_list_no_restriction (p t : Nat) : mobilityAllowed none p t = true := rfl

/-- Without the list neither an MeNB nor an SgNB restricts SCG selection. -/
@[req "REQ-36300-10.4-007" "REQ-36300-10.4-008"]
def scgSelectionAllowed (l : Option RestrictionList) (targetPlmn : Nat) : Bool :=
  match l with
  | none => true
  | some r => r.plmns.contains targetPlmn

/-- Swap the serving PLMN for the target one, moving the old serving PLMN to the equivalent
list. -/
@[req "REQ-36300-10.4-006"]
def RestrictionList.changeServing (l : RestrictionList) (target : Nat) : RestrictionList :=
  if target = l.servingPlmn then l
  else { l with
    servingPlmn := target,
    equivalentPlmns := l.servingPlmn :: l.equivalentPlmns.filter (· ≠ target) }

/-- A change to an equivalent PLMN keeps exactly the same usable PLMNs. -/
theorem changeServing_same_plmns (l : RestrictionList) (t : Nat) (h : t ∈ l.equivalentPlmns) :
    ∀ p, p ∈ (l.changeServing t).plmns ↔ p ∈ l.plmns := by
  intro p
  unfold RestrictionList.changeServing
  split
  · rfl
  · rename_i ht
    simp only [RestrictionList.plmns, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    by_cases hp : p = t
    · subst hp
      simp [h]
    · simp [hp]

/-- Only a list received by S1 or X2 signalling is propagated over X2 at an intra E-UTRAN
handover. -/
@[req "REQ-36300-10.4-005"]
def propagateOverX2 (l : Option (RestrictionList × RestrictionSource)) (targetPlmn : Nat) :
    Option RestrictionList :=
  match l with
  | some (r, .s1) | some (r, .x2) => some (r.changeServing targetPlmn)
  | _ => none

theorem local_list_not_propagated (r : RestrictionList) (p : Nat) :
    propagateOverX2 (some (r, .localConfig)) p = none := rfl

/-- The IEs of a list that an eNB with an older protocol version would not understand. -/
def dropUnknown (known : Nat → Bool) (l : RestrictionList) : RestrictionList :=
  { l with other := l.other.filter known }

/-- A source eNB with an older version loses information of the S1 list at X2 mobility. -/
@[req "REQ-36300-10.4-009"]
theorem old_version_loses (r : RestrictionList) (x : Nat) (hx : x ∈ r.other) :
    x ∉ (dropUnknown (· ≠ x) r).other := by
  simp [dropUnknown, hx]

/-- To avoid that, the source or old eNB may pass the list as received from the EPC in a
container; the target uses it, except for the PLMN fields, which come from the X2AP list, and
may pass the container on. -/
@[req "REQ-36300-10.4-010" "REQ-36300-10.4-011" "REQ-36300-10.4-012"]
def targetRestriction (x2 : RestrictionList) (container : Option RestrictionList) :
    RestrictionList × Option RestrictionList :=
  match container with
  | some c =>
    ({ c with servingPlmn := x2.servingPlmn, equivalentPlmns := x2.equivalentPlmns }, some c)
  | none => (x2, none)

theorem container_keeps_epc_content (x c : RestrictionList) :
    (targetRestriction x (some c)).1.forbiddenTacs = c.forbiddenTacs ∧
      (targetRestriction x (some c)).1.other = c.other ∧
      (targetRestriction x (some c)).1.servingPlmn = x.servingPlmn := ⟨rfl, rfl, rfl⟩

/-! ## CSG cells (10.5.1) -/

/-- The automatic search for CSG cells is off when the permitted list is empty, and the search
function chooses when and where to look without network help. -/
@[req "REQ-36300-10.5.1.1-001" "REQ-36300-10.5.1.1-002"]
def automaticCsgSearch (permitted : List Nat) (searchNow : Bool) : Bool :=
  !permitted.isEmpty && searchNow

theorem empty_list_no_search (b : Bool) : automaticCsgSearch [] b = false := rfl

inductive Proximity where | entering | leaving
  deriving DecidableEq, Repr

/-- When its autonomous search finds it may be near a member cell, the UE may send the source
eNB an entering proximity indication. -/
@[req "REQ-36300-10.5.1.2-001" "REQ-36300-10.5.1.2-014"]
def proximityIndication (nearMember : Bool) : Option Proximity :=
  if nearMember then some .entering else none

/-- What the source eNB does on an indication: configure measurements of a frequency that has no
configuration, and possibly require the indication before asking for system information, or
stop those measurements. -/
@[req "REQ-36300-10.5.1.2-002" "REQ-36300-10.5.1.2-003" "REQ-36300-10.5.1.2-018"]
def onProximity (configured : List Nat) (freq : Nat) : Proximity → List Nat
  | .entering => if configured.contains freq then configured else freq :: configured
  | .leaving => configured.filter (· ≠ freq)

theorem entering_measures (l : List Nat) (f : Nat) : f ∈ onProximity l f .entering := by
  by_cases h : f ∈ l <;> simp [onProximity, h]

/-- The source eNB may decide on other handover actions from the indication, such as not asking
for system information before it, and the network may avoid asking for preparation information
of CSG and hybrid cells when the UE is far from its member cells. -/
@[req "REQ-36300-10.5.1.2-004" "REQ-36300-10.5.1.2-015"]
def requestSiAcquisition (indicated : Bool) : Bool := indicated

/-- A UE near many home cells with the same physical cell identity leads to confusion: several
candidates for one reported PCI. -/
@[req "REQ-36300-10.5.1.2-005" "REQ-36300-10.5.1.2-006"]
def pciConfusion (cells : List (Nat × Nat)) (reportedPci : Nat) : Bool :=
  decide (1 < (cells.filter fun c => c.1 = reportedPci).length)

theorem confused_needs_two (l : List (Nat × Nat)) (p : Nat) (h : pciConfusion l p = true) :
    2 ≤ (l.filter fun c => c.1 = p).length := by
  simp only [pciConfusion, decide_eq_true_eq] at h
  omega

/-- The confusion is solved by the UE reporting the global cell identity, which names one
cell. -/
@[req "REQ-36300-10.5.1.2-007"]
def resolveByGlobalId (cells : List (Nat × Nat)) (cgi : Nat) : Option (Nat × Nat) :=
  cells.find? fun c => c.2 = cgi

theorem global_id_unambiguous (l : List (Nat × Nat)) (g : Nat) (c : Nat × Nat)
    (h : resolveByGlobalId l g = some c) : c.2 = g := by
  simpa [resolveByGlobalId] using List.find?_some h

/-- The UE acquires the target's system information in autonomous gaps, suspending
transmission with the source within the limits of the radio requirements. -/
@[req "REQ-36300-10.5.1.2-016"]
def autonomousGapMs (needed limit : Nat) : Nat := min needed limit

/-- Access control is done in two steps: the UE says whether the cell is a member cell from its
permitted list, then the network verifies. -/
structure MembershipReport where
  plmns : List Nat
  member : Bool
  deriving DecidableEq, Repr

/-- The UE reports the broadcast PLMNs for which its permitted list has the cell's CSG. -/
@[req "REQ-36300-10.5.1.2-009" "REQ-36300-10.5.1.2-010"]
def ueMembershipReport (broadcastPlmns : List Nat) (csg : Nat) (permitted : List (Nat × Nat)) :
    MembershipReport :=
  let plmns := broadcastPlmns.filter fun p => permitted.contains (p, csg)
  ⟨plmns, !plmns.isEmpty⟩

/-- The source eNB picks one of the PLMNs that pass. -/
@[req "REQ-36300-10.5.1.2-011"]
def pickPlmn (r : MembershipReport) : Option Nat := r.plmns.head?

/-- The MME checks the membership from the CSG id, the selected PLMN and the subscription. -/
@[req "REQ-36300-10.5.1.2-012"]
def mmeVerifyMembership (subscription : List (Nat × Nat)) (plmn csg : Nat) : Bool :=
  subscription.contains (plmn, csg)

theorem picked_plmn_is_reported (r : MembershipReport) (p : Nat) (h : pickPlmn r = some p) :
    p ∈ r.plmns := List.mem_of_head? h

/-- Allocated resources may be prioritised by membership at a hybrid cell, and the UE may be
prioritised when its status says it is a member. -/
@[req "REQ-36300-10.5.1.2-008" "REQ-36300-10.5.1.2-017"]
def allocationPriority (hybrid : Bool) (member : Bool) : Nat :=
  if hybrid && member then 1 else 0

/-- Mobility to a CSG or hybrid cell of a HeNB may use S1 handover; on a first visit the
proximity steps may be skipped. -/
@[req "REQ-36300-10.5.1.2-013" "REQ-36300-10.5.1.2-019"]
def csgHandoverSteps (visitedBefore : Bool) : List String :=
  (if visitedBefore then ["measurement configuration", "proximity indication"] else []) ++
    ["measurement report", "S1 handover"]

theorem first_visit_skips : csgHandoverSteps false = ["measurement report", "S1 handover"] := rfl

/-! ## Hybrid cells (10.7.0) -/

/-- The network tells a hybrid cell apart, for example by a reserved list of physical cell
identities. -/
@[req "REQ-36300-10.7.0-001"]
def isHybrid (reservedPcis : List Nat) (pci : Nat) : Bool := reservedPcis.contains pci

end FiveGLean.TS36300
