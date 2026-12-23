/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.305 clauses 4.1 and 4.2: assumptions and the role of UE positioning methods

The content of a position report, the restrictions on the geographic shape, the uses of a
position, and the choice between the UE and the LMF for measuring and computing.

Main properties: `report_complete` (a report built by the LMF carries the uncertainty and the
methods used) and `shape_complies` (the shape sent to a client satisfies every applicable
restriction).
-/

namespace FiveGLean.TS38305.General

open FiveGLean.Spec

/-- Who asks for and receives a position: a client attached to the UE, or one in or attached
to the core network. -/
@[req "REQ-38305-4.1-001"]
inductive Client where
  | ueSide
  | coreNetwork
  deriving DecidableEq, Repr

/-- The geographic shape in which a position is encoded (TS 23.032). -/
inductive Shape where
  | point
  | pointUncertaintyCircle
  | pointUncertaintyEllipse
  | polygon
  | pointAltitude
  | pointAltitudeUncertaintyEllipsoid
  | ellipsoidArc
  | localCoordinates
  | cellBased
  deriving DecidableEq, Repr

/-- A position report: a shape, the estimated errors of position and velocity, and, when
available, the methods used. -/
structure PositionInfo where
  shape : Shape
  uncertaintyMetres : Nat
  velocityUncertainty : Option Nat := none
  methods : Option (List String) := none
  deriving DecidableEq, Repr

/-- What a position computation hands over before reporting. -/
structure Estimate where
  shape : Shape
  uncertaintyMetres : Nat
  velocity : Option (Int × Nat) := none
  usedMethods : List String := []
  deriving DecidableEq, Repr

/-- The standard report of an estimate: the uncertainty of the position is always included,
that of the velocity when there is one, and the list of methods when it is available. -/
@[req "REQ-38305-4.1-002"]
def report (e : Estimate) : PositionInfo :=
  { shape := e.shape
    uncertaintyMetres := e.uncertaintyMetres
    velocityUncertainty := e.velocity.map Prod.snd
    methods := if e.usedMethods.isEmpty then none else some e.usedMethods }

/-- A report keeps the uncertainty of the estimate, and names the methods when known. -/
theorem report_complete (e : Estimate) (h : e.usedMethods ≠ []) :
    (report e).uncertaintyMetres = e.uncertaintyMetres ∧ (report e).methods = some e.usedMethods := by
  refine ⟨rfl, ?_⟩
  simp [report, h]

/-- The restrictions on shapes that apply to a request: those of the 5GS and, per country,
those of the LCS client type. A restriction is a predicate on shapes. -/
@[req "REQ-38305-4.1-003"]
structure Restrictions where
  system : Shape → Bool
  national : Option (Shape → Bool) := none

/-- A shape is permitted if the 5GS allows it and the national standard, when there is one,
allows it. -/
@[req "REQ-38305-4.1-004"]
def Restrictions.permits (r : Restrictions) (s : Shape) : Bool :=
  r.system s && r.national.all (fun p => p s)

/-- The shape to send: the estimate's shape when permitted, otherwise a permitted fallback
(a cell-based or other permitted shape chosen by the network). -/
def chooseShape (r : Restrictions) (preferred : Shape) (fallbacks : List Shape) : Option Shape :=
  (preferred :: fallbacks).find? r.permits

/-- The chosen shape satisfies every restriction in force. -/
theorem shape_complies (r : Restrictions) (p s : Shape) (fb : List Shape)
    (h : chooseShape r p fb = some s) : r.permits s = true :=
  List.find?_some h

/-- The uncertainty that the network states for a measurement is chosen by the operator: it
depends on the network, on the area and, for UE-assisted measurements, on the UE. -/
@[req "REQ-38305-4.1-006" "REQ-38305-4.1-007" "REQ-38305-4.1-008" "REQ-38305-4.1-009"]
structure UncertaintyPolicy where
  /-- Operator's figure per area, in metres. -/
  perArea : Nat → Nat
  /-- Extra uncertainty from the capabilities of a UE in a UE-assisted measurement. -/
  ueCapabilityPenalty : Nat := 0

/-- The uncertainty stated for a measurement in an area. -/
def UncertaintyPolicy.uncertainty (p : UncertaintyPolicy) (area : Nat) (ueAssisted : Bool) : Nat :=
  p.perArea area + (if ueAssisted then p.ueCapabilityPenalty else 0)

/-- A UE-assisted measurement is never stated as more certain than a network one. -/
theorem ueAssisted_not_better (p : UncertaintyPolicy) (a : Nat) :
    p.uncertainty a false ≤ p.uncertainty a true := by
  simp [UncertaintyPolicy.uncertainty]

/-- The load that using location services adds: the number of UEs using LCS and what the
radio and signalling of the NG-RAN can carry. -/
structure LcsLoad where
  capacity : Nat
  costPerUser : Nat
  usersTotal : Nat
  deriving Repr

/-- LCS can be used by the majority of the UEs without exceeding the capacity. -/
@[req "REQ-38305-4.1-005"]
def LcsLoad.serves (l : LcsLoad) : Bool :=
  decide ((l.usersTotal / 2 + 1) * l.costPerUser ≤ l.capacity)

/-- If the capacity serves a majority, any group of up to half the users plus one fits too. -/
theorem majority_fits (l : LcsLoad) (h : l.serves = true) (n : Nat)
    (hn : n ≤ l.usersTotal / 2 + 1) : n * l.costPerUser ≤ l.capacity := by
  simp only [LcsLoad.serves, decide_eq_true_eq] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ hn) h

/-- The design options of the system among which an operator picks to choose a positioning
method. -/
@[req "REQ-38305-4.1-010"]
structure DesignOptions where
  cellSizeMetres : Nat
  adaptiveAntenna : Bool
  pathlossEstimation : Bool
  timingAccuracyNs : Nat
  siteSurveys : Bool
  deriving Repr

/-- Who may use the positioning functions. -/
@[req "REQ-38305-4.1-011" "REQ-38305-4.1-012" "REQ-38305-4.1-013"]
inductive User where
  | fiveGsInternal
  | valueAddedService
  | ue
  | thirdParty
  | emergency
  | systemPerformance
  deriving DecidableEq, Repr

/-- The architecture is open to further measurement and processing techniques: a technique is
identified by a name and can be added without changing the others. -/
@[req "REQ-38305-4.1-014"]
def addTechnique (supported : List String) (t : String) : List String :=
  if t ∈ supported then supported else supported ++ [t]

/-- Adding a technique keeps every technique already supported. -/
theorem addTechnique_keeps (l : List String) (t x : String) (h : x ∈ l) :
    x ∈ addTechnique l t := by
  unfold addTechnique
  split
  · exact h
  · exact List.mem_append_left _ h

/-! ## The role of positioning methods (4.2) -/

/-- Who makes the signal measurements. -/
@[req "REQ-38305-4.2-002"]
inductive Measurer where
  | ue
  | servingNgEnb
  | servingGnb
  deriving DecidableEq, Repr

/-- Who computes the position estimate. -/
@[req "REQ-38305-4.2-006"]
inductive Computer where
  | ue
  | lmf
  deriving DecidableEq, Repr

/-- The kind of signals a method measures: LTE or NR radio signals for terrestrial methods,
GNSS or other radio signals for the others, and sidelink signals. -/
@[req "REQ-38305-4.2-003" "REQ-38305-4.2-007"]
inductive Signals where
  | lteRadio
  | nrRadio
  | gnss
  | other
  | sidelink
  deriving DecidableEq, Repr

/-- What a sidelink method yields, inside or outside NG-RAN coverage. -/
@[req "REQ-38305-4.2-007"]
inductive SidelinkResult where
  | absolute
  | relative
  | ranging
  deriving DecidableEq, Repr

/-- The methods a network uses for one UE: at least one, possibly several, from those
available for the requested service. -/
@[req "REQ-38305-4.2-001" "REQ-38305-4.2-004" "REQ-38305-4.2-005"]
def usableMethods (available : List String) (meets : String → Bool) : List String :=
  available.filter meets

/-- Every method used meets the required service needs and is among the available ones. -/
theorem usable_meets (a : List String) (f : String → Bool) (m : String)
    (h : m ∈ usableMethods a f) : m ∈ a ∧ f m = true := by
  simpa [usableMethods] using h

end FiveGLean.TS38305.General
