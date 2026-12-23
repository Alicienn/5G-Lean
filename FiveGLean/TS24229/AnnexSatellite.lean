/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 annex Y: optimized media routing over satellite access

The P-CSCF procedures that keep media between two satellite served UEs off the ground: the
exchange of satellite identifiers, the choice of the IMS access gateway, early media and
satellite changes.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- Where the IMS access gateway of a dialog sits. -/
inductive Gateway where
  | ground
  | satellite (id : String)
  deriving DecidableEq, Repr

/-- The conditions under which the originating P-CSCF may start optimized routing. -/
structure RoutingFacts where
  supports : Bool
  inHomeCountry : Bool
  satelliteAccessIndicated : Bool
  servingSatellite : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-24229-Y.2.1-001" "REQ-24229-Y.2.2.1-001"]
def mayStartOptimizedRouting (policy : Bool) (f : RoutingFacts) : Bool :=
  policy && f.supports && f.inHomeCountry && f.satelliteAccessIndicated &&
    f.servingSatellite.isSome

theorem no_satellite_no_start (p : Bool) (f : RoutingFacts) (h : f.servingSatellite = none) :
    mayStartOptimizedRouting p f = false := by simp [mayStartOptimizedRouting, h]

/-- The originating side first allocates a ground gateway and sends its satellite identifier
with the offer. -/
@[req "REQ-24229-Y.2.2.1-002" "REQ-24229-Y.2.2.1-003"]
def initialOffer (local_ : String) : Gateway × String := (.ground, local_)

/-- The gateway moves to the satellite only when the remote side reports a satellite and has
activated optimized routing. -/
@[req "REQ-24229-Y.2.2.1-004" "REQ-24229-Y.2.2.1-005"
  "REQ-24229-Y.2.2.1-006"]
def selectGateway (local_ : String) (remote : Option String) (remoteActivated : Bool) :
    Gateway :=
  match remote with
  | some _ => if remoteActivated then .satellite local_ else .ground
  | none => .ground

@[req "REQ-24229-Y.2.2.1-004"]
theorem no_remote_stays_ground (l : String) (b : Bool) : selectGateway l none b = .ground := rfl

/-- The satellite identifier travels in the "satellite-id" parameter, possibly marked
"network-provided"; a parameter without that mark may be discarded. -/
structure SatelliteParameter where
  satelliteId : String
  networkProvided : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24229-Y.2.2.1-007" "REQ-24229-Y.2.2.1-008"]
def addSatelliteParameter (id : String) : SatelliteParameter :=
  { satelliteId := id, networkProvided := true }

@[req "REQ-24229-Y.2.2.1-009" "REQ-24229-Y.2.2.1-010"
  "REQ-24229-Y.2.2.1-011"]
def keepReceivedParameter (discardPolicy : Bool) (p : SatelliteParameter) : Bool :=
  p.networkProvided || !discardPolicy

theorem added_parameter_kept (d : Bool) (i : String) :
    keepReceivedParameter d (addSatelliteParameter i) = true := by cases d <;> rfl

/-- The two satellite identifiers stored for a dialog. -/
structure SatellitePair where
  dialog : Nat
  serving : String
  remote : String
  deriving DecidableEq, Repr

@[req "REQ-24229-Y.2.2.1-012" "REQ-24229-Y.2.2.1-013"
  "REQ-24229-Y.2.2.1-014" "REQ-24229-Y.2.2.1-015"]
def storeSatellite (p : SatellitePair) (pairs : List SatellitePair) : List SatellitePair :=
  p :: pairs.filter (·.dialog != p.dialog)

theorem one_pair_per_dialog (p : SatellitePair) (l : List SatellitePair) :
    (storeSatellite p l).filter (·.dialog == p.dialog) = [p] := by
  simp [storeSatellite, List.filter_filter]

/-! ### Early media and satellite change (annexes Y.2.2.2 and Y.2.2.3) -/

/-- With early media the satellite gateway is allocated and the ground one is released only
once the renegotiated answer arrives. -/
@[req "REQ-24229-Y.2.2.2-001" "REQ-24229-Y.2.2.2-002"]
def earlyMediaGateways (optimize renegotiated : Bool) : List String :=
  if !optimize then ["ground"] else if renegotiated then ["satellite"]
  else ["ground", "satellite"]

theorem ground_released_after_renegotiation :
    "ground" ∉ earlyMediaGateways true true := by simp [earlyMediaGateways]

/-- A satellite change derives the target from the DNAI: optimized routing moves to the new
satellite with a re-INVITE through the IMS AS, else falls back to the ground. -/
@[req "REQ-24229-Y.2.2.3-001" "REQ-24229-Y.2.2.3-002"
  "REQ-24229-Y.2.2.3-003"]
def onSatelliteChange (target : String) (canContinue : Bool) : Gateway × Bool :=
  if canContinue then (.satellite target, true) else (.ground, false)

theorem fallback_is_ground (t : String) : (onSatelliteChange t false).1 = .ground := rfl

end FiveGLean.TS24229
