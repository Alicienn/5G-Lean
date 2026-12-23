/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clauses 4.5 to 4.18: charging, emergency, overlap, priority, overload, data off
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Charging information (clause 4.5) -/

/-- The S-CSCF may pass access network charging information to an AS; each entity may extract
the transit IOI. -/
@[req "REQ-24229-4.5.3.2-001" "REQ-24229-4.5.4A-001"]
def extractTransitIoi (v : Header) : List String :=
  (v.params.filter (·.name == "transit-ioi")).filterMap (·.value)

/-- P-Charging-Function-Addresses: "ccf" and "ecf" addresses, the first being primary. -/
structure ChargingFunctions where
  ccf : List String := []
  ecf : List String := []
  deriving DecidableEq, Repr

/-- At least one of "ccf" and "ecf" is needed; a second "ccf" or "ecf" is redundancy. -/
@[req "REQ-24229-4.5.5-001" "REQ-24229-4.5.5-002" "REQ-24229-4.5.5-003"
  "REQ-24229-4.5.5-004"]
def ChargingFunctions.valid (c : ChargingFunctions) : Bool :=
  !c.ccf.isEmpty || !c.ecf.isEmpty

def ChargingFunctions.primary (c : ChargingFunctions) : Option String := c.ccf.head?

#guard ChargingFunctions.valid {} = false

/-- An AS may treat a request as an emergency call. -/
@[req "REQ-24229-4.7.3-001"]
def asIdentifiesEmergency (fromUe asGenerated : Bool) : Bool := fromUe || asGenerated

/-! ## Overlap signalling (clause 4.9) -/

/-- One overlap method per network. -/
inductive OverlapMethod where
  | multipleInvite
  | inDialog
  deriving DecidableEq, Repr

@[req "REQ-24229-4.9.1-001"]
def singleMethod (used : List OverlapMethod) : Bool := used.eraseDups.length ≤ 1

/-- Deterministic routeing of multiple INVITEs of one call. -/
@[req "REQ-24229-4.9.3.2-001"]
def deterministicHop (seen : List ((String × String) × String)) (callId from_ fresh : String) :
    String := ((seen.find? (·.1 == (callId, from_))).map (·.2)).getD fresh

/-- Digit collection: 404 or 484 for an unknown or incomplete number, or a B2BUA collects
the digits (annex N.2). -/
@[req "REQ-24229-4.9.3.3-001" "REQ-24229-4.9.3.3-002" "REQ-24229-4.9.3.3-003"
  "REQ-24229-4.9.3.3-004"]
def onPartialNumber (found incompleteRecognised : Bool) : Option Nat :=
  if found then none else if incompleteRecognised then some 484 else some 404

/-! ## Priority and overload (clauses 4.11 and 4.12) -/

/-- Priority levels of different namespaces are unrelated: only levels of one namespace
compare. -/
@[req "REQ-24229-4.11-001" "REQ-24229-4.11-002"]
def comparePriority (a b : String × Nat) : Option Bool :=
  if a.1 == b.1 then some (decide (a.2 ≤ b.2)) else none

theorem comparePriority_other (a b : String × Nat) (h : a.1 ≠ b.1) :
    comparePriority a b = none := by
  simp [comparePriority, h]

/-- The P-CSCF marks an MPS REGISTER; attestation of priority and of calling identity is
required or optional as the network demands. -/
@[req "REQ-24229-4.11-003" "REQ-24229-4.11-004" "REQ-24229-4.11-005" "REQ-24229-4.12-001"]
def markMps (mpsSubscribed : Bool) (value : String) (m : Msg) : Msg :=
  if mpsSubscribed then m.add [hdr "Resource-Priority" value] else m

/-! ## PS data off and dynamic service interaction (clauses 4.17 and 4.18) -/

/-- Exemption indications, one for home and one for visited networks; the home one serves both
when it is the only one. -/
structure Exemption where
  home : Bool
  visited : Option Bool := none
  deriving DecidableEq, Repr

@[req "REQ-24229-4.17-001" "REQ-24229-4.17-002" "REQ-24229-4.17-003" "REQ-24229-4.17-004"]
def Exemption.applies (e : Exemption) (roaming : Bool) : Bool :=
  if roaming then e.visited.getD e.home else e.home

theorem Exemption.home_only (b r : Bool) : Exemption.applies { home := b } r = b := by
  cases r <;> rfl

/-- The AS adds services to avoid to Service-Interact-Info. -/
@[req "REQ-24229-4.18-001"]
def avoidServices (avoid : List String) (v : Header) : Header :=
  { v with params := v.params ++ avoid.map (pv "avoid") }

end FiveGLean.TS24229
