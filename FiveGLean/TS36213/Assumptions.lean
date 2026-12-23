/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clause 12: assumptions independent of the physical channel

Quasi co-location of antenna ports, signals a UE may assume with discovery signals and in MBSFN
subframes, and the coverage-enhancement mode of BL/CE UEs.
-/

namespace FiveGLean.TS36213.Assume

/-- The ports the UE may assume quasi co-located in a property: a port with itself, the CRS
ports 0 to 3 among themselves, and the pairs specified elsewhere. -/
@[req "REQ-36213-12-001" "REQ-36213-12-002"]
def quasiCoLocated (specified : Nat → Nat → QclParam → Bool) (a b : Nat) (p : QclParam) :
    Bool :=
  a == b || (decide (a < 4) && decide (b < 4)) || specified a b p

/-- Without other specification, two different ports are co-located only as CRS ports. -/
theorem quasiCoLocated_default (a b : Nat) (p : QclParam) (h : a ≠ b)
    (hq : quasiCoLocated (fun _ _ _ => false) a b p = true) : a < 4 ∧ b < 4 := by
  simp [quasiCoLocated, h] at hq
  exact hq

/-- The signals and channels of a cell. -/
inductive Signal where
  | pss | sss | pbch | crs | pcfich | pdsch | pdcch | epdcch | phich | dmrs | csiRs
  | discovery
deriving DecidableEq, Repr

/-- For discovery-signal measurements, only the discovery signal may be assumed present. -/
@[req "REQ-36213-12-003"]
def assumedInDiscovery (s : Signal) : Bool := s == .discovery

/-- On a deactivated secondary cell with discovery-signal measurements and no MBMS, the other
signals may be absent until the subframe of the activation command. -/
@[req "REQ-36213-12-004"]
def mayBeAbsent (discoveryMeasured mbms : Bool) (activation : Option Nat) (subframe : Nat)
    (s : Signal) : Bool :=
  discoveryMeasured && !mbms && s != .discovery &&
    (match activation with | some a => decide (subframe < a) | none => true)

/-- After the activation command nothing is assumed absent. -/
theorem mayBeAbsent_after (d m : Bool) (a n : Nat) (s : Signal) (h : a ≤ n) :
    mayBeAbsent d m (some a) n s = false := by
  simp only [mayBeAbsent, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Coverage-enhancement mode of a BL/CE UE. -/
inductive CeMode where
  | a
  | b
deriving DecidableEq, Repr

/-- Without a configured mode, PRACH coverage levels 0 and 1 mean CEModeA and levels 2 and 3
CEModeB. -/
@[req "REQ-36213-12-005" "REQ-36213-12-006" "REQ-36213-12-007"]
def ceMode (configured : Option CeMode) (prachLevel : Fin 4) : CeMode :=
  configured.getD (if prachLevel.val ≤ 1 then .a else .b)

/-- The default follows the coverage level: a higher level never gives a smaller mode. -/
theorem ceMode_default_monotone : ∀ x y : Fin 4, x ≤ y →
    ceMode none x = .b → ceMode none y = .b := by
  decide

/-- On an MBMS-dedicated cell, or a FeMBMS mixed cell with a carrier indicator, the signals of
the non-MBSFN region of an MBSFN subframe not used for PMCH may be absent. -/
@[req "REQ-36213-12-008"]
def mbsfnRegionMayBeEmpty (mbmsDedicated femBmsWithCif nonMbsfnRegion usedForPmch : Bool) :
    Bool :=
  (mbmsDedicated || femBmsWithCif) && nonMbsfnRegion && !usedForPmch

end FiveGLean.TS36213.Assume
