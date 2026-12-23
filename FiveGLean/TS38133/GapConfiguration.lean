/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 9.1.2 and 9.1.5 to 9.1.14: measurement gaps

Gap sharing conditions, carrier specific scaling inputs, collisions between gaps (concurrent,
MUSIM, pre-configured and NCSG) and the Pre-MG status rules.
-/

namespace FiveGLean.TS38133.GapConfiguration

/-! ## Gap patterns and timing (clause 9.1.2) -/

@[req "REQ-38133-9.1.2-001" "REQ-38133-9.1.9.2-001"]
def supportsPattern (relevant supported : Bool) : Bool := !relevant || supported

/-- The DL timing of the latest subframe just before the gap, among the serving cells. -/
@[req "REQ-38133-9.1.2-002" "REQ-38133-9.1.2-003" "REQ-38133-9.1.9.2-003"]
def gapStartReference (latestBeforeGapUs : List Nat) : Nat := latestBeforeGapUs.foldl max 0

/-! ## Gap sharing (clause 9.1.2.1) -/

/-- What the UE has to measure with the gaps, or what overlaps them completely. -/
structure Needs where
  intraGaps : Bool
  intraSmtcOverlap : Bool
  interGaps : Bool
  interSmtcOverlap : Bool
  eutraGapNeeded : Bool
  interRatEutra : Bool
  utran : Bool
  gsm : Bool
  positioning : Bool

def Needs.intraSide (n : Needs) : Bool := n.intraGaps || n.intraSmtcOverlap

def Needs.interSide (n : Needs) : Bool := n.interGaps || n.interSmtcOverlap

/-- EN-DC: the other side also includes E-UTRA gap-needed, UTRAN and GSM carriers. -/
@[req "REQ-38133-9.1.2.1-001" "REQ-38133-9.1.2.1-002"]
def endcSharing (n : Needs) : Bool :=
  n.intraSide && (n.interSide || n.eutraGapNeeded || n.utran || n.gsm)

/-- EN-DC with per-FR2 gaps: only the NR inter-frequency side. -/
@[req "REQ-38133-9.1.2.1-003"]
def endcFr2Sharing (n : Needs) : Bool := n.intraSide && n.interSide

@[req "REQ-38133-9.1.2.1-005" "REQ-38133-9.1.2.1-006"]
def saSharing (n : Needs) : Bool :=
  n.intraSide && (n.interSide || n.interRatEutra || n.utran || n.positioning)

@[req "REQ-38133-9.1.2.1-007" "REQ-38133-9.1.2.1-011" "REQ-38133-9.1.2.1-015"]
def fr2Sharing (n : Needs) : Bool := n.intraSide && (n.interSide || n.positioning)

@[req "REQ-38133-9.1.2.1-009" "REQ-38133-9.1.2.1-010"]
def nedcSharing (n : Needs) : Bool :=
  n.intraSide && (n.interSide || n.eutraGapNeeded || n.interRatEutra || n.utran || n.positioning)

@[req "REQ-38133-9.1.2.1-013" "REQ-38133-9.1.2.1-014"]
def nrdcSharing (n : Needs) : Bool :=
  n.intraSide && (n.interSide || n.interRatEutra || n.utran || n.positioning)

/-- The clause that holds the scaling factor for each operation mode. -/
inductive Mode where
  | endc
  | sa
  | nedc
  | nrdc

@[req "REQ-38133-9.1.2.1-004" "REQ-38133-9.1.2.1-008" "REQ-38133-9.1.2.1-012"
  "REQ-38133-9.1.2.1-016"]
def scalingClause : Mode → String
  | .endc => "9.1.5.2.1"
  | .sa => "9.1.5.2.2"
  | .nedc => "9.1.5.2.3"
  | .nrdc => "9.1.5.2.4"

/-! ## Carrier specific scaling inputs (clause 9.1.5) -/

/-- Two objects on one serving carrier count once when the merging conditions hold. -/
@[req "REQ-38133-9.1.5.1-001" "REQ-38133-9.1.5.2.1-001"]
def countedObjects (sameCarrier mergingConditions : Bool) : Nat :=
  if sameCarrier && mergingConditions then 1 else 2

@[req "REQ-38133-9.1.5.1-002" "REQ-38133-9.1.5.2-002" "REQ-38133-9.1.5.4-001"]
def ssbLayers (ssbMobility csiRsAssociated : Nat) : Nat := ssbMobility + csiRsAssociated

/-- With SFTD measurement and no gaps, the periods may be extended. -/
@[req "REQ-38133-9.1.5.1-003"]
def mayExtendForSftd (overlapsSftd gapsProvided : Bool) : Bool := overlapsSftd && !gapsProvided

@[req "REQ-38133-9.1.5.2-001"]
def measuredInAssociatedGap (associatedGap usedGap : Nat) : Bool := associatedGap == usedGap

@[req "REQ-38133-9.1.5.2.2-001" "REQ-38133-9.1.5.3.1-001"]
def occasionsMayBeDropped (colliding : Bool) : Bool := colliding

@[req "REQ-38133-9.1.5.2.2-002"]
def mayExtendForDetection (occasionsDropped overlapsEutraDetect : Bool) : Bool :=
  occasionsDropped && overlapsEutraDetect

/-- A transition between CD-SSB and NCD-SSB takes the longer of the two periods. -/
@[req "REQ-38133-9.1.6-001"]
def transitionPeriod (first second : Nat) : Nat := max first second

theorem transitionPeriod_ge (a b : Nat) : a ≤ transitionPeriod a b ∧ b ≤ transitionPeriod a b :=
  ⟨Nat.le_max_left a b, Nat.le_max_right a b⟩

/-! ## Pre-configured gaps (clauses 9.1.7 and 9.1.12) -/

inductive Trigger where
  | bwpSwitch
  | scellActivation
  | measurementObjectChange
  | scellChange
  deriving DecidableEq

@[req "REQ-38133-9.1.7.3.1-001" "REQ-38133-9.1.7.3.1-002" "REQ-38133-9.1.7.3.1-003"
  "REQ-38133-9.1.7.3.1-004"]
def triggers : List Trigger :=
  [.bwpSwitch, .scellActivation, .measurementObjectChange]

@[req "REQ-38133-9.1.7.3.1-005"]
def scellChangeTrigger : Trigger := .scellChange

inductive PreMgStatus where
  | activated
  | deactivated
  deriving DecidableEq

/-- Activated as soon as one of the measurements needs gaps (per UE: all measurements,
per FR: those of the same FR). -/
@[req "REQ-38133-9.1.7.3.1-006" "REQ-38133-9.1.7.3.1-007" "REQ-38133-9.1.7.3.1-008"
  "REQ-38133-9.1.7.3.1-009"]
def preMgStatus (needsGaps : List Bool) : PreMgStatus :=
  if needsGaps.any id then .activated else .deactivated

theorem preMg_off_iff (l : List Bool) : preMgStatus l = .deactivated ↔ l.any id = false := by
  unfold preMgStatus
  cases l.any id <;> simp

/-- Status determined only from the measurement objects associated with the Pre-MG. -/
@[req "REQ-38133-9.1.12.2-002"]
def associatedPreMgStatus (objects : List (Bool × Bool)) : PreMgStatus :=
  preMgStatus ((objects.filter (·.1)).map (·.2))

@[req "REQ-38133-9.1.12.2-001"]
def associationRulesApply (isGapOrPreMg : Bool) : Bool := isGapOrPreMg

@[req "REQ-38133-9.1.12.3-001"]
def dynamicCollision (higherIsPreMg : Bool) : Bool := higherIsPreMg

/-- A Pre-MG can collide only while activated. -/
@[req "REQ-38133-9.1.12.3-002" "REQ-38133-9.1.12.3-003"]
def preMgMayCollide (firstActive secondActive : Bool) : Bool := firstActive && secondActive

@[req "REQ-38133-9.1.12.3-004" "REQ-38133-9.1.12.3-005" "REQ-38133-9.1.12.3-006"]
def measuredGap (first second : Nat) : Nat := if first ≤ second then first else second

/-- The activation is delayed until 5 ms after the end of the higher priority occasion. -/
@[req "REQ-38133-9.1.12.4-001"]
def preMgActivationAtMs (occasionEndMs : Nat) : Nat := occasionEndMs + 5

@[req "REQ-38133-9.1.12.4-002"]
def occasionDroppedOnDeactivation (preMgHigherPriority : Bool) : Bool := preMgHigherPriority

/-! ## Priorities between gaps (clauses 9.1.8 and 9.1.10) -/

@[req "REQ-38133-9.1.8.2-001" "REQ-38133-9.1.13.2-001"]
def eutraObjectsOneGap (supportsConcurrentEutra : Bool) (gapsUsed : Nat) : Bool :=
  supportsConcurrentEutra || decide (gapsUsed ≤ 1)

@[req "REQ-38133-9.1.8.3-001" "REQ-38133-9.1.13.3-001"]
def collisionsMayOccur (sameFrOrPerUe : Bool) : Bool := sameFrOrPerUe

/-- A smaller number is a higher priority: the occasion of the higher priority gap is kept. -/
@[req "REQ-38133-9.1.8.3-002" "REQ-38133-9.1.10.4-001"]
def keptByPriority (p1 p2 : Nat) : Nat := if p1 ≤ p2 then p1 else p2

theorem keptByPriority_min (p q : Nat) : keptByPriority p q = min p q := by
  unfold keptByPriority
  split <;> omega

@[req "REQ-38133-9.1.8.3-003"]
def usableSlot (interrupted : Bool) : Bool := !interrupted

@[req "REQ-38133-9.1.8.3-004"]
def concurrentRequirementsApply (unprioritisedGap sameFrColliding : Bool) : Bool :=
  !(unprioritisedGap && sameFrColliding)

@[req "REQ-38133-9.1.9.2-002"]
def mlSchedulingClauses : List String := ["9.2.7.3", "9.3.10.3", "9.4.2.5", "9.4.3.5"]

@[req "REQ-38133-9.1.10-001"]
def musimGapsNeeded (purposeRequiresGaps : Bool) : Bool := purposeRequiresGaps

@[req "REQ-38133-9.1.10-002"]
def mayRequestPattern (listed : Bool) : Bool := listed

/-- The UE asks for a priority for every periodic MUSIM gap, all different. -/
@[req "REQ-38133-9.1.10.2-001" "REQ-38133-9.1.10.2-002"]
def validPriorityRequest (periodicGaps : Nat) (priorities : List Nat) : Bool :=
  decide (priorities.length = periodicGaps ∧ priorities.Nodup)

@[req "REQ-38133-9.1.10.2-003" "REQ-38133-9.1.10.2-004"]
def effectivePriority (requested : Nat) (configured : Option Nat) : Nat :=
  configured.getD requested

@[req "REQ-38133-9.1.10.3-001"]
def keepAllCollided (gapKeepGranted : Bool) : Bool := gapKeepGranted

@[req "REQ-38133-9.1.10.5-001"]
def droppedForAperiodicMusim (collidesAperiodic : Bool) : Bool := collidesAperiodic

/-- MUSIM gap against measurement gap: priority first, then the longer MGRP; equal MGRP
leaves the requirements of clause 9 out. Returns which to keep, if defined. -/
@[req "REQ-38133-9.1.10.5-002" "REQ-38133-9.1.10.5-004" "REQ-38133-9.1.10.5-005"]
def keptByMgrp (mgrp1 mgrp2 : Nat) : Option Nat :=
  if mgrp2 < mgrp1 then some mgrp1 else if mgrp1 < mgrp2 then some mgrp2 else none

@[req "REQ-38133-9.1.10.5-003" "REQ-38133-9.1.10.5-006"]
def musimMusimClauses : List String := ["9.1.10.3", "9.1.10.4"]

/-! ## UL gaps, NCSG and DCI cancellation (clauses 9.1.11, 9.1.13 and 9.1.14) -/

@[req "REQ-38133-9.1.11-001"]
def ulGapSupportValid (supported : List Nat) : Bool := supported.contains 1 || supported.contains 3

@[req "REQ-38133-9.1.13.2-002"]
def measuredInNcsg (smtcOverlapsNcsg : Bool) : Bool := smtcOverlapsNcsg

@[req "REQ-38133-9.1.13.2-003"]
def ncsgByAssociation (smtcOverlapsNcsg : Bool) (associated : Nat) : Option Nat :=
  if smtcOverlapsNcsg then some associated else none

@[req "REQ-38133-9.1.14.4-001"]
def mustCancelGap (offsetSlots minimumOffsetSlots : Nat) : Bool :=
  decide (minimumOffsetSlots ≤ offsetSlots)

example : keptByMgrp 40 20 = some 40 := by decide
example : keptByMgrp 40 40 = none := by decide

end FiveGLean.TS38133.GapConfiguration
