/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.2: the remaining initiation steps

The access checks with their barring timers and failure indications, the
NB-IoT initiation, the releases, the default configurations and the message
that is finally sent. The barring checks themselves are in `EpcBarring.lean`
and `AccessControl.lean`.
-/

namespace FiveGLean.TS36331.InitiationSteps

/-- Why upper layers are told that the connection failed. -/
inductive Failure
  | eab
  | acdc
  | emergency
  | originating
  | signalling
  | csFallback
  | disasterRoaming
  deriving Repr, DecidableEq

/-- The barring timer of each access type. -/
inductive Timer
  | t303
  | t305
  | t306
  | t308
  | t395
  deriving Repr, DecidableEq

structure Check where
  timer : Timer
  failure : Failure
  deriving Repr, DecidableEq

/-- ACDC uses T308, stopped before the check. -/
@[req "REQ-36331-5.3.3.2-016" "REQ-36331-5.3.3.2-017" "REQ-36331-5.3.3.2-018"]
def acdcCheck (barred : Bool) : Check × Option Failure :=
  (⟨.t308, .acdc⟩, if barred then some .acdc else none)

/-- EAB ends the procedure with the failure indication. -/
@[req "REQ-36331-5.3.3.2-013"]
def eabCheck (subject barred : Bool) : Option Failure :=
  if subject && barred then some .eab else none

/-- Emergency calls are barred by class or by the emergency flag. -/
@[req "REQ-36331-5.3.3.2-077" "REQ-36331-5.3.3.2-078" "REQ-36331-5.3.3.2-079"]
def emergencyBarred (barringForEmergency special allSpecialBarred : Bool) : Bool :=
  barringForEmergency && (if special then allSpecialBarred else true)

theorem emergency_needs_flag (s a : Bool) : emergencyBarred false s a = false := rfl

/-- Originating data uses T303, signalling T305. -/
@[req "REQ-36331-5.3.3.2-080" "REQ-36331-5.3.3.2-083" "REQ-36331-5.3.3.2-089"]
def checkOf : Failure → Option Check
  | .originating => some ⟨.t303, .originating⟩
  | .signalling => some ⟨.t305, .signalling⟩
  | .disasterRoaming => some ⟨.t395, .disasterRoaming⟩
  | _ => none

/-- A barred call with CS fallback support and no CSFB barring parameters also
starts the other timer. -/
@[req "REQ-36331-5.3.3.2-084" "REQ-36331-5.3.3.2-086" "REQ-36331-5.3.3.2-088"
  "REQ-36331-5.3.3.2-090"]
def barredOriginating (csfbParams csfbUnsupported t306Running : Bool) :
    Failure × Bool :=
  (.originating, !(csfbParams || csfbUnsupported) && !t306Running)

@[req "REQ-36331-5.3.3.2-093" "REQ-36331-5.3.3.2-095" "REQ-36331-5.3.3.2-096"]
theorem csfb_no_second_timer (r : Bool) :
    (barredOriginating true false r).2 = false ∧ (barredOriginating false true r).2 = false := by
  simp [barredOriginating]

/-! ## NB-IoT -/

/-- NB-IoT in EPC is barred by 5.3.3.14; in 5GC by NRSRP first, then unified
access control, except for Access Category 0. -/
@[req "REQ-36331-5.3.3.2-061" "REQ-36331-5.3.3.2-063"]
def nbBarred (fiveGc categoryZero nrsrpBarred uacBarred acBarred : Bool) : Bool :=
  if fiveGc then !categoryZero && (nrsrpBarred || uacBarred) else acBarred

theorem category_zero_passes (n u a : Bool) : nbBarred true true n u a = false := rfl

/-- The actions before transmitting. -/
inductive Step
  | releaseTimingAlignment
  | releasePur
  | discardPur
  | releaseObtainLocationNb
  | physicalDefault
  | spsDefault
  | macDefault
  | ccchConfig
  | timeAlignmentCommon
  | reportTimingAdvance
  | startT300
  | releaseSchedulingRequest
  | discardContext
  | releaseInactiveConfig
  | discardMtEdt
  deriving Repr, DecidableEq

/-- A stored PUR configuration of another cell is released. -/
@[req "REQ-36331-5.3.3.2-065" "REQ-36331-5.3.3.2-066" "REQ-36331-5.3.3.2-097"
  "REQ-36331-5.3.3.2-098"]
def purRelease (stored otherCell timerConfigured : Bool) : List Step :=
  if stored && otherCell then
    (if timerConfigured then [.releaseTimingAlignment] else []) ++ [.releasePur, .discardPur]
  else []

@[req "REQ-36331-5.3.3.2-067" "REQ-36331-5.3.3.2-068" "REQ-36331-5.3.3.2-069"
  "REQ-36331-5.3.3.2-070"]
def nbDefaults (obtainLocation taReport : Bool) : List Step :=
  (if obtainLocation then [.releaseObtainLocationNb] else []) ++
  [.physicalDefault, .macDefault, .ccchConfig] ++
  (if taReport then [.reportTimingAdvance] else [])

@[req "REQ-36331-5.3.3.2-099" "REQ-36331-5.3.3.2-100" "REQ-36331-5.3.3.2-101"
  "REQ-36331-5.3.3.2-102"]
def defaults : List Step := [.physicalDefault, .spsDefault, .macDefault, .ccchConfig]

@[req "REQ-36331-5.3.3.2-071" "REQ-36331-5.3.3.2-103" "REQ-36331-5.3.3.2-104"
  "REQ-36331-5.3.3.2-105"]
def startAccess (taReport : Bool) : List Step :=
  .timeAlignmentCommon :: (if taReport then [.reportTimingAdvance] else []) ++ [.startT300]

theorem t300_last (b : Bool) : (startAccess b).getLast? = some .startT300 := by
  cases b <;> rfl

/-- The messages that can be sent. -/
inductive Msg
  | earlyData
  | resume
  | setup
  deriving Repr, DecidableEq

/-- Resumption first, then early data for CP-EDT or PUR, else the request. -/
@[req "REQ-36331-5.3.3.2-106" "REQ-36331-5.3.3.2-108" "REQ-36331-5.3.3.2-110"
  "REQ-36331-5.3.3.2-111"]
def message (suspendedOrInactive cpEdtOrPur : Bool) : Msg :=
  if suspendedOrInactive then .resume else if cpEdtOrPur then .earlyData else .setup

/-- NB-IoT uses the same selection. -/
@[req "REQ-36331-5.3.3.2-073" "REQ-36331-5.3.3.2-076"]
theorem resume_first (e : Bool) :
    message true e = .resume ∧ message false true = .earlyData := ⟨rfl, rfl⟩

/-- What a resume from RRC_INACTIVE or a new connection does first. -/
@[req "REQ-36331-5.3.3.2-075" "REQ-36331-5.3.3.2-107" "REQ-36331-5.3.3.2-109"]
def beforeTransmission (inactive : Bool) : List Step × Option Bool :=
  if inactive then ([.releaseSchedulingRequest], some false)
  else ([.discardContext, .releaseInactiveConfig, .discardMtEdt], none)

/-- The releases when resuming with the previous configuration. -/
@[req "REQ-36331-5.3.3.2-033" "REQ-36331-5.3.3.2-038" "REQ-36331-5.3.3.2-039"]
def resumeReleases (enDc keepsScg keepsMcgScells : Bool) : Bool × Bool × Bool :=
  (enDc && !keepsScg, enDc, !keepsMcgScells)

@[req "REQ-36331-5.3.3.2-052" "REQ-36331-5.3.3.2-053"]
def offloadReleases (lwa lwip : Bool) : Bool × Bool := (lwa, lwip)

end FiveGLean.TS36331.InitiationSteps
