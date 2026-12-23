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

/-- The ACDC barring check: the timer used as "Tbarring", the
`acdc-BarringConfig` of the selected category used as "ACDC barring parameter",
and the failure reported if the access is barred. -/
structure AcdcBarring where
  timer : Timer
  parameter : Nat
  failure : Option Failure
  deriving Repr, DecidableEq

/-- When upper layers make the connection subject to ACDC, SIB2 has the
category list and ACDC applies to the UE, the check uses T308; a barred access
ends with the ACDC failure. -/
@[req "REQ-36331-5.3.3.2-017" "REQ-36331-5.3.3.2-018"]
def acdcCheck (subject listBroadcast applicable barred : Bool) (selectedConfig : Nat) :
    Option AcdcBarring :=
  if subject && listBroadcast && applicable then
    some ⟨.t308, selectedConfig, if barred then some .acdc else none⟩
  else none

/-- EAB ends the procedure with the failure indication. -/
@[req "REQ-36331-5.3.3.2-013"]
def eabCheck (subject barred : Bool) : Option Failure :=
  if subject && barred then some .eab else none

/-! ## NB-IoT -/

/-- NB-IoT in EPC is barred by 5.3.3.14; in 5GC by NRSRP first, then unified
access control, except for Access Category 0. -/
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

@[req "REQ-36331-5.3.3.2-071" "REQ-36331-5.3.3.2-103" "REQ-36331-5.3.3.2-104"
  "REQ-36331-5.3.3.2-105"]
def startAccess (supportsTaReport taReportIncluded cbMsg3Edt : Bool) : List Step :=
  .timeAlignmentCommon ::
    (if supportsTaReport && taReportIncluded && !cbMsg3Edt then [.reportTimingAdvance]
      else []) ++ [.startT300]

theorem t300_last (a b c : Bool) : (startAccess a b c).getLast? = some .startT300 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The messages that can be sent. -/
inductive Msg
  | earlyData
  | resume
  | setup
  deriving Repr, DecidableEq

/-- A new connection: early data for CP-EDT or PUR, else the request. -/
@[req "REQ-36331-5.3.3.2-110" "REQ-36331-5.3.3.2-111" "REQ-36331-5.3.3.2-074"]
def newConnectionMessage (cpEdtOrPur : Bool) : Msg :=
  if cpEdtOrPur then .earlyData else .setup

/-- Resumption first. -/
@[req "REQ-36331-5.3.3.2-106" "REQ-36331-5.3.3.2-108"]
def message (suspendedOrInactive cpEdtOrPur : Bool) : Msg :=
  if suspendedOrInactive then .resume else newConnectionMessage cpEdtOrPur

/-- What a resume from RRC_INACTIVE or a new connection does first. -/
@[req "REQ-36331-5.3.3.2-107" "REQ-36331-5.3.3.2-109"]
def beforeTransmission (suspended inactive : Bool) : List Step × Option Bool :=
  if suspended then ([.discardMtEdt], none)
  else if inactive then ([.discardMtEdt], some false)
  else ([.discardContext, .releaseInactiveConfig, .discardMtEdt], none)

/-- What a resumption releases or stops of the previous configuration. -/
inductive ResumeRelease
  /-- MR-DC release. -/
  | mrdc
  /-- T346a to T346e of the SCG. -/
  | scgTimers
  | mcgSCells
  deriving Repr, DecidableEq

/-- The releases when resuming with the previous configuration. -/
@[req "REQ-36331-5.3.3.2-033" "REQ-36331-5.3.3.2-038" "REQ-36331-5.3.3.2-039"]
def resumeReleases (enDc keepsScg keepsMcgScells : Bool) : List ResumeRelease :=
  (if enDc && !keepsScg then [.mrdc] else []) ++ (if enDc then [.scgTimers] else []) ++
  (if !keepsMcgScells then [.mcgSCells] else [])

end FiveGLean.TS36331.InitiationSteps
