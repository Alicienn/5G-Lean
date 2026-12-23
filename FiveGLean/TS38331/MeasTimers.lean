/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.2.3: timers started for a new `measId`

T321 for CGI reporting and T322 for SFTD reporting, both in milliseconds.
-/

namespace FiveGLean.TS38331.MeasTimers

open FiveGLean.Spec

inductive Range where
  | fr1
  | fr2
  deriving Repr, DecidableEq

structure CgiSetup where
  autonomousGaps : Bool := false
  /-- A (e)RedCap UE with one receive branch. -/
  oneRxRedCap : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.2.3-006" "REQ-38331-5.5.2.3-007"]
def t321Eutra (s : CgiSetup) : Nat := if s.autonomousGaps then 200 else 1000

@[req "REQ-38331-5.5.2.3-008" "REQ-38331-5.5.2.3-009" "REQ-38331-5.5.2.3-010"]
def t321Fr1 (s : CgiSetup) : Nat := if s.autonomousGaps && s.oneRxRedCap then 3000 else 2000

@[req "REQ-38331-5.5.2.3-011" "REQ-38331-5.5.2.3-012" "REQ-38331-5.5.2.3-013"]
def t321Fr2 (s : CgiSetup) : Nat :=
  if s.autonomousGaps then (if s.oneRxRedCap then 6000 else 5000) else 16000

@[req "REQ-38331-5.5.2.3-014" "REQ-38331-5.5.2.3-015"]
def t322 : Range → Nat
  | .fr1 => 3000
  | .fr2 => 24000

/-- Reading the CGI takes longer on FR2 than on FR1. -/
theorem fr2_not_shorter (s : CgiSetup) : t321Fr1 s ≤ t321Fr2 s := by
  cases s with
  | mk g r => cases g <;> cases r <;> decide

/-- What the reporting configuration of an added `measId` asks for. -/
inductive Purpose where
  | cgiEutra
  | cgiNr (range : Range)
  /-- `reportSFTD`, with or without `drx-SFTD-NeighMeas`. -/
  | sftd (drxNeighbourMeas : Bool) (range : Range)
  | scellActivation
  | other
  deriving Repr, DecidableEq

inductive OnAdd where
  | startT321 (milliseconds : Nat)
  | startT322 (milliseconds : Nat)
  | enableFastUnknownScellReporting
  deriving Repr, DecidableEq

/-- What adding the `measId` starts: the CGI or SFTD timer, or the fast unknown
SCell activation reporting. -/
@[req "REQ-38331-5.5.2.3-016"]
def onMeasIdAdded (s : CgiSetup) : Purpose → Option OnAdd
  | .cgiEutra => some (.startT321 (t321Eutra s))
  | .cgiNr .fr1 => some (.startT321 (t321Fr1 s))
  | .cgiNr .fr2 => some (.startT321 (t321Fr2 s))
  | .sftd true r => some (.startT322 (t322 r))
  | .sftd false _ => none
  | .scellActivation => some .enableFastUnknownScellReporting
  | .other => none

/-! ## Examples -/

#guard t321Eutra {} = 1000
#guard t321Fr2 { autonomousGaps := true } = 5000

end FiveGLean.TS38331.MeasTimers
