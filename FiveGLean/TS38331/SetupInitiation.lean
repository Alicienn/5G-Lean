/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.3.2: initiating the RRC connection establishment

The default configurations applied before T300 starts and the request is sent.
-/

namespace FiveGLean.TS38331.SetupInitiation

open FiveGLean.Spec

inductive Step where
  | establishSrap
  | applySlRlc0
  | applySrb0SdapPdcp
  | applyDefaultL1
  | applyDefaultMac
  | applyCcch
  | applyTimeAlignmentCommon
  | startT300
  | sendSetupRequest
  deriving Repr, DecidableEq

structure Ue where
  /-- An L2 U2N Remote UE. -/
  relayed : Bool := false
  srapEstablished : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.3.2-005" "REQ-38331-5.3.3.2-006"]
def relaySteps (u : Ue) : List Step :=
  if u.relayed then (if u.srapEstablished then [] else [.establishSrap]) ++ [.applySlRlc0]
  else []

@[req "REQ-38331-5.3.3.2-007" "REQ-38331-5.3.3.2-008" "REQ-38331-5.3.3.2-009"
  "REQ-38331-5.3.3.2-010"]
def defaults : List Step :=
  [.applySrb0SdapPdcp, .applyDefaultL1, .applyDefaultMac, .applyCcch]

@[req "REQ-38331-5.3.3.2-011" "REQ-38331-5.3.3.2-012" "REQ-38331-5.3.3.2-013"]
def steps (u : Ue) : List Step :=
  relaySteps u ++ defaults ++ [.applyTimeAlignmentCommon, .startT300, .sendSetupRequest]

/-- The request is the last step, right after T300 starts. -/
theorem t300_runs_when_sending (u : Ue) : ∃ before, steps u = before ++ [.startT300, .sendSetupRequest] :=
  ⟨relaySteps u ++ defaults ++ [.applyTimeAlignmentCommon], by simp [steps]⟩

/-! ## Examples -/

#guard (steps {}).length = 7
#guard (steps { relayed := true }).head? = some .establishSrap

end FiveGLean.TS38331.SetupInitiation
