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
  /-- The default L1 values, as pairs of parameter and value. -/
  | applyDefaultL1 (values : List (Nat × Nat))
  | applyDefaultMac
  | applyCcch
  | applyTimeAlignmentCommon (timer : Nat)
  | startT300
  | sendSetupRequest
  deriving Repr, DecidableEq

structure Ue where
  /-- An L2 U2N Remote UE or L2 Intermediate U2N Relay UE. -/
  relayed : Bool := false
  srapEstablished : Bool := false
  /-- The default L1 values of the physical layer specifications. -/
  l1Defaults : List (Nat × Nat) := []
  /-- The L1 parameters for which `SIB1` provides a value. -/
  l1FromSib1 : List Nat := []
  /-- `timeAlignmentTimerCommon` of `SIB1`. -/
  timeAlignmentCommon : Nat := 0
  deriving Repr, DecidableEq

/-- Through a relay: SRAP, `SL-RLC0` and the SDAP and PDCP of SRB0. -/
@[req "REQ-38331-5.3.3.2-005" "REQ-38331-5.3.3.2-006" "REQ-38331-5.3.3.2-007"]
def relaySteps (u : Ue) : List Step :=
  (if u.srapEstablished then [] else [.establishSrap]) ++ [.applySlRlc0, .applySrb0SdapPdcp]

/-- Directly: the default L1 parameters where `SIB1` gives none, the default
MAC, the CCCH and the common time alignment timer of `SIB1`. -/
@[req "REQ-38331-5.3.3.2-008" "REQ-38331-5.3.3.2-009" "REQ-38331-5.3.3.2-010"
  "REQ-38331-5.3.3.2-011"]
def directSteps (u : Ue) : List Step :=
  [.applyDefaultL1 (u.l1Defaults.filter fun d => !u.l1FromSib1.contains d.1), .applyDefaultMac,
    .applyCcch, .applyTimeAlignmentCommon u.timeAlignmentCommon]

@[req "REQ-38331-5.3.3.2-012" "REQ-38331-5.3.3.2-013"]
def steps (u : Ue) : List Step :=
  (if u.relayed then relaySteps u else directSteps u) ++ [.startT300, .sendSetupRequest]

/-- The request is the last step, right after T300 starts. -/
theorem t300_runs_when_sending (u : Ue) :
    ∃ before, steps u = before ++ [.startT300, .sendSetupRequest] :=
  ⟨_, rfl⟩

theorem remote_ue_takes_no_direct_defaults (u : Ue) (h : u.relayed = true) :
    Step.applyDefaultMac ∉ steps u := by
  cases hs : u.srapEstablished <;> simp [steps, relaySteps, h, hs]

/-! ## Examples -/

#guard (steps {}).length = 6
#guard (directSteps { l1Defaults := [(1, 2), (3, 4)], l1FromSib1 := [1] }).head?
  = some (.applyDefaultL1 [(3, 4)])
#guard (steps { relayed := true }).head? = some .establishSrap

end FiveGLean.TS38331.SetupInitiation
