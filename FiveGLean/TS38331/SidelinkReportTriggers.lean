/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.8.3.2: when `SidelinkUEInformationNR` is sent for DRX and
SL-PRS
-/

namespace FiveGLean.TS38331.SidelinkTriggers

open FiveGLean.Spec

/-- What the last transmission since entering RRC_CONNECTED reported, for one
item. -/
structure History where
  sent : Bool := false
  /-- The UE has since connected to a PCell without the system information. -/
  lostSince : Bool := false
  reported : Option Nat := none
  deriving Repr, DecidableEq

/-- An item is reported when the network cannot already know its value. -/
def needsReport (h : History) (value : Nat) : Bool :=
  !h.sent || h.lostSince || h.reported != some value

inductive Report where
  | value (v : Nat)
  | noLongerWanted
  deriving Repr, DecidableEq

/-- Report a new value, or withdraw one reported before. -/
def trigger (h : History) : Option Nat → Option Report
  | some v => if needsReport h v then some (.value v) else none
  | none => if h.reported.isSome then some .noLongerWanted else none

@[req "REQ-38331-5.8.3.2-035"]
def drxIndication (h : History) (indication : Nat) : Bool := needsReport h indication

@[req "REQ-38331-5.8.3.2-037" "REQ-38331-5.8.3.2-038"]
def slPrsReception (h : History) (frequency : Option Nat) : Option Report := trigger h frequency

@[req "REQ-38331-5.8.3.2-039" "REQ-38331-5.8.3.2-040"]
def slPrsResources (h : History) (resources : Option Nat) : Option Report := trigger h resources

/-- A valid SIB23 is needed before reporting. -/
@[req "REQ-38331-5.8.3.2-036"]
def mustAcquireSib23 (provided valid : Bool) : Bool := provided && !valid

theorem unchanged_value_not_repeated (h : History) (v : Nat) (a : h.sent = true)
    (b : h.lostSince = false) (c : h.reported = some v) : trigger h (some v) = none := by
  simp [trigger, needsReport, a, b, c]

/-! ## Examples -/

#guard trigger {} (some 3) = some (.value 3)
#guard trigger { sent := true, reported := some 3 } none = some .noLongerWanted

end FiveGLean.TS38331.SidelinkTriggers
