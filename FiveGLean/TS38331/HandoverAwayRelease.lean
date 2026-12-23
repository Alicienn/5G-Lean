/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.4.3.4: releases on successful mobility from NR
-/

namespace FiveGLean.TS38331.HandoverAwayRelease

open FiveGLean.Spec

structure Context where
  appLayerConfigs : List Nat := []
  appLayerReports : List Nat := []
  csiLog : List Nat := []
  deriving Repr, DecidableEq

structure Result where
  context : Context
  releasedAppLayer : List Nat
  releaseCause : Option String
  deriving Repr, DecidableEq

inductive Target where
  | eutra (nasSecurityParameter : Bool)
  | utraFdd
  deriving Repr, DecidableEq

/-- The release is reported to upper layers with cause `other` for E-UTRA with
a NAS security parameter and for UTRA. -/
@[req "REQ-38331-5.4.3.4-014"]
def releaseCause : Target → Option String
  | .eutra true => some "other"
  | .eutra false => none
  | .utraFdd => some "other"

@[req "REQ-38331-5.4.3.4-009" "REQ-38331-5.4.3.4-010" "REQ-38331-5.4.3.4-011"
  "REQ-38331-5.4.3.4-012"]
def release (t : Target) (c : Context) : Result :=
  { context := {}, releasedAppLayer := c.appLayerConfigs, releaseCause := releaseCause t }

@[req "REQ-38331-5.4.3.4-013"]
theorem logged_entries_discarded (t : Target) (c : Context) : (release t c).context.csiLog = [] :=
  rfl

/-! ## Examples -/

#guard (release .utraFdd { appLayerConfigs := [2] }).releasedAppLayer = [2]
#guard releaseCause (.eutra false) = none

end FiveGLean.TS38331.HandoverAwayRelease
