/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.5.7: bandwidth parts and radio link monitoring of the
SpCell
-/

namespace FiveGLean.TS38331.SpCellActivation

open FiveGLean.Spec

structure Dedicated where
  firstActiveUplinkBwp : Option Nat := none
  firstActiveDownlinkBwp : Option Nat := none
  deriving Repr, DecidableEq

structure SpCell where
  uplinkBwp : Nat := 0
  downlinkBwp : Nat := 0
  /-- Bandwidth part used for radio link monitoring, beam failure detection and
  measurements. -/
  monitoringBwp : Nat := 0
  t310 : Bool := false
  t312 : Bool := false
  n310 : Nat := 0
  n311 : Nat := 0
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.5.7-011" "REQ-38331-5.3.5.5.7-012" "REQ-38331-5.3.5.5.7-013"]
def activate (c : SpCell) (d : Dedicated) : SpCell :=
  { c with
    uplinkBwp := d.firstActiveUplinkBwp.getD c.uplinkBwp
    downlinkBwp := d.firstActiveDownlinkBwp.getD c.downlinkBwp
    monitoringBwp := d.firstActiveDownlinkBwp.getD c.monitoringBwp }

@[req "REQ-38331-5.3.5.5.7-015" "REQ-38331-5.3.5.5.7-016" "REQ-38331-5.3.5.5.7-017"]
def restartMonitoring (c : SpCell) : SpCell :=
  { c with t310 := false, t312 := false, n310 := 0, n311 := 0 }

/-- Measurements logged for network-side data collection. -/
@[req "REQ-38331-5.3.5.5.7-014"]
def logs (configured : Bool) : Bool := configured

theorem monitoring_follows_downlink (c : SpCell) (d : Dedicated)
    (h : d.firstActiveDownlinkBwp.isSome) :
    (activate c d).monitoringBwp = (activate c d).downlinkBwp := by
  cases k : d.firstActiveDownlinkBwp with
  | none => simp [k] at h
  | some n => simp [activate, k]

/-! ## Examples -/

#guard (activate {} { firstActiveDownlinkBwp := some 2 }).monitoringBwp = 2
#guard (restartMonitoring { t310 := true, n310 := 4 }).n310 = 0

end FiveGLean.TS38331.SpCellActivation
