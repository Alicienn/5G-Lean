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

/-- What a received `spCellConfigDedicated` gives. -/
structure Dedicated where
  firstActiveUplinkBwp : Option Nat := none
  firstActiveDownlinkBwp : Option Nat := none
  /-- The message carrying it indicates that the SCG is deactivated. -/
  scgDeactivated : Bool := false
  /-- `csi-LoggedMeasurementConfigToAddModList` is included. -/
  loggedCsi : Bool := false
  /-- A reference signal of radio link monitoring is reconfigured. -/
  reconfiguresRlmSignal : Bool := false
  deriving Repr, DecidableEq

structure SpCell where
  uplinkBwp : Nat := 0
  downlinkBwp : Nat := 0
  /-- Bandwidth part for radio link monitoring, beam failure detection and
  measurements while it differs from the active one. -/
  dormantMonitoringBwp : Option Nat := none
  t310 : Bool := false
  t312 : Bool := false
  n310 : Nat := 0
  n311 : Nat := 0
  logging : Bool := false
  deriving Repr, DecidableEq

def monitoringBwp (c : SpCell) : Nat := c.dormantMonitoringBwp.getD c.downlinkBwp

/-- The first active bandwidth parts; with a deactivated SCG the downlink one
only serves monitoring and measurements. -/
@[req "REQ-38331-5.3.5.5.7-011" "REQ-38331-5.3.5.5.7-012" "REQ-38331-5.3.5.5.7-013"]
def activateBwps (c : SpCell) (d : Dedicated) : SpCell :=
  let c := { c with uplinkBwp := d.firstActiveUplinkBwp.getD c.uplinkBwp }
  match d.firstActiveDownlinkBwp with
  | none => c
  | some b =>
    if d.scgDeactivated then { c with dormantMonitoringBwp := some b }
    else { c with downlinkBwp := b, dormantMonitoringBwp := none }

/-- Logging of measurements for network-side data collection (5.5c). -/
@[req "REQ-38331-5.3.5.5.7-014"]
def startLogging (c : SpCell) (d : Dedicated) : SpCell :=
  if d.loggedCsi then { c with logging := true } else c

@[req "REQ-38331-5.3.5.5.7-015" "REQ-38331-5.3.5.5.7-016" "REQ-38331-5.3.5.5.7-017"]
def restartMonitoring (c : SpCell) (d : Dedicated) : SpCell :=
  if d.reconfiguresRlmSignal then { c with t310 := false, t312 := false, n310 := 0, n311 := 0 }
  else c

def configure (c : SpCell) (d : Dedicated) : SpCell :=
  restartMonitoring (startLogging (activateBwps c d) d) d

theorem monitoring_follows_first_active (c : SpCell) (d : Dedicated) (b : Nat)
    (h : d.firstActiveDownlinkBwp = some b) : monitoringBwp (activateBwps c d) = b := by
  unfold activateBwps monitoringBwp
  cases hs : d.scgDeactivated <;> simp [h]

theorem deactivated_scg_keeps_active_bwp (c : SpCell) (d : Dedicated)
    (h : d.scgDeactivated = true) : (activateBwps c d).downlinkBwp = c.downlinkBwp := by
  unfold activateBwps
  cases d.firstActiveDownlinkBwp <;> simp [h]

/-! ## Examples -/

#guard monitoringBwp (configure {} { firstActiveDownlinkBwp := some 2 }) = 2
#guard (configure { t310 := true, n310 := 4 } {}).n310 = 4
#guard (configure { n310 := 4 } { reconfiguresRlmSignal := true }).n310 = 0

end FiveGLean.TS38331.SpCellActivation
