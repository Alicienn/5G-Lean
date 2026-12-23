/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.4.2.3: configuring the target cell and completing the
handover into E-UTRA

The default configurations applied, the target PCell, the order of the
procedures that the message triggers and the contents of the complete message.
The security and PDCP choices are in `HandoverIn.lean`.
-/

namespace FiveGLean.TS36331.HandoverInSetup

/-- What is applied to an SRB of the message. -/
structure SrbDefaults where
  specifiedConfig : Bool := true
  rlcDefault : Bool := true
  logicalChannelDefault : Bool := true
  deriving Repr, DecidableEq

/-- Every SRB of a full configuration gets the specified and default ones. -/
@[req "REQ-36331-5.4.2.3-005" "REQ-36331-5.4.2.3-006" "REQ-36331-5.4.2.3-007"]
def srbSetup (srbs : List Nat) : List (Nat × SrbDefaults) := srbs.map (·, {})

/-- The default lower layer configurations of the target cell. -/
inductive Default
  | physical
  | sps
  | mac
  deriving Repr, DecidableEq

/-- They are all applied, in this order. -/
@[req "REQ-36331-5.4.2.3-011" "REQ-36331-5.4.2.3-012" "REQ-36331-5.4.2.3-013"]
def defaults : List Default := [.physical, .sps, .mac]

/-- The target PCell and identity. -/
structure Target where
  freq : Nat
  pci : Nat
  crnti : Nat
  deriving Repr, DecidableEq

/-- From `mobilityControlInfo`. -/
@[req "REQ-36331-5.4.2.3-015" "REQ-36331-5.4.2.3-016" "REQ-36331-5.4.2.3-017"]
def target (currentFreq : Nat) (carrierFreq : Option Nat) (pci newUeId : Nat) : Target :=
  ⟨carrierFreq.getD currentFreq, pci, newUeId⟩

/-- Which dedicated procedures the message asks for. -/
structure Asks where
  wlanOffload : Bool := false
  rclwi : Bool := false
  lwa : Bool := false
  lwip : Bool := false
  otherConfig : Bool := false
  measConfig : Bool := false
  sCellAdd : Bool := false
  deriving Repr, DecidableEq

/-- The procedures run by the handover, in the order of the clause; autonomous
removal of measurement identities always runs. -/
inductive Procedure
  | sCellAddition
  | measurementConfig
  | autonomousRemoval
  | otherConfig
  | wlanOffload
  | wlanSteering
  | lwa
  | lwip
  deriving Repr, DecidableEq

/-- Build the list. -/
@[req "REQ-36331-5.4.2.3-041" "REQ-36331-5.4.2.3-042" "REQ-36331-5.4.2.3-043"
  "REQ-36331-5.4.2.3-044"]
def procedures (a : Asks) : List Procedure :=
  (if a.sCellAdd then [.sCellAddition] else []) ++
  (if a.measConfig then [.measurementConfig] else []) ++ [.autonomousRemoval] ++
  (if a.otherConfig then [.otherConfig] else []) ++
  (if a.wlanOffload then [.wlanOffload] else []) ++
  (if a.rclwi then [.wlanSteering] else []) ++
  (if a.lwa then [.lwa] else []) ++ (if a.lwip then [.lwip] else [])

/-- The removal of measurement identities runs in every handover. -/
@[req "REQ-36331-5.4.2.3-045" "REQ-36331-5.4.2.3-046" "REQ-36331-5.4.2.3-047"
  "REQ-36331-5.4.2.3-048"]
theorem autonomous_always (a : Asks) : Procedure.autonomousRemoval ∈ procedures a := by
  simp [procedures]

/-- What the UE holds for the complete message. -/
structure Held where
  rlfReport : Bool := false
  mbsfnLogs : Bool := false
  logs : Bool := false
  t330Running : Bool := false
  bluetooth : Bool := false
  wlan : Bool := false
  connEstFail : Bool := false
  deriving Repr, DecidableEq

/-- The availability flags. -/
structure Flags where
  rlfInfo : Bool
  logMbsfn : Bool
  logMeas : Bool
  logBt : Bool
  logWlan : Bool
  connEstFail : Bool
  deriving Repr, DecidableEq

/-- Logged measurements are indicated for MBSFN while T330 is stopped, else for
E-UTRA with their Bluetooth and WLAN parts. -/
@[req "REQ-36331-5.4.2.3-049" "REQ-36331-5.4.2.3-050" "REQ-36331-5.4.2.3-051"
  "REQ-36331-5.4.2.3-052"]
def flags (h : Held) : Flags :=
  let mbsfn := h.mbsfnLogs && !h.t330Running
  let eutra := !mbsfn && h.logs
  ⟨h.rlfReport, mbsfn, eutra, eutra && h.bluetooth, eutra && h.wlan, h.connEstFail⟩

/-- At most one of the two logged measurement indications is present. -/
@[req "REQ-36331-5.4.2.3-053" "REQ-36331-5.4.2.3-054"]
theorem one_log (h : Held) : ¬ ((flags h).logMbsfn = true ∧ (flags h).logMeas = true) := by
  intro ⟨a, b⟩
  change (h.mbsfnLogs && !h.t330Running) = true at a
  change (!(h.mbsfnLogs && !h.t330Running) && h.logs) = true at b
  rw [a] at b
  cases b

/-- Without `rlf-TimersAndConstants` set to setup the 9.2.5 defaults apply to
T310, T311, N310 and N311. -/
@[req "REQ-36331-5.4.2.3-057"]
def rlfDefaults (rlfTimersSetup : Bool) : Bool := !rlfTimersSetup

end FiveGLean.TS36331.HandoverInSetup
