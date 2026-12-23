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

/-- The clause of TS 36.331 that gives the default RLC and logical channel
configuration of an SRB: 9.2.1.1 for SRB1, 9.2.1.2 for SRB2. -/
inductive SrbDefaultClause
  | c9_2_1_1
  | c9_2_1_2
  deriving Repr, DecidableEq

/-- What is applied for one SRB. -/
inductive SrbApply
  /-- The specified configuration of clause 9.1.2. -/
  | specified9_1_2
  | rlcDefault (c : SrbDefaultClause)
  | logicalChannelDefault (c : SrbDefaultClause)
  deriving Repr, DecidableEq

/-- With `fullConfig` from E-UTRA, for each SRB of `srb-ToAddModList`: its
specified configuration and the default RLC and logical channel configurations
of the listed clause. -/
@[req "REQ-36331-5.4.2.3-005" "REQ-36331-5.4.2.3-006" "REQ-36331-5.4.2.3-007"]
def srbSetup (fullConfig fromEutra : Bool) (srbs : List Nat) : List (Nat × List SrbApply) :=
  if fullConfig && fromEutra then
    srbs.map fun i =>
      let c : SrbDefaultClause := if i = 1 then .c9_2_1_1 else .c9_2_1_2
      (i, [.specified9_1_2, .rlcDefault c, .logicalChannelDefault c])
  else []

/-- The target PCell and identity. -/
structure Target where
  freq : Nat
  pci : Nat
  crnti : Nat
  deriving Repr, DecidableEq

/-- From `mobilityControlInfo`. -/
@[req "REQ-36331-5.4.2.3-015" "REQ-36331-5.4.2.3-017"]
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

/-- SCell addition, measurement configuration, the removal of measurement
identities and the other configuration. -/
@[req "REQ-36331-5.4.2.3-041" "REQ-36331-5.4.2.3-042" "REQ-36331-5.4.2.3-043"
  "REQ-36331-5.4.2.3-044"]
def radioProcedures (a : Asks) : List Procedure :=
  (if a.sCellAdd then [.sCellAddition] else []) ++
  (if a.measConfig then [.measurementConfig] else []) ++ [.autonomousRemoval] ++
  (if a.otherConfig then [.otherConfig] else [])

/-- The WLAN related procedures. -/
@[req "REQ-36331-5.4.2.3-045" "REQ-36331-5.4.2.3-046" "REQ-36331-5.4.2.3-047"
  "REQ-36331-5.4.2.3-048"]
def wlanProcedures (a : Asks) : List Procedure :=
  (if a.wlanOffload then [.wlanOffload] else []) ++
  (if a.rclwi then [.wlanSteering] else []) ++
  (if a.lwa then [.lwa] else []) ++ (if a.lwip then [.lwip] else [])

/-- Build the list. -/
def procedures (a : Asks) : List Procedure := radioProcedures a ++ wlanProcedures a

/-- The removal of measurement identities runs in every handover. -/
theorem autonomous_always (a : Asks) : Procedure.autonomousRemoval ∈ procedures a := by
  simp [procedures, radioProcedures]

/-- What the UE holds for the complete message. -/
structure Held where
  rlfReport : Bool := false
  /-- The RPLMN is in the `plmn-IdentityList` of `VarRLF-Report`. -/
  rlfPlmnListed : Bool := false
  /-- The RPLMN is in the `plmn-IdentityList` of `VarLogMeasReport`. -/
  logPlmnListed : Bool := false
  /-- The RPLMN is the `plmn-Identity` of `VarConnEstFailReport`. -/
  cefSamePlmn : Bool := false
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

/-- The logged measurement indications. -/
structure LogFlags where
  logMbsfn : Bool
  logMeas : Bool
  logBt : Bool
  logWlan : Bool
  deriving Repr, DecidableEq

/-- Logged measurement indications of this PLMN: for MBSFN while T330 is
stopped, else for E-UTRA with their Bluetooth and WLAN parts. In order: MBSFN,
E-UTRA, Bluetooth, WLAN. -/
@[req "REQ-36331-5.4.2.3-050" "REQ-36331-5.4.2.3-051" "REQ-36331-5.4.2.3-052"
  "REQ-36331-5.4.2.3-053"]
def logFlags (h : Held) : LogFlags :=
  let mbsfn := h.mbsfnLogs && h.logPlmnListed && !h.t330Running
  let eutra := !mbsfn && h.logs && h.logPlmnListed
  { logMbsfn := mbsfn, logMeas := eutra, logBt := eutra && h.bluetooth
    logWlan := eutra && h.wlan }

/-- Availability indications: reports of this PLMN only. -/
@[req "REQ-36331-5.4.2.3-049" "REQ-36331-5.4.2.3-054"]
def flags (h : Held) : Flags :=
  let l := logFlags h
  ⟨h.rlfReport && h.rlfPlmnListed, l.logMbsfn, l.logMeas, l.logBt, l.logWlan,
    h.connEstFail && h.cefSamePlmn⟩

/-- At most one of the two logged measurement indications is present. -/
theorem one_log (h : Held) : ¬ ((flags h).logMbsfn = true ∧ (flags h).logMeas = true) := by
  intro ⟨a, b⟩
  change (h.mbsfnLogs && h.logPlmnListed && !h.t330Running) = true at a
  change (!(h.mbsfnLogs && h.logPlmnListed && !h.t330Running) && h.logs && h.logPlmnListed)
    = true at b
  rw [a] at b
  cases b

/-- Where T310, T311, N310 and N311 come from. -/
inductive RlfTimerSource
  | configured
  /-- The default values of clause 9.2.5. -/
  | default925
  deriving Repr, DecidableEq

/-- Without `rlf-TimersAndConstants` set to setup the 9.2.5 defaults apply to
T310, T311, N310 and N311. -/
@[req "REQ-36331-5.4.2.3-057"]
def rlfDefaults (rlfTimersSetup : Bool) : RlfTimerSource :=
  if rlfTimersSetup then .configured else .default925

end FiveGLean.TS36331.HandoverInSetup
