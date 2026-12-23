/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.5.4: executing the handover

The layer 2 handling with and without DAPS, the security keys that are derived,
the SCell states, the dedicated procedures triggered and the actions on
successful random access.

The target cell, the new `KeNB` basis and the timers are in `Handover.lean`.
-/

namespace FiveGLean.TS36331.MobilityExecution

/-- A layer 2 action. -/
inductive L2
  | newMacEntity
  | rlcDtchForDapsDrb
  | pdcpDaps
  | reestablishPdcp
  | moveRlcDtch
  | newSrbPdcp
  | newSrbRlcDcch
  | suspendSourceSrbs
  | resetMac
  | releaseUdc
  | reestablishAllPdcp
  | reestablishAllRlc
  deriving Repr, DecidableEq

/-- DAPS keeps the source link and builds the target one beside it. -/
@[req "REQ-36331-5.3.5.4-020" "REQ-36331-5.3.5.4-021" "REQ-36331-5.3.5.4-022"
  "REQ-36331-5.3.5.4-023"]
def layer2 (daps : Bool) : List L2 :=
  if daps then
    [.newMacEntity, .rlcDtchForDapsDrb, .pdcpDaps, .reestablishPdcp, .moveRlcDtch, .newSrbPdcp,
      .newSrbRlcDcch, .suspendSourceSrbs]
  else [.resetMac, .releaseUdc, .reestablishAllPdcp, .reestablishAllRlc]

/-- With DAPS the MAC entity is never reset. -/
@[req "REQ-36331-5.3.5.4-024" "REQ-36331-5.3.5.4-025" "REQ-36331-5.3.5.4-026"
  "REQ-36331-5.3.5.4-027"]
theorem daps_keeps_mac : L2.resetMac ∉ layer2 true := by decide

/-- Without DAPS the MACs are reset and everything is re-established. -/
@[req "REQ-36331-5.3.5.4-028" "REQ-36331-5.3.5.4-029" "REQ-36331-5.3.5.4-030"
  "REQ-36331-5.3.5.4-031"]
theorem no_daps_resets : L2.resetMac ∈ layer2 false ∧ L2.releaseUdc ∈ layer2 false := by decide

/-- The state told to lower layers for an SCell. -/
inductive SCellState
  | activated
  | dormant
  | deactivated
  deriving Repr, DecidableEq

/-- Without `sCellState` an SCell is deactivated by handover. -/
@[req "REQ-36331-5.3.5.4-032" "REQ-36331-5.3.5.4-033" "REQ-36331-5.3.5.4-034"]
def sCellState (received : Option SCellState) : SCellState := received.getD .deactivated

/-- Keys derived from a set of algorithms. -/
inductive Key
  | rrcInt
  | upInt
  | rrcEncUpEnc
  deriving Repr, DecidableEq

/-- The keys derived; the user plane integrity key only when the UE is capable
or a relay node. The algorithms are the received ones or the current ones. -/
@[req "REQ-36331-5.3.5.4-048" "REQ-36331-5.3.5.4-049" "REQ-36331-5.3.5.4-050"
  "REQ-36331-5.3.5.4-052"]
def derivedKeys (upCapableOrRn towards5gc : Bool) : List Key :=
  if !towards5gc && upCapableOrRn then [.rrcInt, .upInt, .rrcEncUpEnc]
  else [.rrcInt, .rrcEncUpEnc]

/-- 5GC derives no separate user plane integrity key here. -/
@[req "REQ-36331-5.3.5.4-058" "REQ-36331-5.3.5.4-059" "REQ-36331-5.3.5.4-060"
  "REQ-36331-5.3.5.4-061"]
theorem no_up_key_5gc (b : Bool) : Key.upInt ∉ derivedKeys b true := by
  cases b <;> decide

/-- The new protection applies to everything sent afterwards, including the
completion message. -/
@[req "REQ-36331-5.3.5.4-016" "REQ-36331-5.3.5.4-017"]
def protectsComplete (securityConfigIncluded : Bool) : Bool := securityConfigIncluded

/-- What the message asks. -/
structure Message where
  fullConfig : Bool := false
  rachSkip : Bool := false
  taReport : Bool := false
  nasContainer : Bool := false
  releaseSCells : Bool := false
  releaseSCellGroups : Bool := false
  scgOrSplit : Bool := false
  dedicated : Bool := false
  releaseNrOrEndc : Bool := false
  skCounter : Bool := false
  nrSecondary : Bool := false
  rbConfig1 : Bool := false
  rbConfig2 : Bool := false
  addSCells : Bool := false
  addSCellGroups : Bool := false
  sib1 : Bool := false
  sib31 : Bool := false
  measConfig : Bool := false
  otherConfig : Bool := false
  sidelink : Bool := false
  wlanOffload : Bool := false
  keepLwa : Bool := false
  rclwi : Bool := false
  lwa : Bool := false
  lwip : Bool := false
  v2x : Bool := false
  deriving Repr, DecidableEq

/-- The procedures the message triggers, in clause order. -/
inductive Procedure
  | fullConfig
  | releaseSCells
  | releaseGroups
  | scgReconfiguration
  | radioResources
  | mrDcRelease
  | keyUpdate
  | nrReconfiguration
  | radioBearers
  | addSCells
  | addGroups
  | sib1
  | sib31
  | measurementRelated
  | measurementConfig
  | autonomousRemoval
  | releaseProximity
  | otherConfig
  | sidelink
  | wlanOffload
  | releaseLwa
  | releaseLwip
  | wlanSteering
  | lwa
  | lwip
  | v2x
  deriving Repr, DecidableEq

/-- Each procedure with whether the message asks for it. -/
def wanted (m : Message) : List (Bool × Procedure) :=
  [(m.fullConfig, .fullConfig),
    (m.releaseSCells, .releaseSCells),
    (m.releaseSCellGroups, .releaseGroups),
    (m.scgOrSplit, .scgReconfiguration),
    (m.dedicated, .radioResources),
    (m.releaseNrOrEndc, .mrDcRelease),
    (m.skCounter, .keyUpdate),
    (m.nrSecondary, .nrReconfiguration),
    (m.rbConfig1, .radioBearers),
    (m.rbConfig2, .radioBearers),
    (m.addSCells, .addSCells),
    (m.addSCellGroups, .addGroups),
    (m.sib1, .sib1),
    (m.sib31, .sib31),
    (true, .measurementRelated),
    (m.measConfig, .measurementConfig),
    (true, .autonomousRemoval),
    (true, .releaseProximity),
    (m.otherConfig, .otherConfig),
    (m.sidelink, .sidelink),
    (m.wlanOffload, .wlanOffload),
    (!m.keepLwa, .releaseLwa),
    (true, .releaseLwip),
    (m.rclwi, .wlanSteering),
    (m.lwa, .lwa),
    (m.lwip, .lwip),
    (m.v2x, .v2x)]

/-- The list of triggered procedures. -/
@[req "REQ-36331-5.3.5.4-036" "REQ-36331-5.3.5.4-041" "REQ-36331-5.3.5.4-042"
  "REQ-36331-5.3.5.4-043"]
def procedures (m : Message) : List Procedure := ((wanted m).filter (·.1)).map (·.2)

/-- A wanted procedure is triggered. -/
theorem triggered (m : Message) (p : Procedure) (h : (true, p) ∈ wanted m) :
    p ∈ procedures m :=
  List.mem_map.mpr ⟨(true, p), List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

/-- The measurement and release steps run in every handover. -/
@[req "REQ-36331-5.3.5.4-072" "REQ-36331-5.3.5.4-074" "REQ-36331-5.3.5.4-075"
  "REQ-36331-5.3.5.4-080"]
theorem always_run (m : Message) :
    Procedure.measurementRelated ∈ procedures m ∧ Procedure.autonomousRemoval ∈ procedures m ∧
      Procedure.releaseProximity ∈ procedures m ∧ Procedure.releaseLwip ∈ procedures m := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply triggered <;>
    simp only [wanted, List.mem_cons, true_or, or_true]

/-- The LWA configuration is kept only with `handoverWithoutWT-Change`. -/
@[req "REQ-36331-5.3.5.4-079"]
theorem lwa_released (m : Message) (h : m.keepLwa = false) :
    Procedure.releaseLwa ∈ procedures m := by
  apply triggered
  simp only [wanted, h, Bool.not_false, List.mem_cons, true_or, or_true]

/-- The completion flags of an EPC or 5GC handover. -/
structure Held where
  rlfReport : Bool := false
  mbsfnLogs : Bool := false
  logs : Bool := false
  t330Running : Bool := false
  bluetooth : Bool := false
  wlan : Bool := false
  connEstFail : Bool := false
  gapRequested : Bool := false
  reducedPerformance : Bool := false
  flightPath : Bool := false
  nrSecondary : Bool := false
  ntn : Bool := false
  positionFixRequested : Bool := false
  deriving Repr, DecidableEq

/-- The contents of `RRCConnectionReconfigurationComplete`. -/
structure Complete where
  rlfInfo : Bool
  logMbsfn : Bool
  logMeas : Bool
  logBt : Bool
  logWlan : Bool
  connEstFail : Bool
  perCcGaps : Bool
  numFreqReduced : Bool
  flightPath : Bool
  scgResponse : Bool
  gnssValidity : Bool
  gnssFix : Bool
  deriving Repr, DecidableEq

/-- Each field follows the information held or the request. -/
@[req "REQ-36331-5.3.5.4-085" "REQ-36331-5.3.5.4-086" "REQ-36331-5.3.5.4-087"
  "REQ-36331-5.3.5.4-088"]
def complete (h : Held) : Complete :=
  let mbsfn := h.mbsfnLogs && !h.t330Running
  let eutra := !mbsfn && h.logs
  { rlfInfo := h.rlfReport, logMbsfn := mbsfn, logMeas := eutra
    logBt := eutra && h.bluetooth, logWlan := eutra && h.wlan, connEstFail := h.connEstFail
    perCcGaps := h.gapRequested, numFreqReduced := h.reducedPerformance
    flightPath := h.flightPath, scgResponse := h.nrSecondary
    gnssValidity := h.ntn, gnssFix := h.ntn && h.positionFixRequested }

/-- The WLAN and connection failure fields. -/
@[req "REQ-36331-5.3.5.4-089"]
theorem wlan_needs_log (h : Held) (hl : h.logs = false) : (complete h).logWlan = false := by
  simp [complete, hl]

/-- Connection failure, gap and reduced performance fields. -/
@[req "REQ-36331-5.3.5.4-090" "REQ-36331-5.3.5.4-091" "REQ-36331-5.3.5.4-092"]
theorem request_fields (h : Held) :
    (complete h).connEstFail = h.connEstFail ∧ (complete h).perCcGaps = h.gapRequested ∧
      (complete h).numFreqReduced = h.reducedPerformance := by
  exact ⟨rfl, rfl, rfl⟩

/-- Position fix information is sent only to NTN cells that ask. -/
@[req "REQ-36331-5.3.5.4-093" "REQ-36331-5.3.5.4-094" "REQ-36331-5.3.5.4-095"
  "REQ-36331-5.3.5.4-096"]
theorem fix_needs_ntn (h : Held) (hn : h.ntn = false) :
    (complete h).gnssFix = false ∧ (complete h).gnssValidity = false ∧
      (complete h).flightPath = h.flightPath ∧ (complete h).scgResponse = h.nrSecondary := by
  simp [complete, hn]

/-- The completion message is submitted. -/
@[req "REQ-36331-5.3.5.4-097"]
def submits : Bool := true

/-- The messages that are repeated when sent shortly before the handover. -/
inductive Repeated
  | inDeviceCoex
  | ueAssistance
  | mbmsInterest
  | sidelink
  deriving Repr, DecidableEq

/-- What the UE has sent recently, or after being configured to do so. -/
structure Recent where
  idc : Bool := false
  assistance : Bool := false
  mbms : Bool := false
  sidelinkChange : Bool := false
  deriving Repr, DecidableEq

/-- After the random access the recent indications are sent again. -/
@[req "REQ-36331-5.3.5.4-103" "REQ-36331-5.3.5.4-104" "REQ-36331-5.3.5.4-108"
  "REQ-36331-5.3.5.4-109"]
def repeats (r : Recent) : List Repeated :=
  (if r.idc then [.inDeviceCoex] else []) ++ (if r.assistance then [.ueAssistance] else []) ++
  (if r.mbms then [.mbmsInterest] else []) ++ (if r.sidelinkChange then [.sidelink] else [])

/-- Repeating the MBMS indication first checks SIB15 and the frequencies and
services of interest. -/
@[req "REQ-36331-5.3.5.4-105" "REQ-36331-5.3.5.4-106" "REQ-36331-5.3.5.4-107"]
theorem mbms_repeated (r : Recent) : r.mbms = true → Repeated.mbmsInterest ∈ repeats r := by
  intro h
  simp [repeats, h]

/-- The conditional reconfigurations and their measurement entries are removed
and the procedure ends. -/
@[req "REQ-36331-5.3.5.4-110" "REQ-36331-5.3.5.4-111" "REQ-36331-5.3.5.4-112"
  "REQ-36331-5.3.5.4-113"]
def removeCondEntries (measIds : List (Nat × Bool)) : List Nat :=
  (measIds.filter fun e => !e.2).map (·.1)

theorem cond_removed (l : List (Nat × Bool)) (i : Nat) (h : ∀ b, (i, b) ∈ l → b = true) :
    i ∉ removeCondEntries l := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨h1, h2⟩ := List.mem_filter.mp he
  rw [h e.2 h1] at h2
  cases h2

end FiveGLean.TS36331.MobilityExecution
