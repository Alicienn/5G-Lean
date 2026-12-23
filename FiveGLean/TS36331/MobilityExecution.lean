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
  | rlcDtchForDapsDrb (drb : Nat)
  | pdcpDaps (drb : Nat)
  | reestablishPdcp (drb : Nat)
  /-- Re-establish the RLC entity and associate it and the DTCH with the target
  PCell. -/
  | reestablishRlcAndMoveToTarget (drb : Nat)
  | newSrbPdcp (srb : Nat)
  | newSrbRlcDcch (srb : Nat)
  | suspendSourceSrbs
  /-- Reset the MCG MAC and, if configured, the SCG MAC. -/
  | resetMcgAndScgMac
  | releaseUdc
  | reestablishAllPdcp
  | reestablishAllRlc

/-- A DRB and whether `daps-HO` is configured for it. -/
structure Drb where
  id : Nat
  daps : Bool

/-- Is DAPS configured for any DRB? -/
def anyDaps (drbs : List Drb) : Bool := drbs.any (·.daps)

/-- One DRB in a DAPS handover: a DAPS DRB gets a new RLC entity and DTCH and a
DAPS PDCP, another one re-establishes and moves. -/
@[req "REQ-36331-5.3.5.4-021" "REQ-36331-5.3.5.4-022" "REQ-36331-5.3.5.4-023"
  "REQ-36331-5.3.5.4-024"]
def dapsDrb (d : Drb) : List L2 :=
  if d.daps then [.rlcDtchForDapsDrb d.id, .pdcpDaps d.id]
  else [.reestablishPdcp d.id, .reestablishRlcAndMoveToTarget d.id]

/-- With a DAPS DRB a second MAC entity is established for the target. -/
@[req "REQ-36331-5.3.5.4-020"]
def dapsDrbs (drbs : List Drb) : List L2 :=
  if anyDaps drbs then .newMacEntity :: drbs.flatMap dapsDrb else []

/-- With DAPS each SRB gets target entities and the source SRBs are suspended. -/
@[req "REQ-36331-5.3.5.4-025" "REQ-36331-5.3.5.4-026" "REQ-36331-5.3.5.4-027"]
def dapsSrbs (drbs : List Drb) (srbs : List Nat) : List L2 :=
  if anyDaps drbs then
    (srbs.flatMap fun s => [.newSrbPdcp s, .newSrbRlcDcch s]) ++ [.suspendSourceSrbs]
  else []

/-- Without DAPS the lower layers are reset and re-established. -/
@[req "REQ-36331-5.3.5.4-028" "REQ-36331-5.3.5.4-029" "REQ-36331-5.3.5.4-030"
  "REQ-36331-5.3.5.4-031"]
def noDaps (drbs : List Drb) : List L2 :=
  if anyDaps drbs then [] else [.resetMcgAndScgMac, .releaseUdc, .reestablishAllPdcp, .reestablishAllRlc]

def layer2 (drbs : List Drb) (srbs : List Nat) : List L2 :=
  dapsDrbs drbs ++ dapsSrbs drbs srbs ++ noDaps drbs

/-- With DAPS the MAC entity is never reset. -/
theorem daps_keeps_mac (drbs : List Drb) (srbs : List Nat) (h : anyDaps drbs = true) :
    L2.resetMcgAndScgMac ∉ layer2 drbs srbs := by
  simp only [layer2, dapsDrbs, dapsSrbs, noDaps, h, ite_true, List.append_nil, List.mem_append,
    List.mem_cons, List.mem_flatMap, reduceCtorEq, false_or, not_or]
  refine ⟨?_, ?_, List.not_mem_nil⟩
  · rintro ⟨d, _, hd⟩
    cases hdaps : d.daps <;> simp [dapsDrb, hdaps] at hd
  · rintro ⟨s, _, hs⟩
    simp at hs

/-- Without DAPS the MACs are reset and UDC released. -/
theorem no_daps_resets (drbs : List Drb) (srbs : List Nat) (h : anyDaps drbs = false) :
    L2.resetMcgAndScgMac ∈ layer2 drbs srbs ∧ L2.releaseUdc ∈ layer2 drbs srbs := by
  simp [layer2, dapsDrbs, dapsSrbs, noDaps, h]

/-- The state told to lower layers for an SCell. -/
inductive SCellState
  | activated
  | dormant
  | deactivated
  deriving Repr, DecidableEq

/-- Without `sCellState` an SCell is deactivated by handover. -/
@[req "REQ-36331-5.3.5.4-032" "REQ-36331-5.3.5.4-033" "REQ-36331-5.3.5.4-034"]
def sCellState (received : Option SCellState) : SCellState := received.getD .deactivated

/-- A derived key with the algorithm it is associated with. -/
inductive Key
  | rrcInt (algorithm : Nat)
  | upInt (algorithm : Nat)
  | rrcEncUpEnc (algorithm : Nat)

/-- The keys derived with `securityConfigHO` (EPC) or its `-v1530` version (5GC),
from the received algorithms (integrity, ciphering) or else the current ones;
the user plane integrity key only with EPC, when the UE is capable or a relay
node. -/
@[req "REQ-36331-5.3.5.4-048" "REQ-36331-5.3.5.4-049" "REQ-36331-5.3.5.4-050"
  "REQ-36331-5.3.5.4-052"]
def derivedKeys (upCapableOrRn towards5gc : Bool) (current : Nat × Nat)
    (received : Option (Nat × Nat)) : List Key :=
  let alg := received.getD current
  if !towards5gc && upCapableOrRn then [.rrcInt alg.1, .upInt alg.1, .rrcEncUpEnc alg.2]
  else [.rrcInt alg.1, .rrcEncUpEnc alg.2]

/-- 5GC derives no separate user plane integrity key here. -/
theorem no_up_key_5gc (b : Bool) (c : Nat × Nat) (r : Option (Nat × Nat)) (a : Nat) :
    Key.upInt a ∉ derivedKeys b true c r := by
  simp [derivedKeys]

/-- What the message asks. -/
structure Message where
  fullConfig : Bool := false
  rachSkip : Bool := false
  taReport : Bool := false
  nasContainer : Bool := false
  releaseSCells : Bool := false
  releaseSCellGroups : Bool := false
  scgConfiguration : Bool := false
  /-- The current configuration has a split DRB. -/
  splitDrb : Bool := false
  drbToAddMod : Bool := false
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
    (m.scgConfiguration || m.splitDrb && m.dedicated && m.drbToAddMod, .scgReconfiguration),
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
  rplmn : Nat := 0
  rlfReport : Bool := false
  /-- `plmn-IdentityList` of `VarRLF-Report`. -/
  rlfPlmns : List Nat := []
  mbsfnLogs : Bool := false
  logs : Bool := false
  /-- `plmn-IdentityList` of `VarLogMeasReport`. -/
  logPlmns : List Nat := []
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

/-- Each field follows the information held or the request. -/
@[req "REQ-36331-5.3.5.4-085" "REQ-36331-5.3.5.4-086" "REQ-36331-5.3.5.4-087"
  "REQ-36331-5.3.5.4-088"]
def complete (h : Held) : Complete :=
  let mbsfn := h.mbsfnLogs && h.logPlmns.contains h.rplmn && !h.t330Running
  let eutra := !mbsfn && h.logs && h.logPlmns.contains h.rplmn
  { rlfInfo := h.rlfReport && h.rlfPlmns.contains h.rplmn, logMbsfn := mbsfn, logMeas := eutra
    logBt := eutra && h.bluetooth, logWlan := eutra && h.wlan, connEstFail := h.connEstFail
    perCcGaps := h.gapRequested, numFreqReduced := h.reducedPerformance
    flightPath := h.flightPath, scgResponse := h.nrSecondary
    gnssValidity := h.ntn, gnssFix := h.ntn && h.positionFixRequested }

/-- The WLAN and connection failure fields. -/
theorem wlan_needs_log (h : Held) (hl : h.logs = false) : (complete h).logWlan = false := by
  simp [complete, hl]

/-- Connection failure, gap and reduced performance fields. -/
theorem request_fields (h : Held) :
    (complete h).connEstFail = h.connEstFail ∧ (complete h).perCcGaps = h.gapRequested ∧
      (complete h).numFreqReduced = h.reducedPerformance := by
  exact ⟨rfl, rfl, rfl⟩

/-- Position fix information is sent only to NTN cells that ask. -/
theorem fix_needs_ntn (h : Held) (hn : h.ntn = false) :
    (complete h).gnssFix = false ∧ (complete h).gnssValidity = false ∧
      (complete h).flightPath = h.flightPath ∧ (complete h).scgResponse = h.nrSecondary := by
  simp [complete, hn]

/-- The messages that are repeated when sent shortly before the handover. -/
inductive Repeated
  | inDeviceCoex
  | ueAssistance
  | ensureSib15
  | mbmsFrequencies
  | mbmsServices
  | mbmsInterest
  | sidelink

/-- When a message was last sent. -/
structure Sent where
  /-- During the last second before the reconfiguration. -/
  lastSecond : Bool := false
  /-- Since the UE was configured to send it. -/
  sinceConfigured : Bool := false

/-- Sent in the last second, or, for a conditional reconfiguration, since
configured. -/
def Sent.due (conditional : Bool) (s : Sent) : Bool :=
  s.lastSecond || conditional && s.sinceConfigured

/-- What the UE has sent and what it is configured for. -/
structure Recent where
  /-- MAC completed the random access procedure, or received the PDCCH
  transmission to the C-RNTI with `rach-Skip`. -/
  raDone : Bool := false
  conditional : Bool := false
  idcConfigured : Bool := false
  idc : Sent := {}
  /-- Power preference, overheating, SPS, delay budget or bandwidth preference
  assistance is configured. -/
  assistanceConfigured : Bool := false
  assistance : Sent := {}
  /-- The PCell broadcasts SIB15 or `mbms-ROM-ServiceIndication`. -/
  mbmsBroadcast : Bool := false
  mbmsReception : Bool := false
  mbms : Sent := {}
  /-- The target PCell broadcasts SIB18, SIB19 or SIB21. -/
  sib18 : Bool := false
  sib19 : Bool := false
  sib21 : Bool := false
  /-- A change of sidelink communication, discovery or V2X parameters relevant
  in the target was sent in the last second. -/
  commChange : Bool := false
  discChange : Bool := false
  v2xChange : Bool := false
  sidelinkSinceConfigured : Bool := false

/-- After the random access the recent indications are sent again. -/
@[req "REQ-36331-5.3.5.4-103" "REQ-36331-5.3.5.4-104" "REQ-36331-5.3.5.4-109"]
def repeats (r : Recent) : List Repeated :=
  if !r.raDone then [] else
  (if r.idcConfigured && r.idc.due r.conditional then [.inDeviceCoex] else []) ++
  (if r.assistanceConfigured && r.assistance.due r.conditional then [.ueAssistance] else []) ++
  (if r.sib18 && r.commChange || r.sib19 && r.discChange || r.sib21 && r.v2xChange ||
      r.conditional && (r.sib18 || r.sib19 || r.sib21) && r.sidelinkSinceConfigured
    then [.sidelink] else [])

/-- The MBMS indication is repeated after SIB15, the frequencies and the services
of interest are checked. -/
@[req "REQ-36331-5.3.5.4-105" "REQ-36331-5.3.5.4-106" "REQ-36331-5.3.5.4-107"
  "REQ-36331-5.3.5.4-108"]
def mbmsRepeat (r : Recent) : List Repeated :=
  if r.raDone && r.mbmsBroadcast && (r.mbms.lastSecond ||
      r.conditional && r.mbmsReception && r.mbms.sinceConfigured) then
    [.ensureSib15, .mbmsFrequencies, .mbmsServices, .mbmsInterest]
  else []

/-- A measurement identity of `VarMeasConfig`. -/
structure MeasEntry where
  measId : Nat
  reportConfigId : Nat
  measObjectId : Nat
  /-- Its report configuration is `condReconfigurationTriggerEUTRA`. -/
  condTrigger : Bool

structure VarMeas where
  entries : List MeasEntry
  reportConfigs : List Nat
  measObjects : List Nat
  /-- `VarConditionalReconfiguration`. -/
  condEntries : List Nat

/-- After the random access (`raDone`) the conditional reconfigurations and their
measurement entries are removed; a measurement object goes when no remaining
identity uses it. -/
@[req "REQ-36331-5.3.5.4-110" "REQ-36331-5.3.5.4-111" "REQ-36331-5.3.5.4-112"
  "REQ-36331-5.3.5.4-113"]
def removeCondEntries (raDone : Bool) (v : VarMeas) : VarMeas :=
  if !raDone then v else
  let removed := v.entries.filter (·.condTrigger)
  let kept := v.entries.filter (!·.condTrigger)
  { entries := kept
    reportConfigs := v.reportConfigs.filter fun r => !removed.any (·.reportConfigId == r)
    measObjects := v.measObjects.filter fun o =>
      !(removed.any (·.measObjectId == o) && !kept.any (·.measObjectId == o))
    condEntries := [] }

/-- No measurement identity of a conditional reconfiguration remains. -/
theorem cond_removed (v : VarMeas) (e : MeasEntry)
    (h : e ∈ (removeCondEntries true v).entries) :
    e.condTrigger = false := by
  simp [removeCondEntries] at h
  exact h.2

end FiveGLean.TS36331.MobilityExecution
