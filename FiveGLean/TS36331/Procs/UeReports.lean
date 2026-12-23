/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.UeAssistance
import FiveGLean.TS36331.Procs.Logging

/-!
# TS 36.331 clauses 5.6.5, 5.6.9, 5.6.10, 5.6.19 and 5.6.23: UE initiated
reports

UE information responses (timing and discarding of stored reports), in-device
coexistence indication, the parts of UE assistance information that
`FiveGLean/TS36331/UeAssistance.lean` does not cover, application layer
measurement reports and the PUR configuration request.
-/

namespace FiveGLean.TS36331.Procs.UeReports

open FiveGLean.TS36331.UeAssistance

/-! ## UE information (5.6.5) -/

/-- E-UTRAN requests UE information only after security activation. -/
@[req "REQ-36331-5.6.5.2-001"]
def mayRequestUeInformation (connected securityActivated : Bool) : Bool :=
  connected && securityActivated

/-- A connection establishment failure as stored. -/
structure ConnEstFail (α : Type) where
  failedAt : Nat
  contents : α

/-- The report: the stored contents, with the time since the failure. -/
@[req "REQ-36331-5.6.5.3-013" "REQ-36331-5.6.5.3-014"]
def connEstFailReport {α : Type} (stored : ConnEstFail α) (now : Nat) : Nat × α :=
  (now - stored.failedAt, stored.contents)

/-- `maxCellHistory`. -/
def maxCellHistory : Nat := 16

/-- The mobility history report: the stored entries and one for the current
cell with the time spent in it, the oldest entry leaving a full report. -/
@[req "REQ-36331-5.6.5.3-024" "REQ-36331-5.6.5.3-025"]
def mobilityHistoryReport (entries : List (Nat × Nat)) (currentCell entered now : Nat) :
    List (Nat × Nat) :=
  Logging.addEntry maxCellHistory entries (currentCell, now - entered)

theorem mobilityHistoryReport_bounded (l : List (Nat × Nat)) (c e n : Nat) :
    (mobilityHistoryReport l c e n).length ≤ maxCellHistory :=
  Logging.addEntry_bounded _ _ _

theorem mobilityHistoryReport_has_current (l : List (Nat × Nat)) (c e n : Nat) :
    (mobilityHistoryReport l c e n).getLast? = some (c, n - e) :=
  Logging.addEntry_keeps_new _ (by decide) _ _

/-- The reports the UE keeps until the network has them. -/
structure Stored where
  idle : Option (List Nat) := none
  idleExtended : Option (List Nat) := none
  idleNr : Option (List Nat) := none
  anr : Option (List Nat) := none
  /-- Reports of `VarRA-Report` of TS 38.331. -/
  randomAccess : List Nat := []
  deriving Repr, DecidableEq

/-- The idle mode results of a response, and the NR RA reports it lists. -/
structure Response where
  idle : Option (List Nat) := none
  idleExtended : Option (List Nat) := none
  idleNr : Option (List Nat) := none
  randomAccess : List Nat := []
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.5.3-026" "REQ-36331-5.6.5.3-027" "REQ-36331-5.6.5.3-028"]
def respond (idleRequested : Bool) (raRequested : Bool) (s : Stored) : Response :=
  { idle := if idleRequested then s.idle else none
    idleExtended := if idleRequested then s.idleExtended else none
    idleNr := if idleRequested then s.idleNr else none
    randomAccess := if raRequested then s.randomAccess else [] }

/-- When lower layers confirm the delivery, the reported data is discarded. -/
@[req "REQ-36331-5.6.5.3-029" "REQ-36331-5.6.5.3-036" "REQ-36331-5.6.5.3-039"]
def onDelivery (confirmed anrReported : Bool) (sent : Response) (s : Stored) : Stored :=
  if !confirmed then s
  else
    let idleSent := sent.idle.isSome || sent.idleExtended.isSome || sent.idleNr.isSome
    { idle := if idleSent then none else s.idle
      idleExtended := if idleSent then none else s.idleExtended
      idleNr := if idleSent then none else s.idleNr
      anr := if anrReported then none else s.anr
      randomAccess := s.randomAccess.filter fun r => !sent.randomAccess.contains r }

theorem nothing_lost_before_delivery (a : Bool) (r : Response) (s : Stored) :
    onDelivery false a r s = s := rfl

/-- Once any idle mode result has been delivered, whether E-UTRA, extended or
NR, the whole idle measurement report is discarded. -/
theorem delivered_idle_report_discarded (a : Bool) (r : Response) (s : Stored)
    (h : r.idle.isSome = true ∨ r.idleExtended.isSome = true ∨ r.idleNr.isSome = true) :
    (onDelivery true a r s).idle = none ∧ (onDelivery true a r s).idleExtended = none ∧
      (onDelivery true a r s).idleNr = none := by
  have hs : (r.idle.isSome || r.idleExtended.isSome || r.idleNr.isSome) = true := by
    rcases h with h | h | h <;> simp [h]
  simp only [onDelivery, Bool.not_true, Bool.false_eq_true, ite_false, hs, ite_true, and_self]

theorem delivered_reports_are_not_resent (idle : Bool) (s : Stored) :
    ∀ x ∈ (respond idle true s).randomAccess,
      x ∉ (onDelivery true false (respond idle true s) s).randomAccess := by
  intro x hx
  simp only [onDelivery, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_filter,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  exact fun h => h.2 hx

/-- The flight path report lists the waypoints, with the arrival times when
requested and known. -/
@[req "REQ-36331-5.6.5.3-030" "REQ-36331-5.6.5.3-031"]
def flightPathReport (includeTimeStamp : Bool) (waypoints : List (Nat × Option Nat)) :
    List (Nat × Option Nat) :=
  waypoints.map fun w => (w.1, if includeTimeStamp then w.2 else none)

/-! ## In-device coexistence indication (5.6.9) -/

/-- The TDM assistance information: DRX parameters or a subframe pattern. -/
inductive Tdm where
  | drx (cycle offset active : Nat)
  | subframePatterns (patterns : List Nat)
  deriving Repr, DecidableEq

/-- What the UE knows about its in-device coexistence problems. -/
structure Problems where
  /-- Affected E-UTRA carriers with a measurement object, with the
  interference direction. -/
  carriers : List (Nat × Nat) := []
  tdm : Option Tdm := none
  victimSystem : Option Nat := none
  /-- The victim is WLAN or Bluetooth. -/
  victimWlanOrBt : Bool := false
  ulCaCombinations : List (List Nat) := []
  hardwareSharing : Option Nat := none
  mrdcDirection : Option Nat := none
  mrdcCombinations : List (List Nat) := []
  deriving Repr, DecidableEq

/-- What the UE is configured to report. -/
structure IdcConfig where
  ulCa : Bool := false
  mrdc : Bool := false
  hardwareSharing : Bool := false
  deriving Repr, DecidableEq

/-- The `InDeviceCoexIndication` message: all of the assistance information,
for the configured parts. The UL CA combinations are mandatory for a WLAN or
Bluetooth victim; `optional` says whether the UE adds them otherwise. -/
@[req "REQ-36331-5.6.9.3-001" "REQ-36331-5.6.9.3-002" "REQ-36331-5.6.9.3-006"
  "REQ-36331-5.6.9.3-009"]
def idcMessage (c : IdcConfig) (optional : Bool) (p : Problems) : Problems :=
  { p with
    victimSystem := if c.ulCa || c.mrdc then p.victimSystem else none
    ulCaCombinations :=
      if c.ulCa && (p.victimWlanOrBt || optional) then p.ulCaCombinations else []
    hardwareSharing := if c.hardwareSharing then p.hardwareSharing else none
    mrdcDirection := if c.mrdc then p.mrdcDirection else none
    mrdcCombinations :=
      if c.mrdc && (p.victimWlanOrBt || optional) then p.mrdcCombinations else [] }

@[req "REQ-36331-5.6.9.3-007" "REQ-36331-5.6.9.3-008"]
theorem ulCa_combinations_mandatory_for_wlan_bt (c : IdcConfig) (o : Bool) (p : Problems)
    (hc : c.ulCa = true) (hv : p.victimWlanOrBt = true) :
    (idcMessage c o p).ulCaCombinations = p.ulCaCombinations := by
  simp [idcMessage, hc, hv]

@[req "REQ-36331-5.6.9.3-010" "REQ-36331-5.6.9.3-011" "REQ-36331-5.6.9.3-012"
  "REQ-36331-5.6.9.3-013"]
theorem mrdc_information (c : IdcConfig) (o : Bool) (p : Problems) (hc : c.mrdc = true)
    (hv : p.victimWlanOrBt = true) :
    (idcMessage c o p).victimSystem = p.victimSystem ∧
      (idcMessage c o p).mrdcDirection = p.mrdcDirection ∧
      (idcMessage c o p).mrdcCombinations = p.mrdcCombinations := by
  simp [idcMessage, hc, hv]

/-- The TDM information: DRX assistance when the UE has it, the subframe
patterns otherwise. -/
@[req "REQ-36331-5.6.9.3-003" "REQ-36331-5.6.9.3-004"]
def tdmAssistance (drx : Option (Nat × Nat × Nat)) (patterns : Option (List Nat)) : Option Tdm :=
  match drx with
  | some (c, o, a) => some (.drx c o a)
  | none => patterns.map .subframePatterns

/-- TDM information about the SCG uses the MCG as timing reference. -/
@[req "REQ-36331-5.6.9.3-005"]
def tdmTimingReference (aboutScg : Bool) (scgTiming mcgTiming : Nat) : Nat :=
  if aboutScg then mcgTiming else scgTiming

/-- Whether to send: the first time when there is a problem, afterwards when the
information differs from the last message. -/
@[req "REQ-36331-5.6.9.2-001" "REQ-36331-5.6.9.2-002" "REQ-36331-5.6.9.2-003"
  "REQ-36331-5.6.9.2-004"]
def idcDue (last : Option Problems) (current : Problems) : Bool :=
  match last with
  | none => current != {}
  | some m => current != m

/-- Send when due: the new record of what was last sent, and the message
submitted to lower layers. -/
@[req "REQ-36331-5.6.9.3-014"]
def idcStep (last : Option Problems) (current : Problems) : Option Problems × Option Problems :=
  if idcDue last current then (some current, some current) else (last, none)

theorem idc_not_repeated (p : Problems) (last : Option Problems) :
    (idcStep (idcStep last p).1 p).2 = none := by
  have d : idcDue (some p) p = false := by simp [idcDue]
  by_cases h : idcDue last p = true
  · simp [idcStep, h, d]
  · have h' : idcDue last p = false := by simpa using h
    simp [idcStep, h']

/-! ## UE assistance information (5.6.10) -/

/-- Before any indication, E-UTRAN may take it that the UE does not prefer a
power saving configuration. -/
@[req "REQ-36331-5.6.10.1-001"]
def assumedPowerSaving (lastIndication : Option Bool) : Bool := lastIndication.getD false

/-- A capable UE may initiate the procedure on being configured and on a
change. -/
@[req "REQ-36331-5.6.10.2-001" "REQ-36331-5.6.10.2-002" "REQ-36331-5.6.10.2-003"
  "REQ-36331-5.6.10.2-004"]
def mayInitiate (capable connected justConfigured changed : Bool) : Bool :=
  capable && connected && (justConfigured || changed)

/-- Being configured is enough to initiate, also for the NR SCG deactivation
preference. -/
@[req "REQ-36331-5.6.10.2-006"]
theorem mayInitiate_on_configuration (changed : Bool) :
    mayInitiate true true true changed = true := by
  simp [mayInitiate]

/-- Overheating: once configured, on detecting overheating or its end. -/
@[req "REQ-36331-5.6.10.2-005"]
def mayReportOverheating (capable connected configured stateChanged : Bool) : Bool :=
  capable && connected && configured && stateChanged

/-- In EN-DC with a deactivated SCG, uplink data for a DRB without MCG RLC
bearer obliges the UE to initiate the procedure, when it had none before. -/
@[req "REQ-36331-5.6.10.2-007" "REQ-36331-5.6.10.2-022"]
def sendsForUplinkData (scgDeactivated dataWithoutMcgBearer hadScgData : Bool) : Bool :=
  scgDeactivated && dataWithoutMcgBearer && !hadScgData

/-- The radio link monitoring events `early-out-of-sync` (T314) and
`early-in-sync` (T315), each with its prohibit timer. -/
structure Rlm where
  t343 : Bool := false
  t344 : Bool := false
  deriving Repr, DecidableEq

inductive RlmEvent where
  | earlyOutOfSync
  | earlyInSync
  deriving Repr, DecidableEq

/-- An expiry is reported when the prohibit timer of its event is not running,
and starts it. -/
@[req "REQ-36331-5.6.10.2-014" "REQ-36331-5.6.10.2-015"]
def onRlmEvent (s : Rlm) : RlmEvent → Rlm × Bool
  | .earlyOutOfSync => if s.t343 then (s, false) else ({ s with t343 := true }, true)
  | .earlyInSync => if s.t344 then (s, false) else ({ s with t344 := true }, true)

theorem rlm_event_not_repeated (s : Rlm) (e : RlmEvent) :
    (onRlmEvent (onRlmEvent s e).1 e).2 = false := by
  rcases s with ⟨a, b⟩
  cases e <;> cases a <;> cases b <;> rfl

/-- The fields of `UEAssistanceInformation`. -/
inductive Field where
  | powerPrefIndication (lowPower : Bool)
  | trafficPatternSl
  | trafficPatternUl
  | bwPreference (preferred : Nat)
  | delayBudgetType1 (value : Int)
  | delayBudgetType2 (value : Int)
  | rlmReport (event : RlmEvent)
  | excessRepMpdcch (value : Nat)
  | scgDeactivationPreference (preferred : Bool)
  | uplinkData
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.10.3-001"]
def powerContents (configured prefersLowPower : Bool) : List Field :=
  if configured then [.powerPrefIndication prefersLowPower] else []

@[req "REQ-36331-5.6.10.3-004"]
def spsContents (configured slTraffic ulTraffic : Bool) : List Field :=
  if configured then
    (if slTraffic then [.trafficPatternSl] else []) ++
      (if ulTraffic then [.trafficPatternUl] else [])
  else []

@[req "REQ-36331-5.6.10.3-007" "REQ-36331-5.6.10.3-008"]
def bandwidthContents (preferred : Nat) : List Field := [.bwPreference preferred]

/-- A preference on the DRX cycle length is type 1, on coverage enhancement
type 2. -/
@[req "REQ-36331-5.6.10.3-009"]
def delayBudgetContents (configured : Bool) (drxAdjustment coverageChange : Option Int) :
    List Field :=
  if !configured then []
  else match drxAdjustment, coverageChange with
    | some v, _ => [.delayBudgetType1 v]
    | none, some v => [.delayBudgetType2 v]
    | none, none => []

@[req "REQ-36331-5.6.10.3-012"]
def rlmContents (configured t314Expired t315Expired : Bool) (excessRep : Option Nat) :
    List Field :=
  if !configured then []
  else (if t314Expired then [.rlmReport .earlyOutOfSync] else []) ++
    (if t315Expired then [.rlmReport .earlyInSync] else []) ++
    (excessRep.map fun v => [.excessRepMpdcch v]).getD []

@[req "REQ-36331-5.6.10.3-031" "REQ-36331-5.6.10.3-032"]
def scgContents (configured prefersDeactivation sendsUplinkData : Bool) : List Field :=
  (if configured then [.scgDeactivationPreference prefersDeactivation] else []) ++
    (if sendsUplinkData then [.uplinkData] else [])

/-- The reduced values of an overheating preference. -/
structure Overheating where
  categories : Option (Nat × Nat) := none
  maxCcs : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- While overheating the UE states what it wants reduced; afterwards it states
nothing. -/
@[req "REQ-36331-5.6.10.3-016"]
def overheatingContents (overheating : Bool) (wanted : Overheating) : Overheating :=
  if overheating then wanted else {}

/-- The nested extension containers of `UEAssistanceInformation` that are
present. -/
structure Containers where
  v1450 : Bool
  v1530 : Bool
  v1610 : Bool
  /-- `OverheatingAssistance-v1710` in its container. -/
  v1710 : Bool
  deriving Repr, DecidableEq

/-- A container is included only when it or a container nested in it carries
something: `inN` says that `vN` has contents of its own. -/
@[req "REQ-36331-5.6.10.3-028" "REQ-36331-5.6.10.3-029" "REQ-36331-5.6.10.3-030"]
def containers (in1450 in1530 in1610 overheatingScg fr22Scg : Bool) : Containers :=
  let c1610 := in1610 || overheatingScg
  let c1530 := in1530 || c1610
  ⟨in1450 || c1530, c1530, c1610, fr22Scg⟩

/-- Once the overheating preference for the SCG is gone, nothing is included for
its sake. -/
theorem containers_without_scg_preference (a : Bool) :
    containers a false false false false = ⟨a, false, false, false⟩ := by
  cases a <;> rfl

/-! ## Application layer measurement report (5.6.19) -/

/-- The report of the upper layers, sent on SRB4 when application layer
measurements and SRB4 are configured. -/
@[req "REQ-36331-5.6.19.2-001" "REQ-36331-5.6.19.2-002" "REQ-36331-5.6.19.2-003"
  "REQ-36331-5.6.19.2-004"]
def appLayerReport {α : Type} (measConfigured srb4Configured : Bool) (received : Option (α × Nat)) :
    Option (α × Nat × String) :=
  if measConfigured && srb4Configured then received.map fun (c, t) => (c, t, "SRB4") else none

@[req "REQ-36331-5.6.19.2-005"]
theorem appLayerReport_on_srb4 {α : Type} (m s : Bool) (r : Option (α × Nat))
    (x : α × Nat × String) (h : appLayerReport m s r = some x) : x.2.2 = "SRB4" := by
  unfold appLayerReport at h
  split at h
  · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · cases h

/-! ## PUR configuration request (5.6.23) -/

/-- What broadcasts allow PUR, for the core network the UE is connected to. -/
structure PurBroadcast where
  cpEpc : Bool := false
  upEpc : Bool := false
  cp5gc : Bool := false
  up5gc : Bool := false
  deriving Repr, DecidableEq

/-- The UE may request PUR when the system information allows it for its core
network and transport, and its data fits the largest TBS of its category. -/
@[req "REQ-36331-5.6.23.2-001" "REQ-36331-5.6.23.2-002"]
def mayRequestPur (b : PurBroadcast) (fiveGc userPlane : Bool) (macPduBits maxTbs : Nat) : Bool :=
  (match fiveGc, userPlane with
    | false, false => b.cpEpc
    | false, true => b.upEpc
    | true, false => b.cp5gc
    | true, true => b.up5gc) && macPduBits ≤ maxTbs

/-- The contents of `PURConfigurationRequest`. -/
inductive PurRequest where
  | setup (occasions periodicityAndOffset tbs : Nat)
  | release
  deriving Repr, DecidableEq

/-- An interested UE asks for the occasions, periodicity and TBS it wants; a UE
no longer interested asks for release. -/
@[req "REQ-36331-5.6.23.3-002" "REQ-36331-5.6.23.3-003" "REQ-36331-5.6.23.3-004"
  "REQ-36331-5.6.23.3-005"]
def purRequest (interested : Bool) (occasions periodicity tbs : Nat) : PurRequest :=
  if interested then .setup occasions periodicity tbs else .release

/-- Initiating the procedure submits the request to lower layers. -/
@[req "REQ-36331-5.6.23.2-003" "REQ-36331-5.6.23.2-004" "REQ-36331-5.6.23.3-001"
  "REQ-36331-5.6.23.3-006"]
def initiatePur (interested : Bool) (occasions periodicity tbs : Nat) : List PurRequest :=
  [purRequest interested occasions periodicity tbs]

end FiveGLean.TS36331.Procs.UeReports
