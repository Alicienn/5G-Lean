/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.Authorization

/-!
# TS 29.565 clause 6.1.6: data model of the time synchronization exposure

The data types of Ntsctsf_TimeSynchronization with their presence conditions.
-/

namespace FiveGLean.TS29565

open FiveGLean.Spec
open FiveGLean.TS29500 (FeatureSet)
open FiveGLean.TS29571 (Supi Gpsi GroupId Dnn Snssai ClockQualityAcceptanceCriterion)

/-- `SubscribedEvent` (TS 29.522). -/
inductive SubsEvent where
  | availabilityForTimeSyncService
  deriving DecidableEq, Repr

/-- `NotificationMethod` (TS 29.508). -/
inductive NotifMethod where
  | onEventDetection
  | periodic
  | oneTime
  deriving DecidableEq, Repr

/-- `TimeSyncExposureSubsc` (clause 6.1.6.2.2). -/
structure SubscReq where
  supis : Option (List Supi) := none
  gpsis : Option (List Gpsi) := none
  anyUeInd : Option Bool := none
  interGrpId : Option GroupId := none
  exterGrpId : Option ExternalGroupId := none
  dnn : Option Dnn := none
  snssai : Option Snssai := none
  subscribedEvents : List SubsEvent := []
  eventFilters : List String := []
  notifMethod : Option NotifMethod := none
  maxReportNbr : Option Nat := none
  expiry : Option Time := none
  repPeriod : Option Nat := none
  subsNotifUri : Option String := none
  subsNotifId : Option String := none
  suppFeat : Option FeatureSet := none
  deriving DecidableEq, Repr

/-- The number of attributes that select the UEs. -/
def SubscReq.selectors (r : SubscReq) : Nat :=
  [r.supis.isSome, r.gpsis.isSome, r.anyUeInd.isSome, r.interGrpId.isSome,
    r.exterGrpId.isSome].count true

/-- The UEs are indicated by exactly one of the five attributes. -/
@[req "REQ-29565-5.2.2.2.2-003" "REQ-29565-5.2.2.2.2-004" "REQ-29565-5.2.2.2.2-005"
  "REQ-29565-5.2.2.2.2-006"]
def SubscReq.selectorOk (r : SubscReq) : Bool := r.selectors == 1

/-- The group selectors are mutually exclusive with the individual ones. -/
@[req "REQ-29565-5.2.2.2.2-007" "REQ-29565-5.2.2.2.2-008"]
def SubscReq.groupSelected (r : SubscReq) : Bool :=
  r.interGrpId.isSome || r.exterGrpId.isSome

/-- Subscribed events, notification URI, notification correlation identifier. -/
@[req "REQ-29565-5.2.2.2.2-009" "REQ-29565-5.2.2.2.2-010" "REQ-29565-5.2.2.2.2-011"]
def SubscReq.notificationOk (r : SubscReq) : Bool :=
  !r.subscribedEvents.isEmpty && r.subsNotifUri.isSome && r.subsNotifId.isSome

/-- DNN and S-NSSAI are mandatory. -/
@[req "REQ-29565-5.2.2.2.2-012" "REQ-29565-5.2.2.2.2-013"]
def SubscReq.sliceOk (r : SubscReq) : Bool := r.dnn.isSome && r.snssai.isSome

/-- The optional attributes, with their default when absent: the notification method is
"ON_EVENT_DETECTION". -/
@[req "REQ-29565-5.2.2.2.2-014" "REQ-29565-5.2.2.2.2-015" "REQ-29565-5.2.2.2.2-016"]
def SubscReq.method (r : SubscReq) : NotifMethod := r.notifMethod.getD .onEventDetection

/-- A report limit bounds the number of notifications; without one there is no limit. -/
@[req "REQ-29565-5.2.2.2.2-017"]
def SubscReq.mayReport (r : SubscReq) (sent : Nat) : Bool := r.maxReportNbr.all (sent < ·)

/-- A periodic subscription needs a report period. -/
@[req "REQ-29565-5.2.2.2.2-019"]
def SubscReq.periodOk (r : SubscReq) : Bool :=
  r.method != .periodic || r.repPeriod.isSome

/-- A valid subscription request. -/
def SubscReq.valid (r : SubscReq) : Bool :=
  r.selectorOk && r.notificationOk && r.sliceOk && r.periodOk

theorem SubscReq.valid_one_selector {r : SubscReq} (h : r.valid = true) : r.selectors = 1 := by
  simp only [SubscReq.valid, Bool.and_eq_true, SubscReq.selectorOk, beq_iff_eq] at h
  exact h.1.1.1

/-- A valid request cannot name both individual UEs and a group. -/
theorem SubscReq.valid_not_both {r : SubscReq} (h : r.valid = true) (hg : r.groupSelected = true) :
    r.supis = none ∧ r.gpsis = none := by
  have h1 := SubscReq.valid_one_selector h
  unfold SubscReq.selectors at h1
  unfold SubscReq.groupSelected at hg
  cases hs : r.supis <;> cases hp : r.gpsis <;> cases ha : r.anyUeInd <;>
    cases hi : r.interGrpId <;> cases he : r.exterGrpId <;> simp_all

/-- `anyUeInd` is true exactly when the request applies to all UEs. -/
@[req "REQ-29565-6.1.6.2.2-001" "REQ-29565-A.2-001"]
def anyUeIndOf (appliesToAllUes : Bool) : Bool := appliesToAllUes

/-- The expiry time returned by the TSCTSF: at most the requested one, at most the operator's
limit, and it may be set by operator policy when the consumer requests none. -/
@[req "REQ-29565-6.1.6.2.2-003" "REQ-29565-6.1.6.2.2-004" "REQ-29565-5.2.2.2.2-023"]
def selectExpiry (policy requested : Option Time) : Option Time :=
  match requested, policy with
  | some r, some p => some (min r p)
  | some r, none => some r
  | none, p => p

theorem selectExpiry_le {p : Option Time} {r e : Time}
    (h : selectExpiry p (some r) = some e) : e ≤ r := by
  cases p with
  | none => cases h; exact Nat.le_refl _
  | some p => cases h; exact Nat.min_le_left _ _

/-- After the expiry time the subscription is invalid and no notification is sent; without an
expiry time in the response the consumer associates none. -/
@[req "REQ-29565-6.1.6.2.2-002" "REQ-29565-6.1.6.2.2-005" "REQ-29565-5.2.2.2.2-018"]
def liveAt (expiry : Option Time) (now : Time) : Bool := expiry.all (now < ·)

theorem liveAt_none (now : Time) : liveAt none now = true := rfl

theorem not_liveAt_after {e now : Time} (h : e ≤ now) : liveAt (some e) now = false := by
  simp [liveAt, h]

/-- `suppFeat` is only present when the features have to be negotiated. -/
@[req "REQ-29565-6.1.6.2.2-006"]
def responseSuppFeat (requested : Option FeatureSet) (supported : FeatureSet) :
    Option FeatureSet :=
  requested.map fun f => TS29500.negotiate f supported

theorem responseSuppFeat_none (s : FeatureSet) : responseSuppFeat none s = none := rfl

/-! ## Capability report (clauses 6.1.6.2.3 to 6.1.6.2.6) -/

/-- `GmCapable` (TS 29.522). -/
inductive GmCapable where
  | gptp
  | ptp
  deriving DecidableEq, Repr

/-- `ReportedCapability`: the PTP capability of a DS-TT and the availability status. -/
structure ReportedCapability where
  instanceType : String
  pduSessionTerminated : Bool := false
  deriving DecidableEq, Repr

/-- `PtpCapabilitiesPerUe` (clause 6.1.6.2.6). -/
structure PtpCaps where
  supi : Option Supi := none
  gpsi : Option Gpsi := none
  ptpCaps : List ReportedCapability := []
  deriving DecidableEq, Repr

/-- `TimeSyncCapability` (clause 6.1.6.2.5). -/
structure Capability where
  upNodeId : Nat
  gmCapables : List GmCapable := []
  /-- Supported 5G clock quality (source of time of the 5GS). -/
  asTimeRes : Option String := none
  ptpCapForUes : List (Supi × PtpCaps) := []
  ptpCapForGpsis : List (Gpsi × PtpCaps) := []
  deriving DecidableEq, Repr

/-- At least one of `gmCapables` and `asTimeRes` is included, and each entry of the two maps
carries the identifier that is its key. -/
def Capability.valid (c : Capability) : Bool :=
  (!c.gmCapables.isEmpty || c.asTimeRes.isSome) &&
  c.ptpCapForUes.all (fun e => e.2.supi == some e.1 && e.2.gpsi == none) &&
  c.ptpCapForGpsis.all (fun e => e.2.gpsi == some e.1 && e.2.supi == none)

/-- `SubsEventNotification` (clause 6.1.6.2.4). -/
structure SubsEventNotification where
  event : SubsEvent
  timeSyncCapas : List Capability := []
  deriving DecidableEq, Repr

/-- The capabilities are provided for the availability event. -/
@[req "REQ-29565-6.1.6.2.4-001"]
def SubsEventNotification.valid (n : SubsEventNotification) : Bool :=
  n.event != .availabilityForTimeSyncService || !n.timeSyncCapas.isEmpty

/-- `TimeSyncExposureSubsNotif` (clause 6.1.6.2.3). -/
structure SubsNotif where
  subsNotifId : String
  eventNotifs : List SubsEventNotification
  deriving DecidableEq, Repr

/-! ## Configuration (clauses 6.1.6.2.9 to 6.1.6.2.12) -/

/-- `ConfigForPort` (clause 6.1.6.2.11). -/
structure ConfigForPort where
  supi : Option Supi := none
  gpsi : Option Gpsi := none
  n6Ind : Option Bool := none
  ptpEnable : Option Bool := none
  logSyncInter : Option Int := none
  logAnnouInter : Option Int := none
  deriving DecidableEq, Repr

/-- `n6Ind` with the value `false` is prohibited. -/
@[req "REQ-29565-6.1.6.2.11-001"]
def ConfigForPort.n6Ok (p : ConfigForPort) : Bool := p.n6Ind != some false

/-- Exactly one of `gpsi`, `n6Ind` and, with "TimeSyncExposureConfig_Corr", `supi` identifies the
port. -/
def ConfigForPort.valid (p : ConfigForPort) (corr : Bool) : Bool :=
  p.n6Ok && (corr || p.supi.isNone) &&
    [p.gpsi.isSome, p.n6Ind.isSome, p.supi.isSome].count true == 1

/-- `PtpInstance` (clause 6.1.6.2.10). -/
structure PtpInstance where
  instanceType : String
  protocol : String
  ptpProfile : String
  portConfigs : List ConfigForPort := []
  deriving DecidableEq, Repr

/-- `TimeSyncExposureConfig` (clause 6.1.6.2.9). -/
structure ConfigReq where
  upNodeId : Option Nat := none
  reqPtpIns : Option PtpInstance := none
  timeDom : Option Nat := none
  gmEnable : Option Bool := none
  gmPrio : Option Nat := none
  timeSyncErrBdgt : Option Nat := none
  tempValidity : Option TemporalValidity := none
  covReq : Option Area := none
  clkQltDetLvl : Option ClockDetail := none
  clkQltAcptCri : Option ClockQualityAcceptanceCriterion := none
  configNotifUri : Option String := none
  configNotifId : Option String := none
  deriving DecidableEq, Repr

/-- The default of `gmEnable` is false. -/
@[req "REQ-29565-6.1.6.2.9-001"]
def ConfigReq.grandmaster (c : ConfigReq) : Bool := c.gmEnable.getD false

/-- `gmPrio` may only be present when `gmEnable` is true. -/
@[req "REQ-29565-6.1.6.2.9-002"]
def ConfigReq.gmPrioOk (c : ConfigReq) : Bool := c.gmPrio.isNone || c.grandmaster

/-- For (g)PTP services the clock quality detail level, if provided, is "ACCEPT_INDICATION". -/
@[req "REQ-29565-6.1.6.2.9-003"]
def ConfigReq.detailOk (c : ConfigReq) : Bool := c.clkQltDetLvl.all (· == .acceptIndication)

/-- The acceptance criteria accompany the detail level. -/
@[req "REQ-29565-6.1.6.2.9-004"]
def ConfigReq.criteriaOk (c : ConfigReq) : Bool :=
  c.clkQltDetLvl.isNone || c.clkQltAcptCri.isSome

/-- `timeSyncErrBdgt` is at least 1 nanosecond. -/
def ConfigReq.budgetAtLeastOne (c : ConfigReq) : Bool := c.timeSyncErrBdgt.all (1 ≤ ·)

/-- The user plane node identifier and the requested PTP instance are mandatory. -/
@[req "REQ-29565-5.2.2.5.2-003" "REQ-29565-5.2.2.5.2-004" "REQ-29565-5.2.2.5.2-005"]
def ConfigReq.instanceOk (c : ConfigReq) : Bool := c.upNodeId.isSome && c.reqPtpIns.isSome

/-- The (g)PTP ports are identified by GPSI only, or also by SUPI with
"TimeSyncExposureConfig_Corr". -/
@[req "REQ-29565-5.2.2.5.2-006"]
def ConfigReq.portsOk (c : ConfigReq) (corr : Bool) : Bool :=
  c.reqPtpIns.all fun i => i.portConfigs.all (·.valid corr)

theorem portsOk_without_corr {c : ConfigReq} {i : PtpInstance} {p : ConfigForPort}
    (h : c.portsOk false = true) (hi : c.reqPtpIns = some i) (hp : p ∈ i.portConfigs) :
    p.supi = none := by
  simp only [ConfigReq.portsOk, hi, Option.all_some, List.all_eq_true] at h
  have := h p hp
  simp only [ConfigForPort.valid, Bool.false_or, Bool.and_eq_true] at this
  exact Option.isNone_iff_eq_none.mp this.1.2

/-- The time domain, the notification URI and the notification correlation identifier. -/
@[req "REQ-29565-5.2.2.5.2-007" "REQ-29565-5.2.2.5.2-008" "REQ-29565-5.2.2.5.2-009"]
def ConfigReq.notificationOk (c : ConfigReq) : Bool :=
  c.timeDom.isSome && c.configNotifUri.isSome && c.configNotifId.isSome

/-- The optional attributes that a request may carry, and their conditions. -/
@[req "REQ-29565-5.2.2.5.2-010" "REQ-29565-5.2.2.5.2-011" "REQ-29565-5.2.2.5.2-012"
  "REQ-29565-5.2.2.5.2-013"]
def ConfigReq.optionalOk (c : ConfigReq) : Bool :=
  c.gmPrioOk && c.budgetAtLeastOne

/-- A temporal validity condition has its start before its stop. -/
@[req "REQ-29565-5.2.2.5.2-014"]
def ConfigReq.validityOk (c : ConfigReq) : Bool :=
  c.tempValidity.all fun v => v.start.all fun a => v.stop.all (a < ·)

/-- A valid configuration request. -/
def ConfigReq.valid (c : ConfigReq) (corr : Bool) : Bool :=
  c.instanceOk && c.portsOk corr && c.notificationOk && c.optionalOk && c.validityOk &&
    c.detailOk && c.criteriaOk

/-- `StateOfDstt` (clause 6.1.6.2.12). -/
structure StateOfDstt where
  supi : Option Supi := none
  gpsi : Option Gpsi := none
  state : Bool
  clkQltAcceptable : Option Bool := none
  deriving DecidableEq, Repr

/-- `StateOfConfiguration` (clause 6.1.6.2.8). -/
structure StateOfConfiguration where
  stateNwtt : Option Bool := none
  clkQltNwttAcceptable : Option Bool := none
  stateOfDstts : List StateOfDstt := []
  deriving DecidableEq, Repr

/-- `TimeSyncExposureConfigNotif` (clause 6.1.6.2.7). -/
structure ConfigNotif where
  configNotifId : String
  stateOfConfig : StateOfConfiguration
  deriving DecidableEq, Repr

/-- The simple data types of the API. -/
@[req "REQ-29565-6.1.6.3.2-001"]
def timeSyncSimpleTypes : List String := []

end FiveGLean.TS29565
