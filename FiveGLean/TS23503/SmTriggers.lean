/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clause 6.1.3.5: Policy Control Request Triggers relevant for the SMF

The triggers of the stage 2 table, with their reporting condition, and the values of
`PolicyControlRequestTrigger` (TS 29.512 clause 5.6.3.6) that carry them on N7. The list of
stage 3 values was taken from the converted text of TS 29.512.
-/

namespace FiveGLean.TS23503.Sm

open FiveGLean.Spec

/-- The triggers of the table in clause 6.1.3.5 that apply to 5GS. -/
inductive Trigger where
  | plmnChange | resourceModification | accessTypeChange | epsFallback | servingCellChange
  | servingAreaChange | servingCnNodeChange | praPresenceChange | outOfCredit
  | reallocationOfCredit | enforcedRuleRequest | ueIpChange | ueMacChange
  | chargingCorrelation | usageReport | appStart | appStop | accessNetworkInfo
  | creditSessionFailure | psDataOffChange | sessionAmbrChange | defaultQosChange
  | ruleRemoval | resourceAllocationSuccess | gfbrGuarantee | ueResumed | dnAuthProfile
  | bridgeInfo | qosMonitoring | ddnFailure | dddStatus | qosConstraints | satelliteCategory
  | nwdafInfo | pcfBindingInfo | batOffset | connectionCapabilities | uePolicyViaEps
  | hrSboIndication | sliceReplacement | l4sSupport | qosMonitoringSupport | ueReachability
  | non3GppDeviceId
  deriving DecidableEq, Repr

/-- Every trigger. -/
def Trigger.all : List Trigger :=
  [.plmnChange, .resourceModification, .accessTypeChange, .epsFallback, .servingCellChange,
   .servingAreaChange, .servingCnNodeChange, .praPresenceChange, .outOfCredit,
   .reallocationOfCredit, .enforcedRuleRequest, .ueIpChange, .ueMacChange,
   .chargingCorrelation, .usageReport, .appStart, .appStop, .accessNetworkInfo,
   .creditSessionFailure, .psDataOffChange, .sessionAmbrChange, .defaultQosChange,
   .ruleRemoval, .resourceAllocationSuccess, .gfbrGuarantee, .ueResumed, .dnAuthProfile,
   .bridgeInfo, .qosMonitoring, .ddnFailure, .dddStatus, .qosConstraints, .satelliteCategory,
   .nwdafInfo, .pcfBindingInfo, .batOffset, .connectionCapabilities, .uePolicyViaEps,
   .hrSboIndication, .sliceReplacement, .l4sSupport, .qosMonitoringSupport, .ueReachability,
   .non3GppDeviceId]

theorem Trigger.mem_all (t : Trigger) : t ∈ Trigger.all := by
  cases t <;> simp [Trigger.all]

/-- Whether the SMF reports the event without the PCF asking. -/
@[req "REQ-23503-6.1.3.5-001"]
def Trigger.always : Trigger → Bool
  | .resourceModification | .ueIpChange | .psDataOffChange | .sessionAmbrChange
  | .defaultQosChange | .ruleRemoval | .dnAuthProfile | .qosConstraints | .pcfBindingInfo
  | .connectionCapabilities | .uePolicyViaEps | .non3GppDeviceId => true
  | _ => false

/-- The stage 3 values of TS 29.512 that carry a trigger. The removal of a PCC rule has no
value of its own: it is carried by the rule reports, which the SMF always sends. -/
def Trigger.wire : Trigger → Option String
  | .plmnChange => some "PLMN_CH"
  | .resourceModification => some "RES_MO_RE"
  | .accessTypeChange => some "AC_TY_CH"
  | .epsFallback => some "EPS_FALLBACK"
  | .servingCellChange => some "SCELL_CH"
  | .servingAreaChange => some "SAREA_CH"
  | .servingCnNodeChange => some "SCNN_CH"
  | .praPresenceChange => some "PRA_CH"
  | .outOfCredit => some "NO_CREDIT"
  | .reallocationOfCredit => some "REALLO_OF_CREDIT"
  | .enforcedRuleRequest => some "RE_TIMEOUT"
  | .ueIpChange => some "UE_IP_CH"
  | .ueMacChange => some "UE_MAC_CH"
  | .chargingCorrelation => some "AN_CH_COR"
  | .usageReport => some "US_RE"
  | .appStart => some "APP_STA"
  | .appStop => some "APP_STO"
  | .accessNetworkInfo => some "AN_INFO"
  | .creditSessionFailure => some "CM_SES_FAIL"
  | .psDataOffChange => some "PS_DA_OFF"
  | .sessionAmbrChange => some "SE_AMBR_CH"
  | .defaultQosChange => some "DEF_QOS_CH"
  | .ruleRemoval => none
  | .resourceAllocationSuccess => some "SUCC_RES_ALLO"
  | .gfbrGuarantee => some "QOS_NOTIF"
  | .ueResumed => some "UE_STATUS_RESUME"
  | .dnAuthProfile => some "AUTH_PROF_CH"
  | .bridgeInfo => some "TSN_BRIDGE_INFO"
  | .qosMonitoring => some "QOS_MONITORING"
  | .ddnFailure => some "DDN_FAILURE"
  | .dddStatus => some "DDN_DELIVERY_STATUS"
  | .qosConstraints => some "VPLMN_QOS_CH"
  | .satelliteCategory => some "SAT_CATEGORY_CHG"
  | .nwdafInfo => some "NWDAF_DATA_CHG"
  | .pcfBindingInfo => some "PCF_UE_NOTIF_IND"
  | .batOffset => some "BAT_OFFSET_INFO"
  | .connectionCapabilities => some "URSP_ENFORCEMENT_INFO"
  | .uePolicyViaEps => some "UE_POL_CONT_IND"
  | .hrSboIndication => some "HR_SBO_IND_CHG"
  | .sliceReplacement => some "NET_SLICE_REPL"
  | .l4sSupport => some "L4S_SUPP"
  | .qosMonitoringSupport => some "QOS_MON_CAP_REPO"
  | .ueReachability => some "UE_REACH_STATUS_CH"
  | .non3GppDeviceId => some "N3G_DEV_INFO"

/-- Only the removal of a rule lacks a stage 3 trigger value, and it is always reported. -/
theorem wire_none_iff (t : Trigger) : t.wire = none ↔ t = .ruleRemoval := by
  cases t <;> simp [Trigger.wire]

/-- Two different triggers never share a stage 3 value. -/
theorem wire_injective {a b : Trigger} (h : a.wire = b.wire) : a = b := by
  have key : ∀ t ∈ Trigger.all, ∀ u ∈ Trigger.all, t.wire = u.wire → t = u := by decide
  exact key a (Trigger.mem_all a) b (Trigger.mem_all b) h

/-- The SMF interacts with the PCF for an event when the trigger is one it always reports or
one the PCF subscribed to. -/
def reports (subscribed : List Trigger) (t : Trigger) : Bool :=
  t.always || subscribed.contains t

theorem reports_always (s : List Trigger) (t : Trigger) (h : t.always = true) :
    reports s t = true := by
  simp [reports, h]

theorem reports_unsubscribed (t : Trigger) (h : t.always = false) : reports [] t = false := by
  simp [reports, h]

/-! ## Conditions of particular triggers -/

/-- New 5GS bridge or router information: the fields it may carry, with the MTU sizes of a
deterministic network. -/
@[req "REQ-23503-6.1.3.5-002" "REQ-23503-6.1.3.5-044" "REQ-23503-6.1.3.5-045"]
structure BridgeInfo where
  nodeId : Nat
  residenceTime : Option Nat := none
  port : Option (Nat × String) := none
  mtuIpv4 : Option Nat := none
  mtuIpv6 : Option Nat := none
  pmic : Option (List Nat) := none
  umic : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- The SMF reports the information when it determines it or it changes. -/
def bridgeReport (armed : Bool) (old new : Option BridgeInfo) : Option BridgeInfo :=
  if armed && old != new then new else none

theorem bridgeReport_unchanged (a : Bool) (i : Option BridgeInfo) :
    bridgeReport a i i = none := by
  simp [bridgeReport]

/-- With the EPS fallback trigger armed, the rejection of a QoS flow with 5QI 1 because of
EPS fallback is reported. -/
@[req "REQ-23503-6.1.3.5-003"]
def epsFallbackReport (armed rejectedForFallback : Bool) (fiveQi : Nat) : Bool :=
  armed && rejectedForFallback && fiveQi == 1

/-- The levels of detail of a location report, from coarse to fine. -/
inductive LocationLevel where
  | servingCnNode | servingArea | servingCell
  deriving DecidableEq, Repr

/-- Rank of a level. -/
def LocationLevel.rank : LocationLevel → Nat
  | .servingCnNode => 0
  | .servingArea => 1
  | .servingCell => 2

/-- The SMF subscribes to the AMF at the highest level of detail that credit authorization
or the PCF require. -/
@[req "REQ-23503-6.1.3.5-004" "REQ-23503-6.1.3.5-005"]
def amfLevel (credit pcf : Option LocationLevel) : Option LocationLevel :=
  match credit, pcf with
  | some a, some b => some (if a.rank ≤ b.rank then b else a)
  | a, b => a.or b

/-- A report more detailed than the PCF asked for does not make the SMF request rules. -/
@[req "REQ-23503-6.1.3.5-006"]
def requestsRules (pcf report : LocationLevel) (changed : LocationLevel → Bool) : Bool :=
  report.rank ≤ pcf.rank && changed pcf

theorem requestsRules_finer (p r : LocationLevel) (f) (h : p.rank < r.rank) :
    requestsRules p r f = false := by
  unfold requestsRules
  have : ¬ r.rank ≤ p.rank := by omega
  simp [this]

theorem amfLevel_covers (c p l : LocationLevel) (h : amfLevel (some c) (some p) = some l) :
    c.rank ≤ l.rank ∧ p.rank ≤ l.rank := by
  simp only [amfLevel, Option.some.injEq] at h
  subst h
  split <;> omega

/-- A UE initiated resource modification not tied to a QoS flow is reported: a change of the
guaranteed bit rate of a traffic aggregate, of its 5QI association or of the aggregate. -/
@[req "REQ-23503-6.1.3.5-007" "REQ-23503-6.1.3.5-008"]
inductive ResourceChange where
  | guaranteedBitRate (aggregate kbps : Nat)
  | associate5qi (aggregate fiveQi : Nat)
  | modifyAggregate (aggregate : Nat)
  deriving DecidableEq, Repr

/-- A request on a specific QoS flow is not of this kind. -/
def reportsResourceRequest (specificFlow : Option Nat) : Bool := specificFlow.isNone

/-- The enforced PCC rule request trigger: the SMF requests rules within the revalidation
time limit of the PDU Session policy. -/
@[req "REQ-23503-6.1.3.5-009" "REQ-23503-6.1.3.5-010"]
def revalidationDue (now limit : Nat) (requested : Bool) : Bool := !requested && limit ≤ now

/-- Allocation and release of UE IP addresses are both reported. -/
@[req "REQ-23503-6.1.3.5-011"]
def ipChanged (before after : List String) : Bool := before != after

/-- On an Ethernet session, a new MAC address or one inactive for the set period. -/
@[req "REQ-23503-6.1.3.5-012"]
def macEvent (known : List Nat) (seen : Option Nat) (idleFor period : Nat) : Bool :=
  match seen with
  | some m => !known.contains m
  | none => period ≤ idleFor

/-- The charging identifier is reported for rules installed with a request for it. -/
@[req "REQ-23503-6.1.3.5-013"]
def chargingIdFor (rules : List (Nat × Bool)) (assigned : Nat) : List (Nat × Nat) :=
  (rules.filter (·.2)).map fun r => (r.1, assigned)

/-- The PCF sets or removes a presence reporting area; the SMF then subscribes at the AMF
with an area of interest holding the identifiers and elements. -/
@[req "REQ-23503-6.1.3.5-016" "REQ-23503-6.1.3.5-017"]
def praSubscription (areas : List (Nat × List Nat)) (id : Nat) (elements : Option (List Nat)) :
    List (Nat × List Nat) :=
  match elements with
  | some e => (id, e) :: areas.filter (·.1 != id)
  | none => areas.filter (·.1 != id)

/-- Out of credit and reallocation of credit: the rules concerned and the termination action
applied. -/
@[req "REQ-23503-6.1.3.5-018" "REQ-23503-6.1.3.5-019"]
structure CreditReport where
  rules : List Nat
  terminationAction : String
  reallocated : Bool
  deriving DecidableEq, Repr

/-- Start or stop of a detected application. -/
structure AppReport where
  appId : String
  start : Bool
  filters : Option (List String) := none
  instanceId : Option Nat := none
  deriving DecidableEq, Repr

/-- The report of detection: nothing if a rule mutes it, or for unsolicited reporting always
nothing to mute. The filters are included if deducible, and then an instance identifier. -/
@[req "REQ-23503-6.1.3.5-020" "REQ-23503-6.1.3.5-021" "REQ-23503-6.1.3.5-022"]
def appReport (muted : Bool) (appId : String) (start : Bool) (filters : Option (List String))
    (instanceId : Nat) : Option AppReport :=
  if muted then none
  else some ⟨appId, start, filters, filters.map fun _ => instanceId⟩

theorem appReport_instance {m a s f i r} (h : appReport m a s f i = some r) :
    r.instanceId.isSome = r.filters.isSome := by
  unfold appReport at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    cases f <;> rfl

/-! ## Access network information -/

/-- The report parameters of a rule. -/
structure AnParameters where
  userLocation : Bool := false
  timeZone : Bool := false
  satelliteId : Bool := false
  deriving DecidableEq, Repr

/-- Whether any report was asked. -/
def AnParameters.requested (p : AnParameters) : Bool :=
  p.userLocation || p.timeZone || p.satelliteId

/-- What the SMF can report. -/
structure AnState where
  cell : Option Nat := none
  timeZone : Int := 0
  satellite : Option Nat := none
  plmn : Nat := 0
  deriving DecidableEq, Repr

/-- The access network information report. When the cell is not available the serving PLMN
identifier takes its place. -/
@[req "REQ-23503-6.1.3.5-023" "REQ-23503-6.1.3.5-025" "REQ-23503-6.1.3.5-028"]
structure AnReport where
  cell : Option Nat := none
  plmn : Option Nat := none
  timeZone : Option Int := none
  satellite : Option Nat := none
  deriving DecidableEq, Repr

/-- Fill the report from the parameters. -/
def anReport (p : AnParameters) (s : AnState) : AnReport :=
  { cell := if p.userLocation then s.cell else none,
    plmn := if p.userLocation && s.cell.isNone then some s.plmn else none,
    timeZone := if p.timeZone then some s.timeZone else none,
    satellite := if p.satelliteId then s.satellite else none }

theorem anReport_location (p : AnParameters) (s : AnState) (h : p.userLocation = true) :
    (anReport p s).cell.isSome ∨ (anReport p s).plmn.isSome := by
  unfold anReport
  cases hc : s.cell <;> simp [h]

/-- With the trigger set, the SMF checks after a rule is installed, modified or removed, or
the session ends; installing or removing a rule with report parameters starts a session
modification to get the current information. -/
@[req "REQ-23503-6.1.3.5-024" "REQ-23503-6.1.3.5-027"]
inductive AnEvent where
  | ruleInstalled (p : AnParameters) | ruleModified (p : AnParameters)
  | ruleRemoved (p : AnParameters) | sessionEnd | unsolicited
  deriving DecidableEq, Repr

/-- Whether the SMF starts a PDU Session modification to retrieve the information. -/
def retrieves (triggerSet : Bool) : AnEvent → Bool
  | .ruleInstalled p | .ruleModified p | .ruleRemoved p => triggerSet && p.requested
  | .sessionEnd => triggerSet
  | .unsolicited => false

/-- The SMF does not report later updates that no rule change preceded, unless the flow or
session was released. -/
@[req "REQ-23503-6.1.3.5-026"]
def mayReport (afterRuleChange released : Bool) : Bool := afterRuleChange || released

/-- A credit management session failure: the reason and the rules concerned. -/
@[req "REQ-23503-6.1.3.5-029"]
structure CreditFailure where
  reason : String
  rules : List Nat
  deriving DecidableEq, Repr

/-- The default QoS and the Session-AMBR: the value of the DN-AAA takes over the subscribed
one. -/
@[req "REQ-23503-6.1.3.5-030" "REQ-23503-6.1.3.5-031"]
def reportedSessionAmbr (dnAaa : Option (Nat × Nat)) (udm : Nat × Nat) : Nat × Nat :=
  dnAaa.getD udm

/-! ## Failures and resource allocation -/

/-- Why a rule failed. -/
structure Failure where
  reason : String
  unreachableMaxWait : Option Nat := none
  accessType : Option String := none
  deriving DecidableEq, Repr

/-- The SMF reports removed or failed rules; for temporary unreachability it may add the
maximum waiting time. -/
@[req "REQ-23503-6.1.3.5-032"]
def failureReport (rules : List Nat) (f : Failure) : List Nat × Failure := (rules, f)

/-- The PCF does not provide the same or updated rules before the maximum waiting time has
expired; in other failures it may. -/
@[req "REQ-23503-6.1.3.5-032" "REQ-23503-6.1.3.5-033"]
def mayReprovision (failedAt now : Nat) (f : Failure) : Bool :=
  match f.unreachableMaxWait with
  | some w => failedAt + w ≤ now
  | none => true

theorem mayReprovision_waits (t n w : Nat) (r : String) (a : Option String)
    (h : mayReprovision t n ⟨r, some w, a⟩ = true) : t + w ≤ n := by
  simpa [mayReprovision] using h

/-- Successful allocation is reported for rules the PCF marked, failure always; for a rule
with Redundant steering the failure carries the access type. -/
@[req "REQ-23503-6.1.3.5-034" "REQ-23503-6.1.3.5-035" "REQ-23503-6.1.3.5-036"]
def allocationReport (armed marked success redundant : Bool) (access : String) :
    Option (Bool × Option String) :=
  if success then (if armed && marked then some (true, none) else none)
  else some (false, if redundant then some access else none)

theorem allocationReport_failure (a m r : Bool) (acc : String) :
    (allocationReport a m false r acc).isSome = true := rfl

/-! ## GFBR, direction and alternative QoS -/

/-- A notification of the RAN that the GFBR can no longer, or can again, be guaranteed. -/
structure GfbrNotification where
  guaranteed : Bool
  direction : Option String := none
  alternativeSet : Option Nat := none
  lowestFails : Bool := false
  batOffset : Option (Int × Option Nat) := none
  deriving DecidableEq, Repr

/-- The SMF reports the notification for the rules bound to the flow that have QoS
notification control set, with any direction and alternative QoS information. -/
@[req "REQ-23503-6.1.3.5-037" "REQ-23503-6.1.3.5-038" "REQ-23503-6.1.3.5-039"]
def gfbrReport (armed : Bool) (boundRules : List (Nat × Bool)) (n : GfbrNotification) :
    Option (List Nat × GfbrNotification) :=
  if armed then some ((boundRules.filter (·.2)).map (·.1), n) else none

/-- The alternative QoS parameter set the SMF refers to, or the information that even the
lowest priority one cannot be fulfilled. -/
@[req "REQ-23503-6.1.3.5-040" "REQ-23503-6.1.3.5-041"]
inductive AlternativeQos where
  | set (index : Nat) | lowestUnfulfillable
  deriving DecidableEq, Repr

/-- Translate the RAN information. -/
def alternativeOf (n : GfbrNotification) : Option AlternativeQos :=
  if n.lowestFails then some .lowestUnfulfillable else n.alternativeSet.map .set

/-- The BAT offset and adjusted periodicity received in a GFBR notification are reported for
the rule bound to that flow. -/
@[req "REQ-23503-6.1.3.5-050"]
def batReport (armed : Bool) (n : GfbrNotification) : Option (Int × Option Nat) :=
  if armed then n.batOffset else none

/-! ## Further triggers -/

/-- In an interworking scenario the PCF may also subscribe, through the SMF, to the access
and mobility triggers of clause 6.1.2.5. A change of the DN authorization profile index
leads the SMF to get the rules and session policy; the report of QoS monitoring forwards
the report of the UPF. -/
@[req "REQ-23503-6.1.3.5-042" "REQ-23503-6.1.3.5-043" "REQ-23503-6.1.3.5-046"]
def onDnProfileChange (old new : Nat) : Option Nat := if old != new then some new else none

/-- A subscription or cancellation of DDN Failure or DDD Status notifications with a traffic
descriptor makes the SMF request policies. -/
@[req "REQ-23503-6.1.3.5-047"]
def ddnRequest (triggerSet : Bool) (hasDescriptor : Bool) : Bool := triggerSet && hasDescriptor

/-- QoS constraints of the visited network, and changes of NWDAF instance or analytics
identifiers, are reported. -/
@[req "REQ-23503-6.1.3.5-048" "REQ-23503-6.1.3.5-049"]
def listChanged (old new : List String) : Bool := old != new

/-- Connection capabilities from the UE are forwarded to the PCF. -/
@[req "REQ-23503-6.1.3.5-051"]
def forwardCapabilities (fromUe : Option (List String)) : Option (List String) := fromUe

/-- A UE Policy container received from the UE via EPS, or a delivery failure with its
reason. -/
@[req "REQ-23503-6.1.3.5-052"]
inductive UePolicyEvent where
  | received (container : List Nat) | failed (reason : String)
  deriving DecidableEq, Repr

/-- Network slice replacement is reported when the session and the policy association can be
kept. -/
@[req "REQ-23503-6.1.3.5-053"]
def sliceReport (retained : Bool) (initial alternative : Nat) : Option (Nat × Nat) :=
  if retained then some (initial, alternative) else none

/-- Whether ECN marking for L4S, or QoS monitoring, is possible: a change in either
direction is reported for the affected rules. -/
@[req "REQ-23503-6.1.3.5-054" "REQ-23503-6.1.3.5-055"]
def supportChange (armed : Bool) (rules : List Nat) (was now : Bool) :
    Option (List Nat × Bool) :=
  if armed && was != now then some (rules, now) else none

theorem supportChange_both (rs : List Nat) (b : Bool) :
    supportChange true rs b (!b) = some (rs, !b) := by
  cases b <;> rfl

/-- Once subscribed, every trigger of the table is reported. -/
theorem reports_subscribed (t : Trigger) : reports [t] t = true := by
  simp [reports]

end FiveGLean.TS23503.Sm
