/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.PccRules

/-!
# TS 29.512 clause 4.2.6.5: requests of information, usage monitoring,
presence reporting and reflective QoS
-/

namespace FiveGLean.TS29512

/-! ## Requested rule data (4.2.6.5.1, 4.2.6.5.2, 4.2.6.5.4, 4.2.6.5.5) -/

/-- A "RequestedRuleData" instance. -/
structure RequestedRuleData where
  reqData : List String
  refPccRuleIds : List String
  deriving DecidableEq, Repr

/-- A request of information: triggers to add and the requested data. -/
structure InfoRequestDecision where
  policyCtrlReqTriggers : List String
  lastReqRuleData : List RequestedRuleData
  deriving DecidableEq, Repr

/-- The trigger is added only when not yet set. -/
def requestWith (set : List String) (trigger data : String) (rules : List String) :
    InfoRequestDecision :=
  { policyCtrlReqTriggers := if set.contains trigger then [] else [trigger]
    lastReqRuleData := [{ reqData := [data], refPccRuleIds := rules }] }

/-- The access network charging identifier, asked for when unknown with
"AN_CH_COR" and "CH_ID". -/
@[req "REQ-29512-4.2.6.5.1-001" "REQ-29512-4.2.6.5.1-002" "REQ-29512-4.2.6.5.1-003"]
def requestChargingIdentifier (known : Bool) (set rules : List String) :
    Option InfoRequestDecision :=
  if known then none else some (requestWith set "AN_CH_COR" "CH_ID" rules)

/-- The identifier is known with "sessionChScope" true. -/
@[req "REQ-29512-4.2.6.5.1-004"]
def chargingIdKnown (ids : List AccNetChId) : Bool := ids.any (·.sessionChScope)

/-- With "RAN-NAS-Cause", the outcome of a removal is asked with "RES_RELEASE". -/
@[req "REQ-29512-4.2.6.5.2-001" "REQ-29512-4.2.6.5.2-002" "REQ-29512-4.2.6.5.2-003"]
def requestRemovalResult (f : Features) (set removed : List String) :
    Option InfoRequestDecision :=
  if f.has "RAN-NAS-Cause" then some (requestWith set "RES_RELEASE" "RES_RELEASE" removed)
  else none

/-- The successful resource allocation is asked with "SUCC_RES_ALLO". -/
@[req "REQ-29512-4.2.6.5.5-001" "REQ-29512-4.2.6.5.5-002" "REQ-29512-4.2.6.5.5-003"]
def requestAllocationConfirmation (set rules : List String) : InfoRequestDecision :=
  requestWith set "SUCC_RES_ALLO" "SUCC_RES_ALLO" rules

/-- The requested access network information. -/
structure AnInfoWanted where
  timeZone : Bool := false
  location : Bool := false
  satellite : Bool := false
  deriving DecidableEq, Repr

/-- With "NetLoc", "AN_INFO" and the wanted items for the rules, the satellite
identifier with "UeSatUeComm". -/
@[req "REQ-29512-4.2.6.5.4-001" "REQ-29512-4.2.6.5.4-002" "REQ-29512-4.2.6.5.4-003"]
def requestAccessInfo (f : Features) (set rules : List String) (w : AnInfoWanted) :
    Option InfoRequestDecision :=
  if f.has "NetLoc" then
    some
      { policyCtrlReqTriggers := if set.contains "AN_INFO" then [] else ["AN_INFO"]
        lastReqRuleData :=
          [{ reqData :=
               (if w.timeZone then ["MS_TIME_ZONE"] else []) ++
                 (if w.location then ["USER_LOC_INFO"] else []) ++
                 (if w.satellite && f.has "UeSatUeComm" then ["UE_SAT_INFO"] else [])
             refPccRuleIds := rules }] }
  else none

/-- Rules for preliminary or signalling information may use the default flow or
AF signalling QoS to avoid UE signalling, without "packetFilterUsage". -/
@[req "REQ-29512-4.2.6.5.4-004" "REQ-29512-4.2.6.5.4-005" "REQ-29512-4.2.6.5.4-006"
  "REQ-29512-4.2.6.5.4-007"]
def silentRule (qosId : String) (r : PccRuleData) : PccRuleData :=
  { r with refQosData := some qosId,
           flowInfos := r.flowInfos.map fun i => { i with packetFilterUsage := false } }

theorem silentRule_no_usage (q r) : ∀ i ∈ (silentRule q r).flowInfos,
    i.packetFilterUsage = false := by
  intro i hi
  simp only [silentRule, List.mem_map] at hi
  obtain ⟨_, _, rfl⟩ := hi
  rfl

/-! ## Usage monitoring control (4.2.6.5.3) -/

/-- Volume and time thresholds. -/
structure UsageThreshold where
  volume : Option Nat := none
  volumeUl : Option Nat := none
  volumeDl : Option Nat := none
  time : Option Nat := none
  deriving DecidableEq, Repr

/-- The volume thresholds are total only, uplink only, downlink only or uplink
and downlink. -/
@[req "REQ-29512-4.2.6.5.3.1-011" "REQ-29512-4.2.6.5.3.1-012" "REQ-29512-4.2.6.5.3.1-013"
  "REQ-29512-4.2.6.5.3.1-014"]
def UsageThreshold.valid (t : UsageThreshold) : Bool :=
  !t.volume.isSome || (t.volumeUl.isNone && t.volumeDl.isNone)

@[req "REQ-29512-4.2.6.5.3.1-015" "REQ-29512-4.2.6.5.3.1-016"]
theorem UsageThreshold.valid_both (u d time) :
    UsageThreshold.valid { volumeUl := some u, volumeDl := some d, time := time } = true := rfl

/-- A "UsageMonitoringData" instance. -/
structure UsageMonitoringData where
  umId : String
  threshold : UsageThreshold := {}
  monitoringTime : Option Nat := none
  nextThreshold : Option UsageThreshold := none
  inactivityTime : Option Nat := none
  exUsagePccRuleIds : List String := []
  deriving DecidableEq, Repr

/-- One monitoring key per single flow, set of flows or whole session, with
optional exclusions of the session level. -/
inductive MonitoringLevel where
  | session
  | flows (pccRuleIds : List String)
  deriving DecidableEq, Repr

/-- The rule references of an instance: from the session rule at session level,
from the PCC rules otherwise. -/
@[req "REQ-29512-4.2.6.5.3.1-002" "REQ-29512-4.2.6.5.3.1-027" "REQ-29512-4.2.6.5.3.1-028"
  "REQ-29512-4.2.6.5.3.1-029"]
def umReference (level : MonitoringLevel) : List String × Bool :=
  match level with
  | .session => ([], true)
  | .flows ids => (ids, false)

/-- The session level traffic without the excluded rules; removing an identifier
re-includes the flow. -/
@[req "REQ-29512-4.2.6.5.3.1-001" "REQ-29512-4.2.6.5.3.1-003" "REQ-29512-4.2.6.5.3.1-030"
  "REQ-29512-4.2.6.5.3.1-031"]
def countedRules (um : UsageMonitoringData) (rules : List String) : List String :=
  rules.filter fun r => !um.exUsagePccRuleIds.contains r

def reinclude (rule : String) (um : UsageMonitoringData) : UsageMonitoringData :=
  { um with exUsagePccRuleIds := um.exUsagePccRuleIds.filter (· != rule) }

theorem reinclude_counted (r : String) (um : UsageMonitoringData) (l : List String)
    (h : r ∈ l) : r ∈ countedRules (reinclude r um) l := by
  simp [countedRules, reinclude, h]

/-- The allowed usage from the UDR bounds the thresholds the PCF grants. -/
@[req "REQ-29512-4.2.6.5.3.1-004"]
def grant (allowed : Option Nat) (wanted : Nat) : Nat :=
  match allowed with
  | some a => min a wanted
  | none => wanted

/-- With "UMC" the PCF may request monitoring, adding "US_RE" if missing, and
keeps the trigger while monitoring is active. -/
@[req "REQ-29512-4.2.6.5.3.1-005" "REQ-29512-4.2.6.5.3.1-006" "REQ-29512-4.2.6.5.3.1-007"]
def usageTriggers (f : Features) (provisioned : List String) (active : Bool) : List String :=
  if f.has "UMC" && active && !provisioned.contains "US_RE" then provisioned ++ ["US_RE"]
  else provisioned

theorem usageTriggers_mem (f p) (h : f.has "UMC" = true) : "US_RE" ∈ usageTriggers f p true := by
  unfold usageTriggers
  split
  · simp
  · rename_i c
    simpa [h] using c

/-- The instances provided with their thresholds, monitoring time and the
threshold for after it. -/
@[req "REQ-29512-4.2.6.5.3.1-008" "REQ-29512-4.2.6.5.3.1-009" "REQ-29512-4.2.6.5.3.1-010"
  "REQ-29512-4.2.6.5.3.1-017"]
def provisionUm (id : String) (t : UsageThreshold) (monitoringTime : Option Nat)
    (next : Option UsageThreshold) (inactivity : Option Nat) : UsageMonitoringData :=
  { umId := id, threshold := t, monitoringTime := monitoringTime, nextThreshold := next,
    inactivityTime := inactivity }

/-- The threshold attributes. -/
@[req "REQ-29512-4.2.6.5.3.1-018" "REQ-29512-4.2.6.5.3.1-019" "REQ-29512-4.2.6.5.3.1-020"
  "REQ-29512-4.2.6.5.3.1-021"]
def thresholdAttributes (t : UsageThreshold) : List (String × Nat) :=
  (t.volume.toList.map ("volumeThreshold", ·)) ++
    (t.volumeUl.toList.map ("volumeThresholdUplink", ·)) ++
    (t.volumeDl.toList.map ("volumeThresholdDownlink", ·)) ++
    (t.time.toList.map ("timeThreshold", ·))

/-- The threshold that applies at a time: after the monitoring time the
subsequent one. -/
@[req "REQ-29512-4.2.6.5.3.1-022"]
def thresholdAt (um : UsageMonitoringData) (now : Nat) : UsageThreshold :=
  match um.monitoringTime, um.nextThreshold with
  | some t, some n => if t ≤ now then n else um.threshold
  | _, _ => um.threshold

/-- Whether time is counted: continuously without a positive inactivity time,
otherwise until it elapses without a packet; disabling stops it. -/
@[req "REQ-29512-4.2.6.5.3.1-023" "REQ-29512-4.2.6.5.3.1-024" "REQ-29512-4.2.6.5.3.1-025"
  "REQ-29512-4.2.6.5.3.1-026"]
def timeCounted (um : UsageMonitoringData) (enabled : Bool) (lastPacket : Option Nat)
    (now : Nat) : Bool :=
  enabled &&
    match lastPacket with
    | none => false
    | some t =>
      match um.inactivityTime with
      | some (i + 1) => decide (now ≤ t + (i + 1))
      | _ => true

/-- New thresholds replace the previous ones. -/
@[req "REQ-29512-4.2.6.5.3.1-032"]
def newThresholds (t : UsageThreshold) (um : UsageMonitoringData) : UsageMonitoringData :=
  { um with threshold := t }

/-- The SMF asks the UPF with a PFCP establishment or modification. -/
@[req "REQ-29512-4.2.6.5.3.1-033"]
def smfUsageProcedure (sessionExists : Bool) : String :=
  if sessionExists then "PFCP Session Modification" else "PFCP Session Establishment"

/-- At the reset time the remaining usage returns to the configured value and
restrictions for exhausted usage are lifted. -/
@[req "REQ-29512-4.2.6.5.3.1-034"]
def resetUsage (now resetTime configured remaining : Nat) (restricted : Bool) : Nat × Bool :=
  if resetTime ≤ now then (configured, restricted && remaining != 0 && configured == 0)
  else (remaining, restricted)

/-! ### Disabling monitoring and requested reports -/

/-- Disabling by "NULL" thresholds: the SMF reports the accumulated usage, by a
new Update when disabled by UpdateNotify or Update. -/
@[req "REQ-29512-4.2.6.5.3.2-001" "REQ-29512-4.2.6.5.3.2-002" "REQ-29512-4.2.6.5.3.2-003"
  "REQ-29512-4.2.6.5.3.2-004"]
def disableUsage (accumulated : Nat) (um : UsageMonitoringData) :
    UsageMonitoringData × List (String × Nat) :=
  ({ um with threshold := {}, nextThreshold := none }, [(um.umId, accumulated)])

theorem disableUsage_reports (a um) : (disableUsage a um).2 = [(um.umId, a)] := rfl

/-- The requested usage data: given identifiers or all. -/
structure RequestedUsage where
  refUmIds : List String := []
  allUmIds : Bool := false
  deriving DecidableEq, Repr

/-- The PCF asks for a report only for instances whose usage was not already in
the request of the SMF. -/
@[req "REQ-29512-4.2.6.5.3.3-001" "REQ-29512-4.2.6.5.3.3-002" "REQ-29512-4.2.6.5.3.3-003"]
def requestUsage (enabled reported : List String) : RequestedUsage :=
  { refUmIds := enabled.filter fun i => !reported.contains i }

theorem requestUsage_fresh (e r) : ∀ i ∈ (requestUsage e r).refUmIds, i ∉ r := by
  intro i hi
  simp [requestUsage] at hi
  exact hi.2

/-! ### Network slice replacement -/

/-- Which slice the usage is counted for. -/
inductive SliceBasis where
  | initial | alternative
  deriving DecidableEq, Repr

/-- The keys disabled and enabled when the session moves to the alternative
slice: with the initial slice basis, monitoring continues unchanged. -/
@[req "REQ-29512-4.2.6.5.3.4-001" "REQ-29512-4.2.6.5.3.4-002" "REQ-29512-4.2.6.5.3.4-003"
  "REQ-29512-4.2.6.5.3.4-004"]
def onSliceReplaced (basis : SliceBasis) (initialKeys alternativeKeys : List String) :
    List String × List String :=
  match basis with
  | .initial => ([], [])
  | .alternative => (initialKeys, alternativeKeys)

@[req "REQ-29512-4.2.6.5.3.4-005" "REQ-29512-4.2.6.5.3.4-006" "REQ-29512-4.2.6.5.3.4-007"]
def onSliceRestored (basis : SliceBasis) (initialKeys alternativeKeys : List String) :
    List String × List String :=
  match basis with
  | .initial => ([], [])
  | .alternative => (alternativeKeys, initialKeys)

/-- On disabling, the keys of the basis are disabled and the usage information in
the UDR is updated for its slice. -/
@[req "REQ-29512-4.2.6.5.3.4-008" "REQ-29512-4.2.6.5.3.4-009" "REQ-29512-4.2.6.5.3.4-010"
  "REQ-29512-4.2.6.5.3.4-011"]
def disableOnSlice (basis : SliceBasis) (initialKeys alternativeKeys : List String) :
    List String × SliceBasis :=
  match basis with
  | .initial => (initialKeys, .initial)
  | .alternative => (alternativeKeys, .alternative)

@[req "REQ-29512-4.2.6.5.3.4-012" "REQ-29512-4.2.6.5.3.4-013" "REQ-29512-4.2.6.5.3.4-014"]
theorem disableOnSlice_udr (b i a) : (disableOnSlice b i a).2 = b := by
  cases b <;> rfl

/-! ## Presence reporting areas (4.2.6.5.6) -/

/-- A "PresenceInfoRm" instance. -/
structure PresenceArea where
  praId : String
  elements : List String := []
  deriving DecidableEq, Repr

/-- The areas and the trigger activating the reports, with "PRA" or "ePRA". -/
@[req "REQ-29512-4.2.6.5.6-001" "REQ-29512-4.2.6.5.6-002" "REQ-29512-4.2.6.5.6-003"
  "REQ-29512-4.2.6.5.6-004"]
def providePras (f : Features) (wanted : Bool) (areas : List PresenceArea) :
    Option (MapChange PresenceArea × List String) :=
  if (f.has "PRA" || f.has "ePRA") && wanted then
    some (areas.map fun a => (a.praId, some a), ["PRA_CH"])
  else none

/-- A set of predefined core network areas is given by its identifier only. -/
@[req "REQ-29512-4.2.6.5.6-005"]
def areaSet (setId : String) : PresenceArea := { praId := setId }

/-- Areas are added, removed or updated by key; with "ePRA" an update of the
elements replaces the whole area, which also applies when both features are
supported. -/
@[req "REQ-29512-4.2.6.5.6-006" "REQ-29512-4.2.6.5.6-007" "REQ-29512-4.2.6.5.6-008"
  "REQ-29512-4.2.6.5.6-010"]
def modifyAreaElements (f : Features) (new old : PresenceArea) : PresenceArea :=
  if f.has "ePRA" then new
  else { old with elements := old.elements ++ new.elements.filter fun e => !old.elements.contains e }

/-- The number of provisioned areas respects the configured maximum, possibly
separate for predefined and UE dedicated areas. -/
@[req "REQ-29512-4.2.6.5.6-011" "REQ-29512-4.2.6.5.6-012" "REQ-29512-4.2.6.5.6-013"]
def withinPraLimit (maxPredefined maxDedicated : Nat) (predefined dedicated : List PresenceArea) :
    Bool :=
  decide (predefined.length ≤ maxPredefined) && decide (dedicated.length ≤ maxDedicated)

/-- The SMF subscribes to the AMF presence events while the triggers are needed. -/
@[req "REQ-29512-4.2.6.5.6-014" "REQ-29512-4.2.6.5.6-018"]
def amfSubscription (pcfWants chfWants : Bool) : Option String :=
  if pcfWants || chfWants then some "Namf_EventExposure" else none

/-- Removing the trigger, and with it the areas when the access does not support
reporting. -/
@[req "REQ-29512-4.2.6.5.6-009" "REQ-29512-4.2.6.5.6-015" "REQ-29512-4.2.6.5.6-016"
  "REQ-29512-4.2.6.5.6-017"]
def removePraReporting (unsupported : Bool) (triggers : List String) :
    List String × AttrChange (List PresenceArea) :=
  (triggers.filter (· != "PRA_CH"), if unsupported then some none else none)

/-! ## Reflective QoS (4.2.6.5.7) -/

/-- The timer given when the SMF indicates support and policy enables reflective
QoS; the trigger for changes of the indication is provisioned. -/
@[req "REQ-29512-4.2.6.5.7-001" "REQ-29512-4.2.6.5.7-005"]
def reflectiveTimer (refQosIndication enabled : Bool) (timer : Nat) :
    Option (Nat × List String) :=
  if refQosIndication && enabled then some (timer, ["REF_QOS_IND_CH"]) else none

/-- The QoS data of a rule as far as reflective QoS is concerned. -/
structure ReflectiveQosData where
  reflectiveQos : Option Bool := none
  gbr : Bool := false
  defQosFlowIndication : Bool := false
  deriving DecidableEq, Repr

/-- "reflectiveQos" is set for a non-GBR downlink flow with both directions
open, never for a match-all rule. -/
@[req "REQ-29512-4.2.6.5.7-002" "REQ-29512-4.2.6.5.7-003" "REQ-29512-4.2.6.5.7-004"
  "REQ-29512-4.2.6.5.7-007"]
def enableReflective (matchAll bothOpen : Bool) (q : ReflectiveQosData) : ReflectiveQosData :=
  if !matchAll && bothOpen && !q.gbr then { q with reflectiveQos := some true } else q

theorem enableReflective_matchAll (o q) : enableReflective true o q = q := rfl

/-- With a match-all rule provisioned, the default flow data carry no
"reflectiveQos" either. -/
@[req "REQ-29512-4.2.6.5.7-008"]
def reflectiveWithMatchAll (matchAllProvisioned : Bool) (q : ReflectiveQosData) :
    ReflectiveQosData :=
  if matchAllProvisioned && q.defQosFlowIndication then { q with reflectiveQos := none } else q

/-- The SMF applies reflective QoS for the rules whose data ask for it. -/
@[req "REQ-29512-4.2.6.5.7-006"]
def smfReflective (rules : List (String × ReflectiveQosData)) : List String :=
  (rules.filter fun r => r.2.reflectiveQos == some true).map (·.1)

/-- A withdrawn indication disables reflective QoS, possibly signalling the
packet filters to the UE. -/
@[req "REQ-29512-4.2.6.5.7-009" "REQ-29512-4.2.6.5.7-010"]
def disableReflective (signalFilters : Bool) (q : ReflectiveQosData) (r : PccRuleData) :
    ReflectiveQosData × PccRuleData :=
  ({ q with reflectiveQos := some false },
   if signalFilters then
     { r with flowInfos := r.flowInfos.map fun i => { i with packetFilterUsage := true } }
   else r)

end FiveGLean.TS29512
