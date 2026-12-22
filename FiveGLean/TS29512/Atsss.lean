/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.PccRules

/-!
# TS 29.512 clause 4.2.6.2.17: access traffic steering, switching and splitting
-/

namespace FiveGLean.TS29512

/-! ## MA PDU session control information of a rule -/

/-- Steering functionalities. -/
inductive SteerFunctionality where
  | mptcp | atsssLl | mpquicUdp | mpquicIp | mpquicE
  deriving DecidableEq, Repr

/-- Access traffic steering modes. -/
inductive SteerModeValue where
  | activeStandby | loadBalancing | smallestDelay | priorityBased | redundant
  deriving DecidableEq, Repr

/-- Access identifiers of a steering mode. -/
inductive Access where
  | threeGpp | nonThreeGpp
  deriving DecidableEq, Repr

/-- The "SteeringMode" data structure. -/
structure SteeringMode where
  steerModeValue : SteerModeValue
  active : Option Access := none
  standby : Option Access := none
  threeGLoad : Option Nat := none
  prioAcc : Option Access := none
  primary : Option Access := none
  rttThres : Option Nat := none
  plrThres : Option Nat := none
  steerModeInd : Option String := none
  deriving DecidableEq, Repr

/-- The ATSSS part of a PCC rule and its traffic control data. -/
structure MaSessionControl where
  refChgN3gData : Option String := none
  refUmN3gData : Option String := none
  appDescriptor : List String := []
  steerFun : Option SteerFunctionality := none
  transMode : Option String := none
  steerModeDl : Option SteeringMode := none
  steerModeUl : Option SteeringMode := none
  deriving DecidableEq, Repr

/-- Whether a functionality is available: MPQUIC-UDP needs "EnATSSS_v2", MPQUIC-IP
and MPQUIC-E need "EnATSSS_v3". -/
def functionalitySupported (f : Features) : SteerFunctionality → Bool
  | .mpquicUdp => f.has "EnATSSS_v2"
  | .mpquicIp | .mpquicE => f.has "EnATSSS_v3"
  | _ => true

/-- With "ATSSS" a rule may carry the control information, with a supported
steering functionality and a steering mode. -/
@[req "REQ-29512-4.2.6.2.17-001" "REQ-29512-4.2.6.2.17-009" "REQ-29512-4.2.6.2.17-010"]
def attachAtsss (f : Features) (c : MaSessionControl) : Option MaSessionControl :=
  if f.has "ATSSS" && c.steerFun.any (functionalitySupported f) &&
      (c.steerModeDl.isSome || c.steerModeUl.isSome) then some c
  else none

/-- Separate charging and usage monitoring for non-3GPP access; the referred data
are included when not yet provided. -/
@[req "REQ-29512-4.2.6.2.17-002" "REQ-29512-4.2.6.2.17-003" "REQ-29512-4.2.6.2.17-004"
  "REQ-29512-4.2.6.2.17-005"]
def atsssDataToInclude (provided : List DataRef) (c : MaSessionControl) : List DataRef :=
  (c.refChgN3gData.toList.map (DataRef.mk .chgDecs) ++
    c.refUmN3gData.toList.map (DataRef.mk .umDecs)).filter fun d => !provided.contains d

/-- The application descriptor for a rule with an application identifier, from
the OS identifiers of the UDR, or else those given by the PEI. -/
@[req "REQ-29512-4.2.6.2.17-006" "REQ-29512-4.2.6.2.17-007" "REQ-29512-4.2.6.2.17-008"]
def appDescriptorFor (appId : Option String) (udrOsIds peiOsIds : List String)
    (osAppId : String → String → String) : List String :=
  match appId with
  | some a => (if udrOsIds.isEmpty then peiOsIds else udrOsIds).map (osAppId · a)
  | none => []

/-- The transport mode only goes with the MPQUIC functionalities that have one:
MPQUIC-UDP, and MPQUIC-IP or MPQUIC-E with "EnATSSS_v3". -/
@[req "REQ-29512-4.2.6.2.17-011"]
def transportModeAllowed (f : Features) : SteerFunctionality → Bool
  | .mpquicUdp => true
  | .mpquicIp | .mpquicE => f.has "EnATSSS_v3"
  | _ => false

/-- The steering mode content: "REDUNDANT" with "EnATSSS_v2" may name a primary
access; thresholds or an indicator need "EnATSSS", and not both. -/
@[req "REQ-29512-4.2.6.2.17-012" "REQ-29512-4.2.6.2.17-013" "REQ-29512-4.2.6.2.17-014"
  "REQ-29512-4.2.6.2.17-015"]
def validSteeringMode (f : Features) (m : SteeringMode) : Bool :=
  let hasThresholds := m.rttThres.isSome || m.plrThres.isSome
  (m.steerModeValue != .activeStandby || m.active.isSome) &&
    (m.steerModeValue != .loadBalancing || m.threeGLoad.isSome) &&
    (m.steerModeValue != .priorityBased || m.prioAcc.isSome) &&
    (m.steerModeValue != .redundant || f.has "EnATSSS_v2") &&
    (m.primary.isNone || (m.steerModeValue == .redundant && f.has "EnATSSS_v2")) &&
    ((!hasThresholds && m.steerModeInd.isNone) || f.has "EnATSSS") &&
    !(hasThresholds && m.steerModeInd.isSome)

/-- Thresholds go with load balancing with fixed percentages, priority based and
redundant steering; the indicator with load balancing. -/
@[req "REQ-29512-4.2.6.2.17-016" "REQ-29512-4.2.6.2.17-024" "REQ-29512-4.2.6.2.17-025"
  "REQ-29512-4.2.6.2.17-026"]
def validSteeringExtras (m : SteeringMode) : Bool :=
  ((m.rttThres.isNone && m.plrThres.isNone) ||
      (m.steerModeValue == .priorityBased || m.steerModeValue == .redundant ||
        (m.steerModeValue == .loadBalancing && m.steerModeInd.isNone))) &&
    m.steerModeInd.all fun i =>
      m.steerModeValue == .loadBalancing && (i == "AUTO_LOAD_BALANCE" || i == "UE_ASSISTANCE")

/-! ## Behaviour of the UE and UPF -/

/-- Measured round trip time and packet loss on an access. -/
structure Measurement where
  rtt : Nat
  plr : Nat
  deriving DecidableEq, Repr

/-- Whether a threshold is exceeded. -/
def exceeds (m : SteeringMode) (x : Measurement) : Bool :=
  m.rttThres.any (· < x.rtt) || m.plrThres.any (· < x.plr)

/-- The share of traffic on 3GPP access for load balancing: the configured
percentage while neither access exceeds the thresholds; with one exceeding, its
share is reduced and moved to the other; with an indicator the UE and UPF may
choose. -/
@[req "REQ-29512-4.2.6.2.17-017" "REQ-29512-4.2.6.2.17-018" "REQ-29512-4.2.6.2.17-027"
  "REQ-29512-4.2.6.2.17-028"]
def threeGppShare (m : SteeringMode) (chosen reduction : Nat) (on3 onN3 : Measurement) : Nat :=
  let load := if m.steerModeInd.isSome then chosen else m.threeGLoad.getD chosen
  if exceeds m on3 && !exceeds m onN3 then load - reduction
  else if !exceeds m on3 && exceeds m onN3 then min 100 (load + reduction)
  else load

theorem threeGppShare_le (m c r a b) (h : c ≤ 100) (hl : ∀ l, m.threeGLoad = some l → l ≤ 100) :
    threeGppShare m c r a b ≤ 100 := by
  have : (if m.steerModeInd.isSome then c else m.threeGLoad.getD c) ≤ 100 := by
    split
    · exact h
    · cases e : m.threeGLoad with
      | none => simpa using h
      | some l => simpa using hl l e
  unfold threeGppShare
  simp only []
  generalize (if m.steerModeInd.isSome then c else m.threeGLoad.getD c) = load at this ⊢
  split
  · omega
  · split
    · exact Nat.min_le_left _ _
    · exact this

/-- Priority based steering: the preferred access is congested when it exceeds a
threshold. -/
@[req "REQ-29512-4.2.6.2.17-019"]
def priorityCongested (m : SteeringMode) (high : Measurement) : Bool :=
  m.steerModeValue == .priorityBased && exceeds m high

/-- The accesses carrying redundant traffic. Without a primary access, both. With
one and no threshold, the primary always and possibly the other; with thresholds,
both only when both exceed, only the other when the primary alone does, only the
primary otherwise. -/
@[req "REQ-29512-4.2.6.2.17-020" "REQ-29512-4.2.6.2.17-021" "REQ-29512-4.2.6.2.17-022"
  "REQ-29512-4.2.6.2.17-023"]
def redundantAccesses (m : SteeringMode) (duplicate : Bool) (on3 onN3 : Measurement) :
    List Access :=
  match m.primary with
  | none => [.threeGpp, .nonThreeGpp]
  | some primary =>
    let other : Access := if primary = .threeGpp then .nonThreeGpp else .threeGpp
    let onPrimary := if primary = .threeGpp then on3 else onN3
    let onOther := if primary = .threeGpp then onN3 else on3
    if m.rttThres.isNone && m.plrThres.isNone then
      if duplicate then [primary, other] else [primary]
    else
      match exceeds m onPrimary, exceeds m onOther with
      | true, true => [primary, other]
      | true, false => [other]
      | false, true => [primary]
      | false, false => [primary]

theorem redundantAccesses_ne_nil (m d a b) : redundantAccesses m d a b ≠ [] := by
  unfold redundantAccesses
  split
  · simp
  · dsimp only
    split
    · split <;> simp
    · split <;> simp

/-! ## The rule for non-MPTCP and non-MPQUIC traffic -/

/-- The groups of ATSSS capabilities that need such a rule. -/
inductive NonMultipathCase where
  | extendedDlModes | asModeUl | asModeDlUl | basic
  deriving DecidableEq, Repr

/-- The group of the capability received from the SMF. -/
def nonMultipathCase : AtsssCapability → Option NonMultipathCase
  | .mptcpAtsssLlExSdModeDlAsModeUl | .mpquicAtsssLlExSdModeDlAsModeUl
  | .mptcpMpquicAtsssLlExSdModeDlAsModeUl => some .extendedDlModes
  | .mptcpAtsssLlAsModeUl | .mpquicAtsssLlAsModeUl | .mptcpMpquicAtsssLlAsModeUl =>
    some .asModeUl
  | .mptcpAtsssLlAsModeDlUl | .mpquicAtsssLlAsModeDlUl | .mptcpMpquicAtsssLlAsModeDlUl =>
    some .asModeDlUl
  | .mptcpAtsssLl | .mpquicAtsssLl | .mptcpMpquicAtsssLl => some .basic
  | .atsssLl => none

/-- Which downlink modes the group allows. -/
def downlinkModeAllowed (f : Features) (c : NonMultipathCase) (m : SteerModeValue) : Bool :=
  let noRedundant := !(f.has "EnATSSS_v2" && m == .redundant)
  match c with
  | .extendedDlModes => m != .smallestDelay && noRedundant
  | .asModeUl => noRedundant
  | .asModeDlUl => m == .activeStandby
  | .basic => noRedundant

/-- A steering mode with the attributes it needs. -/
def modeWith (m : SteerModeValue) (access : Access) : SteeringMode :=
  { steerModeValue := m
    active := if m = .activeStandby then some access else none
    threeGLoad := if m = .loadBalancing then some 50 else none
    prioAcc := if m = .priorityBased then some access else none }

/-- The uplink mode: any mode but redundant for the basic group with
"EnATSSS_v2", active-standby for the others. -/
def uplinkModeAllowed (f : Features) (c : NonMultipathCase) (m : SteerModeValue) : Bool :=
  match c with
  | .basic => !(f.has "EnATSSS_v2" && m == .redundant)
  | _ => m == .activeStandby

/-- The match all rule: highest precedence value, ATSSS-LL, and allowed uplink
and downlink modes. -/
@[req "REQ-29512-4.2.6.2.17-029" "REQ-29512-4.2.6.2.17-030" "REQ-29512-4.2.6.2.17-031"
  "REQ-29512-4.2.6.2.17-032"]
def nonMultipathRule (f : Features) (cap : AtsssCapability) (highest : Nat)
    (ul dl : SteerModeValue) (access : Access) (qos tc : String) :
    Option (PccRuleData × MaSessionControl) :=
  (nonMultipathCase cap).bind fun c =>
    if downlinkModeAllowed f c dl && uplinkModeAllowed f c ul then
      some
        ({ pccRuleId := "match-all", precedence := some highest,
           flowInfos := [{ description := "match all" }], refQosData := some qos,
           refTcData := some tc },
         { steerFun := some .atsssLl,
           steerModeUl := some (modeWith ul access),
           steerModeDl := some (modeWith dl access) })
    else none

/-- With active-standby in both directions, or basic capabilities. -/
@[req "REQ-29512-4.2.6.2.17-033" "REQ-29512-4.2.6.2.17-034" "REQ-29512-4.2.6.2.17-035"
  "REQ-29512-4.2.6.2.17-036"]
theorem nonMultipathRule_dlul (f : Features) (cap : AtsssCapability) (h : Nat)
    (ul dl : SteerModeValue) (a : Access) (q t : String) (r)
    (hc : nonMultipathCase cap = some .asModeDlUl)
    (hr : nonMultipathRule f cap h ul dl a q t = some r) :
    ul = .activeStandby ∧ dl = .activeStandby := by
  cases ul <;> cases dl <;>
    simp [nonMultipathRule, hc, downlinkModeAllowed, uplinkModeAllowed] at hr ⊢

/-! ## Enforcement at the SMF -/

/-- On a rule with control information the SMF derives the ATSSS rules for the
UE, gives the QoS profile to the accesses, instructs the UPF for downlink
steering, and applies charging and usage monitoring per access. -/
@[req "REQ-29512-4.2.6.2.17-037" "REQ-29512-4.2.6.2.17-038" "REQ-29512-4.2.6.2.17-051"
  "REQ-29512-4.2.6.2.17-052"]
def smfAtsssActions (c : MaSessionControl) (access : Access) :
    List String × Option String × Option String :=
  (["ATSSS rules to UE", "downlink steering to UPF"],
   match access with
   | .threeGpp => none
   | .nonThreeGpp => c.refChgN3gData,
   match access with
   | .threeGpp => none
   | .nonThreeGpp => c.refUmN3gData)

@[req "REQ-29512-4.2.6.2.17-053"]
theorem smfAtsssActions_usage (c) :
    (smfAtsssActions c .nonThreeGpp).2.2 = c.refUmN3gData := rfl

/-- The accesses that get the QoS profile: all registered ones at establishment,
the activated ones at modification. -/
@[req "REQ-29512-4.2.6.2.17-039" "REQ-29512-4.2.6.2.17-040"]
def qosProfileAccesses (establishment : Bool) (registered activated : List Access) :
    List Access :=
  if establishment then registered else activated

/-- A GBR flow goes to the only access the rule allows, or to the one chosen by
local policy when both are allowed. -/
@[req "REQ-29512-4.2.6.2.17-041" "REQ-29512-4.2.6.2.17-042"]
def gbrAccess (allowed : List Access) (localChoice : Access) : Access :=
  match allowed with
  | [a] => a
  | _ => localChoice

/-- What follows the loss of the active access of a GBR flow. -/
inductive GbrMove where
  /-- Release the resources and report the rule removal. -/
  | releaseAndReport
  /-- Move the flow to the other access. -/
  | move
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.17-043" "REQ-29512-4.2.6.2.17-044" "REQ-29512-4.2.6.2.17-045"
  "REQ-29512-4.2.6.2.17-046"]
def onActiveAccessLost (bothAllowed otherAvailable : Bool) : GbrMove :=
  if bothAllowed && otherAvailable then .move else .releaseAndReport

/-- The reports while moving: without notification control a refusal removes the
rule; with it, the targets are not guaranteed until the other access accepts, and
a refusal removes the flow. -/
@[req "REQ-29512-4.2.6.2.17-047" "REQ-29512-4.2.6.2.17-048" "REQ-29512-4.2.6.2.17-049"
  "REQ-29512-4.2.6.2.17-050"]
def moveReports (notificationControl accepted : Bool) : List String :=
  (if notificationControl then ["QNC not guaranteed"] else []) ++
    (if accepted then (if notificationControl then ["QNC guaranteed again"] else [])
     else ["release GBR flow", "report rule removal"])

/-! ## Loss of redundancy and updates -/

/-- With "EnATSSS_v2", losing one of the redundant flows may keep the rule: it is
reported "ACTIVE" with "RES_ALLO_FAIL" and the released access. -/
structure RedundancyReport where
  pccRuleIds : List String
  ruleStatus : String
  failureCode : String
  relAccessInfo : Access
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.17-054" "REQ-29512-4.2.6.2.17-055"]
def redundancyLost (f : Features) (keep : Bool) (rules : List String) (lost : Access) :
    Option RedundancyReport :=
  if f.has "EnATSSS_v2" && keep then
    some { pccRuleIds := rules, ruleStatus := "ACTIVE", failureCode := "RES_ALLO_FAIL",
           relAccessInfo := lost }
  else none

/-- The PCF chooses what to do with a GBR flow without redundancy. -/
@[req "REQ-29512-4.2.6.2.17-056"]
def onRedundancyReport (decide : RedundancyReport → List RuleOperation)
    (r : RedundancyReport) : List RuleOperation :=
  decide r

/-- Updating the steering: another traffic control decision, or new values in the
referred one. -/
@[req "REQ-29512-4.2.6.2.17-057" "REQ-29512-4.2.6.2.17-058" "REQ-29512-4.2.6.2.17-059"
  "REQ-29512-4.2.6.2.17-060"]
def updateSteering (r : PccRuleData) (newTc : Option String) (values : MaSessionControl)
    (old : MaSessionControl) : PccRuleData × MaSessionControl :=
  ({ r with refTcData := newTc.or r.refTcData },
   { old with steerFun := values.steerFun.or old.steerFun,
              steerModeDl := values.steerModeDl.or old.steerModeDl,
              steerModeUl := values.steerModeUl.or old.steerModeUl })

end FiveGLean.TS29512
