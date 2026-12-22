/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateReports

/-!
# TS 29.512 clauses 4.2.4.11 to 4.2.4.16: IPv6 multi-homing, rule reports,
charging identifiers and presence reporting areas
-/

namespace FiveGLean.TS29512

/-! ## IPv6 multi-homing (4.2.4.11) -/

/-- The prefixes of the multi-homed session known to the PCF. -/
structure MultiHoming where
  prefixes : List String := []
  /-- PCC and session rules tied to a prefix. -/
  ruleOfPrefix : List (String × String) := []
  deriving DecidableEq, Repr

/-- The SMF may add a PDU Session Anchor, and then reports the new prefixes with
"UE_IP_CH". -/
@[req "REQ-29512-4.2.4.11-001" "REQ-29512-4.2.4.11-002" "REQ-29512-4.2.4.11-003"]
def prefixesAdded (f : Features) (new : List String) : Option SmPolicyUpdateContextData :=
  buildUpdate f ["UE_IP_CH"] { ipv6Prefixes := new }

/-- The released prefixes, when an anchor is removed, are reported with "UE_IP_CH". -/
@[req "REQ-29512-4.2.4.11-007" "REQ-29512-4.2.4.11-008"]
def prefixesReleased (f : Features) (old : List String) : Option SmPolicyUpdateContextData :=
  buildUpdate f ["UE_IP_CH"] { relIpv6Prefixes := old }

/-- The PCF finds the rules impacted by new prefixes, provisions them, and keeps
the prefixes for later updates. -/
@[req "REQ-29512-4.2.4.11-004" "REQ-29512-4.2.4.11-006"]
def pcfAddPrefixes (rulesFor : String → List String) (new : List String) (s : MultiHoming) :
    MultiHoming × List String :=
  let rules := new.flatMap rulesFor
  ({ prefixes := s.prefixes ++ new,
     ruleOfPrefix := s.ruleOfPrefix ++ new.flatMap fun p => (rulesFor p).map fun r => (p, r) },
   rules)

/-- On release the PCF removes or updates the rules of the released prefixes and
forgets those prefixes. -/
@[req "REQ-29512-4.2.4.11-009" "REQ-29512-4.2.4.11-010"]
def pcfReleasePrefixes (released : List String) (s : MultiHoming) :
    MultiHoming × List String :=
  let impacted := (s.ruleOfPrefix.filter fun x => released.contains x.1).map (·.2)
  ({ prefixes := s.prefixes.filter fun p => !released.contains p,
     ruleOfPrefix := s.ruleOfPrefix.filter fun x => !released.contains x.1 }, impacted)

theorem pcfReleasePrefixes_forgets (released : List String) (s : MultiHoming) :
    ∀ p ∈ (pcfReleasePrefixes released s).1.prefixes, p ∉ released := by
  intro p hp
  simp [pcfReleasePrefixes] at hp
  exact hp.2

/-- The SMF derives the policies and provisions them where applicable. -/
@[req "REQ-29512-4.2.4.11-005"]
def smfProvisionPrefixPolicies (upf an ue : Bool) : List EnforcementTarget :=
  (if upf then [.upf] else []) ++ (if an then [.accessNetwork] else []) ++
    (if ue then [.ue] else [])

/-! ## Result of PCC rule removal (4.2.4.12) -/

/-- The PCF asks for the result of a removal with "RAN-NAS-Cause". -/
@[req "REQ-29512-4.2.4.12-001"]
def mayAskRemovalResult (f : Features) : Bool := f.has "RAN-NAS-Cause"

/-- The SMF keeps the removed rules until the network gives the release outcome. -/
@[req "REQ-29512-4.2.4.12-002"]
def keptRemovedRules (asked outcomeReceived : Bool) (removed : List String) : List String :=
  if asked && !outcomeReceived then removed else []

/-- Report of the release outcome: "RES_RELEASE", one report of the rules as
"INACTIVE", the received causes and the access information. -/
@[req "REQ-29512-4.2.4.12-003" "REQ-29512-4.2.4.12-005" "REQ-29512-4.2.4.12-006"]
def releaseOutcomeReport (f : Features) (removed causes : List String) (a : AccessInfo) :
    RuleUpdate :=
  { triggers := ["RES_RELEASE"]
    ruleReports := [{ pccRuleIds := removed, ruleStatus := .inactive,
                      ranNasRelCauses := causes }]
    access := { userLocationInfo := a.userLocationInfo,
                userLocationInfoTime := a.userLocationInfoTime, ueTimeZone := a.ueTimeZone,
                servSatId := if f.has "UeSatUeComm" then a.servSatId else none } }

/-- When the flow ends with the removal, the SMF tells the PCF that the procedure
for the rules that asked for release notification is complete. -/
@[req "REQ-29512-4.2.4.12-004"]
def releaseCompletion (flowTerminated : Bool) (notifyRules : List String) :
    List (String × String) :=
  if flowTerminated then notifyRules.map fun r => ("RES_RELEASE", r) else []

/-! ## Access network charging identifier (4.2.4.13) -/

/-- With "AN_CH_COR", the identifier for the rules that requested "CH_ID" is
reported; a Uint32 value as a number, a longer one as a string when both sides
support "AccNetChargId_String". -/
@[req "REQ-29512-4.2.4.13-001" "REQ-29512-4.2.4.13-002"]
def chargingIdReport (triggers : List String) (requested : List String) (smfString pcfString : Bool)
    (value : Nat) : Option AccNetChId :=
  if triggers.contains "AN_CH_COR" && !requested.isEmpty then
    if value < 2 ^ 32 then some { accNetChaIdValue := some value, sessionChScope := true }
    else if smfString && pcfString then
      some { accNetChargId := some (toString value), sessionChScope := true }
    else none
  else none

/-- Without the identifier the PCF may request it for new rules. -/
@[req "REQ-29512-4.2.4.13-003"]
def requestChargingId (known : Bool) (newRules : List String) : List String :=
  if known then [] else newRules

/-! ## Successful resource allocation (4.2.4.14) -/

/-- The SMF knowledge about a rule whose allocation succeeded. -/
structure Allocation where
  pccRuleId : String
  /-- Alternative QoS profile that NG-RAN can guarantee. -/
  altQos : Option String := none
  contVer : Option Nat := none
  deriving DecidableEq, Repr

/-- Report of the allocation of the rules that asked for "SUCC_RES_ALLO": they
are "ACTIVE", with the matching alternative profile and content version when the
features apply. -/
@[req "REQ-29512-4.2.4.14-003" "REQ-29512-4.2.4.14-004" "REQ-29512-4.2.4.14-005"
  "REQ-29512-4.2.4.14-006"]
def allocationReport (f : Features) (a : Allocation) : RuleUpdate :=
  { triggers := ["SUCC_RES_ALLO"]
    ruleReports := [
      { pccRuleIds := [a.pccRuleId]
        ruleStatus := .active
        altQosParamId := if f.has "AuthorizationWithRequiredQoS" then a.altQos else none
        contVers := if f.has "RuleVersioning" then a.contVer.toList else [] }] }

/-- The confirmation is made only with the "SUCC_RES_ALLO" trigger provisioned,
for the rules referred by the requested data. -/
@[req "REQ-29512-4.2.4.14-001" "REQ-29512-4.2.4.14-002"]
def confirmedRules (triggers referred allocated : List String) : List String :=
  if triggers.contains "SUCC_RES_ALLO" then allocated.filter referred.contains else []

/-! ## PCC rule error report (4.2.4.15) -/

/-- Why the SMF reports a rule. -/
inductive RuleProblem where
  | installationFailed | modificationFailed (affectsExisting : Bool) | noLongerEnforceable
  | removal
  deriving DecidableEq, Repr

/-- Rule status after a problem. A removal never fails; a failed modification
keeps the active rule unless the reason affects it. -/
@[req "REQ-29512-4.2.4.15-003" "REQ-29512-4.2.4.15-004" "REQ-29512-4.2.4.15-006"
  "REQ-29512-4.2.4.15-008"]
def ruleStatusAfter : RuleProblem → Option RuleStatus
  | .installationFailed => some .inactive
  | .modificationFailed affects => some (if affects then .inactive else .active)
  | .noLongerEnforceable => some .inactive
  | .removal => none

/-- Report of a rule problem, for failed installation, resource allocation or
temporary unreachability of the UE, including failed modifications. -/
@[req "REQ-29512-4.2.4.15-001" "REQ-29512-4.2.4.15-002" "REQ-29512-4.2.4.15-007"]
def ruleErrorReport (ids : List String) (failureCode : String) (p : RuleProblem) :
    Option FailedRuleReport :=
  (ruleStatusAfter p).map fun st =>
    { pccRuleIds := ids, ruleStatus := st, failureCode := some failureCode }

/-- Removals not yet performed towards the UE are retained and done later. -/
@[req "REQ-29512-4.2.4.15-005"]
def retainedRemovals (ueReachable : Bool) (pending : List String) : List String :=
  if ueReachable then [] else pending

/-- The PCF chooses its action from the failure code. -/
@[req "REQ-29512-4.2.4.15-009"]
def pcfRuleFailureAction (policy : String → PcfRuleAction) (r : FailedRuleReport) :
    PcfRuleAction :=
  policy (r.failureCode.getD "")

/-- With "UEUnreachable", after "UE_TEMPORARILY_UNAVAILABLE" with "retryAfter"
the PCF does not retry before the timer ends or the UE is reported reachable. -/
@[req "REQ-29512-4.2.4.15-010"]
def pcfMayRetry (f : Features) (code : String) (retryAt : Option Nat) (now : Nat)
    (reachable : Bool) : Bool :=
  if f.has "UEUnreachable" && code == "UE_TEMPORARILY_UNAVAILABLE" then
    reachable || retryAt.all (· ≤ now)
  else true

/-- The received causes and, with "RAN-NAS-Cause", the access information go
into the report; with "RuleVersioning" the content version of a failed
allocation. -/
@[req "REQ-29512-4.2.4.15-011" "REQ-29512-4.2.4.15-012" "REQ-29512-4.2.4.15-013"]
def completeRuleReport (f : Features) (causes : List String) (contVer : Option Nat)
    (a : AccessInfo) (r : FailedRuleReport) : FailedRuleReport × AccessInfo :=
  ({ r with ranNasRelCauses := if f.has "RAN-NAS-Cause" then causes else [],
            contVers := if f.has "RuleVersioning" then contVer.toList else [] },
   if f.has "RAN-NAS-Cause" then
     { userLocationInfo := a.userLocationInfo,
       userLocationInfoTime := a.userLocationInfoTime, ueTimeZone := a.ueTimeZone,
       servSatId := if f.has "UeSatUeComm" then a.servSatId else none }
   else {})

/-! ## Presence reporting area (4.2.4.16) -/

/-- A presence report from the serving node. -/
structure PresenceReport where
  praId : String
  presenceState : String
  additionalPraId : Option String := none
  deriving DecidableEq, Repr

/-- A report of a set of predefined areas with an individual area is given to the
PCF with the individual identifier as "praId". -/
@[req "REQ-29512-4.2.4.16-004"]
def individualPra (r : PresenceReport) : PresenceReport :=
  match r.additionalPraId with
  | some i => { r with praId := i, additionalPraId := none }
  | none => r

/-- With "PRA" or "ePRA", the areas relevant to the PCF are reported with
"PRA_CH", each with its identifier and state. -/
@[req "REQ-29512-4.2.4.16-001" "REQ-29512-4.2.4.16-002" "REQ-29512-4.2.4.16-003"]
def praReport (f : Features) (relevant : List String) (reports : List PresenceReport) :
    Option (List String × List PresenceReport) :=
  if f.has "PRA" || f.has "ePRA" then
    -- the set identifier, when present, names the requester
    let mine := (reports.filter fun r =>
      relevant.contains r.praId || r.additionalPraId.any relevant.contains).map individualPra
    if mine.isEmpty then none else some (["PRA_CH"], mine)
  else none

end FiveGLean.TS29512
