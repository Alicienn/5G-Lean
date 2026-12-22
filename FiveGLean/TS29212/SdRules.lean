/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.GxxServices

/-!
# TS 29.212 clause 4b: ADC rules on Sd

The Traffic Detection Function (TDF) detects applications and enforces ADC rules of the PCRF:
rule content, provisioning, TDF sessions, rule failures and event triggers.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- An ADC rule. A rule selects traffic by an application identifier or by service data flow
filters. -/
structure AdcRule where
  name : String
  appId : Option String := none
  filters : List Filter := []
  gateUl : Bool := true
  gateDl : Bool := true
  maxUl : Option Nat := none
  maxDl : Option Nat := none
  gbrUl : Option Nat := none
  redirect : Option Redirect := none
  redirectDisabled : Bool := false
  monitoringKey : Option String := none
  excludeFromSession : Bool := false
  dscpMark : Option Nat := none
  steering : Option String := none
  mute : Bool := false
  deriving DecidableEq, Repr

/-- The rule has a traffic selector. -/
@[req "REQ-29212-4.6-301" "REQ-29212-4.6-304" "REQ-29212-4.6-305" "REQ-29212-4.6-306"]
def AdcRule.wellFormed (r : AdcRule) : Bool := r.appId.isSome || !r.filters.isEmpty

/-- A dynamic rule refers to the application of its rule set. -/
@[req "REQ-29212-4.6-302" "REQ-29212-4.6-338"]
def AdcRule.validDynamic (r : AdcRule) : Bool := r.appId.isSome

/-- At most one ADC rule is active per application identifier. -/
@[req "REQ-29212-4.6-303"]
def adcAppUnique (active : List AdcRule) : Bool := decide (active.filterMap (·.appId)).Nodup

/-- A matched packet is selected by the filters or by the application detection. -/
def AdcRule.selects (detected : String → Packet → Bool) (r : AdcRule) (p : Packet) : Bool :=
  r.filters.any (fun f => f.matches p) || (r.appId.map (fun a => detected a p)).getD false

/-- Charging and monitoring parameters of an ADC rule. -/
structure AdcCharging where
  online : Bool
  offline : Bool
  meteringMethod : Option Nat
  reportingLevel : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-4.6-307"]
def AdcCharging.usesOnline (c : AdcCharging) : Bool := c.online

/-- The traffic of a session that the monitoring key covers: one rule, several, or all. -/
@[req "REQ-29212-4.6-308"]
def monitoredRules (rules : List AdcRule) (key : String) : List String :=
  (rules.filter (·.monitoringKey == some key)).map (·.name)

/-- The verdict for a packet of a detected application. -/
inductive AdcVerdict where
  | pass
  | drop
  deriving DecidableEq, Repr

/-- The gate of the rule opens or closes each direction. -/
@[req "REQ-29212-4.6-309" "REQ-29212-4.6-364" "REQ-29212-4.6-365" "REQ-29212-4.6-366"]
def AdcRule.gate (r : AdcRule) : Dir → AdcVerdict
  | .ul => if r.gateUl then .pass else .drop
  | .dl => if r.gateDl then .pass else .drop

theorem AdcRule.gate_closed (r : AdcRule) (h : r.gateUl = false) : r.gate .ul = .drop := by
  simp [AdcRule.gate, h]

/-- Where uplink traffic of the application goes: the address of the rule, else the
preconfigured one, unless redirection is disabled. -/
@[req "REQ-29212-4.6-310" "REQ-29212-4.6-311" "REQ-29212-4.6-371" "REQ-29212-4.6-375"]
def AdcRule.redirectTarget (preconfigured : Option String) (r : AdcRule) : Option String :=
  match r.redirect with
  | some rd =>
    if r.redirectDisabled then none else rd.server.orElse (fun _ => preconfigured)
  | none => none

/-- The address of the rule overrides the preconfigured one. -/
@[req "REQ-29212-4.6-376" "REQ-29212-4.6-378" "REQ-29212-4.6-379" "REQ-29212-4.6-381"]
theorem AdcRule.redirect_override (p : Option String) (r : AdcRule) (rd : Redirect) (a : String)
    (h : r.redirect = some rd) (hd : r.redirectDisabled = false) (hs : rd.server = some a) :
    r.redirectTarget p = some a := by
  simp [AdcRule.redirectTarget, h, hd, hs]

/-- Redirection applies to the uplink; with no address anywhere the TDF handles a rule error. -/
@[req "REQ-29212-4.6-377" "REQ-29212-4.6-380"]
def AdcRule.redirectError (preconfigured : Option String) (r : AdcRule) : Bool :=
  r.redirect.isSome && !r.redirectDisabled && (r.redirectTarget preconfigured).isNone

/-- Disabled redirection does not redirect and is no error. -/
theorem AdcRule.disabled_no_redirect (p : Option String) (r : AdcRule)
    (h : r.redirectDisabled = true) : r.redirectTarget p = none ∧ r.redirectError p = false := by
  refine ⟨?_, ?_⟩
  · unfold AdcRule.redirectTarget
    split <;> simp [h]
  · simp [AdcRule.redirectError, h]

/-- The redirect instruction comes in a `Redirect-Information` AVP, two of them (IPv4 and IPv6)
for a dual stack UE with `ADC-Add-Redirection`. -/
@[req "REQ-29212-4.6-372" "REQ-29212-4.6-373" "REQ-29212-4.6-374"]
def adcRedirectCount (addRedirection : Bool) (ipv4 ipv6 : Bool) : Nat :=
  if addRedirection && ipv4 && ipv6 then 2 else 1

/-- Bandwidth limits of an ADC rule: maximum bandwidth only, plain or extended. -/
@[req "REQ-29212-4.6-367" "REQ-29212-4.6-368" "REQ-29212-4.6-369" "REQ-29212-4.6-370"]
def AdcRule.bandwidthValid (r : AdcRule) : Bool := r.gbrUl.isNone

/-- Forwarding at the limit: traffic beyond the maximum is not forwarded. -/
def AdcRule.limit (r : AdcRule) (d : Dir) (offered : Nat) : Nat :=
  match (match d with | .ul => r.maxUl | .dl => r.maxDl) with
  | some m => min offered m
  | none => offered

theorem AdcRule.limit_le (r : AdcRule) (d : Dir) (n : Nat) : r.limit d n ≤ n := by
  unfold AdcRule.limit
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

/-- Monitoring keys of dynamic rules come in the definition, of predefined rules from the TDF. -/
@[req "REQ-29212-4.6-382" "REQ-29212-4.6-383" "REQ-29212-4.6-384" "REQ-29212-4.6-385"]
def adcMonitoringKey (dynamic : Option String) (predefined : Option String) : Option String :=
  dynamic.orElse (fun _ => predefined)

/-- Marking of downlink packets of the detected application, by `ToS-Traffic-Class`. -/
@[req "REQ-29212-4.6-386" "REQ-29212-4.6-387" "REQ-29212-4.6-388"]
def AdcRule.mark (r : AdcRule) (d : Dir) (tos : Nat) : Nat :=
  match d with
  | .dl => r.dscpMark.getD tos
  | .ul => tos

theorem AdcRule.mark_uplink (r : AdcRule) (t : Nat) : r.mark .ul t = t := rfl

/-- The operations of the PCRF on the ADC rules of a TDF. -/
inductive AdcOp where
  | define (rule : AdcRule)
  | activate (name : String)
  | activateGroup (baseName : String)
  | remove (name : String)
  | removeGroup (baseName : String)
  deriving Repr

/-- Predefined rules of the TDF grouped by base name. -/
@[req "REQ-29212-4.6-300"]
structure AdcGroup where
  baseName : String
  members : List AdcRule
  deriving Repr

/-- A definition with the name of an installed rule overwrites the attributes it has and keeps
the others. -/
@[req "REQ-29212-4.6-356" "REQ-29212-4.6-357" "REQ-29212-4.6-358" "REQ-29212-4.6-359"]
def AdcRule.merge (old new : AdcRule) : AdcRule :=
  { old with
    appId := new.appId <|> old.appId
    filters := if new.filters.isEmpty then old.filters else new.filters
    gateUl := new.gateUl
    gateDl := new.gateDl
    maxUl := new.maxUl <|> old.maxUl
    maxDl := new.maxDl <|> old.maxDl
    redirect := new.redirect <|> old.redirect
    redirectDisabled := new.redirectDisabled
    monitoringKey := new.monitoringKey <|> old.monitoringKey
    excludeFromSession := new.excludeFromSession
    dscpMark := new.dscpMark <|> old.dscpMark
    steering := new.steering <|> old.steering }

theorem AdcRule.merge_keeps_key (o n : AdcRule) (h : n.monitoringKey = none) :
    (o.merge n).monitoringKey = o.monitoringKey := by
  simp [AdcRule.merge, h]

def installAdc (table : List AdcRule) (r : AdcRule) : List AdcRule :=
  match table.find? (fun x => x.name == r.name) with
  | some old => (table.filter (fun x => x.name != r.name)) ++ [old.merge r]
  | none => table ++ [r]

/-- One operation: install from definition, activate by name or group, remove by name or
group. -/
@[req "REQ-29212-4.6-349" "REQ-29212-4.6-350" "REQ-29212-4.6-351" "REQ-29212-4.6-352"]
def applyAdcOp (predefined : List AdcGroup) (table : List AdcRule) : AdcOp → List AdcRule
  | .define r => installAdc table r
  | .activate n =>
    match (predefined.flatMap (·.members)).find? (fun x => x.name == n) with
    | some r => installAdc table r
    | none => table
  | .activateGroup b =>
    ((predefined.filter (fun g => g.baseName == b)).flatMap (·.members)).foldl installAdc table
  | .remove n => table.filter (fun x => x.name != n)
  | .removeGroup b =>
    let gone := ((predefined.filter (fun g => g.baseName == b)).flatMap (·.members)).map (·.name)
    table.filter (fun x => !gone.contains x.name)

/-- Several operations in one command apply in turn; none is allowed. -/
@[req "REQ-29212-4.6-347" "REQ-29212-4.6-348" "REQ-29212-4.6-353"]
def applyAdcOps (predefined : List AdcGroup) (table : List AdcRule) (ops : List AdcOp) :
    List AdcRule := ops.foldl (applyAdcOp predefined) table

/-- Removal by name leaves no rule of that name. -/
@[req "REQ-29212-4.6-354" "REQ-29212-4.6-355" "REQ-29212-4.6-360" "REQ-29212-4.6-361"]
theorem adc_remove_absent (p : List AdcGroup) (t : List AdcRule) (n : String) :
    ∀ r ∈ applyAdcOp p t (.remove n), r.name ≠ n := by
  intro r hr
  simp [applyAdcOp, List.mem_filter] at hr
  exact hr.2

/-- What the PCRF bases ADC decisions on. -/
@[req "REQ-29212-4.6-298" "REQ-29212-4.6-312" "REQ-29212-4.6-313" "REQ-29212-4.6-317"]
def adcDecision (enabledBySubscription : Bool) (candidates : List AdcRule) : List AdcRule :=
  if enabledBySubscription then candidates else []

/-- Information from the PCEF (Gx) and the subscription repository (Sp). -/
@[req "REQ-29212-4.6-314" "REQ-29212-4.6-315" "REQ-29212-4.6-316" "REQ-29212-4.6-318"]
def steeringFor (subscriberInput : Option String) (operatorDefault : Option String) :
    Option String := subscriberInput.orElse (fun _ => operatorDefault)

/-- Solicited reporting is of rules the PCRF activated, unsolicited of rules preconfigured in the
TDF, which only detect and report. -/
inductive Reporting where
  | solicited
  | unsolicited
  deriving DecidableEq, Repr

structure AdcActions where
  gating : Bool
  redirection : Bool
  bandwidth : Bool
  usageMonitoring : Bool
  charging : Bool
  deriving DecidableEq, Repr

/-- The enforcement the TDF performs for a detected application. -/
@[req "REQ-29212-4.6-319" "REQ-29212-4.6-322" "REQ-29212-4.6-332"]
def enforcementOf (mode : Reporting) (r : AdcRule) : AdcActions :=
  match mode with
  | .solicited =>
    { gating := true, redirection := r.redirect.isSome, bandwidth := r.maxUl.isSome || r.maxDl.isSome
      usageMonitoring := r.monitoringKey.isSome, charging := true }
  | .unsolicited =>
    { gating := false, redirection := false, bandwidth := false, usageMonitoring := false
      charging := false }

/-- Solicited reporting supports gating, redirection, bandwidth limits, usage monitoring and
charging. -/
@[req "REQ-29212-4.6-323" "REQ-29212-4.6-324" "REQ-29212-4.6-325" "REQ-29212-4.6-327"]
theorem enforcement_solicited (r : AdcRule) :
    (enforcementOf .solicited r).gating = true := rfl

@[req "REQ-29212-4.6-328"]
theorem enforcement_charging (r : AdcRule) : (enforcementOf .solicited r).charging = true := rfl

/-- Start and stop of an application are reported to the PCRF when subscribed, unless muted for a
solicited rule. -/
@[req "REQ-29212-4.6-299" "REQ-29212-4.6-320" "REQ-29212-4.6-321"]
def adcReports (mode : Reporting) (subscribed : Bool) (r : AdcRule) : Bool :=
  subscribed && !(mode == .solicited && r.mute)

theorem adcReports_unsolicited (r : AdcRule) : adcReports .unsolicited true r = true := rfl

/-- Downlink packets are marked so that the PCEF or BBERF can detect flows that cannot be
deduced. -/
@[req "REQ-29212-4.6-326"]
def marksForDownlink (requested deducible : Bool) : Bool := requested && !deducible

/-- The TDF passes an application under charging control only with authorized credit, or while
re-authorizing. -/
@[req "REQ-29212-4.6-329" "REQ-29212-4.6-330"]
def tdfPasses (underCharging online creditAuthorized reauthorizing : Bool) : Bool :=
  !underCharging || !online || creditAuthorized || reauthorizing

/-- Discarded traffic is neither reported for offline charging nor consumes credit. -/
@[req "REQ-29212-4.6-331"]
def chargedBytes (v : AdcVerdict) (bytes : Nat) : Nat := if v = .pass then bytes else 0

theorem chargedBytes_drop (n : Nat) : chargedBytes .drop n = 0 := rfl

/-- The TDF enforces the referenced steering policy, for example by marking the packets. -/
@[req "REQ-29212-4.6-333" "REQ-29212-4.6-334" "REQ-29212-4.6-335"]
def steeringApplied (configured : List (String × Nat)) (r : AdcRule) : Option Nat :=
  r.steering.bind (fun s => (configured.find? (fun c => c.1 == s)).map Prod.snd)

end FiveGLean.TS29212
