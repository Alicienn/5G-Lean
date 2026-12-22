/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Request

/-!
# TS 29.212 clauses 4.4.1, 4.5.3 and 4.5.4: PCRF decisions, event triggers and charging

The PCRF inputs and duties, the event trigger list armed at the PCEF, the charging system
addresses, the default charging method and the charging correlation.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The sources on which a PCC decision may be based. -/
@[req "REQ-29212-4.4.1-003" "REQ-29212-4.4.1-004" "REQ-29212-4.4.1-005" "REQ-29212-4.4.1-006"]
inductive DecisionSource where
  /-- Application Function, over Rx. -/
  | af
  /-- PCEF, over Gx (bearer attributes, request type, routing rules, detected applications,
  3GPP PS Data Off status). -/
  | pcef
  /-- Subscription Profile Repository, over Sp. -/
  | spr
  /-- Traffic Detection Function, over Sd. -/
  | tdf
  /-- BBERF, over Gxx. -/
  | bberf
  /-- Pre-configured information of the PCRF. -/
  | local_
  deriving DecidableEq, Repr

/-- The information sources that are not available without the corresponding feature. -/
@[req "REQ-29212-4.4.1-007"]
def usableSources (tdfDeployed bberfPresent : Bool) : List DecisionSource :=
  [.af, .pcef, .spr, .local_] ++ (if tdfDeployed then [.tdf] else []) ++
  (if bberfPresent then [.bberf] else [])

/-- Traffic mapping information from the PCEF that matches no filter known to the PCRF becomes
a filter of the corresponding rule when enhanced QoS for unknown services is allowed; missing
parts stay wildcarded. -/
@[req "REQ-29212-4.4.1-008" "REQ-29212-4.4.1-009"]
def addUnknownFilters (allowed : Bool) (known requested : List Filter) (r : Rule) : Rule :=
  if allowed then
    { r with filters := some (r.filters.getD [] ++ requested.filter (fun f => !known.any (·.covers f))) }
  else r

theorem addUnknownFilters_refused (known req : List Filter) (r : Rule) :
    addUnknownFilters false known req r = r := rfl

/-- An event that the PCRF reports to the AF over Rx. -/
@[req "REQ-29212-4.4.1-010"]
def reportToAf (subscribed : List Nat) (event : Nat) : Bool := subscribed.contains event

/-- Bearer control mode selected by the PCRF for the session. -/
@[req "REQ-29212-4.4.1-012"]
inductive BearerControlMode where
  | ueOnly | networkOnly | ueAndNetwork
  deriving DecidableEq, Repr

/-- Every service data flow under PCC control is treated as a rule of the decision says. -/
@[req "REQ-29212-4.4.1-011"]
def decisionRules (controlled : List String) (decide_ : String → Rule) : List Rule :=
  controlled.map decide_

/-- On a subscription of the AF to the loss of the signalling bearer, the PCRF asks the PCEF
for loss of resource notification, unless already asked. -/
@[req "REQ-29212-4.4.1-013"]
def lossSubscription (alreadyRequested afSubscribed : Bool) : Bool :=
  afSubscribed && !alreadyRequested

/-- Application detection is requested only if the subscriber profile permits it and the PCEF
supports it. -/
@[req "REQ-29212-4.4.1-014"]
def mayInvokeAdc (profilePermits pcefSupports : Bool) : Bool := profilePermits && pcefSupports

/-- Traffic steering policy selection from any of the decision inputs, for instance the
detected application. -/
@[req "REQ-29212-4.4.1-015"]
def selectSteeringPolicy (table : String → Option String) (detectedApp : Option String)
    (fallback : Option String) : Option String :=
  detectedApp.bind table <|> fallback

/-- The clauses that govern 3GPP PS Data Off and UE status changes. -/
@[req "REQ-29212-4.4.1-016" "REQ-29212-4.4.1-017" "REQ-29212-4.4.2-012" "REQ-29212-4.4.2-013"]
def featureClause (psDataOff : Bool) : String := if psDataOff then "4.5.29" else "4.5.32"

/-! ## Event triggers (clause 4.5.3) -/

/-- An event trigger value. `noEventTriggers` is the value which removes them all. -/
inductive EventTrigger where
  | noEventTriggers
  | value (code : Nat)
  deriving DecidableEq, Repr

/-- The triggers present in one CCA or RAR: the complete new list. `NO_EVENT_TRIGGERS` must
stand alone. -/
@[req "REQ-29212-4.5.3-001" "REQ-29212-4.5.3-003" "REQ-29212-4.5.3-006" "REQ-29212-4.5.3-007"]
def triggersWellFormed (l : List EventTrigger) : Bool :=
  !l.contains .noEventTriggers || l.length == 1

/-- The armed set at the PCEF after a command. A command without `Event-Trigger` AVP keeps the
set; otherwise the new list replaces it, and `NO_EVENT_TRIGGERS` empties it. -/
@[req "REQ-29212-4.5.3-004" "REQ-29212-4.5.3-005"]
def armTriggers (armed : List Nat) (command : List EventTrigger) : List Nat :=
  if command.isEmpty then armed
  else command.filterMap (fun t => match t with
    | .value c => some c
    | .noEventTriggers => none)

theorem arm_none (armed : List Nat) : armTriggers armed [.noEventTriggers] = [] := rfl

theorem arm_replace (armed : List Nat) (c : Nat) : armTriggers armed [.value c] = [c] := rfl

/-- The events that cause the PCEF to inform the PCRF: the armed ones and those always
reported without provisioning. -/
@[req "REQ-29212-4.5.3-002" "REQ-29212-4.5.3-008"]
def reportsEvent (always armed : List Nat) (e : Nat) : Bool := always.contains e || armed.contains e

theorem after_no_triggers (always armed : List Nat) (e : Nat) :
    reportsEvent always (armTriggers armed [.noEventTriggers]) e = always.contains e := by
  simp [reportsEvent, arm_none]

/-- The data of an armed trigger can be changed without sending the trigger again. -/
@[req "REQ-29212-4.5.3-009"]
def updateTriggerData (armed : List Nat) (data : List (Nat × Nat)) (code value : Nat) :
    List (Nat × Nat) :=
  if armed.contains code then (code, value) :: data.filter (·.1 != code) else data

/-! ## Charging (clause 4.5.4) -/

/-- Primary and secondary address of an OCS or OFCS; both are provided together. -/
structure ChargingAddresses where
  primary : String
  secondary : String
  deriving DecidableEq, Repr

/-- The `Charging-Information` content, provided only with the initial provisioning. -/
@[req "REQ-29212-4.5.4.1-001" "REQ-29212-4.5.4.1-003"]
structure ChargingInformation where
  ofcs : Option ChargingAddresses := none
  ocs : Option ChargingAddresses := none
  deriving DecidableEq, Repr

/-- The provided addresses overwrite the predefined ones, only on the initial provisioning.
Addresses without charged rules are accepted: rules may follow. -/
@[req "REQ-29212-4.5.4.1-002" "REQ-29212-4.5.4.1-004"]
def applyChargingInformation (initial : Bool) (predefined provided : ChargingInformation) :
    ChargingInformation :=
  if initial then
    { ofcs := provided.ofcs <|> predefined.ofcs, ocs := provided.ocs <|> predefined.ocs }
  else predefined

/-- Where the OCS is. -/
inductive OcsSelection where
  | configured (addresses : ChargingAddresses)
  /-- Home network domain name built from the MCC and MNC of the IMSI (TS 23.003 clause 25). -/
  | fromImsi (mcc mnc : String)
  deriving DecidableEq, Repr

/-- OCS selection: supplied by the PCRF, the Charging Characteristics or predefined; failing
all of these, derived from the IMSI. -/
@[req "REQ-29212-4.5.4.1-005"]
def selectOcs (pcrf chargingCharacteristics predefined : Option ChargingAddresses)
    (mcc mnc : String) : OcsSelection :=
  match pcrf <|> chargingCharacteristics <|> predefined with
  | some a => .configured a
  | none => .fromImsi mcc mnc

/-- The charging method of a rule: its own, else the default provided by the PCRF, else the
preconfigured default of the PCEF. -/
@[req "REQ-29212-4.5.4.2-001" "REQ-29212-4.5.4.2-005"]
def chargingMethodFor (r : Rule) (pcrfDefault preconfigured : Option ChargingMethod) :
    Option ChargingMethod :=
  r.charging <|> pcrfDefault <|> preconfigured

/-- The default charging method sent with the initial request, when preconfigured, and by the
PCRF in the initial answer. -/
@[req "REQ-29212-4.5.4.2-002" "REQ-29212-4.5.4.2-003" "REQ-29212-4.5.4.2-004"]
def defaultChargingAvps : Option ChargingMethod → List String
  | some m => (if m.online then ["Online"] else []) ++ (if m.offline then ["Offline"] else [])
  | none => []

/-- The charging correlation request: the event trigger `CHARGING_CORRELATION_EXCHANGE` (28) if
not yet armed, and the `Charging-Correlation-Indicator` in the rule install. -/
@[req "REQ-29212-4.5.4.4-001" "REQ-29212-4.5.4.4-002"]
def correlationRequest (idKnown : Bool) (armed : List Nat) : Option (List Nat × Bool) :=
  if idKnown then none
  else some (if armed.contains 28 then armed else armed ++ [28], true)

/-- The PCEF returns the identifier of the dynamic rules that carried the indicator, when the
event trigger 28 is armed. -/
@[req "REQ-29212-4.5.4.4-003" "REQ-29212-4.5.4.4-004"]
def correlationReport (armed : List Nat) (indicated : List String) (idOf : String → Option Nat) :
    List (String × Nat) :=
  if armed.contains 28 then indicated.filterMap (fun n => (idOf n).map (n, ·)) else []

end FiveGLean.TS29212
