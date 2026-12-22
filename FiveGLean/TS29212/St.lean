/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.SdPolicy

/-!
# TS 29.212 clause 4c: traffic steering on St

The PCRF controls the steering of traffic by ADC rules at a Traffic Steering Support Function
(TSSF).
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The PCRF decides steering policies and tells the TSSF by ADC rules. -/
@[req "REQ-29212-4.6-586" "REQ-29212-4.6-587" "REQ-29212-4.6-588" "REQ-29212-4.6-593"]
def needsSteering (policy : Option String) (rules : List AdcRule) : List AdcRule :=
  match policy with
  | some p => rules.map (fun r => { r with steering := some p })
  | none => []

/-- A traffic steering ADC rule: name, application or flows, precedence and a steering policy. -/
structure SteeringRule where
  rule : AdcRule
  precedence : Option Nat
  policyUl : Option String
  policyDl : Option String
  deriving Repr

@[req "REQ-29212-4.6-594" "REQ-29212-4.6-595" "REQ-29212-4.6-596" "REQ-29212-4.6-597"]
def SteeringRule.valid (s : SteeringRule) : Bool :=
  !s.rule.name.isEmpty && s.rule.wellFormed && s.precedence.isSome &&
  (s.policyUl.isSome || s.policyDl.isSome)

@[req "REQ-29212-4.6-598"]
theorem SteeringRule.valid_policy (s : SteeringRule) (h : s.valid = true) :
    s.policyUl.isSome = true ∨ s.policyDl.isSome = true := by
  simp [SteeringRule.valid] at h
  exact h.2

/-- The Request-Type of a `TDF-Session-Request`. -/
inductive StRequestType where
  | initialRequest
  | updateRequest
  deriving DecidableEq, Repr

def StRequestType.code : StRequestType → Nat
  | .initialRequest => 0
  | .updateRequest => 1

/-- Without a St session the PCRF opens one; with one it updates it, installing and removing
rules. -/
@[req "REQ-29212-4.6-589" "REQ-29212-4.6-590" "REQ-29212-4.6-592"]
def stRequestType (active : Bool) : StRequestType :=
  if active then .updateRequest else .initialRequest

/-- The initial request carries the UE addresses, the rules and, if required, the PDN. -/
@[req "REQ-29212-4.6-591"]
def stInitialAvps (ipv4 ipv6 : Option Nat) (pdn : Option String) (requirePdn : Bool) :
    List String :=
  present "Framed-IP-Address" ipv4 ++ present "Framed-IPv6-Prefix" ipv6 ++ ["ADC-Rule-Install"] ++
  (if requirePdn then present "Called-Station-Id" pdn else [])

/-- The operations on the ADC rules of the TSSF are those of the Sd rules. -/
@[req "REQ-29212-4.6-599" "REQ-29212-4.6-600" "REQ-29212-4.6-601" "REQ-29212-4.6-602"]
def applyStOp (predefined : List AdcGroup) (table : List AdcRule) (op : AdcOp) : List AdcRule :=
  applyAdcOp predefined table op

@[req "REQ-29212-4.6-603" "REQ-29212-4.6-604" "REQ-29212-4.6-605" "REQ-29212-4.6-606"]
def applyStOps (predefined : List AdcGroup) (table : List AdcRule) (ops : List AdcOp) :
    List AdcRule := applyAdcOps predefined table ops

/-- A definition of an existing rule overwrites what it gives and keeps the rest. -/
@[req "REQ-29212-4.6-607" "REQ-29212-4.6-608" "REQ-29212-4.6-609" "REQ-29212-4.6-610"]
def stMerge (old new : AdcRule) : AdcRule := old.merge new

@[req "REQ-29212-4.6-611" "REQ-29212-4.6-612"]
theorem st_remove_absent (p : List AdcGroup) (t : List AdcRule) (n : String) :
    ∀ r ∈ applyStOp p t (.remove n), r.name ≠ n := adc_remove_absent p t n

/-- The TSSF applies the rules to the traffic of the UE addresses and, if given, the PDN. -/
@[req "REQ-29212-4.6-613"]
def tssfApplies (addresses : List Nat) (pdn : Option String) (address : Nat)
    (packetPdn : String) : Bool :=
  tdfApplies addresses address && (pdn.map (· == packetPdn)).getD true

/-- After an event the PCRF may re-install, modify or remove rules; with a PCEF/TDF steering and
a TSSF both, TS 23.203 clause 6.1.17 applies. -/
@[req "REQ-29212-4.6-614" "REQ-29212-4.6-615"]
def stReaction (needsChange : Bool) (ops : List AdcOp) : List AdcOp := reactsToEvent needsChange ops

/-- The traffic detection information goes with the service data flow; marking and application
identifiers match the steering policy values. -/
@[req "REQ-29212-4.6-616" "REQ-29212-4.6-617" "REQ-29212-4.6-618"]
def detectionAligned (tosDetection steeringValue : Option Nat)
    (appConfigured : String → Option Nat) (appId : Option String) : Bool :=
  (match tosDetection with | some t => steeringValue == some t | none => true) &&
  (match appId with | some a => appConfigured a == steeringValue | none => true)

/-- The session ends with the IP-CAN session or by decision: an `STR`, after which the TSSF drops
every rule at once. -/
@[req "REQ-29212-4.6-619" "REQ-29212-4.6-620"]
def releaseStSession (ipCanEnded pcrfDecides : Bool) : Option (String × List AdcRule) :=
  if ipCanEnded || pcrfDecides then some ("STA", []) else none

/-- Failed rules come back in the answer: new ones inactive, modified ones keep the old version
unless the failure affects it. -/
@[req "REQ-29212-4.6-621" "REQ-29212-4.6-622" "REQ-29212-4.6-623" "REQ-29212-4.6-624"]
def stFailureReport (name : String) (code : Nat) (wasActive affects : Bool) : AdcReport :=
  ⟨[name], code, statusAfterFailure wasActive affects⟩

@[req "REQ-29212-4.6-625"]
def stReactsToFailure (retry : Bool) (ops : List AdcOp) : List AdcOp := reactsToEvent retry ops

/-- A rule that can no longer be enforced is reported inactive in a `TNR`. -/
@[req "REQ-29212-4.6-626" "REQ-29212-4.6-627"]
def stLostEnforcement (name : String) (code : Nat) : String × AdcReport :=
  ("TNR", ⟨[name], code, .inactive⟩)

/-- An address event of the PCEF is passed to the TSSF in an update `TSR`, with the new
address. -/
@[req "REQ-29212-4.6-628" "REQ-29212-4.6-629"]
def stAddressNotification (allocate : Bool) (address : Option Nat) : StRequestType × List String :=
  (.updateRequest,
   [if allocate then "UE_IP_ADDRESS_ALLOCATE" else "UE_IP_ADDRESS_RELEASE"] ++
   (if allocate then present "Framed-IP-Address" address else []))

/-- The TSSF follows the addresses: it applies the rules to a new one and stops for a released
one. -/
@[req "REQ-29212-4.6-630" "REQ-29212-4.6-631"]
def tssfAddresses (current : List Nat) (allocate : Bool) (address : Nat) : List Nat :=
  if allocate then addressAdded current address else addressReleased current address

theorem tssfAddresses_release (c : List Nat) (a : Nat) :
    tdfApplies (tssfAddresses c false a) a = false := tdfApplies_released c a

end FiveGLean.TS29212
