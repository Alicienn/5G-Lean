/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clause 6.2.3 and Annex C: the Application Function

What an AF exchanges with the PCF, directly or through the NEF, and the support of AFs
using the Rx interface.
-/

namespace FiveGLean.TS23503.Af

open FiveGLean.Spec

/-- How an AF reaches the PCF (or the TSCTSF). -/
inductive Path where
  | direct | viaNef
  deriving DecidableEq, Repr

/-- An AF that the operator does not allow to interact directly uses the network capability
exposure framework through the NEF, for the PCF and for the TSCTSF. -/
@[req "REQ-23503-6.2.3-001" "REQ-23503-6.2.3-002" "REQ-23503-6.2.3-016"]
def path (operatorAllowsDirect : Bool) : Path :=
  if operatorAllowsDirect then .direct else .viaNef

theorem not_allowed_uses_nef : path false = .viaNef := rfl

/-- What an AF sends to the PCF. -/
@[req "REQ-23503-6.2.3-004" "REQ-23503-6.2.3-009" "REQ-23503-6.2.3-010" "REQ-23503-6.2.3-011"]
inductive Request where
  | session (flows : List String) (instructions : Bool)
  | backgroundTransfer (volume ueCount : Nat)
  | plannedTransfer (qos : String)
  | sponsored (sponsor : String) (usageThreshold : Option Nat)
  | urspGuidance (guidance : String)
  deriving DecidableEq, Repr

/-- The AF may send guidance to the PCF for determining the URSP rules of a UE. -/
@[req "REQ-23503-6.2.3-015"]
def urspGuidance (guidance : String) : Request := .urspGuidance guidance

/-- An AF may talk to several PCFs; a time window for a planned transfer with QoS goes
through the NEF. -/
@[req "REQ-23503-6.2.3-003"]
def pcfsFor (flows : List (String × Nat)) : List Nat := (flows.map (·.2)).eraseDups

/-- What an AF receives from the PCF: an acceptable alternative when the service information
is refused, notifications of events, the termination of a session. -/
@[req "REQ-23503-6.2.3-005" "REQ-23503-6.2.3-008" "REQ-23503-6.2.3-013"]
inductive Indication where
  | notAccepted (acceptable : Option String)
  | event (name : String)
  | terminate (psToCs : Bool)
  | unreachable (maxWait : Option Nat)
  | reachable
  deriving DecidableEq, Repr

/-- A termination indication may say the transmission resources were lost by PS to CS
handover. -/
@[req "REQ-23503-6.2.3-014"]
def lostByHandover : Indication → Bool
  | .terminate b => b
  | _ => false

/-- For events of the session or QoS Flow, including sponsored data and QoS measurements,
the AF subscribes; it may tell the PCF to act on the information it has. -/
@[req "REQ-23503-6.2.3-006" "REQ-23503-6.2.3-007" "REQ-23503-6.2.3-012" "REQ-23503-6.2.3-017"]
def subscribe (subscriptions : List String) (event : String) : List String :=
  if subscriptions.contains event then subscriptions else event :: subscriptions

theorem subscribe_present (s : List String) (e : String) : e ∈ subscribe s e := by
  unfold subscribe
  split
  · rename_i h
    simpa using h
  · exact List.mem_cons_self

/-- The AF may send its periodicity in each direction. -/
@[req "REQ-23503-6.2.3-018"]
structure Periodicity where
  uplinkMs : Option Nat := none
  downlinkMs : Option Nat := none
  deriving DecidableEq, Repr

/-- The maximum waiting time of the AF after a temporary unreachability: it stops the timer
when the UE is reachable again and may ask for resources. -/
@[req "REQ-23503-6.2.3-019" "REQ-23503-6.2.3-020"]
def onIndication (timer : Option Nat) : Indication → Option Nat × Bool
  | .unreachable w => (w, false)
  | .reachable => (none, true)
  | _ => (timer, false)

theorem reachable_stops (t : Option Nat) : onIndication t .reachable = (none, true) := rfl

/-! ## Annex C: AFs using Rx -/

/-- The PCF supports over Rx the IMS procedures of the main body, so that services such as
IMS and Mission Critical Push To Talk interwork. -/
@[req "REQ-23503-C-001"]
def rxProcedures : List String :=
  ["service authorization", "event notification", "session termination"]

/-- Over Rx, for an emergency session, the PCF gives the IMEI and the IMSI and MSISDN, if
available, when the P-CSCF asks for them. -/
@[req "REQ-23503-C-002"]
def emergencyIdentifiers (requested : Bool) (imei imsi msisdn : Option String) :
    List String :=
  if requested then imei.toList ++ imsi.toList ++ msisdn.toList else []

theorem emergencyIdentifiers_unrequested (a b c : Option String) :
    emergencyIdentifiers false a b c = [] := rfl

end FiveGLean.TS23503.Af
