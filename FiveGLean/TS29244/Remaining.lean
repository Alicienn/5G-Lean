/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244: statements of clauses 4, 5.2, 5.4, 6.2, 7.4.6 and 8.1.2 not covered
by the modules of those clauses
-/

namespace FiveGLean.TS29244.Remaining

/-- Protocol stacks of the control plane (4.1) and user plane, and the free
choice of layers 1 and 2. -/
@[req "REQ-29244-4.1-001" "REQ-29244-4.1-002" "REQ-29244-4.4-001" "REQ-29244-4.5-001"]
inductive Layer2 where
  | ethernet
  | other (name : String)
  deriving DecidableEq, Repr

/-- Packet replication uses of the 5.2.1 provisioning: VN group broadcast, IPTV
and MBS individual delivery. -/
@[req "REQ-29244-5.2.1-027" "REQ-29244-5.2.1-030" "REQ-29244-5.2.1-033"]
inductive Replication where
  | vnBroadcast
  | iptv
  | mbsIndividual
  deriving DecidableEq, Repr

/-- A usage report is sent soon after the monitoring time. -/
@[req "REQ-29244-5.2.2.3.1-019"]
def monitoringDue (now monitoringTime maxDelay : Nat) : Bool :=
  decide (monitoringTime ≤ now) && decide (now ≤ monitoringTime + maxDelay)

/-- What the CP function may do after a usage report. -/
@[req "REQ-29244-5.2.2.3.1-058" "REQ-29244-5.2.2.3.1-059" "REQ-29244-5.2.2.3.1-060"
  "REQ-29244-5.2.2.3.1-061"]
inductive AfterReport where
  | modifyUrr (threshold : Option Nat) (quota : Option Nat) (disable : Bool)
  | createOrModifyFar (far : Nat)
  | modifyQer (qer : Nat)
  | nothing
  deriving DecidableEq, Repr

/-- Reflective QoS, its marking and the further clause on the measurement
function. -/
@[req "REQ-29244-5.2.5.3-001" "REQ-29244-5.2.1A.1-008"]
def reflectiveQos (supported requested : Bool) : Bool := supported && requested

/-- Charging requirements of the PS domain are preserved with split nodes. -/
@[req "REQ-29244-5.4.10-001"]
def chargingPreserved (splitArchitecture requirementsKept : Bool) : Bool :=
  !splitArchitecture || requirementsKept

/-- The quota action FAR follows the service data flow handling instruction of
the PCF or local policy. -/
@[req "REQ-29244-5.4.11-005"]
def quotaActionFar (pcfInstruction localPolicy : Option Nat) : Option Nat :=
  pcfInstruction.orElse fun _ => localPolicy

/-- Load control information: implementation dependent but cheap, propagated
within an acceptable delay, and may consider used capacity and node load. -/
@[req "REQ-29244-6.2.3.2-002" "REQ-29244-6.2.3.3.2.2-002" "REQ-29244-6.2.3.3.3-001"]
def propagatedInTime (generated delivered bound : Nat) : Bool := decide (delivered ≤ generated + bound)

/-- The same for overload control information, whose calculation shall not
burden the overloaded UP function. -/
@[req "REQ-29244-6.2.4.2-002" "REQ-29244-6.2.4.2-003" "REQ-29244-6.2.4.3.3-001"]
def overloadCalculationCost (costPermille budget : Nat) : Bool := decide (costPermille ≤ budget)

/-- Priority handling works only when homogeneous: otherwise requests from
non-supporting nodes get the default priority. -/
@[req "REQ-29244-6.2.4.5.2-009"]
def priorityOf (supportsPriority : Bool) (requested fallback : Nat) : Nat :=
  if supportsPriority then requested else fallback

/-- The IEs of the Session Set Deletion Request carry the FQ-CSIDs required by the
restoration clauses. -/
@[req "REQ-29244-7.4.6.1-004" "REQ-29244-7.4.6.1-005" "REQ-29244-7.4.6.1-006"
  "REQ-29244-7.4.6.1-007"]
def fqCsidRequired (node : Nat) (affected : List (Nat × Nat)) : List Nat :=
  (affected.filter (·.1 == node)).map (·.2)

/-- The same for the remaining node types. -/
@[req "REQ-29244-7.4.6.1-008" "REQ-29244-7.4.6.1-009"]
theorem fqCsidRequired_none (node : Nat) : fqCsidRequired node [] = [] := rfl

/-- Octet numbering of variable length IEs, such as "5 to (n+4)". -/
@[req "REQ-29244-8.1.2-003"]
def lastOctet (n : Nat) : Nat := n + 4

end FiveGLean.TS29244.Remaining
