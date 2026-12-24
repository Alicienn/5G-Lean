/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: NF context transfer, Enhanced Coverage restriction, time
synchronization without an AF request and energy information
(clauses 4.26 to 4.29)
-/

namespace FiveGLean.TS23502.ContextTransfer

open FiveGLean.Spec

/-- A context transfer may trigger procedures that give every NF/NF Service that needs it
the new context location: (service, location). -/
@[req "REQ-23502-4.26.2-001" "REQ-23502-4.26.3-001"]
def updatePeers (trigger : Bool) (needed : List Nat) (newLocation : Nat) : List (Nat × Nat) :=
  if trigger then needed.map fun p => (p, newLocation) else []

/-- An NF about to be decommissioned may tell the NRF: (to, notice, NF). -/
@[req "REQ-23502-4.26.4-001"]
def decommissionNotice (inform : Bool) (oldNf : Nat) : Option (String × String × Nat) :=
  if inform then some ("NRF", "about to be decommissioned", oldNf) else none

/-- Whether the UPF releases the N4 session of the old SMF now: when told that it will be
re-established, a UPF that supports it keeps the session until the new SMF has
established it. -/
@[req "REQ-23502-4.26.5.3-001"]
def releaseN4Now (reestablishmentFlag supported newEstablished : Bool) : Bool :=
  !(reestablishmentFlag && supported) || newEstablished

/-- When no deregistration came and the timer expired, the old SMF re-establishes the N4
session, for which the UPF may use the information it stored. -/
@[req "REQ-23502-4.26.5.3-003"]
def oldSmfReestablishment (deregistered timerExpired useStored : Bool)
    (stored fromSmf : List Nat) : Option (List Nat) :=
  if !deregistered && timerExpired then some (if useStored then stored else fromSmf) else none

/-- The new SMF may request the SM subscription data from the UDM. -/
@[req "REQ-23502-4.26.5.3-002"]
def fetchSubscription (request : Bool) (supi : Nat) : Option (String × String × Nat) :=
  if request then some ("UDM", "SM subscription data request", supi) else none

/-- AF operations on Enhanced Coverage Restriction. -/
inductive EcOp where
  | enable
  | disable
  | get
  deriving DecidableEq, Repr

/-- The AF may enable or disable Enhanced Coverage Restriction with an Update Request, or
query it with a Get Request: (from, to, message). -/
@[req "REQ-23502-4.27.1-001"]
def ecRequest (send : Bool) (op : EcOp) : Option (String × String × String) :=
  if send then
    some ("AF", "NEF", if op == .get then "Nnef_ECRestriction_Get Request"
      else "Nnef_ECRestriction_Update Request")
  else none

/-- On a Nudm_SDM_Get Request the UDM may retrieve the status from the UDR and skip
steps 5 and 6: (from, service operation, skipped steps). -/
@[req "REQ-23502-4.27.1-002"]
def udmQueryStatus (sdmGet retrieve : Bool) : Option (String × String × List Nat) :=
  if sdmGet && retrieve then some ("UDR", "Nudr_DM_Query Request", [5, 6]) else none

/-- Access stratum time synchronization parameters from subscription data. -/
structure AstParameters where
  enabled : Bool
  errorBudget : Option Nat := none
  activeTimes : List (Nat × Nat) := []
  coverage : List Nat := []
  detailLevel : Option Nat := none
  acceptance : Option Nat := none
  reconnectionIndication : Bool := false
  deriving DecidableEq, Repr

/-- The two time synchronization distribution services. -/
inductive TimeService where
  | accessStratum
  | gptp
  deriving DecidableEq, Repr

/-- The distribution of the 5G clock and of (g)PTP may be controlled by subscription
data. -/
@[req "REQ-23502-4.28.1-001"]
def controlledBySubscription (useSubscription default_ : Bool)
    (subscribed : TimeService → Option Bool) (service : TimeService) : Bool :=
  if useSubscription then (subscribed service).getD default_ else default_

/-- The Access and Mobility Subscription data with the service authorization may further
include the Uu error budget, periods of active times, a coverage area, the clock quality
detail level and the acceptance criteria. -/
@[req "REQ-23502-4.28.2.1-001"]
def subscriptionData (authorized : Bool) (errorBudget : Option Nat)
    (periods : List (Nat × Nat)) (area : List Nat) (detailLevel acceptance : Option Nat) :
    AstParameters :=
  { enabled := authorized, errorBudget := errorBudget, activeTimes := periods,
    coverage := area, detailLevel := detailLevel, acceptance := acceptance }

/-- Whether the time is inside the active periods of an authorized service. -/
def activeAt (p : AstParameters) (t : Nat) : Bool :=
  p.enabled && (p.activeTimes.isEmpty || p.activeTimes.any fun w => w.1 ≤ t && t ≤ w.2)

/-- Without an AF request, the TSCTSF may use the subscription data to control the
(g)PTP based distribution: (controller, subscribed setting). -/
@[req "REQ-23502-4.28.3.1-001"]
def gptpFromSubscription (use_ : Bool) (afRequest subscription : Option Nat) :
    Option (String × Nat) :=
  if use_ && afRequest.isNone then subscription.map fun s => ("TSCTSF", s) else none

/-- The AMF stores the indication and parameters in the UE context and the NG-RAN
stores them in its UE Context. -/
@[req "REQ-23502-4.28.2.1-002" "REQ-23502-4.28.2.1-005"]
def storeContext (supported : Bool) (p : AstParameters) : Option AstParameters :=
  if supported then some p else none

/-- With a coverage area the AMF decides activation from the UE location. -/
@[req "REQ-23502-4.28.2.1-003"]
def activateInArea (p : AstParameters) (tai : Nat) : Bool :=
  p.enabled && (p.coverage.isEmpty || p.coverage.contains tai)

/-- Outside a configured coverage area the service is deactivated. -/
theorem inactive_outside (p : AstParameters) (t : Nat) (h : p.coverage ≠ [])
    (hn : t ∉ p.coverage) : activateInArea p t = false := by
  simp [activateInArea, h, hn]

/-- Having received Coverage Area information, the AMF sends the UE reconnection
indication to the UE in a configuration update, by registration or by the UE
Configuration Update procedure: (to, procedure, indication). -/
@[req "REQ-23502-4.28.2.1-004"]
def sendReconnection (coverageReceived byRegistration : Bool) :
    Option (String × String × String) :=
  if coverageReceived then
    some ("UE", if byRegistration then "Registration" else "UE Configuration Update",
      "UE reconnection indication")
  else none

/-- For a configured Usage Reporting Rule, the SMF may request immediate reporting of the
current values when it receives a new gNB ID or I-UPF ID for the PDU Session. -/
@[req "REQ-23502-4.29.2-001"]
def reportNow (request : Bool) (rule : Option Nat) (newGnb newIUpf : Bool) :
    Option (String × Nat) :=
  rule.bind fun r =>
    if request && (newGnb || newIUpf) then some ("immediate reporting", r) else none

end FiveGLean.TS23502.ContextTransfer
