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

/-- Where the contexts live: a new location may trigger updates of the peers. -/
@[req "REQ-23502-4.26.2-001" "REQ-23502-4.26.3-001"]
def updatePeers (peers : List Nat) (newLocation : Nat) : List (Nat × Nat) :=
  peers.map fun p => (p, newLocation)

/-- A NF being decommissioned may tell the NRF. -/
@[req "REQ-23502-4.26.4-001"]
def decommissionNotice (inform : Bool) (nf : Nat) : Option Nat :=
  if inform then some nf else none

/-- SMF context transfer: the UPF keeps the N4 session until the new SMF
re-establishes it. -/
structure UpfState where
  sessionHeld : Bool
  stored : List Nat
  deriving DecidableEq, Repr

/-- The UPF should delay the release and may reuse the stored information. -/
@[req "REQ-23502-4.26.5.3-001" "REQ-23502-4.26.5.3-003"]
def onTransferStart (info : List Nat) : UpfState := ⟨true, info⟩

/-- The release happens once the new SMF has established the session. -/
def onReestablish (s : UpfState) : UpfState := { s with sessionHeld := false }

/-- Stored information survives the release. -/
theorem reestablish_keeps (i : List Nat) : (onReestablish (onTransferStart i)).stored = i := rfl

/-- The new SMF may request SM subscription data from the UDM. -/
@[req "REQ-23502-4.26.5.3-002"]
def fetchSubscription (cached : Option Nat) (fetch : Nat) : Nat := cached.getD fetch

/-- AF operations on Enhanced Coverage Restriction. -/
inductive EcOp where
  | enable
  | disable
  | get
  deriving DecidableEq, Repr

/-- The UDM holds the status, retrieving it from the UDR for a query. -/
@[req "REQ-23502-4.27.1-001" "REQ-23502-4.27.1-002"]
def ecStep (restricted : Bool) : EcOp → Bool × Bool
  | .enable => (true, true)
  | .disable => (false, false)
  | .get => (restricted, restricted)

/-- A query never changes the restriction. -/
theorem get_keeps (r : Bool) : (ecStep r .get).1 = r := rfl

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

/-- Distribution of the 5G clock and of (g)PTP may be controlled by subscription
data, which holds the error budget, active times, coverage area, clock quality
detail and acceptance criteria. -/
@[req "REQ-23502-4.28.1-001" "REQ-23502-4.28.2.1-001" "REQ-23502-4.28.3.1-001"]
def activeAt (p : AstParameters) (t : Nat) : Bool :=
  p.enabled && (p.activeTimes.isEmpty || p.activeTimes.any fun w => w.1 ≤ t && t ≤ w.2)

/-- The AMF stores the indication and parameters in the UE context and the NG-RAN
stores them in its UE Context. -/
@[req "REQ-23502-4.28.2.1-002" "REQ-23502-4.28.2.1-005"]
def storeContext (supported : Bool) (p : AstParameters) : Option AstParameters :=
  if supported then some p else none

/-- With a coverage area the AMF decides activation from the UE location and sends
the reconnection indication in the UE configuration update. -/
@[req "REQ-23502-4.28.2.1-003" "REQ-23502-4.28.2.1-004"]
def activateInArea (p : AstParameters) (tai : Nat) : Bool :=
  p.enabled && (p.coverage.isEmpty || p.coverage.contains tai)

/-- Outside a configured coverage area the service is deactivated. -/
theorem inactive_outside (p : AstParameters) (t : Nat) (h : p.coverage ≠ [])
    (hn : t ∉ p.coverage) : activateInArea p t = false := by
  simp [activateInArea, h, hn]

/-- The SMF may ask for immediate reporting of a usage reporting rule when a new gNB
or I-UPF is received for the session. -/
@[req "REQ-23502-4.29.2-001"]
def reportNow (newGnb newIUpf : Bool) : Bool := newGnb || newIUpf

end FiveGLean.TS23502.ContextTransfer
