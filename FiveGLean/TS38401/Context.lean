/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# UE, bearer, MBS and A-IoT contexts (TS 38.401 clauses 6.4 to 6.6)
-/

namespace FiveGLean.TS38401

/-- The minimum content of an NG-RAN node UE context. -/
structure UeContext where
  ueState : List UInt8
  security : List UInt8
  capability : List UInt8
  /-- AP IDs of the UE-associated logical NG-connection (AMF and RAN side). -/
  ngIds : Nat × Nat
  deriving DecidableEq, Repr

/-- The events after which a node establishes a UE context. -/
inductive ContextTrigger where
  | rrcConnectedCompleted
  | handoverResourceAllocationCompleted
  | snAdditionPreparationCompleted
  deriving DecidableEq, Repr

/-- A UE context is established at one of the triggers, and only when every
mandatory item is known. -/
@[req "REQ-38401-6.4-001"]
def establishUeContext (_ : ContextTrigger) (st sec cap : Option (List UInt8))
    (ng : Option (Nat × Nat)) : Option UeContext := do
  some { ueState := ← st, security := ← sec, capability := ← cap, ngIds := ← ng }

/-- No context exists with a mandatory item missing. -/
theorem establishUeContext_complete {tr st sec cap ng c}
    (h : establishUeContext tr st sec cap ng = some c) :
    st = some c.ueState ∧ sec = some c.security ∧ cap = some c.capability ∧
      ng = some c.ngIds := by
  cases st <;> cases sec <;> cases cap <;> cases ng <;>
    simp [establishUeContext] at h
  subst h; simp

/-- The bearer context of a UE in a gNB-CU-UP. Each list may be empty. -/
@[req "REQ-38401-6.4-002"]
structure BearerContext where
  drbs : List Nat := []
  pduSessions : List Nat := []
  qosFlows : List Nat := []
  deriving DecidableEq, Repr

/-- The state of a UE at a node: the logical connection and the UE context are
independent, the connection may exist first. -/
structure UeAssociation where
  connection : Option (Nat × Nat) := none
  context : Option UeContext := none

/-- Establishing the logical connection (first NGAP or F1AP message exchange)
does not require a UE context. -/
@[req "REQ-38401-6.4-003" "REQ-38401-6.4-004"]
def connectBeforeContext (ids : Nat × Nat) : UeAssociation := { connection := some ids }

theorem connectBeforeContext_no_context (ids : Nat × Nat) :
    (connectBeforeContext ids).connection = some ids ∧
      (connectBeforeContext ids).context = none := ⟨rfl, rfl⟩

/-- A node retrieves the UE of a received UE-associated message by its AP ID. -/
def retrieve {β : Type} (table : List (Nat × β)) (apId : Nat) : Option β :=
  table.lookup apId

/-! ## MBS -/

/-- NG-RAN MBS session resource context: one context, possibly several NG-U
resources (one per MBS service area). -/
@[req "REQ-38401-6.5-001"]
structure MbsResourceContext where
  tmgi : Nat
  multicast : Bool
  active : Bool := true
  joinedUes : List Nat := []
  ngUResources : List (Option Nat) := []
  deriving DecidableEq, Repr

/-- MBS session context in a gNB-DU: one or several MRB contexts, one or several
F1-U tunnels. -/
@[req "REQ-38401-6.5-002"]
structure MbsDuContext where
  tmgi : Nat
  mrbs : List Nat
  f1UTunnels : List Nat
  mrbs_ne : mrbs ≠ []
  tunnels_ne : f1UTunnels ≠ []

/-- How a multicast F1-U context is scoped. -/
inductive F1UScope where
  | perDu | perCell (cell : Nat) | perAreaSession (id : Nat)
  | ptpRetransmission | ptpForwarding | ptpOnlyLeg
  deriving DecidableEq, Repr

/-- Several multicast F1-U contexts may exist in parallel for one session. -/
@[req "REQ-38401-6.5-003"]
def addF1UContext (ctxs : List (Nat × F1UScope)) (tmgi : Nat) (s : F1UScope) :
    List (Nat × F1UScope) := (tmgi, s) :: ctxs

/-- The scope within which an MRB ID identifies an MRB. -/
inductive MrbIdScope where
  | allMulticastInDu | oneSession | allBroadcast
  deriving DecidableEq, Repr

inductive MbsInterface where
  | f1 | e1 | xn | ng
  deriving DecidableEq, Repr

def mrbIdScope (multicast : Bool) (i : MbsInterface) : MrbIdScope :=
  if multicast then
    match i with
    | .f1 => .allMulticastInDu
    | .e1 | .xn | .ng => .oneSession
  else .allBroadcast

/-! ## A-IoT -/

structure AiotSessionContext where
  correlationId : Nat
  /-- One or more device contexts. -/
  devices : List Nat

@[req "REQ-38401-6.6-001"]
def addAiotDevice (c : AiotSessionContext) (d : Nat) : AiotSessionContext :=
  { c with devices := d :: c.devices }

end FiveGLean.TS38401
