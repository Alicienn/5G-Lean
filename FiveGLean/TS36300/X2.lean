/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.DualConnectivity
import FiveGLean.TS36300.Signalling

/-!
# TS 36.300 clause 20.2: X2 procedures (stage 2)

The detailed procedures are in the X2AP model (TS 36.423); here are the stage 2 additions.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-- A NAS message the eNB got from the MME during an X2 handover is handled as in the NAS
transport of S1. -/
inductive NasHandling where | asInS1NasTransport
  deriving DecidableEq, Repr

@[req "REQ-36300-20.2.2.1-001"]
def nasDuringX2Handover (_nas : List Nat) : NasHandling := .asInS1NasTransport

/-- The bearers for which dual connectivity (or EN-DC) is to be configured go in the addition
request. -/
structure AdditionRequest where
  target : String
  bearers : List ScgBearer
  deriving Repr

@[req "REQ-36300-20.2.2.2-001"]
def senbAdditionRequest (bearers : List ScgBearer) : AdditionRequest := ⟨"SeNB", bearers⟩

@[req "REQ-36300-20.2.2.20-001"]
def sgnbAdditionRequest (bearers : List ScgBearer) : AdditionRequest := ⟨"SgNB", bearers⟩

theorem request_carries_bearers (b : List ScgBearer) :
    (senbAdditionRequest b).bearers = b ∧ (sgnbAdditionRequest b).bearers = b := ⟨rfl, rfl⟩

/-- With inter-eNB CoMP the eNB signals hypotheses and benefit metrics to its neighbours. -/
@[req "REQ-36300-20.2.2.6-001"]
def loadIndicationComp (compEnabled : Bool) (neighbours : List Nat)
    (hypotheses : List (Nat × Int)) : List (Nat × List (Nat × Int)) :=
  if compEnabled then neighbours.map fun n => (n, hypotheses) else []

/-- The former serving eNB matches the context of a failed UE or analyses the RLF report, and
may then prepare a handover towards the eNB that signalled the failure. -/
structure FailureContext where
  cRnti : Nat
  shortMacI : Nat
  report : Option (List Nat)
  deriving DecidableEq, Repr

@[req "REQ-36300-20.2.2.12-001"]
def matchContext (contexts : List FailureContext) (cRnti shortMacI : Nat) :
    Option FailureContext :=
  contexts.find? fun c => c.cRnti = cRnti && c.shortMacI = shortMacI

@[req "REQ-36300-20.2.2.12-002"]
def handoverTowardsReporter (ctx : Option FailureContext) (reporter : Nat) : Option Nat :=
  ctx.map fun _ => reporter

theorem no_context_no_handover (r : Nat) : handoverTowardsReporter none r = none := rfl

/-- On a successful X2 Removal both eNBs drop the signalling connection and may free the
resources; the initiator may give a removal threshold. -/
structure X2Link where
  connected : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-36300-20.2.2.18-001"]
def x2AfterRemoval (success : Bool) (a b : X2Link) : X2Link × X2Link :=
  if success then (⟨false⟩, ⟨false⟩) else (a, b)

theorem removal_both_sides (a b : X2Link) : (x2AfterRemoval true a b).1.connected = false ∧
    (x2AfterRemoval true a b).2.connected = false := ⟨rfl, rfl⟩

@[req "REQ-36300-20.2.2.18-002"]
def removalAllowed (threshold : Option Nat) (activeSignalling : Nat) : Bool :=
  threshold.all fun t => activeSignalling ≤ t

/-- At re-establishment the new eNB may give a data forwarding address per E-RAB to the old one
when the old eNB proposed downlink forwarding. -/
@[req "REQ-36300-20.2.2.19-001"]
def forwardingAddressIndication (oldProposed : Bool) (erabs : List Nat) (address : Nat → Nat) :
    List (Nat × Nat) :=
  if oldProposed then erabs.map fun e => (e, address e) else []

theorem no_proposal_no_address (e : List Nat) (a : Nat → Nat) :
    forwardingAddressIndication false e a = [] := rfl

end FiveGLean.TS36300
