/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.10: sidelink communication

Which resource pool the UE uses to transmit sidelink communication (clause
5.10.4, non relay case), which synchronisation reference it takes for V2X
sidelink (clause 5.10.8.2) and how it ranks candidate SyncRef UEs.

Relay operation, discovery and the rest of clause 5.10 are in `Procs/`. Not
modelled: sensing and the contents of the pools (a pool is a number).
-/

namespace FiveGLean.TS36331.Sidelink

/-- What the UE transmits with. -/
inductive Choice
  /-- Autonomous transmission on the listed pools. -/
  | pools (p : List Nat)
  /-- Ask E-UTRAN for scheduled resources. -/
  | request
  | none
  deriving Repr, DecidableEq

/-- The pool list of a configuration: all entries with `priorityList`, else the
first one. -/
def pick (priority : Bool) : List Nat → Choice
  | [] => .none
  | p :: rest => .pools (if priority then p :: rest else [p])

/-- What the choice depends on. -/
structure Ctx where
  inCoverage : Bool
  /-- RRC_CONNECTED and using the PCell for sidelink. -/
  onPCell : Bool
  /-- `commTxResources` set to `scheduled`. -/
  scheduled : Bool
  /-- T310, T311 or T301 runs (radio link problem or re-establishment). -/
  radioProblem : Bool
  /-- `commTxPoolExceptional` of the relevant cell, first entry. -/
  exceptional : Option Nat
  /-- A connection is being established and `sl-CommConfig` not yet received. -/
  establishing : Bool
  dedicated : List Nat
  common : List Nat
  preconfigured : List Nat
  priority : Bool

/-- Transmission resources (clause 5.10.4). -/
@[req "REQ-36331-5.10.4-002" "REQ-36331-5.10.4-003" "REQ-36331-5.10.4-004"
  "REQ-36331-5.10.4-005"]
def txResources (c : Ctx) : Choice :=
  if !c.inCoverage then pick c.priority c.preconfigured
  else if c.onPCell then
    if c.scheduled then
      match c.radioProblem, c.exceptional with
      | true, some p => .pools [p]
      | _, _ => .request
    else pick c.priority c.dedicated
  else if !c.common.isEmpty then pick c.priority c.common
  else match c.establishing, c.exceptional with
    | true, some p => .pools [p]
    | _, _ => .none

theorem pick_ne_request (b : Bool) (l : List Nat) : pick b l ≠ .request := by
  cases l <;> simp [pick]

/-- The UE only asks the network for resources when it is in coverage, on the
PCell and configured for scheduled resources. -/
theorem request_scheduled (c : Ctx) (h : txResources c = .request) :
    c.inCoverage = true ∧ c.onPCell = true ∧ c.scheduled = true := by
  unfold txResources at h
  repeat' split at h
  all_goals first
    | exact absurd h (pick_ne_request _ _)
    | simp_all

/-- Out of coverage only preconfigured pools are used. -/
theorem out_of_coverage (c : Ctx) (h : c.inCoverage = false) :
    txResources c = pick c.priority c.preconfigured := by
  simp [txResources, h]

/-- Synchronisation reference for V2X sidelink. -/
inductive SyncRef
  | cell
  | gnss
  | syncRefUE
  deriving Repr, DecidableEq

/-- `typeTxSync` of the frequency. -/
inductive TxSync
  | enb
  | gnss
  deriving Repr, DecidableEq

/-- Selection in coverage (clause 5.10.8.2): the configured type, GNSS being the
default when reliable; otherwise a detected SyncRef UE with SLSSID 0, else a
cell. -/
@[req "REQ-36331-5.10.8.2-002" "REQ-36331-5.10.8.2-003" "REQ-36331-5.10.8.2-005"
  "REQ-36331-5.10.8.2-006"]
def syncRef (type : Option TxSync) (gnssReliable slss0Suitable : Bool) : SyncRef :=
  if type == some .enb then .cell
  else if gnssReliable then .gnss
  else if slss0Suitable then .syncRefUE
  else .cell

/-- GNSS is taken only when it is reliable. -/
theorem syncRef_gnss (t : Option TxSync) (g s : Bool) (h : syncRef t g s = .gnss) :
    g = true := by
  unfold syncRef at h
  repeat' split at h
  all_goals simp_all

example : txResources ⟨true, true, true, true, some 9, false, [], [], [], false⟩ = .pools [9] := by
  decide

end FiveGLean.TS36331.Sidelink
