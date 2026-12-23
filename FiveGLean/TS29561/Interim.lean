/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Accounting

/-!
# TS 29.561 clauses 11.2.2 and 12.2.2: interim accounting

Interim updates for chargeable events, and the update of the accounting sessions when a UE
moves from 5GS to EPS. The mapping of QoS flows to EPS bearers leaves exactly one
accounting session per bearer (`one_session_per_bearer`).
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-- What happens during the life of a QoS flow and may be charged. -/
inductive Chargeable where
  | ratChange
  | dnaiChange
  | qosChange
  | timeLimit
  deriving DecidableEq, Repr

/-- An interim update is sent for a chargeable event, reported by
`Nsmf_PDUSession_UpdateSMContext`, or when an operator configured time limit expires. -/
@[req "REQ-29561-11.2.2-001" "REQ-29561-11.2.2-002" "REQ-29561-11.2.2-003"
  "REQ-29561-11.2.2-005"]
def interimOn (configured : Chargeable → Bool) (e : Chargeable) (flow : Nat) :
    Option AcctMessage :=
  if configured e then some (.interim flow) else none

@[req "REQ-29561-12.2.2-001" "REQ-29561-12.2.2-002" "REQ-29561-12.2.2-003"
  "REQ-29561-12.2.2-005"]
theorem interim_keeps_server (c : Chargeable → Bool) (e : Chargeable) (flow : Nat)
    (s : ServerSession) (m : AcctMessage) (h : interimOn c e flow = some m) :
    serverStep s m = s := by
  unfold interimOn at h
  split at h
  · cases h; rfl
  · cases h

/-- Without an Accounting-Response (or Answer) the SMF may delete the QoS flow. -/
@[req "REQ-29561-11.2.2-004" "REQ-29561-12.2.2-004"]
def afterInterim (flows : List Nat) (flow : Nat) (answered deleteOnSilence : Bool) : List Nat :=
  if !answered && deleteOnSilence then flows.erase flow else flows

theorem afterInterim_answered (fs : List Nat) (f : Nat) (d : Bool) :
    afterInterim fs f true d = fs := rfl

/-! ## Move from 5GS to EPS (no authentication impact) -/

/-- The attributes of the accounting update that the EPS adds. -/
structure EpsUpdate where
  accountingSession : Nat
  ratType : String
  sgwAddress : Nat
  nsapi : Nat
  userLocation : Option String
  qosProfile : Option String
  chargingId : Option ChargingAttr
  packetFilters : List String
  deriving DecidableEq, Repr

/-- The move is detected when the S-GW sends the Modify Bearer Request or the Create Session
Request. -/
inductive MoveSignal where
  | modifyBearer
  | createSession
  | other
  deriving DecidableEq, Repr

@[req "REQ-29561-11.2.2-006" "REQ-29561-12.2.2-006"]
def movedToEps (authImpact : Bool) : MoveSignal → Bool
  | .modifyBearer => !authImpact
  | .createSession => !authImpact
  | .other => false

/-- With one accounting session per PDU Session, it is updated with the default EPS bearer. -/
@[req "REQ-29561-11.2.2-007" "REQ-29561-12.2.2-007"]
def perSessionUpdate (acct sgw defaultEbi : Nat) (uli profile : Option String) : EpsUpdate :=
  ⟨acct, "EUTRA", sgw, defaultEbi, uli, profile, none, []⟩

/-- A QoS flow mapped to an EPS bearer updates its accounting session with the bearer. -/
@[req "REQ-29561-11.2.2-008" "REQ-29561-12.2.2-008"]
def bearerUpdate (acct sgw ebi : Nat) (uli profile : Option String)
    (newCharging : Option ChargingAttr) (filters : List String) : EpsUpdate :=
  ⟨acct, "EUTRA", sgw, ebi, uli, profile, newCharging, filters⟩

theorem updates_are_eutra (a s e : Nat) (u p : Option String) (c : Option ChargingAttr)
    (f : List String) : (bearerUpdate a s e u p c f).ratType = "EUTRA" ∧
      (perSessionUpdate a s e u p).ratType = "EUTRA" := ⟨rfl, rfl⟩

/-- The accounting sessions of the flows mapped to one EPS bearer. One is selected for the
bearer and the others are terminated. -/
structure BearerAccounts where
  kept : Option Nat
  terminated : List Nat
  deriving DecidableEq, Repr

@[req "REQ-29561-11.2.2-009" "REQ-29561-12.2.2-009"]
def selectForBearer : List Nat → BearerAccounts
  | [] => ⟨none, []⟩
  | a :: t => ⟨some a, t⟩

/-- **One session per bearer**: every session of the bearer is either the kept one or a
terminated one, and none is both. -/
theorem one_session_per_bearer (l : List Nat) (hl : l.Nodup) (hne : l ≠ []) :
    ∃ k, (selectForBearer l).kept = some k ∧ (∀ x ∈ l, x = k ∨ x ∈ (selectForBearer l).terminated)
      ∧ k ∉ (selectForBearer l).terminated := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    refine ⟨a, rfl, fun x hx => ?_, (List.nodup_cons.mp hl).1⟩
    rcases List.mem_cons.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- A flow mapped to no EPS bearer has its accounting session attached to the default bearer,
or terminated. -/
@[req "REQ-29561-11.2.2-010" "REQ-29561-12.2.2-010"]
def unmapped (attachToDefault : Bool) (acct defaultEbi : Nat) : Option (Nat × Nat) :=
  if attachToDefault then some (acct, defaultEbi) else none

end FiveGLean.TS29561
