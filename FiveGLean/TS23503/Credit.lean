/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 6.1.3.3, 6.1.3.4 and 6.1.3.8: charging reports and credit management

Usage reports grouped into containers by charging key, the credit sessions of the SMF with
the CHF, and the reversal of termination actions.
-/

namespace FiveGLean.TS23503.Credit

open FiveGLean.Spec

/-! ## Reporting (6.1.3.3) -/

/-- A measured piece of traffic with the charging parameters of its rule. -/
structure Measurement where
  chargingKey : Nat
  serviceId : Option Nat := none
  sponsor : Option (String × String) := none
  serviceIdLevel : Bool := false
  online : Bool := true
  session : Nat
  volume : Nat
  deriving DecidableEq, Repr

/-- The key of a report container: the charging key, with the sponsor and application service
provider when sponsored data connectivity is charged offline, or with the service identifier
when that level of reporting is requested. -/
@[req "REQ-23503-6.1.3.3-001" "REQ-23503-6.1.3.3-002" "REQ-23503-6.1.3.3-003"
  "REQ-23503-6.1.3.3-004"]
structure ContainerKey where
  chargingKey : Nat
  sponsor : Option (String × String) := none
  serviceId : Option Nat := none
  deriving DecidableEq, Repr

/-- The key of a measurement. -/
def keyOf (m : Measurement) : ContainerKey :=
  { chargingKey := m.chargingKey,
    sponsor := if m.online then none else m.sponsor,
    serviceId := if m.serviceIdLevel then m.serviceId else none }

/-- A report holds one container per key, each with the volume of the measurements of that
key, on the basis of the detection and measurement of one PDU Session. -/
@[req "REQ-23503-6.1.3.3-005" "REQ-23503-6.1.3.3-006"]
def report (session : Nat) (ms : List Measurement) : List (ContainerKey × Nat) :=
  let own := ms.filter (·.session == session)
  ((own.map keyOf).eraseDups).map fun k =>
    (k, ((own.filter fun m => keyOf m == k).map (·.volume)).sum)

theorem report_other_session (s : Nat) (ms : List Measurement) (m : Measurement)
    (h : m.session ≠ s) : report s (m :: ms) = report s ms := by
  have : (m.session == s) = false := by simpa using h
  simp [report, this]

#guard report 1 [{ chargingKey := 7, session := 1, volume := 3 },
  { chargingKey := 7, session := 1, volume := 4 },
  { chargingKey := 9, session := 1, volume := 1 },
  { chargingKey := 7, session := 2, volume := 100 }] ==
  [({ chargingKey := 7 }, 7), ({ chargingKey := 9 }, 1)]

/-! ## Credit management (6.1.3.4) -/

/-- The credit state of one charging key. -/
inductive CreditState where
  | idle | requested | granted (quota : Nat) | exhausted
  deriving DecidableEq, Repr

/-- When the SMF asks for credit: with the activation of the rule, or on the first packet of
the service, by operator configuration. -/
@[req "REQ-23503-6.1.3.4-004"]
inductive RequestPoint where
  | onActivation | onFirstPacket
  deriving DecidableEq, Repr

/-- Events of a charging key at the SMF. -/
inductive CreditEvent where
  | ruleActivated | firstPacket
  | chfGrant (quota : Nat) | chfDeny
  | used (amount : Nat)
  deriving DecidableEq, Repr

/-- Credit management applies to online charged flows only, per charging key; the SMF asks
for credit for each key, and the CHF grants or denies it, controlling the rating. -/
@[req "REQ-23503-6.1.3.4-001" "REQ-23503-6.1.3.4-003" "REQ-23503-6.1.3.4-005"
  "REQ-23503-6.1.3.4-006"]
def step (p : RequestPoint) (online : Bool) (s : CreditState) (e : CreditEvent) :
    CreditState :=
  if !online then s else
  match s, e with
  | .idle, .ruleActivated => if p = .onActivation then .requested else .idle
  | .idle, .firstPacket => if p = .onFirstPacket then .requested else .idle
  | .requested, .chfGrant q => if q = 0 then .exhausted else .granted q
  | .requested, .chfDeny => .exhausted
  | .granted q, .used a => if q ≤ a then .exhausted else .granted (q - a)
  | .exhausted, .chfGrant q => if q = 0 then .exhausted else .granted q
  | s, _ => s

theorem step_offline (p : RequestPoint) (s : CreditState) (e : CreditEvent) :
    step p false s e = s := rfl

/-- Credit is only ever granted by the CHF. -/
theorem granted_from_chf {p o s e q} (h : step p o s e = .granted q)
    (hs : ∀ q', s ≠ .granted q') : ∃ q'', e = .chfGrant q'' := by
  cases o <;> cases s <;> cases e <;> cases p <;> simp [step] at h <;> try exact ⟨_, rfl⟩
  all_goals first | exact absurd rfl (hs _) | (split at h <;> first | cases h | exact ⟨_, rfl⟩)

/-- The SMF should open one charging session with the CHF for each PDU Session subject to
charging. -/
@[req "REQ-23503-6.1.3.4-002"]
def openSession (sessions : List Nat) (pdu : Nat) (subjectToCharging : Bool) : List Nat :=
  if subjectToCharging && !sessions.contains pdu then pdu :: sessions else sessions

theorem openSession_once (s : List Nat) (p : Nat) (h : p ∈ s) : openSession s p true = s := by
  simp [openSession, h]

/-- At establishment and modification the credit request uses the QoS after policy
enforcement, even if the AMF and RAN were not told of it yet. -/
@[req "REQ-23503-6.1.3.4-007"]
def creditQos (enforced : Option Nat) (requested : Nat) : Nat := enforced.getD requested

/-- The CHF's event triggers cause usage reporting and a credit request; the CHF may at any
time subscribe to changes of UE presence in a presence reporting area. -/
@[req "REQ-23503-6.1.3.4-008" "REQ-23503-6.1.3.4-009"]
def onChfEvent (armed : List String) (event : String) : Bool × Bool :=
  if armed.contains event then (true, true) else (false, false)

/-- With the out of credit trigger, the SMF tells the PCF the rules without credit and the
termination action applied. -/
@[req "REQ-23503-6.1.3.4-010"]
def outOfCreditReport (armed : Bool) (rules : List (Nat × Nat)) (key : Nat) (action : String) :
    Option (List Nat × String) :=
  if armed then some ((rules.filter (·.2 == key)).map (·.1), action) else none

/-! ## Termination action (6.1.3.8) -/

/-- The termination action of a rule, and its reversal. -/
structure RuleAction where
  rule : Nat
  chargingKey : Nat
  applied : Option String := none
  deriving DecidableEq, Repr

/-- When credit is available again, the SMF reverts the termination action instructions of
all rules of the charging key. -/
@[req "REQ-23503-6.1.3.8-001"]
def revert (key : Nat) (rules : List RuleAction) : List RuleAction :=
  rules.map fun r => if r.chargingKey == key then { r with applied := none } else r

theorem revert_clears (k : Nat) (rules : List RuleAction) :
    ∀ r ∈ revert k rules, r.chargingKey = k → r.applied = none := by
  intro r hr hk
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
  by_cases h : (x.chargingKey == k) = true
  · simp only [h, ite_true]
  · rw [ite_eq_right h] at hk
    exact absurd (by simpa using hk) h

end FiveGLean.TS23503.Credit
