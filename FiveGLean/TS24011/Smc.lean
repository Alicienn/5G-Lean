/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.Core.Spec

/-!
# TS 24.011: the CM sublayer entity (SMC), clauses 3.2 and 5

One SMC entity handles one transaction. It sends an RPDU in CP-DATA, waits for the CP-ACK
under timer TC1*, retransmits a bounded number of times, acknowledges the CP-DATA it
receives, and returns to idle on any error. The same machine serves the circuit switched
(MM connection) and packet switched cases; the differences are fields of `SmcConfig`.
-/

namespace FiveGLean.TS24011.Smc

open FiveGLean.Core

structure SmcConfig where
  /-- Packet switched service (GPRS, EPS, 5GS) rather than an MM connection. -/
  packetSwitched : Bool
  /-- The originating side has to establish a connection before the first CP-DATA. -/
  needsConnection : Bool
  /-- The maximum number of CP-DATA retransmissions, less one. -/
  retransmissions : Fin 3
  deriving DecidableEq, Repr

/-- The maximum number of retransmissions: 1, 2 or 3, as the implementation chooses. -/
@[req "REQ-24011-5.3.2.1-004" "REQ-24011-5.3.2.2-004"]
def SmcConfig.maxRetransmissions (c : SmcConfig) : Nat := c.retransmissions.val + 1

theorem maxRetransmissions_range (c : SmcConfig) :
    1 ≤ c.maxRetransmissions ∧ c.maxRetransmissions ≤ 3 := by
  unfold SmcConfig.maxRetransmissions
  have := c.retransmissions.isLt
  omega

inductive State where
  | idle
  /-- MM (or PS signalling) connection pending, with the RPDU to send. -/
  | connectionPending (rpdu : Bytes)
  /-- Waiting for the CP-ACK of the CP-DATA holding `rpdu`. `last` marks the closing RPDU
  of the transfer (RP-ACK or RP-ERROR), `release` a release request kept for later. -/
  | waitCpAck (rpdu : Bytes) (last : Bool) (retransmitted : Nat) (release : Bool)
  /-- Connection established (in packet switched service, waiting for CP-DATA). -/
  | established
  deriving DecidableEq, Repr

inductive Event where
  /-- MNSMS-EST request from the relay layer. -/
  | establish (rpdu : Bytes)
  /-- MNSMS-DATA request from the relay layer. -/
  | dataRequest (rpdu : Bytes)
  | connectionConfirmed
  /-- CP-DATA received; `acceptable` when the CP parameters are valid and the entity can
  take it. -/
  | cpData (rpdu : Bytes) (acceptable : Bool)
  | cpAck
  | cpError
  | tc1Expiry
  | releaseRequest
  /-- Upper layer abort (MNSMS-ABORT). -/
  | upperAbort
  /-- Error inside the CP layer. -/
  | cpAbort
  | lowerLayerAbort
  | lowerLayerRelease
  deriving DecidableEq, Repr

inductive Out where
  | requestConnection
  | sendCpData (rpdu : Bytes)
  | sendCpAck
  | sendCpError
  | passToRelay (rpdu : Bytes)
  | errorToRelay
  | releaseConnection
  | startTc1
  | stopTc1
  deriving DecidableEq, Repr

/-- The release of the connection, which only the circuit switched service has. -/
def release (c : SmcConfig) : List Out := if c.packetSwitched then [] else [.releaseConnection]

/-- One step of the entity. Events that the current state does not expect leave it as it
is; the replies to unexpected messages are in the error handling (`cpReaction`). -/
def step (c : SmcConfig) : State → Event → State × List Out
  -- upper and lower layer aborts, errors: always back to idle
  | .idle, .cpError => (.idle, [.errorToRelay] ++ release c)
  | _, .cpError => (.idle, [.stopTc1, .errorToRelay] ++ release c)
  | .idle, .upperAbort => (.idle, [])
  | .connectionPending _, .upperAbort => (.idle, release c)
  | _, .upperAbort => (.idle, [.stopTc1, .sendCpError] ++ release c)
  | .idle, .cpAbort => (.idle, [])
  | _, .cpAbort => (.idle, [.stopTc1, .errorToRelay, .sendCpError])
  | .idle, .lowerLayerAbort => (.idle, [])
  | _, .lowerLayerAbort => (.idle, [.stopTc1, .errorToRelay] ++ release c)
  | .idle, .lowerLayerRelease => (.idle, [])
  | _, .lowerLayerRelease => (.idle, [.stopTc1, .errorToRelay])
  -- originating side
  | .idle, .establish r =>
    if c.needsConnection then (.connectionPending r, [.requestConnection])
    else (.waitCpAck r false 0 false, [.sendCpData r, .startTc1])
  | .connectionPending r, .connectionConfirmed =>
    (.waitCpAck r false 0 false, [.sendCpData r, .startTc1])
  | .waitCpAck r l n rel, .tc1Expiry =>
    if n < c.maxRetransmissions then (.waitCpAck r l (n + 1) rel, [.sendCpData r, .startTc1])
    else (.idle, [.errorToRelay] ++ release c)
  | .waitCpAck _ l _ rel, .cpAck =>
    if rel then (.idle, [.stopTc1] ++ release c)
    else if c.packetSwitched && l then (.idle, [.stopTc1])
    else (.established, [.stopTc1])
  | .waitCpAck r l n _, .releaseRequest => (.waitCpAck r l n true, [])
  -- terminating side and established connection
  | .idle, .cpData r true => (.established, [.sendCpAck, .passToRelay r])
  | .idle, .cpData _ false => (.idle, [.sendCpError] ++ release c)
  | .established, .cpData r true => (.established, [.sendCpAck, .passToRelay r])
  | .established, .dataRequest r => (.waitCpAck r true 0 false, [.sendCpData r, .startTc1])
  | .established, .releaseRequest => (.idle, release c)
  | s, _ => (s, [])

/-- A run of events. -/
def run (c : SmcConfig) (s : State) : List Event → State × List Out
  | [] => (s, [])
  | e :: es =>
    let r := step c s e
    let t := run c r.1 es
    (t.1, r.2 ++ t.2)

/-! ## Retransmission -/

/-- How many CP-DATA messages are sent. -/
def cpDataCount (l : List Out) : Nat :=
  l.countP fun o => match o with | .sendCpData _ => true | _ => false

/-- With no CP-ACK, the CP-DATA is retransmitted while the maximum is not reached, then an
error goes to the relay layer and the entity is idle. -/
@[req "REQ-24011-5.3.2.1-001" "REQ-24011-5.3.2.1-002" "REQ-24011-5.3.2.2-001"
  "REQ-24011-5.3.2.2-002"]
theorem run_expiries (c : SmcConfig) (r : Bytes) (l rel : Bool) (k n : Nat)
    (h : n + k = c.maxRetransmissions) :
    (run c (.waitCpAck r l n rel) (List.replicate (k + 1) .tc1Expiry)).1 = .idle ∧
    cpDataCount (run c (.waitCpAck r l n rel) (List.replicate (k + 1) .tc1Expiry)).2 = k ∧
    Out.errorToRelay ∈ (run c (.waitCpAck r l n rel) (List.replicate (k + 1) .tc1Expiry)).2 := by
  induction k generalizing n with
  | zero =>
    have hn : ¬ n < c.maxRetransmissions := by omega
    cases hp : c.packetSwitched <;>
      simp [run, step, release, hn, hp, cpDataCount]
  | succ k ih =>
    have hn : n < c.maxRetransmissions := by omega
    have hih := ih (n + 1) (by omega)
    rw [List.replicate_succ, run]
    simp only [step, ite_eq_left hn]
    refine ⟨hih.1, ?_, ?_⟩
    · have h2 := hih.2.1
      simp only [cpDataCount] at h2 ⊢
      simp [h2]
    · exact List.mem_append_right _ hih.2.2

/-- A whole transfer sends the CP-DATA at most `1 + maxRetransmissions` times, whatever
the retransmission timer does. -/
theorem cpData_bounded (c : SmcConfig) (r : Bytes) (l rel : Bool) (n m : Nat)
    (hn : n ≤ c.maxRetransmissions) :
    cpDataCount (run c (.waitCpAck r l n rel) (List.replicate m .tc1Expiry)).2 ≤
      c.maxRetransmissions - n := by
  induction m generalizing n with
  | zero => simp [run, cpDataCount]
  | succ m ih =>
    rw [List.replicate_succ, run]
    simp only [step]
    by_cases h : n < c.maxRetransmissions
    · have := ih (n + 1) (by omega)
      simp only [ite_eq_left h, cpDataCount] at this ⊢
      simp only [List.cons_append, List.nil_append, List.countP_cons]
      simp
      omega
    · have idle : ∀ k, (run c .idle (List.replicate k .tc1Expiry)).2 = [] := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, run, step, ih]
      simp only [ite_eq_right h, idle]
      cases hp : c.packetSwitched <;> simp [release, hp, cpDataCount]

/-! ## Errors and release -/

/-- A received CP-ERROR is never answered with a CP-ERROR, so two entities cannot send
errors to each other for ever. -/
@[req "REQ-24011-9.2-001" "REQ-24011-9.2-003"]
theorem cpError_no_reply (c : SmcConfig) (s : State) :
    (step c s .cpError).1 = .idle ∧ Out.sendCpError ∉ (step c s .cpError).2 ∧
    Out.errorToRelay ∈ (step c s .cpError).2 := by
  cases hp : c.packetSwitched <;> cases s <;> simp [step, release, hp]

/-- After a CP-ERROR is sent on an abort the entity is idle, and the connection, when there
is one, is released. -/
@[req "REQ-24011-9.2-002" "REQ-24011-9.2-004"]
theorem sendCpError_then_idle (c : SmcConfig) (s : State) (e : Event)
    (h : Out.sendCpError ∈ (step c s e).2) :
    (step c s e).1 = .idle ∧
    (c.packetSwitched = false → e ≠ .cpAbort → Out.releaseConnection ∈ (step c s e).2) := by
  cases hp : c.packetSwitched <;> cases s <;> cases e <;>
    simp_all [step, release] <;> repeat' (split at h <;> simp_all)

/-- Every abnormal case ends in the idle state. -/
@[req "REQ-24011-5.3.4-001" "REQ-24011-5.3.4-002" "REQ-24011-5.3.4-003"
  "REQ-24011-5.3.4-004"]
theorem abnormal_idle (c : SmcConfig) (s : State) (e : Event)
    (h : e = .upperAbort ∨ e = .cpAbort ∨ e = .lowerLayerAbort ∨ e = .lowerLayerRelease ∨
      e = .cpError) : (step c s e).1 = .idle := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases s <;> rfl

/-- Errors in the protocol exchange, and a release by the lower layers, are reported to the
relay layer. -/
@[req "REQ-24011-5.3.4-005" "REQ-24011-5.3.4-006" "REQ-24011-3.2.1.6-001"
  "REQ-24011-3.2.2.6-001"]
theorem abnormal_reported (c : SmcConfig) (s : State) (e : Event) (hs : s ≠ .idle)
    (h : e = .cpAbort ∨ e = .lowerLayerAbort ∨ e = .lowerLayerRelease ∨ e = .cpError) :
    Out.errorToRelay ∈ (step c s e).2 := by
  cases hp : c.packetSwitched <;> rcases h with rfl | rfl | rfl | rfl <;> cases s <;>
    simp_all [step, release]

/-- On an upper layer abort with a connection, the mobile sends CP-ERROR (the network may);
with or without it the connection is released. -/
@[req "REQ-24011-5.3.4-007" "REQ-24011-5.3.4-008" "REQ-24011-3.2.1.1-001"
  "REQ-24011-3.2.2.1-001"]
theorem upperAbort_sends (c : SmcConfig) (s : State)
    (h : s = .established ∨ ∃ r l n rel, s = .waitCpAck r l n rel) :
    Out.sendCpError ∈ (step c s .upperAbort).2 := by
  rcases h with rfl | ⟨r, l, n, rel, rfl⟩ <;> simp [step]

/-- The lower layer services are released whether or not a CP-ERROR could be sent. -/
@[req "REQ-24011-3.2.1.1-002" "REQ-24011-3.2.2.1-002"]
theorem upperAbort_releases (c : SmcConfig) (s : State) (hs : s ≠ .idle)
    (hp : c.packetSwitched = false) :
    Out.releaseConnection ∈ (step c s .upperAbort).2 := by
  cases s <;> simp_all [step, release]

/-- A release requested while waiting for the CP-ACK is performed once it arrives. -/
theorem release_is_stored (c : SmcConfig) (r : Bytes) (l : Bool) (n : Nat)
    (hp : c.packetSwitched = false) :
    run c (.waitCpAck r l n false) [.releaseRequest, .cpAck] =
      (.idle, [.stopTc1, .releaseConnection]) := by
  simp [run, step, release, hp]

/-- The CP-ACK leads to the established state, except for the closing RPDU of a packet
switched transfer, which ends the transaction. -/
theorem cpAck_state (c : SmcConfig) (r : Bytes) (l : Bool) (n : Nat) :
    (step c (.waitCpAck r l n false) .cpAck).1 =
      if c.packetSwitched && l then .idle else .established := by
  simp only [step, Bool.false_eq_true, ite_false]
  cases c.packetSwitched && l <;> rfl

/-- A terminating entity answers an acceptable CP-DATA with CP-ACK and passes the RPDU up. -/
theorem cpData_acknowledged (c : SmcConfig) (r : Bytes) :
    step c .idle (.cpData r true) = (.established, [.sendCpAck, .passToRelay r]) := rfl

end FiveGLean.TS24011.Smc
