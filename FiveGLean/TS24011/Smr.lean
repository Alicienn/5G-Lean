/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.011: the relay layer entity (SMR), clause 6

The mobile entity sends RP-DATA or RP-SMMA under timer TR1M and, for a memory available
notification, retransmits it once after TRAM with a new message reference. On reception it
passes the TPDU up and waits under TR2M for the report to send back. The network entity is
the same with TR1N and TR2N and no notification of its own.
-/

namespace FiveGLean.TS24011.Smr

/-! ## Mobile station side -/

inductive MsState where
  | idle
  /-- Waiting for RP-ACK; `smma` for a notification, `noMore` when the RETRANS flag is
  set and no further transmission is allowed. -/
  | waitRpAck (reference : UInt8) (smma : Bool) (noMore : Bool)
  /-- A notification is waiting for TRAM to be sent again. -/
  | waitRetransmission (reference : UInt8)
  /-- A TPDU went up and the report to send back is awaited. -/
  | waitToSendRpAck (reference : UInt8)
  deriving DecidableEq, Repr

inductive MsEvent where
  /-- SM-TL asks to relay a TPDU. -/
  | relayRequest (reference : UInt8)
  /-- SM-TL says memory is available. -/
  | memoryAvailable (reference : UInt8)
  /-- The same request with SMS-MEM-NOTIF-ABORT. -/
  | memoryAbort
  | rpAck (reference : UInt8)
  | rpError (reference : UInt8) (cause : Nat) (temporary : Bool)
  | rpData (reference : UInt8)
  /-- SM-TL gives the report to send. -/
  | reportRequest
  | cmError
  | tr1Expiry
  | tr2Expiry
  | tramExpiry
  deriving DecidableEq, Repr

inductive MsOut where
  | sendRpData (reference : UInt8)
  | sendRpSmma (reference : UInt8)
  | sendReport (reference : UInt8)
  | passTpdu
  | reportToTransfer
  | startTr1
  | stopTr1
  | startTr2
  | stopTr2
  | startTram
  | stopTram
  | releaseCm
  | abortCm
  /-- Use the circuit switched domain (cause 69 over GPRS, clause 2.6). -/
  | fallback
  deriving DecidableEq, Repr

/-- The reference of a retransmitted notification. -/
def nextReference (r : UInt8) : UInt8 := r + 1

/-- A retransmitted RP-SMMA has a new reference. -/
@[req "REQ-24011-6.3.3.1.3-002"]
theorem nextReference_ne (r : UInt8) : nextReference r ≠ r := by
  have h : ∀ n : Fin 256, nextReference (UInt8.ofNat n.val) ≠ UInt8.ofNat n.val := by
    decide +kernel
  have := h ⟨r.toNat, r.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- After a temporary failure or a TR1M expiry of a notification: give up when the
RETRANS flag is set, otherwise wait TRAM and send it again. -/
@[req "REQ-24011-6.3.3.1.2-004" "REQ-24011-6.3.3.1.2-005" "REQ-24011-6.3.3.1.2-006"]
def retry (reference : UInt8) (noMore : Bool) : MsState × List MsOut :=
  if noMore then (.idle, [.reportToTransfer, .releaseCm, .stopTr1])
  else (.waitRetransmission reference, [.releaseCm, .stopTr1, .startTram])

/-- One step of the mobile entity. `gprs` says whether the transfer is over GPRS. -/
def msStep (gprs : Bool) : MsState → MsEvent → MsState × List MsOut
  | .idle, .relayRequest r => (.waitRpAck r false false, [.sendRpData r, .startTr1])
  | .idle, .memoryAvailable r => (.waitRpAck r true false, [.sendRpSmma r, .startTr1])
  | .idle, .rpData r => (.waitToSendRpAck r, [.passTpdu, .startTr2])
  | .waitRpAck r smma n, .rpAck r' =>
    if r' = r then (.idle, [.stopTr1, .reportToTransfer, .releaseCm] ++
      (if smma then [.stopTram] else []))
    else (.waitRpAck r smma n, [])
  | .waitRpAck r smma n, .rpError r' cause temporary =>
    if r' ≠ r then (.waitRpAck r smma n, [])
    else if smma && temporary then
      let t := retry r n
      (t.1, t.2 ++ if cause == 69 && gprs then [.fallback] else [])
    else (.idle, [.stopTr1, .reportToTransfer, .releaseCm] ++
      (if smma then [.stopTram] else []) ++ if cause == 69 && gprs then [.fallback] else [])
  | .waitRpAck _ smma _, .cmError =>
    (.idle, [.stopTr1, .reportToTransfer, .releaseCm] ++ if smma then [.stopTram] else [])
  | .waitRpAck _ false _, .tr1Expiry => (.idle, [.abortCm, .reportToTransfer])
  | .waitRpAck r true n, .tr1Expiry => retry r n
  | .waitRpAck r true _, .memoryAbort => (.waitRpAck r true true, [])
  | .waitRetransmission r, .tramExpiry =>
    (.waitRpAck (nextReference r) true true, [.sendRpSmma (nextReference r), .startTr1])
  | .waitRetransmission _, .memoryAbort => (.idle, [.stopTram, .reportToTransfer])
  | .waitToSendRpAck r, .reportRequest => (.idle, [.stopTr2, .sendReport r, .releaseCm])
  | .waitToSendRpAck _, .cmError => (.idle, [.stopTr2, .reportToTransfer])
  | .waitToSendRpAck _, .tr2Expiry => (.idle, [.abortCm, .reportToTransfer])
  | s, _ => (s, [])

/-- A run of events. -/
def msRun (gprs : Bool) (s : MsState) : List MsEvent → MsState × List MsOut
  | [] => (s, [])
  | e :: es =>
    let r := msStep gprs s e
    let t := msRun gprs r.1 es
    (t.1, r.2 ++ t.2)

/-- How many RP-SMMA messages are sent. -/
def smmaCount (l : List MsOut) : Nat :=
  l.countP fun o => match o with | .sendRpSmma _ => true | _ => false

/-- How many more times the pending notification may be sent. -/
def budget : MsState → Nat
  | .waitRpAck _ true false => 1
  | .waitRetransmission _ => 1
  | _ => 0

/-- A step that does not start a new notification sends no more than the budget. -/
theorem smma_step (g : Bool) (s : MsState) (e : MsEvent)
    (h : ∀ r, e ≠ .memoryAvailable r) :
    smmaCount (msStep g s e).2 + budget (msStep g s e).1 ≤ budget s := by
  cases s with
  | idle =>
    cases e <;> simp_all [msStep, smmaCount, budget]
  | waitRpAck r smma n =>
    cases e <;> cases smma <;> cases n <;> simp [msStep, smmaCount, budget, retry] <;>
      repeat' (split <;> simp_all)
  | waitRetransmission r =>
    cases e <;> simp [msStep, smmaCount, budget]
  | waitToSendRpAck r =>
    cases e <;> simp [msStep, smmaCount, budget]

/-- A notification is sent at most twice: once at the request and once more after TRAM,
whatever happens next. -/
@[req "REQ-24011-6.3.3.1.3-001" "REQ-24011-6.3.3.1.2-001"]
theorem smma_at_most_twice (g : Bool) (r : UInt8) (es : List MsEvent)
    (h : ∀ e ∈ es, ∀ r', e ≠ .memoryAvailable r') :
    smmaCount (msRun g .idle (.memoryAvailable r :: es)).2 ≤ 2 := by
  have tail : ∀ (s : MsState) (es : List MsEvent),
      (∀ e ∈ es, ∀ r', e ≠ .memoryAvailable r') → smmaCount (msRun g s es).2 ≤ budget s := by
    intro s es
    induction es generalizing s with
    | nil => intro _; simp [msRun, smmaCount]
    | cons e es ih =>
      intro he
      have h1 := smma_step g s e (he e (List.mem_cons_self ..))
      have h2 := ih (msStep g s e).1 fun x hx => he x (List.mem_cons_of_mem _ hx)
      simp only [msRun, smmaCount, List.countP_append] at h1 h2 ⊢
      omega
  have := tail (.waitRpAck r true false) es h
  simp only [msRun, msStep, smmaCount, budget] at this ⊢
  simp only [List.countP_append, List.countP_cons, List.countP_nil] at this ⊢
  simp
  omega

/-- The abort request stops the retransmission of a notification. -/
@[req "REQ-24011-6.3.3.1.2-007" "REQ-24011-6.3.3.1.3-003" "REQ-24011-3.3.1.3-001"]
theorem memoryAbort_stops (g : Bool) (r : UInt8) :
    (msStep g (.waitRpAck r true false) .memoryAbort).1 = .waitRpAck r true true ∧
    (msStep g (.waitRetransmission r) .memoryAbort).1 = .idle := ⟨rfl, rfl⟩

/-- RP-ACK, RP-ERROR or a CM error with the matching reference end the wait with a report
and a release. -/
@[req "REQ-24011-6.3.1-001" "REQ-24011-6.3.1-002" "REQ-24011-6.3.1-003"]
theorem waitRpAck_ends (g : Bool) (r : UInt8) (c : Nat) (e : MsEvent)
    (h : e = .rpAck r ∨ e = .rpError r c false ∨ e = .cmError) :
    (msStep g (.waitRpAck r false false) e).1 = .idle ∧
    MsOut.reportToTransfer ∈ (msStep g (.waitRpAck r false false) e).2 ∧
    MsOut.releaseCm ∈ (msStep g (.waitRpAck r false false) e).2 := by
  rcases h with rfl | rfl | rfl <;> simp [msStep]

/-- On TR1M expiry of a TPDU transfer the CM connection is aborted and SM-TL told. -/
@[req "REQ-24011-6.3.1-004"]
theorem tr1_expiry (g : Bool) (r : UInt8) (n : Bool) :
    msStep g (.waitRpAck r false n) .tr1Expiry = (.idle, [.abortCm, .reportToTransfer]) := rfl

/-- Cause 69 received over GPRS sends the mobile to the circuit switched domain. -/
@[req "REQ-24011-6.3.1-005" "REQ-24011-6.3.1-006" "REQ-24011-6.3.3.1.2-002"
  "REQ-24011-6.3.3.1.2-003"]
theorem cause69_fallback (r : UInt8) (smma temporary n : Bool) :
    MsOut.fallback ∈ (msStep true (.waitRpAck r smma n) (.rpError r 69 temporary)).2 := by
  cases smma <;> cases temporary <;> cases n <;> simp [msStep, retry]

/-! ## Network side -/

inductive NetState where
  | idle
  /-- RP-DATA sent, TR1N running. -/
  | waitRpAck (reference : UInt8)
  /-- RP-DATA or RP-SMMA received, TR2N running. -/
  | waitToSendRpAck (reference : UInt8)
  deriving DecidableEq, Repr

inductive NetEvent where
  | relayRequest (reference : UInt8)
  | rpData (reference : UInt8)
  | rpSmma (reference : UInt8)
  | rpAck (reference : UInt8)
  | rpError (reference : UInt8)
  | reportRequest
  | cmError
  | tr1Expiry
  | tr2Expiry
  deriving DecidableEq, Repr

inductive NetOut where
  | sendRpData (reference : UInt8)
  | sendReport (reference : UInt8)
  /-- RP-ERROR with cause 69, requested facility not implemented. -/
  | sendNotImplemented (reference : UInt8)
  | passToTransfer
  | reportToTransfer
  | startTr1
  | stopTr1
  | startTr2
  | stopTr2
  | releaseCm
  | abortCm
  deriving DecidableEq, Repr

/-- One step of the network entity. `gprsActive` is false in an SGSN where SMS over GPRS
is not activated. -/
def netStep (gprsActive : Bool) : NetState → NetEvent → NetState × List NetOut
  | .idle, .relayRequest r => (.waitRpAck r, [.sendRpData r, .startTr1])
  | .idle, .rpData r =>
    if gprsActive then (.waitToSendRpAck r, [.passToTransfer, .startTr2])
    else (.idle, [.sendNotImplemented r])
  | .idle, .rpSmma r =>
    if gprsActive then (.waitToSendRpAck r, [.passToTransfer, .startTr2])
    else (.idle, [.sendNotImplemented r])
  | .waitRpAck r, .rpAck r' =>
    if r' = r then (.idle, [.stopTr1, .reportToTransfer, .releaseCm]) else (.waitRpAck r, [])
  | .waitRpAck r, .rpError r' =>
    if r' = r then (.idle, [.stopTr1, .reportToTransfer, .releaseCm]) else (.waitRpAck r, [])
  | .waitRpAck _, .cmError => (.idle, [.stopTr1, .reportToTransfer, .releaseCm])
  | .waitRpAck _, .tr1Expiry => (.idle, [.abortCm, .reportToTransfer])
  | .waitToSendRpAck r, .reportRequest => (.idle, [.stopTr2, .sendReport r, .releaseCm])
  | .waitToSendRpAck _, .cmError => (.idle, [.stopTr2, .reportToTransfer])
  | .waitToSendRpAck _, .tr2Expiry => (.idle, [.abortCm, .reportToTransfer])
  | s, _ => (s, [])

/-- An SGSN without SMS over GPRS answers RP-DATA and RP-SMMA with cause 69 and stays
idle. -/
@[req "REQ-24011-6.3.1-007" "REQ-24011-6.3.3.2.1-001"]
theorem gprs_not_activated (r : UInt8) :
    netStep false .idle (.rpData r) = (.idle, [.sendNotImplemented r]) ∧
    netStep false .idle (.rpSmma r) = (.idle, [.sendNotImplemented r]) := ⟨rfl, rfl⟩

/-- Every report the network gives back carries the reference it received. -/
theorem report_reference (g : Bool) (r : UInt8) :
    netStep g (.waitToSendRpAck r) .reportRequest =
      (.idle, [.stopTr2, .sendReport r, .releaseCm]) := rfl

end FiveGLean.TS24011.Smr
