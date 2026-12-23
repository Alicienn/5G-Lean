/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.ErrorHandling
import FiveGLean.RanAp.S1.Procedures
import FiveGLean.RanAp.S1.Messages

/-!
# Handling of unknown, unforeseen and erroneous protocol data (clause 10)

The reaction of a receiver is the generic model `RanAp.Crit`, instantiated with the S1AP
procedure and message tables. The handling of the AP IDs (clause 10.6) is modelled here.
-/

namespace FiveGLean.TS36413

open FiveGLean.RanAp.Crit

/-- The S1AP receiver: it comprehends the procedures of the generated table. -/
def s1Receiver (peerKnown : Bool := true) : Receiver FiveGLean.RanAp.ProcDesc :=
  FiveGLean.RanAp.ErrorHandling.receiver FiveGLean.RanAp.S1.procedures
    FiveGLean.RanAp.S1.messages (peerKnown := peerKnown)

variable {ε : Type} [ProcInfo ε]

/-! ## What a report contains (clause 10.1) -/

/-- A report with an Error Indication carries at least the procedure code, triggering message and
procedure criticality with the IE diagnostics; one in a response message carries the IE
diagnostics. -/
@[req "REQ-36413-10.1-001" "REQ-36413-10.1-002" "REQ-36413-10.3.4.2-013" "REQ-36413-10.3.4.2-014"]
theorem report_contents (m : RxMsg) (ies : List FiveGLean.TS38413.IEDiag) :
    (eiDiag m ies).procedureCode = some m.procCode ∧
      (eiDiag m ies).triggeringMessage = some m.kind ∧
      (eiDiag m ies).procedureCriticality = some m.procCrit ∧
      (eiDiag m ies).ies = ies ∧ (respDiag ies).ies = ies :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A transfer syntax error, or a type of message that cannot be decoded, initiates an Error
Indication with a cause of the transfer syntax group. -/
@[req "REQ-36413-10.2-001" "REQ-36413-10.3.4.1A-001"]
theorem transfer_syntax_error_reported (r : Receiver ε) :
    (r.receive {} (.undecodable none)).report =
      (if r.peerKnown then
        .errorIndication (.protocol .transferSyntaxError) ⟨none, none, none, []⟩
      else .localError) := by
  unfold Receiver.receive applyPrecedence undecodableVerdict
  cases r.peerKnown <;> simp [Report.isSent]

/-! ## Detection (clauses 10.3.1 and 10.3.2) -/

/-- The abstract syntax errors detected in a message: not comprehended IEs and missing IEs, over
the whole message, and the erroneously present or misordered ones. -/
@[req "REQ-36413-10.3.1-001" "REQ-36413-10.3.1-002" "REQ-36413-10.3.1-003"]
def abstractSyntaxErrors (specs : List IESpec) (ies : List RxIE) : List FiveGLean.TS38413.IEDiag × Bool :=
  (diagsOf specs ies, structuralError specs ies)

/-- A not comprehended IE is treated by its own criticality, whatever else is comprehended. -/
@[req "REQ-36413-10.3.2-001" "REQ-36413-10.3.2-002" "REQ-36413-10.3.4.2-001" "REQ-36413-10.3.5-001"]
theorem reaction_by_criticality (specs : List IESpec) (ie : RxIE)
    (h : comprehends specs ie.id = false) :
    reactionOf specs ie = (match ie.crit with
      | .reject => .rejected
      | .notify => .notified
      | .ignore => .ignored) := by
  simp only [reactionOf, h, Bool.false_eq_true, ite_false]
  cases ie.crit <;> rfl

/-- An IE the receiver does not support is not comprehended. -/
@[req "REQ-36413-10.3.2-003"]
theorem unsupported_not_comprehended (specs : List IESpec) (id : Nat)
    (h : ∀ s ∈ specs, s.id = id → s.supported = false) : comprehends specs id = false := by
  rw [comprehends, List.any_eq_false]
  intro s hs
  by_cases e : s.id = id
  · simp [h s hs e]
  · simp [e]

/-- An unsupported procedure is not comprehended: it is handled by the criticality of the
procedure code. -/
@[req "REQ-36413-10.3.2-004"]
theorem unsupported_procedure (r : Receiver ε) (pol : Policy) (m : RxMsg)
    (h : r.epOf m.procCode = none) :
    r.receive pol (.msg m) = applyPrecedence r false (procCodeVerdict m) := by
  simp [Receiver.receive, h]

/-! ## Procedure code (clause 10.3.4.1) -/

/-- "Reject IE" rejects the procedure with an Error Indication. -/
@[req "REQ-36413-10.3.4.1-001" "REQ-36413-10.3.4.1-002" "REQ-36413-10.3.4.1-005"]
theorem proc_reject (m : RxMsg) (h : m.procCrit = .reject) :
    procCodeVerdict m =
      ⟨false, .errorIndication (.protocol .abstractSyntaxErrorReject) (eiDiag m [])⟩ := by
  simp [procCodeVerdict, h]

/-- "Ignore IE and Notify Sender" ignores the procedure and sends an Error Indication. -/
@[req "REQ-36413-10.3.4.1-003"]
theorem proc_notify (m : RxMsg) (h : m.procCrit = .notify) :
    procCodeVerdict m =
      ⟨false, .errorIndication (.protocol .abstractSyntaxErrorIgnoreAndNotify)
        (eiDiag m [])⟩ := by
  simp [procCodeVerdict, h]

/-- "Ignore IE" ignores the procedure silently. -/
@[req "REQ-36413-10.3.4.1-004"]
theorem proc_ignore (m : RxMsg) (h : m.procCrit = .ignore) :
    procCodeVerdict m = ⟨false, .none⟩ := by
  simp [procCodeVerdict, h]

/-! ## IEs, not comprehended or missing (clauses 10.3.4.2 and 10.3.5) -/

variable (r : Receiver ε) (pol : Policy) (ep : ε) (m : RxMsg)

/-- Initiating message with a "reject" diagnostic: nothing is executed, and the failure message
reports it when the procedure has one and the information suffices. -/
@[req "REQ-36413-10.3.4.2-002" "REQ-36413-10.3.4.2-003"
  "REQ-36413-10.3.5-002" "REQ-36413-10.3.5-003"]
theorem reject_with_failure_message (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = true)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hf : ProcInfo.hasFailure ep = true) (hi : r.sufficient m = true) :
    iesVerdict r pol ep m =
      ⟨false, .failureMsg (.protocol .abstractSyntaxErrorReject)
        (respDiag (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  unfold iesVerdict terminate
  rw [hk] at hr hs ⊢
  simp [hr, hs, hf, hi]

/-- Without a failure message, or with insufficient information, the procedure is terminated
with an Error Indication. -/
@[req "REQ-36413-10.3.4.2-004" "REQ-36413-10.3.4.2-005"
  "REQ-36413-10.3.5-004" "REQ-36413-10.3.5-005"]
theorem reject_without_failure_message (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = true)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (h : ProcInfo.hasFailure ep = false ∨ r.sufficient m = false) :
    iesVerdict r pol ep m =
      ⟨false, .errorIndication (.protocol .abstractSyntaxErrorReject)
        (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  unfold iesVerdict terminate
  rw [hk] at hr hs ⊢
  rcases h with h | h <;> simp [hr, hs, h]

/-- A response message with a "reject" diagnostic ends the procedure unsuccessfully with local
error handling. -/
@[req "REQ-36413-10.3.4.2-006" "REQ-36413-10.3.5-006"]
theorem response_reject (hk : m.kind ≠ .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = true) :
    iesVerdict r pol ep m = ⟨false, .localError⟩ := by
  unfold iesVerdict
  cases e : m.kind
  · exact absurd e hk
  all_goals
    rw [e] at hr
    simp [hr]

/-- "Ignore and notify" in a class 1 initiating message: executed without the IEs, reported in
the response. -/
@[req "REQ-36413-10.3.4.2-007" "REQ-36413-10.3.5-007"]
theorem notify_class1 (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = false)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hd : diagsOf (r.spec ep m.kind) m.ies ≠ [])
    (hc : ProcInfo.cls ep = .class1) (hi : r.sufficient m = true) :
    iesVerdict r pol ep m =
      ⟨true, .inResponse (respDiag (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  unfold iesVerdict notifyOnly
  rw [hk] at hr hs hd ⊢
  simp [hr, hs, hc, hi, hd]

/-- With insufficient information for the response the procedure is terminated. -/
@[req "REQ-36413-10.3.4.2-008" "REQ-36413-10.3.5-008"]
theorem notify_class1_insufficient (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = false)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hd : diagsOf (r.spec ep m.kind) m.ies ≠ [])
    (hc : ProcInfo.cls ep = .class1) (hi : r.sufficient m = false) :
    iesVerdict r pol ep m =
      ⟨false, .errorIndication (.protocol .abstractSyntaxErrorIgnoreAndNotify)
        (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  unfold iesVerdict notifyOnly
  rw [hk] at hr hs hd ⊢
  simp [hr, hs, hc, hi, hd]

/-- A procedure without response continues and sends an Error Indication. -/
@[req "REQ-36413-10.3.4.2-009" "REQ-36413-10.3.5-009"]
theorem notify_class2 (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = false)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hd : diagsOf (r.spec ep m.kind) m.ies ≠ [])
    (hc : ProcInfo.cls ep = .class2) :
    iesVerdict r pol ep m =
      ⟨true, .errorIndication (.protocol .abstractSyntaxErrorIgnoreAndNotify)
        (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  unfold iesVerdict notifyOnly
  rw [hk] at hr hs hd ⊢
  simp [hr, hs, hc, hd]

/-- A response message with only "notify" diagnostics is processed and reported with an Error
Indication. -/
@[req "REQ-36413-10.3.4.2-010" "REQ-36413-10.3.5-010"]
theorem response_notify (hk : m.kind ≠ .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = false)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hd : diagsOf (r.spec ep m.kind) m.ies ≠ []) :
    (iesVerdict r pol ep m).execute = true ∧
      (iesVerdict r pol ep m).report =
        .errorIndication (.protocol .abstractSyntaxErrorIgnoreAndNotify)
          (eiDiag m (diagsOf (r.spec ep m.kind) m.ies)) := by
  unfold iesVerdict
  cases e : m.kind
  · exact absurd e hk
  all_goals
    rw [e] at hr hs hd
    simp [hr, hs, hd]

/-- "Ignore IE" diagnostics are never reported: an ignored IE is not in the not understood list,
and a missing "ignore" IE is not in the missing list. -/
@[req "REQ-36413-10.3.4.2-011" "REQ-36413-10.3.4.2-012"
  "REQ-36413-10.3.5-011" "REQ-36413-10.3.5-012"]
theorem ignore_not_reported (specs : List IESpec) (ies : List RxIE) :
    ∀ d ∈ diagsOf specs ies, d.iECriticality ≠ .ignore := by
  intro d hd
  unfold diagsOf at hd
  rcases List.mem_append.mp hd with h | h
  · obtain ⟨ie, _, hie⟩ := List.mem_filterMap.mp h
    split at hie <;> simp_all <;> subst hie <;> simp
  · obtain ⟨s, _, hs⟩ := List.mem_filterMap.mp h
    split at hs
    · split at hs <;> simp_all <;> subst hs <;> simp
    · simp at hs

omit [ProcInfo ε] in
/-- Each missing "reject" or "notify" IE is reported with its own diagnostics, in a response
message or in an Error Indication (which also names the procedure and triggering message). -/
@[req "REQ-36413-10.3.5-013" "REQ-36413-10.3.5-014"]
theorem missing_reported (r : Receiver ε) (ep : ε) (m : RxMsg) (d : FiveGLean.TS38413.IEDiag)
    (h : d ∈ missingIEs (r.spec ep m.kind) m.ies) :
    d ∈ (respDiag (diagsOf (r.spec ep m.kind) m.ies)).ies ∧
      d ∈ (eiDiag m (diagsOf (r.spec ep m.kind) m.ies)).ies :=
  ⟨List.mem_append_right _ h, List.mem_append_right _ h⟩

/-! ## Wrong order, too many occurrences, erroneously present (clause 10.3.6) -/

/-- Only the IEs of the receiver's version are considered for the order. -/
@[req "REQ-36413-10.3.6-007"]
theorem unknown_ie_keeps_order (specs : List IESpec) (ies : List RxIE) (x : RxIE)
    (h : specIndex specs x.id = none) : orderedOk specs (x :: ies) = orderedOk specs ies := by
  simp [orderedOk, h]

/-- An initiating message with a structural error is not executed and is reported as falsely
constructed, in the failure message or with an Error Indication. -/
@[req "REQ-36413-10.3.6-001" "REQ-36413-10.3.6-002" "REQ-36413-10.3.6-003" "REQ-36413-10.3.6-004"]
theorem falsely_constructed (hk : m.kind = .initiating)
    (hs : structuralError (r.spec ep m.kind) m.ies = true)
    (hp : pol.falselyConstructedFirst = true) :
    iesVerdict r pol ep m =
      terminate r ep m (.protocol .abstractSyntaxErrorFalselyConstructedMessage)
        (diagsOf (r.spec ep m.kind) m.ies) ∧ (iesVerdict r pol ep m).execute = false := by
  have e : iesVerdict r pol ep m =
      terminate r ep m (.protocol .abstractSyntaxErrorFalselyConstructedMessage)
        (diagsOf (r.spec ep m.kind) m.ies) := by
    unfold iesVerdict
    rw [hk] at hs ⊢
    simp [hs, hp]
  refine ⟨e, ?_⟩
  rw [e]
  unfold terminate
  split <;> rfl

/-- A structural error in an initiating message of a procedure without failure message gives an
Error Indication; in a response message, local error handling. -/
@[req "REQ-36413-10.3.6-005" "REQ-36413-10.3.6-006"]
theorem structural_without_failure (hs : structuralError (r.spec ep m.kind) m.ies = true)
    (hp : pol.falselyConstructedFirst = true) :
    (m.kind = .initiating → ProcInfo.hasFailure ep = false →
      (iesVerdict r pol ep m).report =
        .errorIndication (.protocol .abstractSyntaxErrorFalselyConstructedMessage)
          (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))) ∧
    (m.kind ≠ .initiating → iesVerdict r pol ep m = ⟨false, .localError⟩) := by
  refine ⟨fun hk hf => ?_, fun hk => ?_⟩
  · rw [(falsely_constructed r pol ep m hk hs hp).1]
    simp [terminate, hf]
  · unfold iesVerdict
    cases e : m.kind
    · exact absurd e hk
    all_goals
      rw [e] at hs
      simp [hs]

/-! ## Logical errors (clause 10.4) -/

/-- The reaction to a logical error depends only on the class of the procedure and the kind of
message, never on the criticality of the erroneous IEs. -/
@[req "REQ-36413-10.4-001"]
theorem logical_error_ignores_criticality (cause : FiveGLean.TS38413.Cause) (ies : List RxIE) :
    logicalErrorVerdict r ep { m with ies := ies } cause = logicalErrorVerdict r ep m cause := by
  rfl

/-- Class 1 request: the failure message, else termination with an Error Indication that names
the procedure code and triggering message. -/
@[req "REQ-36413-10.4-002" "REQ-36413-10.4-003" "REQ-36413-10.4-004"]
theorem logical_class1_request (cause : FiveGLean.TS38413.Cause) (hc : ProcInfo.cls ep = .class1)
    (hk : m.kind = .initiating) (he : ProcInfo.isErrorIndication ep = false)
    (hp : r.peerKnown = true) :
    logicalErrorVerdict r ep m cause =
      (if ProcInfo.hasFailure ep then ⟨false, .failureMsg cause (respDiag [])⟩
      else ⟨false, .errorIndication cause (eiDiag m [])⟩) := by
  unfold logicalErrorVerdict applyPrecedence
  cases hf : ProcInfo.hasFailure ep <;> simp [hc, hk, he, hp, Report.isSent]

/-- Class 1 response: local error handling. Class 2: termination and Error Indication. -/
@[req "REQ-36413-10.4-005" "REQ-36413-10.4-006" "REQ-36413-10.4-007"]
theorem logical_response_and_class2 (cause : FiveGLean.TS38413.Cause) (he : ProcInfo.isErrorIndication ep = false)
    (hp : r.peerKnown = true) :
    (ProcInfo.cls ep = .class1 → m.kind ≠ .initiating →
      logicalErrorVerdict r ep m cause = ⟨false, .localError⟩) ∧
    (ProcInfo.cls ep = .class2 →
      logicalErrorVerdict r ep m cause = ⟨false, .errorIndication cause (eiDiag m [])⟩) := by
  refine ⟨fun hc hk => ?_, fun hc => ?_⟩
  · unfold logicalErrorVerdict applyPrecedence
    cases e : m.kind
    · exact absurd e hk
    all_goals simp [hc, he]
  · unfold logicalErrorVerdict applyPrecedence
    cases m.kind <;> simp [hc, he, hp, Report.isSent]

/-! ## Exceptions (clause 10.5) -/

omit [ProcInfo ε] in
/-- The precedence rules override the other clauses: nothing is sent for an error in an Error
Indication message, nor when the receiver of the report cannot be determined (the procedure then
ends unsuccessfully). -/
@[req "REQ-36413-10.5-001" "REQ-36413-10.5-002" "REQ-36413-10.5-003"]
theorem precedence (v : Verdict) (hv : v.report ≠ .none) :
    applyPrecedence r true v = ⟨v.execute, .localError⟩ ∧
      (r.peerKnown = false → v.report.isSent = true →
        applyPrecedence r false v = ⟨false, .localError⟩) := by
  refine ⟨by simp [applyPrecedence, hv], fun hp hs => ?_⟩
  simp [applyPrecedence, hv, hp, hs]

/-- Termination reports the cause of the terminating error, not of an earlier "ignore and
notify" error. -/
@[req "REQ-36413-10.5-004"]
theorem terminating_cause (c : FiveGLean.TS38413.Cause) (ies : List FiveGLean.TS38413.IEDiag) :
    (∃ d, (terminate r ep m c ies).report = .failureMsg c d) ∨
      (∃ d, (terminate r ep m c ies).report = .errorIndication c d) :=
  terminate_cause r ep m c ies

/-! ## AP IDs (clause 10.6) -/

namespace ApIds

/-- One UE-associated logical connection as a node sees it: its own identifier and, once
received, the peer's. -/
structure Conn where
  localId : Nat
  remote : Option Nat
  deriving DecidableEq, Repr

/-- The messages received about a connection. -/
inductive Msg where
  /-- First message of a connection, with the peer's identifier. -/
  | first (remote newLocal : Nat)
  /-- First message returned by the peer, with both identifiers. -/
  | firstReturned (localId remote : Nat)
  /-- A later message; `last` marks the final one of the connection. -/
  | later (localId remote : Nat) (last : Bool)
  deriving DecidableEq, Repr

/-- The identifiers named in the Error Indication: `localId` is the one the node allocated. -/
structure Indication where
  localId : Option Nat
  remote : Option Nat
  deriving DecidableEq, Repr

/-- Local release of every connection having one of the erroneous identifiers. -/
def release (s : List Conn) (localId remote : Option Nat) : List Conn :=
  s.filter fun c => !(localId == some c.localId) && !(remote.isSome && c.remote == remote)

/-- Whether the peer's identifier is already used by a connection other than `localId`. -/
def usedElsewhere (s : List Conn) (localId remote : Nat) : Bool :=
  s.any fun c => c.remote == some remote && c.localId != localId

/-- The handling of a received message. An Error Indication for a first message includes only
the peer's identifier; for a returned one both received identifiers; a last message only
releases. -/
@[req "REQ-36413-10.6-001" "REQ-36413-10.6-003" "REQ-36413-10.6-005" "REQ-36413-10.6-007"]
def handle (s : List Conn) : Msg → List Conn × Option Indication
  | .first remote newLocal =>
    if s.any (·.remote == some remote) then
      (release s none (some remote), some ⟨none, some remote⟩)
    else (⟨newLocal, some remote⟩ :: s, none)
  | .firstReturned l r =>
    if usedElsewhere s l r || !s.any (fun c => c.localId == l && c.remote == none) then
      (release s (some l) (some r), some ⟨some l, some r⟩)
    else (s.map fun c => if c.localId == l then { c with remote := some r } else c, none)
  | .later l r last =>
    if s.any (fun c => c.localId == l && c.remote == some r) then
      (if last then release s (some l) (some r) else s, none)
    else (release s (some l) (some r), if last then none else some ⟨some l, some r⟩)

theorem release_removes (s : List Conn) (l r : Option Nat) :
    ∀ c ∈ release s l r, l ≠ some c.localId ∧ (r.isSome = true → c.remote ≠ r) := by
  intro c hc
  have h := (List.mem_filter.mp hc).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
  refine ⟨h.1, fun hr e => ?_⟩
  simp [hr, e] at h

/-- An Error Indication comes with the release of every connection having the erroneous
identifiers. -/
@[req "REQ-36413-10.6-002" "REQ-36413-10.6-004" "REQ-36413-10.6-006" "REQ-36413-10.5-005"]
theorem erroneous_released (s : List Conn) (msg : Msg) (ind : Indication)
    (h : (handle s msg).2 = some ind) :
    ∀ c ∈ (handle s msg).1, ind.localId ≠ some c.localId ∧
      (ind.remote.isSome = true → c.remote ≠ ind.remote) := by
  cases msg with
  | first r nl =>
    simp only [handle] at h ⊢
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [hc, ite_true]
      exact release_removes _ _ _
    · simp at h
  | firstReturned l r =>
    simp only [handle] at h ⊢
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [hc, ite_true]
      exact release_removes _ _ _
    · simp at h
  | later l r last =>
    simp only [handle] at h ⊢
    split at h
    · simp at h
    · rename_i hc
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        simp only [hc, Bool.false_eq_true, ite_false]
        exact release_removes _ _ _

/-- A first message with a fresh identifier creates the connection without error. -/
theorem fresh_accepted (s : List Conn) (r nl : Nat) (h : s.any (·.remote == some r) = false) :
    handle s (.first r nl) = (⟨nl, some r⟩ :: s, none) := by
  simp [handle, h]

end ApIds

end FiveGLean.TS36413
