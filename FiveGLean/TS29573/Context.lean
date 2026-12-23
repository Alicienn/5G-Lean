/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.ParamExchange
import FiveGLean.TS29500.PeerInfo

/-!
# TS 29.573 clauses 5.2.4, 5.2.5 and 6.1.5.2.10 to 6.1.8: N32-f context and errors

The life cycle of an N32-f context is a small state machine: after the termination procedure
no new message is sent, and the context is deleted only once the ongoing exchanges are
completed or timed out. The N32-f error report, the release indications of roaming
intermediaries (RI) and the redirection of N32-c requests are modelled with their data.
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571

/-! ## Context life cycle (clause 5.2.4) -/

/-- State of one N32-f context in one SEPP. -/
structure CtxState where
  present : Bool := true
  /-- No new message is sent over N32-f. -/
  stopped : Bool := false
  /-- Exchanges started and neither completed nor timed out. -/
  pending : Nat := 0
  deriving DecidableEq, Repr

inductive CtxEvent where
  /-- A new message is to be forwarded. -/
  | send
  /-- An exchange completes or times out. -/
  | done
  /-- The context is terminated (request sent or received). -/
  | terminate
  deriving DecidableEq, Repr

/-- The context identifier stays stored until the context is terminated; then nothing more
is sent and it is deleted when the last exchange ends. -/
@[req "REQ-29573-5.2.4-001" "REQ-29573-5.2.4-005" "REQ-29573-5.2.4-006" "REQ-29573-5.2.4-010"]
def CtxState.step (s : CtxState) : CtxEvent → CtxState
  | .send => if s.present && !s.stopped then { s with pending := s.pending + 1 } else s
  | .done =>
    let p := s.pending - 1
    { s with pending := p, present := s.present && !(s.stopped && p == 0) }
  | .terminate => { s with stopped := true, present := s.present && s.pending != 0 }

@[req "REQ-29573-5.2.4-011" "REQ-29573-5.2.4-009"]
def CtxState.run (s : CtxState) (es : List CtxEvent) : CtxState := es.foldl CtxState.step s

/-- A deleted context has no exchange left. -/
def CtxState.Inv (s : CtxState) : Prop := s.present = false → s.pending = 0

theorem CtxState.inv_step (s : CtxState) (e : CtxEvent) (h : s.Inv) : (s.step e).Inv := by
  unfold CtxState.Inv at h ⊢
  cases e with
  | send =>
    simp only [CtxState.step]
    split
    · rename_i hc
      simp at hc
      simp [hc.1]
    · exact h
  | done =>
    simp only [CtxState.step]
    intro hp
    simp at hp
    by_cases h0 : s.present = true
    · exact (hp h0).2
    · have := h (by simpa using h0)
      omega
  | terminate =>
    simp only [CtxState.step]
    intro hp
    simp at hp
    by_cases h0 : s.present = true
    · exact hp h0
    · exact h (by simpa using h0)

theorem CtxState.inv_run (s : CtxState) (es : List CtxEvent) (h : s.Inv) : (s.run es).Inv := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (s.inv_step e h)

/-- After termination no event starts a new exchange. -/
theorem CtxState.stopped_run (s : CtxState) (es : List CtxEvent) (h : s.stopped = true) :
    (s.run es).stopped = true ∧ (s.run es).pending ≤ s.pending := by
  induction es generalizing s with
  | nil => exact ⟨h, Nat.le_refl _⟩
  | cons e es ih =>
    have h1 : (s.step e).stopped = true ∧ (s.step e).pending ≤ s.pending := by
      cases e <;> simp [CtxState.step, h]
    have h2 := ih _ h1.1
    exact ⟨h2.1, Nat.le_trans h2.2 h1.2⟩

theorem CtxState.no_send_after_terminate (s : CtxState) (es : List CtxEvent) :
    ((s.step .terminate).run es).pending ≤ s.pending :=
  (CtxState.stopped_run _ es (by simp [CtxState.step])).2

/-- Once the exchanges still pending have all ended, the terminated context is gone. -/
theorem CtxState.terminated_after_drain (s : CtxState) :
    ((s.step .terminate).run (List.replicate s.pending .done)).present = false := by
  have key : ∀ (n : Nat) (t : CtxState), t.stopped = true → t.pending = n →
      (n = 0 → t.present = false) → (t.run (List.replicate n .done)).present = false := by
    intro n
    induction n with
    | zero => intro t _ _ h0; exact h0 rfl
    | succ n ih =>
      intro t hs hp _
      show ((t.step .done).run (List.replicate n .done)).present = false
      apply ih
      · simp [CtxState.step, hs]
      · simp [CtxState.step, hp]
      · intro hn
        simp [CtxState.step, hp, hs, hn]
  refine key s.pending _ ?_ ?_ ?_
  · simp [CtxState.step]
  · simp [CtxState.step]
  · intro h0
    simp [CtxState.step, h0]

/-- An N32-f HTTP/2 connection and where it ends. -/
structure N32fConnection where
  id : Nat
  endsAtRi : Bool
  deriving DecidableEq, Repr

/-- The connections ending at a roaming intermediary are kept: they may serve other PLMNs. -/
@[req "REQ-29573-5.2.4-007"]
def connectionsKept (cs : List N32fConnection) : List N32fConnection := cs.filter (·.endsAtRi)

theorem connectionsKept_ri (cs : List N32fConnection) (c : N32fConnection) (h : c ∈ cs)
    (hr : c.endsAtRi = true) : c ∈ connectionsKept cs := by
  simp [connectionsKept, h, hr]

/-- `N32fContextInfo` (clause 6.1.5.2.10): a context identifier in hexadecimal. -/
@[req "REQ-29573-6.1.5.2.10-001" "REQ-29573-6.1.5.2.10-002" "REQ-29573-6.1.5.2.10-003" "REQ-29573-6.1.5.2.10-004"]
def contextInfo (i : UInt64) : String := encodeId64 i

theorem contextInfo_valid (i : UInt64) : isId64 (contextInfo i) = true := by
  simp [contextInfo, isId64, decodeId64_encodeId64]

/-- The contexts of a SEPP: my identifier and the peer's identifier. -/
structure CtxEntry where
  mine : UInt64
  peers : UInt64
  state : CtxState := {}
  deriving DecidableEq, Repr

/-- Terminate request: `POST {apiRoot}/n32c-handshake/v1/n32f-terminate`, on a connection
that is created first when needed. -/
@[req "REQ-29573-5.2.4-002" "REQ-29573-5.2.4-003"]
def terminationRequest (apiRoot : String) (hasConnection : Bool) (e : CtxEntry) :
    List String × String :=
  ((if hasConnection then [] else ["open"]) ++
    [s!"POST {apiRoot}/n32c-handshake/v1/n32f-terminate"], contextInfo e.peers)

/-- The responding SEPP handles a termination request for the context it calls `id`: it
answers 200 with the identifier of the initiator that it stored. -/
@[req "REQ-29573-5.2.4-004" "REQ-29573-5.2.4-008" "REQ-29573-6.1.4.4.2-002" "REQ-29573-6.1.4.4.2-003"]
def respondTermination (table : List CtxEntry) (id : UInt64) :
    Except (Nat × String) (List CtxEntry × String) :=
  match table.find? (·.mine == id) with
  | none => .error (403, "CONTEXT_NOT_FOUND")
  | some e =>
    .ok (table.map (fun x => if x.mine == id then { x with state := x.state.step .terminate }
      else x), contextInfo e.peers)

theorem respondTermination_unknown (table : List CtxEntry) (id : UInt64)
    (h : ∀ e ∈ table, e.mine ≠ id) :
    respondTermination table id = .error (403, "CONTEXT_NOT_FOUND") := by
  have : table.find? (·.mine == id) = none := by
    rw [List.find?_eq_none]
    simpa using h
  simp [respondTermination, this]

/-- On collision the initiator processes the peer's request at once, without waiting for
the answer to its own. -/
@[req "REQ-29573-5.2.4-012" "REQ-29573-5.2.4-013" "REQ-29573-5.2.4-014"]
def onTerminationWhileOwnPending (table : List CtxEntry) (id : UInt64) :
    Except (Nat × String) (List CtxEntry × String) :=
  respondTermination table id

/-! ## Error reporting (clause 5.2.5, types of clause 6.1.5.2) -/

/-- `FailedModificationInfo` (clause 6.1.5.2.12). -/
structure FailedModificationInfo where
  ipxId : Fqdn
  n32fErrorType : N32fErrorType
  deriving DecidableEq, Repr

/-- The FQDN names one RI node and the error is one of the two modification errors. -/
@[req "REQ-29573-6.1.5.2.12-001" "REQ-29573-6.1.5.2.12-002" "REQ-29573-6.1.5.2.12-003" "REQ-29573-6.1.5.2.12-004"]
def FailedModificationInfo.wellFormed (f : FailedModificationInfo) : Bool :=
  !f.ipxId.isEmpty && (f.n32fErrorType == .integrityCheckOnModificationsFailed ||
    f.n32fErrorType == .modificationsInstructionsFailed)

/-- `N32fErrorDetail` (clause 6.1.5.2.13). -/
structure N32fErrorDetail where
  attribute_ : String
  msgReconstructFailReason : FailureReason
  deriving DecidableEq, Repr

/-- The attribute is one of the `iePath` values of the failing message. -/
@[req "REQ-29573-6.1.5.2.13-001"]
def N32fErrorDetail.refersTo (iePaths : List String) (d : N32fErrorDetail) : Bool :=
  iePaths.contains d.attribute_

/-- Reasons of a policy mismatch. -/
@[req "REQ-29573-6.1.5.2.11-014" "REQ-29573-6.1.5.2.11-015"]
def shouldBeEncrypted : String := "Parameter shall be encrypted"

def shouldNotBeEncrypted : String := "Parameter shall not be encrypted"

/-- Release instructions of a roaming intermediary (clause 6.1.5.2.17). -/
structure RiErrorInformation where
  n32fConnectionRelInd : Option N32ReleaseIndication := none
  n32fContextRelInd : Option N32ReleaseIndication := none
  alternativeRi : Option Fqdn := none
  deriving DecidableEq, Repr

/-- At most one of the two indications, and an alternative RI only together with one. -/
@[req "REQ-29573-6.1.5.2.17-003" "REQ-29573-6.1.5.2.17-004"]
def RiErrorInformation.wellFormed (i : RiErrorInformation) : Bool :=
  !(i.n32fConnectionRelInd.isSome && i.n32fContextRelInd.isSome) &&
    (i.alternativeRi.isNone || i.n32fConnectionRelInd.isSome || i.n32fContextRelInd.isSome)

/-- What a release indication asks the SEPP to do. -/
structure ReleasePlan where
  terminateConnection : Bool
  terminateContext : Bool
  reestablish : Bool
  via : Option Fqdn := none
  deriving DecidableEq, Repr

/-- A connection indication releases only the connection, a context indication releases both;
re-establishment goes through the alternative RI when one is given. -/
@[req "REQ-29573-6.1.5.2.17-001" "REQ-29573-6.1.5.2.17-002" "REQ-29573-6.1.5.2.11-017" "REQ-29573-6.2.5.2.16-004"]
def RiErrorInformation.plan (i : RiErrorInformation) : Option ReleasePlan :=
  match i.n32fContextRelInd, i.n32fConnectionRelInd with
  | some r, _ => some ⟨true, true, r.mayReestablish && r == .reestablish, i.alternativeRi⟩
  | none, some r => some ⟨true, false, r.mayReestablish && r == .reestablish, i.alternativeRi⟩
  | none, none => none

theorem context_release_releases_connection (i : RiErrorInformation) (p : ReleasePlan)
    (h : i.plan = some p) (hc : p.terminateContext = true) : p.terminateConnection = true := by
  unfold RiErrorInformation.plan at h
  split at h
  · injection h with h
    subst h
    rfl
  · injection h with h
    subst h
    simp at hc
  · simp at h

/-- `N32fErrorInfo` (clause 6.1.5.2.11). -/
structure N32fErrorInfo where
  n32fMessageId : String
  n32fErrorType : N32fErrorType
  n32fContextId : Option String := none
  failedModificationList : List FailedModificationInfo := []
  errorDetailsList : List N32fErrorDetail := []
  policyMismatchList : List InvalidParam := []
  riErrorInformation : Option RiErrorInformation := none
  deriving DecidableEq, Repr

/-- Message identifier and error type are always there. -/
@[req "REQ-29573-6.1.5.2.11-001" "REQ-29573-6.1.5.2.11-002" "REQ-29573-6.1.4.5.2-002"]
def N32fErrorInfo.identified (e : N32fErrorInfo) : Bool :=
  isMessageId e.n32fMessageId && e.n32fErrorType.usableOnN32c

/-- The context identifier is given when available, encoded like every context identifier. -/
@[req "REQ-29573-6.1.5.2.11-003" "REQ-29573-6.1.5.2.11-004" "REQ-29573-6.1.5.2.11-005" "REQ-29573-6.1.5.2.11-006"]
def N32fErrorInfo.contextOk (available : Option UInt64) (e : N32fErrorInfo) : Bool :=
  e.n32fContextId == available.map encodeId64

/-- The failed modification list is present for the two modification errors, and its entries
name the failing RI. -/
@[req "REQ-29573-6.1.5.2.11-008" "REQ-29573-6.1.5.2.11-009" "REQ-29573-6.1.5.2.11-007"]
def N32fErrorInfo.modificationListOk (e : N32fErrorInfo) : Bool :=
  if e.n32fErrorType == .integrityCheckOnModificationsFailed ||
      e.n32fErrorType == .modificationsInstructionsFailed then
    !e.failedModificationList.isEmpty &&
      e.failedModificationList.all FailedModificationInfo.wellFormed
  else true

/-- Details of a reconstruction failure and of a policy mismatch only go with their own error. -/
@[req "REQ-29573-6.1.5.2.11-010" "REQ-29573-6.1.5.2.11-011" "REQ-29573-6.1.5.2.11-012" "REQ-29573-6.1.5.2.11-013"]
def N32fErrorInfo.detailsOk (e : N32fErrorInfo) : Bool :=
  (e.errorDetailsList.isEmpty || e.n32fErrorType == .messageReconstructionFailed) &&
    (e.policyMismatchList.isEmpty || e.n32fErrorType == .policyMismatch)

/-- Only an RI adds release instructions, and they are well formed. -/
@[req "REQ-29573-6.1.5.2.11-016" "REQ-29573-6.2.5.2.16-003"]
def N32fErrorInfo.riInfoOk (fromRi : Bool) (e : N32fErrorInfo) : Bool :=
  e.riErrorInformation.all (fun i => fromRi && i.wellFormed)

/-- Request line of the error report, on a connection created first when needed. -/
@[req "REQ-29573-5.2.5-001" "REQ-29573-5.2.5-002"]
def errorReportRequest (apiRoot : String) (hasConnection : Bool) : List String :=
  (if hasConnection then [] else ["open"]) ++ [s!"POST {apiRoot}/n32c-handshake/v1/n32f-error"]

/-- The receiving SEPP logs that the message was not processed and answers 204. -/
@[req "REQ-29573-5.2.5-003" "REQ-29573-5.2.5-004" "REQ-29573-5.2.5-005" "REQ-29573-5.2.5-006"]
def respondErrorReport (log : List String) (e : N32fErrorInfo) :
    Except (Nat × String) (List String × Nat) :=
  if e.identified && e.modificationListOk && e.detailsOk then
    .ok (s!"not processed by the peer: {e.n32fMessageId}" :: log, 204)
  else .error (400, "MANDATORY_IE_INCORRECT")

theorem respondErrorReport_logs (log : List String) (e : N32fErrorInfo) (l : List String)
    (s : Nat) (h : respondErrorReport log e = .ok (l, s)) :
    s = 204 ∧ s!"not processed by the peer: {e.n32fMessageId}" ∈ l := by
  unfold respondErrorReport at h
  split at h
  · injection h with h
    injection h with h1 h2
    subst h1
    exact ⟨h2.symm, by simp⟩
  · simp at h

/-! ## Callback names and redirection (clauses 6.1.5.2.14, 6.1.5.2.19 and 6.1.8) -/

/-- `CallbackName` (clause 6.1.5.2.14): a value of TS 29.500 Annex B. -/
@[req "REQ-29573-6.1.5.2.14-001" "REQ-29573-6.1.5.2.14-002"]
def callbackName (serviceName operation : String) : String :=
  FiveGLean.TS29500.callbackValue serviceName operation

/-- A 307 answer to an N32 request. -/
structure SeppRedirect where
  response : RedirectResponse := {}
  location : Option Uri := none
  seppFqdnForDiscovery : Option Fqdn := none
  deriving DecidableEq, Repr

/-- Redirection to a dedicated SEPP of the same PLMN: the `Location` header carries it, the
cause is not `SEPP_REDIRECTION` and no `targetSepp` is given. -/
@[req "REQ-29573-6.1.8.1-001" "REQ-29573-6.1.8.1-002" "REQ-29573-6.1.8.1-003"]
def redirectToSepp (uri : Uri) : SeppRedirect := { location := some uri }

theorem redirectToSepp_no_target (u : Uri) :
    (redirectToSepp u).response.targetSepp = none ∧
      (redirectToSepp u).response.cause ≠ some "SEPP_REDIRECTION" := by
  simp [redirectToSepp]

/-- Redirection with discovery of the target SEPP. -/
@[req "REQ-29573-6.1.8.2-001" "REQ-29573-6.1.8.2-002" "REQ-29573-6.1.8.2-003" "REQ-29573-6.1.5.2.19-001"]
def redirectWithDiscovery (fqdn : Fqdn) : SeppRedirect :=
  { response := { cause := some "SEPP_REDIRECTION_WITH_DISCOVERY" },
    seppFqdnForDiscovery := some fqdn }

/-- Where the redirected SEPP goes: the discovery FQDN wins and `Location` is ignored. -/
@[req "REQ-29573-6.1.8.2-002" "REQ-29573-6.1.8.2-003"]
def followRedirect (r : SeppRedirect) : Option (Bool × String) :=
  if r.response.cause == some "SEPP_REDIRECTION_WITH_DISCOVERY" then
    r.seppFqdnForDiscovery.map (fun f => (true, f))
  else r.location.map (fun u => (false, u))

theorem followRedirect_discovery (f : Fqdn) (u : Uri) :
    followRedirect { redirectWithDiscovery f with location := some u } = some (true, f) := by
  simp [followRedirect, redirectWithDiscovery]

end FiveGLean.TS29573
