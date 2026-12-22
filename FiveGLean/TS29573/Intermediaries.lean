/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Forwarding
import FiveGLean.TS29500.ReqHeaders

/-!
# TS 29.573 clauses 5.5 and 7: roaming intermediaries (RI)

At most two RIs sit between two SEPPs. The c-SEPP asks them with HTTP CONNECT to open the
TCP connection to the p-SEPP on which N32-c TLS runs end to end. On N32-f an RI may report
errors, answer for a network function, send its own requests and ask a SEPP to release a
connection or a context.
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571
open FiveGLean.TS29500 (N32Purpose)
open FiveGLean.TS29500.ReqHeaders (ApiRoot)

/-- At most two RIs between two SEPPs. -/
@[req "REQ-29573-5.5.1-001"]
def pathAllowed (ris : List Fqdn) : Bool := ris.length ≤ 2

/-! ## HTTP CONNECT (clauses 5.5.2 and 7) -/

/-- Network identity of the originator: PLMN, or SNPN with its NID. -/
structure NetworkId where
  plmn : PlmnId
  nid : Option Nid := none
  deriving DecidableEq, Repr

/-- `3gpp-Connect-Req-Info` (clause 7.3.1). -/
structure ConnectReqInfo where
  connectPurpose : String := "n32c"
  originatingNetwork : NetworkId
  senderFqdn : Fqdn
  intendedPurposes : List N32Purpose := []
  extra : List (String × String) := []
  deriving DecidableEq, Repr

/-- The HTTP CONNECT request: `:authority` is the p-SEPP FQDN, without content. -/
structure ConnectRequest where
  method : HttpMethod := .connect
  authorityHost : Fqdn
  authorityPort : Option Nat := none
  info : ConnectReqInfo
  content : List UInt8 := []
  deriving DecidableEq, Repr

/-- `:authority = uri-host [":" port]`. -/
@[req "REQ-29573-7.1-004" "REQ-29573-7.1-005"]
def ConnectRequest.authority (r : ConnectRequest) : String :=
  match r.authorityPort with
  | some p => s!"{r.authorityHost}:{p}"
  | none => r.authorityHost

/-- The c-SEPP builds the CONNECT request for a p-SEPP. -/
@[req "REQ-29573-5.5.2.1.2-002" "REQ-29573-5.5.2.1.2-003" "REQ-29573-5.5.2.1.2-004" "REQ-29573-5.5.2.1.2-005"]
def connectRequest (psepp : Fqdn) (own : NetworkId) (ownFqdn : Fqdn)
    (purposes : List N32Purpose) : ConnectRequest :=
  { authorityHost := psepp
    info := { originatingNetwork := own, senderFqdn := ownFqdn, intendedPurposes := purposes } }

/-- The request carries the originator, and the intended purposes when given, with no
content. -/
@[req "REQ-29573-5.5.2.1.2-006" "REQ-29573-5.5.2.1.2-007" "REQ-29573-5.5.2.1.2-008" "REQ-29573-5.5.2.1.2-009"]
theorem connectRequest_info (p : Fqdn) (n : NetworkId) (f : Fqdn) (l : List N32Purpose) :
    (connectRequest p n f l).info.originatingNetwork = n ∧
      (connectRequest p n f l).info.senderFqdn = f ∧
      (connectRequest p n f l).info.connectPurpose = "n32c" ∧
      (connectRequest p n f l).info.intendedPurposes = l := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29573-5.5.2.1.2-010" "REQ-29573-7.1-003" "REQ-29573-7.1-006"]
theorem connectRequest_no_content (p : Fqdn) (n : NetworkId) (f : Fqdn) (l : List N32Purpose) :
    (connectRequest p n f l).method = .connect ∧ (connectRequest p n f l).content = [] :=
  ⟨rfl, rfl⟩

/-- Fields of the header in their wire order; `n32-purpose-value` repeats per purpose. -/
@[req "REQ-29573-7.3.1-001"]
def ConnectReqInfo.params (i : ConnectReqInfo) : List (String × String) :=
  [("connect-purpose", i.connectPurpose),
    ("originating-network-id",
      i.originatingNetwork.plmn.toKeyString ++ (i.originatingNetwork.nid.map ("-" ++ ·)).getD ""),
    ("sender-fqdn", i.senderFqdn)] ++
    i.intendedPurposes.map (fun p => ("intended-n32-purpose", p.toString)) ++ i.extra

/-- Contract of an RI. -/
structure RiConfig where
  fqdn : Fqdn
  allowed : NetworkId → NetworkId → List N32Purpose
  onlyN32c : Bool := true
  connected : Bool := true
  resources : Bool := true
  /-- p-SEPP FQDN the RI wants the c-SEPP to use instead. -/
  overwrite : Option Fqdn := none

/-- Application errors of the CONNECT service (Table 7.4.2-1). -/
inductive ConnectError where
  | invalidMsgFormat
  | contractualReason
  | insufficientResources
  | systemFailure
  | connectivityIssue
  deriving DecidableEq, Repr

@[req "REQ-29573-7.4.1-002" "REQ-29573-7.4.1-003"]
def ConnectError.status : ConnectError → Nat
  | .invalidMsgFormat => 400
  | .contractualReason => 403
  | .insufficientResources => 500
  | .systemFailure => 500
  | .connectivityIssue => 502

theorem ConnectError.status_is_error (e : ConnectError) : 400 ≤ e.status := by
  cases e <;> decide

/-- A successful CONNECT answer. -/
structure ConnectResponse where
  allowedPurposes : List N32Purpose
  pseppFqdn : Option Fqdn := none
  content : List UInt8 := []
  deriving DecidableEq, Repr

/-- The purposes asked for, or roaming and inter-PLMN mobility when none. -/
def askedPurposes (l : List N32Purpose) : List N32Purpose :=
  if l.isEmpty then [.roaming, .interPlmnMobility] else l

/-- The decision of one RI, from its agreements, the source and target networks, the connect
purpose and the intended purposes. -/
@[req "REQ-29573-5.5.2.1.2-011" "REQ-29573-5.5.2.1.2-012" "REQ-29573-5.5.2.1.2-013" "REQ-29573-5.5.2.1.2-014"]
def riDecide (cfg : RiConfig) (target : NetworkId) (r : ConnectRequest) :
    Except ConnectError ConnectResponse :=
  if r.method != .connect || !r.content.isEmpty then .error .invalidMsgFormat
  else if cfg.onlyN32c && r.info.connectPurpose != "n32c" then .error .contractualReason
  else
    let ok := (askedPurposes r.info.intendedPurposes).filter
      (cfg.allowed r.info.originatingNetwork target).contains
    if ok.isEmpty then .error .contractualReason
    else if !cfg.resources then .error .insufficientResources
    else if !cfg.connected then .error .connectivityIssue
    else .ok { allowedPurposes := ok, pseppFqdn := cfg.overwrite }

/-- An accepted connection only allows purposes that were asked for and that the agreement
between source and target covers. -/
@[req "REQ-29573-5.5.2.1.2-015" "REQ-29573-5.5.2.1.2-016" "REQ-29573-5.5.2.1.2-019" "REQ-29573-5.5.2.1.2-020"]
theorem riDecide_allowed (cfg : RiConfig) (t : NetworkId) (r : ConnectRequest)
    (rsp : ConnectResponse) (h : riDecide cfg t r = .ok rsp) :
    rsp.allowedPurposes ≠ [] ∧ rsp.content = [] ∧
      ∀ p ∈ rsp.allowedPurposes, p ∈ askedPurposes r.info.intendedPurposes ∧
        p ∈ cfg.allowed r.info.originatingNetwork t := by
  unfold riDecide at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only at h
      split at h
      · simp at h
      · rename_i hne
        split at h
        · simp at h
        · split at h
          · simp at h
          · injection h with h
            subst h
            refine ⟨by simpa using hne, rfl, ?_⟩
            intro p hp
            rw [List.mem_filter] at hp
            exact ⟨hp.1, by simpa using hp.2⟩

/-- A refusal is an error answer: a 4xx or 5xx status with a problem. -/
@[req "REQ-29573-5.5.2.2.1-001" "REQ-29573-5.5.2.1.1-003" "REQ-29573-5.5.2.2.2-002"]
def connectAnswer (d : Except ConnectError ConnectResponse) : Nat :=
  match d with
  | .ok _ => 200
  | .error e => e.status

/-- With two RIs, RI-A sends the CONNECT to RI-B with its own FQDN as sender and answers the
c-SEPP only with what RI-B answered. -/
@[req "REQ-29573-5.5.2.1.3-001" "REQ-29573-5.5.2.1.3-002" "REQ-29573-5.5.2.1.3-003" "REQ-29573-5.5.2.2.3-001"]
def twoRiDecide (a b : RiConfig) (target : NetworkId) (r : ConnectRequest) :
    Except ConnectError ConnectResponse :=
  match riDecide a target r with
  | .error e => .error e
  | .ok ra =>
    match riDecide b target { r with info := { r.info with senderFqdn := a.fqdn } } with
    | .error e => .error e
    | .ok rb =>
      .ok { allowedPurposes := ra.allowedPurposes.filter rb.allowedPurposes.contains,
            pseppFqdn := rb.pseppFqdn }

/-- The c-SEPP gets a success only when both RIs accept. -/
theorem twoRiDecide_ok (a b : RiConfig) (t : NetworkId) (r : ConnectRequest)
    (rsp : ConnectResponse) (h : twoRiDecide a b t r = .ok rsp) :
    (∃ x, riDecide a t r = .ok x) ∧
      ∃ y, riDecide b t { r with info := { r.info with senderFqdn := a.fqdn } } = .ok y := by
  unfold twoRiDecide at h
  split at h
  · simp at h
  · rename_i x hx
    split at h
    · simp at h
    · rename_i y hy
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

/-- What the c-SEPP does, in order. -/
inductive CSeppStep where
  | openTcp (ri : Fqdn)
  | sendConnect (authority : Fqdn)
  | establishN32cTls (psepp : Fqdn)
  | n32Handshake
  | abort (status : Nat)
  deriving DecidableEq, Repr

/-- TCP to RI-A, CONNECT, then end to end TLS with the p-SEPP (or the FQDN the RI gave) and
the handshake procedures of clause 5.2. -/
@[req "REQ-29573-5.5.2.1.1-001" "REQ-29573-5.5.2.1.1-002" "REQ-29573-5.5.2.1.2-001" "REQ-29573-5.5.2.1.2-022"]
def cSeppConnect (riA psepp : Fqdn) (answer : Except ConnectError ConnectResponse) :
    List CSeppStep :=
  [.openTcp riA, .sendConnect psepp] ++
    match answer with
    | .ok r => [.establishN32cTls (r.pseppFqdn.getD psepp), .n32Handshake]
    | .error e => [.abort e.status]

/-- The c-SEPP sends the CONNECT request and then uses the returned p-SEPP FQDN. -/
@[req "REQ-29573-5.5.2.2.2-001" "REQ-29573-5.5.2.1.2-021" "REQ-29573-5.5.2.1.2-017" "REQ-29573-5.5.2.1.2-018"]
theorem cSeppConnect_tls_only_after_success (a p : Fqdn) (e : ConnectError) (x : Fqdn) :
    CSeppStep.establishN32cTls x ∉ cSeppConnect a p (.error e) := by
  simp [cSeppConnect]

/-! ## HTTP standard headers of an RI (clause 7.2) -/

/-- The `Via` entry of an RI. -/
@[req "REQ-29573-7.2-002" "REQ-29573-7.2-003" "REQ-29573-7.2-004"]
def riVia (ri : Fqdn) : String := s!"HTTP/2.0 RI-{ri}"

/-- The `Server` value of an RI that originates an error response. -/
@[req "REQ-29573-7.2-005" "REQ-29573-7.2-006" "REQ-29573-7.2-007"]
def riServer (ri : Fqdn) : String := s!"RI-{ri}"

/-- Response headers of a CONNECT error: a relaying RI adds `Via`, the originator `Server`. -/
@[req "REQ-29573-7.2-001"]
def connectErrorHeaders (originator : Fqdn) (relays : List Fqdn) : List (String × String) :=
  ("server", riServer originator) :: relays.map (fun r => ("via", riVia r))

/-! ## Errors and requests originated by an RI (clauses 5.5.3 and 6.2.5.2.9) -/

/-- Meta data of a message the RI originates: no authorized intermediary (empty string), its
FQDN when it sends a request. -/
@[req "REQ-29573-6.2.5.2.9-007" "REQ-29573-6.2.5.2.9-008" "REQ-29573-6.2.5.2.9-009" "REQ-29573-6.2.5.2.9-010"]
def riMetaData (contextId messageId : String) (request : Bool) (riFqdn : Fqdn) : MetaData :=
  { n32fContextId := contextId, messageId, authorizedIpxId := "",
    riFqdn := if request then some riFqdn else none }

/-- Instructions of the RI's `modificationsBlock`. -/
inductive RiOperation where
  | requestLine (method : HttpMethod) (uri : String)
  | statusLine (status : Nat)
  | header (name value : String)
  | payload (content : String)
  deriving DecidableEq, Repr

/-- A message originated by an RI: meta data only in the protected block, the content in
patches signed by the RI. -/
structure RiMessage where
  metaData : MetaData
  operations : List RiOperation
  signature : List UInt8
  deriving DecidableEq, Repr

/-- The protected block of such a message has only the meta data. -/
@[req "REQ-29573-6.2.5.2.5-003" "REQ-29573-5.5.3.3.2-002" "REQ-29573-5.5.3.3.2-003" "REQ-29573-5.5.3.3.2-001"]
def riBlocks (md : MetaData) : Blocks String :=
  { metaData := some md, line := ⟨none, "", "", [], "", [], none⟩, headers := [], payload := [],
    ciphered := [] }

theorem riBlocks_only_metadata (md : MetaData) :
    (riBlocks md).headers = [] ∧ (riBlocks md).payload = [] ∧ (riBlocks md).ciphered = [] :=
  ⟨rfl, rfl, rfl⟩

/-- Dummy N32-c apiRoot: the N32-f apiRoot with the label `n32c` in front of its authority. -/
@[req "REQ-29573-5.5.3.3.2-005"]
def dummyN32cApiRoot (n32f : ApiRoot) : ApiRoot := { n32f with host := "n32c." ++ n32f.host }

theorem dummyN32cApiRoot_port (r : ApiRoot) : (dummyN32cApiRoot r).port = r.port := rfl

/-- An N32-f error report encapsulated in an N32-f request: a POST to the dummy N32-c API
with the error information, signed by the RI. -/
@[req "REQ-29573-5.5.3.3.2-004" "REQ-29573-5.5.3.3.2-006" "REQ-29573-5.5.3.3.2-007" "REQ-29573-5.5.3.3.2-008"]
def riErrorReport (n32f : ApiRoot) (contextId messageId : String) (riFqdn : Fqdn)
    (errorInfo : String) (sign : List RiOperation → List UInt8) : RiMessage :=
  let ops : List RiOperation :=
    [.requestLine .post ((dummyN32cApiRoot n32f).print ++ "/n32c-handshake/v1/n32f-error"),
      .payload errorInfo]
  { metaData := riMetaData contextId messageId true riFqdn, operations := ops,
    signature := sign ops }

/-- A service error response of the RI, sent in a successful N32-f response: status line, SBI
headers and content. -/
@[req "REQ-29573-5.5.3.4.2-001" "REQ-29573-5.5.3.4.2-002" "REQ-29573-5.5.3.4.2-003" "REQ-29573-5.5.3.4.2-004"]
def riServiceError (contextId messageId : String) (status : Nat)
    (headers : List (String × String)) (problem : String) (sign : List RiOperation → List UInt8) :
    RiMessage :=
  let ops := [.statusLine status] ++ headers.map (fun h => .header h.1 h.2) ++ [.payload problem]
  { metaData := riMetaData contextId messageId false "", operations := ops,
    signature := sign ops }

@[req "REQ-29573-5.5.3.4.2-005" "REQ-29573-5.5.3.4.2-006" "REQ-29573-5.5.3.4.2-007" "REQ-29573-5.5.3.4.2-008"]
theorem riServiceError_shape (c m : String) (s : Nat) (h : List (String × String)) (p : String)
    (sign : List RiOperation → List UInt8) :
    (riServiceError c m s h p sign).operations.head? = some (.statusLine s) ∧
      .payload p ∈ (riServiceError c m s h p sign).operations ∧
      (riServiceError c m s h p sign).signature =
        sign (riServiceError c m s h p sign).operations := by
  simp [riServiceError]

/-- The response travels back to the c-SEPP, possibly through the other RI. -/
@[req "REQ-29573-5.5.3.4.2-009" "REQ-29573-5.5.3.5.2-001" "REQ-29573-5.5.3.5.2-002"]
def returnPath (ris : List Fqdn) : List Fqdn := ris.reverse

/-- An applicative request of the RI: a POST to the target network function with its headers
and content, signed by the RI. -/
@[req "REQ-29573-5.5.3.5.2-003" "REQ-29573-5.5.3.5.2-004" "REQ-29573-5.5.3.5.2-005" "REQ-29573-5.5.3.5.1-001"]
def riApplicativeRequest (contextId messageId : String) (riFqdn : Fqdn) (target : String)
    (headers : List (String × String)) (content : String)
    (sign : List RiOperation → List UInt8) : RiMessage :=
  let ops := [.requestLine .post target] ++ headers.map (fun h => .header h.1 h.2) ++
    [.payload content]
  { metaData := riMetaData contextId messageId true riFqdn, operations := ops,
    signature := sign ops }

/-- Outcome at the p-SEPP for a request originated by an RI. -/
inductive RiRequestOutcome where
  | forwardToNf (request : RiMessage)
  | refuse (status : Nat)
  deriving DecidableEq, Repr

/-- The p-SEPP checks the signature and that operator policy allows this RI to send this
request. -/
@[req "REQ-29573-5.5.3.5.1-002" "REQ-29573-5.5.3.5.1-003" "REQ-29573-5.5.3.5.1-004" "REQ-29573-6.2.4.2.2-013"]
def pSeppRiRequest (allowed : Fqdn → List RiOperation → Bool)
    (verify : Fqdn → RiMessage → Bool) (m : RiMessage) : RiRequestOutcome :=
  match m.metaData.riFqdn with
  | some ri => if verify ri m && allowed ri m.operations then .forwardToNf m else .refuse 403
  | none => .refuse 400

theorem pSeppRiRequest_forward (al : Fqdn → List RiOperation → Bool)
    (v : Fqdn → RiMessage → Bool) (m r : RiMessage)
    (h : pSeppRiRequest al v m = .forwardToNf r) :
    r = m ∧ ∃ ri, m.metaData.riFqdn = some ri ∧ v ri m = true ∧ al ri m.operations = true := by
  unfold pSeppRiRequest at h
  split at h
  · rename_i ri hri
    split at h
    · rename_i hc
      simp at hc
      injection h with h
      exact ⟨h.symm, ri, hri, hc.1, hc.2⟩
    · simp at h
  · simp at h

/-- The answer of the network function goes back over PRINS to the RI only. -/
@[req "REQ-29573-5.5.3.5.1-005" "REQ-29573-5.5.3.5.1-006"]
def riRequestAnswer (ri : Fqdn) (answer : Message String) : Fqdn × Message String :=
  (ri, answer)

/-- Errors can be sent by SEPPs and RIs, and name their originator. -/
structure N32Problem where
  originator : Fqdn
  cause : String
  invalidParams : List InvalidParam := []
  additional : AdditionInfoMsgForwarding := {}
  deriving DecidableEq, Repr

@[req "REQ-29573-5.5.3.1.1-001" "REQ-29573-5.5.3.2.1-002" "REQ-29573-5.5.3.2.2-002"]
def riProblem (ri : Fqdn) (cause : String) (suggestedStatus : Option Nat)
    (suggestedCause : Option String) : N32Problem :=
  { originator := ri, cause,
    additional := { suggestedStatusCode := suggestedStatus,
                    suggestedProblemDetails := suggestedCause } }

/-- A SEPP sends error messages to an RI over N32-f when its policy allows. -/
@[req "REQ-29573-5.5.3.1.1-002"]
def maySendErrorToRi (plmnPolicyAllows : Bool) : Bool := plmnPolicyAllows

/-- Reaction of the c-SEPP to a policy mismatch: resend with the corrected protection when
local policy allows, else answer the consumer. -/
inductive CSeppReaction where
  | resend (policy : Policy)
  | answer (status : Nat) (cause : String)

/-- The policy with the protection of the reported parameters switched. -/
def correctedPolicy (p : Policy) (bad : List InvalidParam) : Policy :=
  fun loc name =>
    match bad.find? (·.param == name) with
    | some i => i.reason == some shouldBeEncrypted
    | none => p loc name

@[req "REQ-29573-5.5.3.2.1-004" "REQ-29573-5.5.3.2.1-005" "REQ-29573-5.5.3.2.2-006" "REQ-29573-5.5.3.2.2-007"]
def cSeppOnMismatch (maySwitch : Bool) (p : Policy) (problem : N32Problem) : CSeppReaction :=
  if maySwitch && problem.cause == "POLICY_MISMATCH" then
    .resend (correctedPolicy p problem.invalidParams)
  else .answer (problem.additional.suggestedStatusCode.getD 504)
    (problem.additional.suggestedProblemDetails.getD "TARGET_PLMN_NOT_REACHABLE")

/-- The reported parameters are protected as asked in the resent request. -/
@[req "REQ-29573-5.5.3.2.1-006" "REQ-29573-5.5.3.2.2-008"]
theorem correctedPolicy_protects (p : Policy) (loc : IeLocation) (name : String) :
    correctedPolicy p [{ param := name, reason := some shouldBeEncrypted }] loc name = true := by
  simp [correctedPolicy]

/-- A pSEPP may also report its error to the cSEPP over N32-c; the cSEPP answers 204. -/
@[req "REQ-29573-5.5.3.2.2-003" "REQ-29573-5.5.3.2.2-004"]
def pSeppReport (log : List String) (e : N32fErrorInfo) :
    Except (Nat × String) (List String × Nat) := respondErrorReport log e

/-- RI-B detecting an error in a response may still pass the response on. -/
@[req "REQ-29573-5.5.3.3.1-001" "REQ-29573-5.5.3.3.1-002"]
def riBOnBadResponse (policyForwards : Bool) (response : Nat) (problem : N32Problem) :
    Option Nat × N32Problem :=
  (if policyForwards then some response else none, problem)

/-- The p-SEPP finds the failed message by its identifier, logs the error and may adapt what it
sends next. -/
@[req "REQ-29573-5.5.3.3.1-003" "REQ-29573-5.5.3.3.1-004"]
def pSeppOnReport (sent : List (String × Blocks String)) (p : Policy) (maySwitch : Bool)
    (messageId : String) (bad : List InvalidParam) : Option (Blocks String) × Policy :=
  ((sent.find? (·.1 == messageId)).map (·.2), if maySwitch then correctedPolicy p bad else p)

/-- Without an answer the consumer may repeat its request and the c-SEPP may resend. -/
@[req "REQ-29573-5.5.3.3.1-005" "REQ-29573-5.5.3.3.1-006"]
def mayRepeat (responseReceived : Bool) : Bool := !responseReceived

/-! ## Release of connections and contexts by an RI (clause 5.5.4) -/

/-- Carriers of the instruction. -/
inductive ReleaseCarrier where
  /-- An N32-f error report encapsulated in an N32-f request. -/
  | errorReportRequest
  /-- A 4xx or 5xx answer to an N32-f request, with the error information. -/
  | errorResponse (status : Nat)
  deriving DecidableEq, Repr

/-- The RI picks the response when a request is at hand, else its own request. -/
@[req "REQ-29573-5.5.4.1-001" "REQ-29573-5.5.4.1-002" "REQ-29573-5.5.4.1-003" "REQ-29573-5.5.4.1-004"]
def releaseCarrier (requestInFlight : Bool) (status : Nat) : ReleaseCarrier :=
  if requestInFlight then .errorResponse status else .errorReportRequest

/-- The RI states a cause and whether to terminate or re-establish, possibly through another RI
of its operator. -/
@[req "REQ-29573-5.5.4.1-005" "REQ-29573-5.5.4.1-006" "REQ-29573-6.1.5.2.17-003" "REQ-29573-5.5.4.3-001"]
def releaseInfo (cause : N32fErrorType) (context : Bool) (indication : N32ReleaseIndication)
    (alternative : Option Fqdn) : N32fErrorType × RiErrorInformation :=
  (cause,
    { n32fContextRelInd := if context then some indication else none
      n32fConnectionRelInd := if context then none else some indication
      alternativeRi := alternative })

theorem releaseInfo_wellFormed (c : N32fErrorType) (b : Bool) (i : N32ReleaseIndication)
    (a : Option Fqdn) : (releaseInfo c b i a).2.wellFormed = true := by
  cases b <;> simp [releaseInfo, RiErrorInformation.wellFormed]

/-- What the SEPP does on the instruction. -/
inductive ReleaseAction where
  | terminateConnection
  | terminateContext
  | reestablishConnection (via : Option Fqdn)
  | reestablishContext (via : Option Fqdn)
  deriving DecidableEq, Repr

/-- The SEPP terminates or re-establishes as asked; through the alternative RI when given. -/
@[req "REQ-29573-5.5.4.2-001" "REQ-29573-5.5.4.2-002" "REQ-29573-5.5.4.2-003" "REQ-29573-5.5.4.2-004"]
def releaseActions (i : RiErrorInformation) : List ReleaseAction :=
  match i.plan with
  | none => []
  | some p =>
    let closing : List ReleaseAction :=
      (if p.terminateContext then [.terminateContext] else []) ++ [.terminateConnection]
    let again : List ReleaseAction :=
      if p.reestablish then
        if p.terminateContext then [.reestablishContext p.via] else [.reestablishConnection p.via]
      else []
    closing ++ again

theorem releaseActions_alternative (a : Option Fqdn) :
    releaseActions { n32fContextRelInd := some .reestablish, alternativeRi := a } =
      [.terminateContext, .terminateConnection, .reestablishContext a] := rfl

theorem releaseActions_no_reestablish (a : Option Fqdn) :
    let i : RiErrorInformation :=
      { n32fContextRelInd := some N32ReleaseIndication.releaseReestablishmentNotAllowed
        alternativeRi := a }
    releaseActions i = [.terminateContext, .terminateConnection] := rfl

end FiveGLean.TS29573
