/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Reformat
import FiveGLean.TS33501.N32f

/-!
# TS 29.573 clauses 5.3 and 6.2: message forwarding over N32-f with PRINS

The receiving SEPP pipeline: locate the N32-f context, check the purpose, the JWE integrity
result and the protection policy, verify and apply the patches of the roaming intermediaries
(RI, checks of TS 33.501), rebuild the message and compare the PLMN of the consumer's token.
JWE and JWS are abstract: their results are inputs.

`receive_reformat` shows that a message reformatted by the peer under the agreed policy is
delivered unchanged; `receive_keeps_ciphered` that no accepted RI modification touches a
ciphered element.
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571
open FiveGLean.TS29500 (N32Purpose)

/-- With TLS the PRINS procedures are not applied and messages go as in TS 29.500. -/
@[req "REQ-29573-5.3.1-001" "REQ-29573-5.3.3.1-001" "REQ-29573-5.3.3.1-002"]
def forwardingByReformatting (selected : SecurityCapability) : Bool := selected == .prins

/-- With PRINS one or more HTTP/2 connections carry the protected messages, possibly through
RIs; the URI scheme of the API is `http`. -/
@[req "REQ-29573-5.3.2.1-001" "REQ-29573-4.3.2.4-003" "REQ-29573-6.2.1-009"]
def n32fScheme : String := "http"

/-! ## Protection policy lookup (clause 5.3.2.2) -/

/-- What the sending SEPP looks at. -/
structure Outgoing where
  targetPlmn : PlmnId
  /-- `3gpp-Sbi-Callback` header, present on notifications. -/
  callback : Option String := none
  /-- API URI built from `:authority` and `:path`. -/
  apiUri : String
  method : HttpMethod
  deriving DecidableEq, Repr

/-- The policy of a notification type, or else the one of the API of the request. -/
@[req "REQ-29573-5.3.2.2-001" "REQ-29573-5.3.2.2-002"]
def lookupPolicy (table : PlmnId → List ApiIeMapping) (o : Outgoing) : Option ApiIeMapping :=
  match o.callback with
  | some c => (table o.targetPlmn).find? (·.apiSignature == .callback c)
  | none =>
    (table o.targetPlmn).find? (fun m => m.apiSignature == .uri o.apiUri && m.apiMethod == o.method)

/-- A response uses the policy of the request sent on the same HTTP/2 stream. -/
@[req "REQ-29573-5.3.2.2-003"]
def lookupResponsePolicy (streams : List (Nat × ApiIeMapping)) (stream : Nat) :
    Option ApiIeMapping :=
  (streams.find? (·.1 == stream)).map (·.2)

theorem lookupPolicy_callback_first (t : PlmnId → List ApiIeMapping) (o : Outgoing) (c : String)
    (m : ApiIeMapping) (hc : o.callback = some c) (h : lookupPolicy t o = some m) :
    m.apiSignature = .callback c := by
  simp only [lookupPolicy, hc] at h
  have := List.find?_some h
  simpa using this

/-! ## JWE and JWS serializations (clauses 6.2.5.2.11 and 6.2.5.2.12) -/

def base64Alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

def base64Char (n : Nat) : Char := base64Alphabet.getD (n % 64) 'A'

/-- BASE64URL without padding (RFC 4648 clause 5 as profiled by JOSE). -/
def base64url : List UInt8 → List Char
  | [] => []
  | [a] => [base64Char (a.toNat / 4), base64Char (a.toNat % 4 * 16)]
  | [a, b] =>
    [base64Char (a.toNat / 4), base64Char (a.toNat % 4 * 16 + b.toNat / 16),
      base64Char (b.toNat % 16 * 4)]
  | a :: b :: c :: rest =>
    base64Char (a.toNat / 4) :: base64Char (a.toNat % 4 * 16 + b.toNat / 16) ::
      base64Char (b.toNat % 16 * 4 + c.toNat / 64) :: base64Char (c.toNat % 64) :: base64url rest

/-- A member is present exactly when the value is not empty. -/
def member (b : List UInt8) : Option String :=
  if b.isEmpty then none else some (String.ofList (base64url b))

theorem member_isSome (b : List UInt8) : (member b).isSome = !b.isEmpty := by
  cases b <;> simp [member]

/-- `FlatJweJson`: the flattened JWE serialization. -/
structure FlatJweJson where
  protected_ : Option String
  unprotected : Option (List (String × String))
  header : Option (List (String × String))
  encryptedKey : Option String
  aad : Option String
  iv : Option String
  ciphertext : String
  tag : Option String
  deriving DecidableEq, Repr

/-- The raw values of a JWE. -/
structure JweParts where
  protectedHeader : List UInt8 := []
  sharedHeader : List (String × String) := []
  recipientHeader : List (String × String) := []
  encryptedKey : List UInt8 := []
  /-- UTF-8 of the `DataToIntegrityProtectBlock`. -/
  aad : List UInt8 := []
  iv : List UInt8 := []
  ciphertext : List UInt8 := []
  tag : List UInt8 := []
  deriving DecidableEq, Repr

@[req "REQ-29573-6.2.5.2.11-001" "REQ-29573-6.2.5.2.11-002" "REQ-29573-6.2.5.2.11-003" "REQ-29573-6.2.5.2.11-004"]
def protectedMembers (p : JweParts) :
    Option String × Option (List (String × String)) × Option (List (String × String)) :=
  (member p.protectedHeader,
    if p.sharedHeader.isEmpty then none else some p.sharedHeader,
    if p.recipientHeader.isEmpty then none else some p.recipientHeader)

@[req "REQ-29573-6.2.5.2.11-005" "REQ-29573-6.2.5.2.11-006" "REQ-29573-6.2.5.2.11-007" "REQ-29573-6.2.5.2.11-008"]
def keyAndAad (p : JweParts) : Option String × Option String := (member p.encryptedKey, member p.aad)

@[req "REQ-29573-6.2.5.2.11-009" "REQ-29573-6.2.5.2.11-010" "REQ-29573-6.2.5.2.11-011" "REQ-29573-6.2.5.2.11-012"]
def ivCipherTag (p : JweParts) : Option String × String × Option String :=
  (member p.iv, String.ofList (base64url p.ciphertext), member p.tag)

@[req "REQ-29573-6.2.5.2.11-013" "REQ-29573-5.3.2.3-003" "REQ-29573-5.3.2.3-004"]
def flatJwe (p : JweParts) : FlatJweJson :=
  let h := protectedMembers p
  let k := keyAndAad p
  let c := ivCipherTag p
  ⟨h.1, h.2.1, h.2.2, k.1, k.2, c.1, c.2.1, c.2.2⟩

theorem flatJwe_tag_present (p : JweParts) : (flatJwe p).tag.isSome = !p.tag.isEmpty := by
  simp [flatJwe, ivCipherTag, member_isSome]

/-- `FlatJwsJson`: the flattened JWS serialization of one `modificationsBlock` entry. -/
structure FlatJwsJson where
  payload : String
  protected_ : Option String := none
  header : Option (List (String × String)) := none
  signature : String
  deriving DecidableEq, Repr

@[req "REQ-29573-6.2.5.2.12-001" "REQ-29573-6.2.5.2.12-002" "REQ-29573-6.2.5.2.12-003" "REQ-29573-6.2.5.2.12-004"]
def flatJws (modifications protectedHeader : List UInt8) (header : List (String × String))
    (signature : List UInt8) : FlatJwsJson :=
  { payload := String.ofList (base64url modifications)
    protected_ := member protectedHeader
    header := if header.isEmpty then none else some header
    signature := String.ofList (base64url signature) }

/-- The signature of an intermediary is always carried. -/
@[req "REQ-29573-6.2.5.2.12-005" "REQ-29573-6.2.5.2.10-005" "REQ-29573-6.2.5.2.10-006"]
def modificationTag (jweTag : List UInt8) : Option String := member jweTag

/-- `N32fReformattedReqMsg` and `N32fReformattedRspMsg` (clauses 6.2.5.2.2 and 6.2.5.2.3):
the JWE of the message and, when intermediaries modified it or originated it, the chain of
their signed patches. -/
structure N32fReformattedMsg where
  reformattedData : FlatJweJson
  modificationsBlock : Option (List FlatJwsJson) := none
  deriving DecidableEq, Repr

/-- The request body carries both the integrity protected and the ciphered parts. -/
@[req "REQ-29573-6.2.5.2.2-001" "REQ-29573-6.2.5.2.2-002" "REQ-29573-6.2.4.2.2-002"]
def reformattedRequest (p : JweParts) : N32fReformattedMsg := { reformattedData := flatJwe p }

@[req "REQ-29573-6.2.5.2.3-001" "REQ-29573-6.2.5.2.3-002" "REQ-29573-6.2.4.2.2-003" "REQ-29573-5.3.2.4-014"]
def reformattedResponse (p : JweParts) : N32fReformattedMsg := { reformattedData := flatJwe p }

/-- Intermediaries add their patches in a `modificationsBlock`, also when they originate the
message. -/
@[req "REQ-29573-6.2.5.2.2-003" "REQ-29573-6.2.5.2.2-004" "REQ-29573-6.2.5.2.3-003" "REQ-29573-6.2.5.2.3-004"]
def withModification (m : N32fReformattedMsg) (patch : FlatJwsJson) : N32fReformattedMsg :=
  { m with modificationsBlock := some (m.modificationsBlock.getD [] ++ [patch]) }

/-! ## Errors on N32-f (clauses 6.2.4.2.2 and 5.3.3.4) -/

/-- Application errors of the N32-f POST. -/
inductive FwdCause where
  | plmnIdMismatch
  | snpnIdMismatch
  | requestedPurposeNotAllowed
  | contextNotFound
  | unspecified
  | policyMismatch
  | noConnectionDueToContract
  | noConnectionDueToConnectivity
  | msgNotDeliveredDueToContract
  | invalidRiJwsSignature
  | switchingToAnotherRi
  | insufficientResources
  | networkMaintenance
  deriving DecidableEq, Repr

def FwdCause.name : FwdCause → String
  | .plmnIdMismatch => "PLMNID_MISMATCH"
  | .snpnIdMismatch => "SNPNID_MISMATCH"
  | .requestedPurposeNotAllowed => "REQUESTED_PURPOSE_NOT_ALLOWED"
  | .contextNotFound => "CONTEXT_NOT_FOUND"
  | .unspecified => "UNSPECIFIED"
  | .policyMismatch => "POLICY_MISMATCH"
  | .noConnectionDueToContract => "NO_CONNECTION_DUE_TO_CONTRACT"
  | .noConnectionDueToConnectivity => "NO_CONNECTION_DUE_TO_CONNECTIVITY"
  | .msgNotDeliveredDueToContract => "MSG_NOT_DELIVERED_DUE_TO_CONTRACT"
  | .invalidRiJwsSignature => "INVALID_RI_JWS_SIGNATURE"
  | .switchingToAnotherRi => "SWITCHING_TO_ANOTHER_RI"
  | .insufficientResources => "INSUFFICIENT_RESOURCES"
  | .networkMaintenance => "NETWORK_MAINTENANCE"

/-- 403 for errors about the message or the relationship, 503 for an RI that cannot relay
now. -/
@[req "REQ-29573-6.2.4.2.2-010" "REQ-29573-6.2.4.2.2-011" "REQ-29573-6.2.4.2.2-012"]
def FwdCause.status : FwdCause → Nat
  | .switchingToAnotherRi | .insufficientResources | .networkMaintenance => 503
  | _ => 403

theorem FwdCause.status_503 (c : FwdCause) (h : c.status = 503) :
    c = .switchingToAnotherRi ∨ c = .insufficientResources ∨ c = .networkMaintenance := by
  cases c <;> simp_all [FwdCause.status]

/-- Error answer with its `ProblemDetails` parameters. -/
structure FwdError where
  cause : FwdCause
  invalidParams : List InvalidParam := []
  deriving DecidableEq, Repr

/-! ## The receiving SEPP -/

/-- N32-f context of the receiving SEPP. -/
structure N32fContext where
  /-- The identifier the peer uses in its messages. -/
  myId : UInt64
  peerId : UInt64
  remotePlmns : List PlmnId
  remoteSnpns : List PlmnIdNid := []
  allowedPurposes : List N32Purpose
  /-- Elements that shall be ciphered. -/
  policy : Policy
  /-- Elements the RIs on the peer side may modify. -/
  modifiable : Policy
  /-- Keys of the RIs and authorized first RI (TS 33.501). -/
  ri : FiveGLean.TS33501.ReceiveEnv

/-- A message received over N32-f. -/
structure Inbound where
  /-- `n32fContextId` of the meta data. -/
  contextId : String
  /-- `3gpp-Sbi-Interplmn-Purpose` of the carried request. -/
  purpose : Option N32Purpose := none
  /-- Result of the JWE verification and decryption. -/
  jweOk : Bool := true
  blocks : Blocks String
  chain : List FiveGLean.TS33501.Signed := []

/-- The context is located by the identifier the receiver chose. -/
@[req "REQ-29573-5.3.2.4-001" "REQ-29573-5.3.2.4-002" "REQ-29573-5.3.2.4-003" "REQ-29573-6.2.4.2.2-006"]
def locateContext (ctxs : List N32fContext) (contextId : String) : Option N32fContext :=
  (decodeId64 contextId).bind fun i => ctxs.find? (·.myId == i)

theorem locateContext_some (ctxs : List N32fContext) (s : String) (c : N32fContext)
    (h : locateContext ctxs s = some c) : c ∈ ctxs ∧ decodeId64 s = some c.myId := by
  unfold locateContext at h
  obtain ⟨i, hi, hf⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨List.mem_of_find?_eq_some hf, ?_⟩
  have := List.find?_some hf
  simp at this
  rw [this, hi]

/-- The identifier a SEPP gave in the parameter exchange leads it back to the context, with its
cipher suite and protection policy. -/
@[req "REQ-29573-6.1.5.2.4-002" "REQ-29573-6.1.5.2.5-002"]
theorem locateContext_own (c : N32fContext) :
    locateContext [c] (encodeId64 c.myId) = some c := by
  simp [locateContext, decodeId64_encodeId64]

/-- Is the purpose one that the capability negotiation allowed? A missing header counts as
roaming or inter-PLMN mobility (TS 29.500 clause 6.14). -/
@[req "REQ-29573-6.2.4.2.2-005"]
def purposeOk (allowed : List N32Purpose) (header : Option N32Purpose) : Bool :=
  match header with
  | some p => allowed.contains p
  | none => allowed.any (fun p => p == .roaming || p == .interPlmnMobility)

/-- Patches verified by the RI security information, then applied to the clear block. -/
def patchesOf (ops : List (String × String)) : List (Patch String) :=
  ops.map fun o => ⟨.body, o.1, o.2⟩

def cipheredNames (b : Blocks String) : List String :=
  ((b.headers ++ b.payload).filter (fun e => e.value.isIndex)).map (·.name)

/-- Verification and application of the `modificationsBlock` (steps 4 of clause 5.3.2.1 and
clause 13.2.4.7 of TS 33.501). -/
@[req "REQ-29573-6.2.4.2.2-013" "REQ-29573-5.2.3.3-009"]
def verifyModifications (c : N32fContext) (m : Inbound) :
    Except FwdError (List (Field (Enc String))) :=
  match FiveGLean.TS33501.seppReceiveFull
      { c.ri with encrypted := cipheredNames m.blocks } m.jweOk true m.chain with
  | none => .error ⟨.invalidRiJwsSignature, []⟩
  | some ops =>
    match applyPatches c.modifiable m.blocks.payload (patchesOf ops) with
    | none => .error ⟨.unspecified, []⟩
    | some p => .ok p

/-- The consumer's PLMN in the bearer token is compared with the PLMN of the context; no token
PLMN, no comparison. -/
@[req "REQ-29573-5.3.2.1-002" "REQ-29573-5.3.2.1-003" "REQ-29573-6.2.4.2.2-004"]
def tokenPlmnCheck (remote : List PlmnId) (tokenPlmn : String → Option PlmnId)
    (msg : Message String) : Bool :=
  ((msg.headers.filter (·.1 == "authorization")).filterMap (fun h => tokenPlmn h.2)).all
    remote.contains

theorem tokenPlmnCheck_no_header (r : List PlmnId) (t : String → Option PlmnId)
    (msg : Message String) (h : ∀ x ∈ msg.headers, x.1 ≠ "authorization") :
    tokenPlmnCheck r t msg = true := by
  have : msg.headers.filter (·.1 == "authorization") = [] := by
    rw [List.filter_eq_nil_iff]
    simpa using h
  simp [tokenPlmnCheck, this]

/-- The receiving SEPP on a message over N32-f. -/
@[req "REQ-29573-5.3.2.4-007" "REQ-29573-6.2.4.2.2-007" "REQ-29573-5.3.2.4-019" "REQ-29573-5.3.2.4-020"]
def receive (ctxs : List N32fContext) (tokenPlmn : String → Option PlmnId) (m : Inbound) :
    Except FwdError (Message String) :=
  match locateContext ctxs m.contextId with
  | none => .error ⟨.contextNotFound, []⟩
  | some c =>
    if !purposeOk c.allowedPurposes m.purpose then .error ⟨.requestedPurposeNotAllowed, []⟩
    else if !m.jweOk then .error ⟨.unspecified, []⟩
    else
      match policyProblem c.policy m.blocks with
      | some x => .error ⟨.policyMismatch, x.2⟩
      | none =>
        match verifyModifications c m with
        | .error e => .error e
        | .ok payload =>
          match reconstruct { m.blocks with payload } with
          | none => .error ⟨.unspecified, []⟩
          | some msg =>
            if tokenPlmnCheck c.remotePlmns tokenPlmn msg then .ok msg
            else .error ⟨.plmnIdMismatch, []⟩

/-- An accepted message comes from a known context, has an allowed purpose, a verified JWE,
no policy mismatch and verified patches. -/
theorem receive_ok (ctxs : List N32fContext) (t : String → Option PlmnId) (m : Inbound)
    (msg : Message String) (h : receive ctxs t m = .ok msg) :
    ∃ c payload, locateContext ctxs m.contextId = some c ∧
      purposeOk c.allowedPurposes m.purpose = true ∧ m.jweOk = true ∧
      policyProblem c.policy m.blocks = none ∧ verifyModifications c m = .ok payload ∧
      reconstruct { m.blocks with payload } = some msg ∧
      tokenPlmnCheck c.remotePlmns t msg = true := by
  unfold receive at h
  split at h
  · simp at h
  · rename_i c hc
    split at h
    · simp at h
    · rename_i hp
      split at h
      · simp at h
      · rename_i hj
        split at h
        · simp at h
        · rename_i hm
          split at h
          · simp at h
          · rename_i payload hv
            split at h
            · simp at h
            · rename_i x hr
              split at h
              · rename_i ht
                injection h with h
                subst h
                exact ⟨c, payload, hc, by simpa using hp, by simpa using hj, hm, hv, hr, ht⟩
              · simp at h

/-- An unknown context identifier is refused. -/
theorem receive_unknown_context (ctxs : List N32fContext) (t : String → Option PlmnId)
    (m : Inbound) (h : locateContext ctxs m.contextId = none) :
    receive ctxs t m = .error ⟨.contextNotFound, []⟩ := by
  simp [receive, h]

/-- No accepted modification removes or changes a ciphered element. -/
theorem receive_keeps_ciphered (c : N32fContext) (m : Inbound)
    (payload : List (Field (Enc String))) (h : verifyModifications c m = .ok payload)
    (e : Field (Enc String)) (he : e ∈ m.blocks.payload) (i : Nat) (hi : e.value = .index i) :
    e ∈ payload := by
  unfold verifyModifications at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i p hp
      injection h with h
      subst h
      exact applyPatches_keeps_ciphered _ _ _ _ hp e he i hi

/-- End to end: a message reformatted under the agreed policy and not modified on the way is
delivered as it was sent. -/
theorem receive_reformat (ctxs : List N32fContext) (c : N32fContext) (s : String)
    (t : String → Option PlmnId) (md : Option MetaData) (msg : Message String)
    (purpose : Option N32Purpose) (hc : locateContext ctxs s = some c)
    (hp : purposeOk c.allowedPurposes purpose = true)
    (ht : tokenPlmnCheck c.remotePlmns t msg = true) :
    receive ctxs t { contextId := s, purpose, blocks := reformat c.policy md msg } = .ok msg := by
  have hmm : mismatches c.policy ((reformat c.policy md msg).line.query ++
      (reformat c.policy md msg).headers ++ (reformat c.policy md msg).payload) = [] := by
    have h1 := policyProblem_reformat c.policy md msg
    have hq : mismatches c.policy (reformat c.policy md msg).line.query = [] := by
      show mismatches c.policy (encodeLine c.policy msg.start).1.query = []
      cases msg.start with
      | response _ => rfl
      | request r => exact mismatches_encodeFields _ _ _
    unfold mismatches at h1 hq ⊢
    rw [List.append_assoc, List.filterMap_append, hq, h1, List.append_nil]
  have hpp : policyProblem c.policy (reformat c.policy md msg) = none := by
    simp only [policyProblem, hmm, List.isEmpty_nil, ite_true]
  have hrec := reconstruct_reformat c.policy md msg
  have hv : verifyModifications c
      { contextId := s, purpose, blocks := reformat c.policy md msg } =
      .ok (reformat c.policy md msg).payload := by
    simp [verifyModifications, FiveGLean.TS33501.seppReceiveFull,
      FiveGLean.TS33501.chainOkFull, patchesOf, applyPatches]
  simp [receive, hc, hp, hpp, hv, hrec, ht]

/-! ## Forwarding (clause 5.3.2.4) -/

/-- The request carries the identifier given by the responding SEPP, the response the one
given by the initiating SEPP. -/
@[req "REQ-29573-5.3.2.4-015" "REQ-29573-5.3.2.4-004" "REQ-29573-6.2.5.2.5-002"]
def outboundContextId (c : N32fContext) : String := encodeId64 c.peerId

/-- The message priority header is repeated outside the protected message. -/
@[req "REQ-29573-5.3.2.4-005"]
def outerHeaders (msg : Message String) : List (String × String) :=
  msg.headers.filter (·.1 == "3gpp-sbi-message-priority")

theorem outerHeaders_same (msg : Message String) (h : (String × String))
    (hh : h ∈ outerHeaders msg) : h ∈ msg.headers := (List.mem_filter.mp hh).1

/-- Gzip on a hop is allowed when both ends of the hop support it. -/
@[req "REQ-29573-5.3.2.4-006" "REQ-29573-5.3.2.4-018" "REQ-29573-5.3.2.1-004" "REQ-29573-6.2.2.2.3-001"]
def mayCompressHop (senderGzip nextHopGzip : Bool) : Bool := senderGzip && nextHopGzip

/-- The receiving SEPP decompresses the N32-f content, and compresses the rebuilt request only
if it says `Content-Encoding: gzip`. -/
@[req "REQ-29573-5.3.2.4-008" "REQ-29573-5.3.2.4-010"]
def compressRebuilt (msg : Message String) : Bool :=
  msg.headers.any (fun h => h.1 == "content-encoding" && h.2 == "gzip")

/-- Steps after a successful verification: forward to the producer, wait, answer 200. -/
@[req "REQ-29573-5.3.2.4-011" "REQ-29573-5.3.2.4-012" "REQ-29573-5.3.2.4-013"]
def serve (producer : Message String → Message String) (request : Message String) :
    Nat × Message String :=
  (200, producer request)

/-- HTTP/2 streams of the two hops, kept to map the producer's answer back. -/
@[req "REQ-29573-5.3.2.4-016" "REQ-29573-5.3.2.4-017"]
def mapResponseStream (map : List ((Nat × Nat) × (Nat × Nat))) (producerSide : Nat × Nat) :
    Option (Nat × Nat) :=
  (map.find? (·.1 == producerSide)).map (·.2)

/-! ## Discovery of the options of the next hop (clause 5.3.2.5) -/

/-- Answer to `OPTIONS {apiRoot}/n32f-forward/v1/n32f-process`. -/
@[req "REQ-29573-5.3.2.5-001" "REQ-29573-5.3.2.5-002" "REQ-29573-5.3.2.5-003"]
def respondOptions (supported implemented : Bool) (encodings : List String) :
    Nat × List (String × String) :=
  if !implemented then (501, [])
  else if !supported then (405, [])
  else (204, [("accept-encoding", ", ".intercalate encodings)])

theorem respondOptions_success (s i : Bool) (e : List String)
    (h : (respondOptions s i e).1 = 204) : s = true ∧ i = true := by
  cases s <;> cases i <;> simp [respondOptions] at h ⊢

/-! ## Additional information in error answers (clause 6.2.5.2.16) -/

/-- What an RI or pSEPP suggests to the cSEPP for the answer to the consumer. -/
structure AdditionInfoMsgForwarding where
  suggestedStatusCode : Option Nat := none
  suggestedProblemDetails : Option String := none
  riErrorInformation : Option RiErrorInformation := none
  deriving DecidableEq, Repr

/-- What the cSEPP answers to the consumer when it does not resend: the suggestion, or its own
status. -/
@[req "REQ-29573-6.2.5.2.16-001" "REQ-29573-6.2.5.2.16-002" "REQ-29573-5.5.3.2.1-003" "REQ-29573-5.5.3.2.2-005"]
def answerToConsumer (resends : Bool) (fallbackStatus : Nat) (fallbackCause : String)
    (info : AdditionInfoMsgForwarding) : Option (Nat × String) :=
  if resends then none
  else some (info.suggestedStatusCode.getD fallbackStatus,
    info.suggestedProblemDetails.getD fallbackCause)

theorem answerToConsumer_suggested (st : Nat) (ca : String) (s : Nat) (c : String) :
    answerToConsumer false st ca
      { suggestedStatusCode := some s, suggestedProblemDetails := some c } = some (s, c) := rfl

end FiveGLean.TS29573
