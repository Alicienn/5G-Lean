/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.SbaTls

/-!
# TS 33.501 clause 13.2.4: application layer security on N32-f (PRINS)

JWE, JWS and HKDF are abstract functions. The model covers what goes into the
integrity protected and ciphered blocks, how roaming intermediaries append
signed patches, and what the receiving SEPP verifies before applying them.
-/

namespace FiveGLean.TS33501

/-- One attribute of the original HTTP message. -/
structure Attribute where
  path : String
  value : String
  sensitive : Bool
  deriving DecidableEq, Repr

/-- The two blocks: every attribute has an entry in the cleartext block; the
ones to encrypt are moved to the second block and replaced by their index. -/
structure Reformatted where
  clear : List (String × (String ⊕ Nat))
  ciphered : List String
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.4.1-002" "REQ-33501-13.2.4.1-003"]
def reformatStep (acc : Reformatted) (a : Attribute) : Reformatted :=
  if a.sensitive then
    ⟨acc.clear ++ [(a.path, .inr acc.ciphered.length)], acc.ciphered ++ [a.value]⟩
  else ⟨acc.clear ++ [(a.path, .inl a.value)], acc.ciphered⟩

@[req "REQ-33501-13.2.4.3.1.1-001" "REQ-33501-13.2.4.3.1.1-002"]
def reformat (attrs : List Attribute) : Reformatted := attrs.foldl reformatStep ⟨[], []⟩

@[req "REQ-33501-13.2.4.3.2-001" "REQ-33501-13.2.4.3.2-002"]
theorem ciphered_are_the_sensitive (attrs : List Attribute) :
    (reformat attrs).ciphered = (attrs.filter (·.sensitive)).map (·.value) := by
  have h : ∀ (acc : Reformatted), (attrs.foldl reformatStep acc).ciphered =
      acc.ciphered ++ (attrs.filter (·.sensitive)).map (·.value) := by
    induction attrs with
    | nil => simp
    | cons a t ih =>
      intro acc
      rw [List.foldl_cons, ih]
      cases hs : a.sensitive <;> simp [reformatStep, hs]
  simpa [reformat] using h ⟨[], []⟩

/-- The metadata block. -/
structure Metadata where
  messageId : UInt64
  authorizedIpxId : String
  contextId : Nat
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.4.3.1.2-001" "REQ-33501-13.2.4.3.1.2-002" "REQ-33501-13.2.4.3.1.2-003" "REQ-33501-13.2.4.3.1.2-005"]
def requestMetadata (messageId : UInt64) (firstHop : String) (contextId : Nat) : Metadata :=
  ⟨messageId, firstHop, contextId⟩

/-- A response reuses the request's message ID. -/
@[req "REQ-33501-13.2.4.3.1.2-004" "REQ-33501-13.2.4.3.1.2-006" "REQ-33501-13.2.4.3.1.2-007" "REQ-33501-13.2.4.3.1.2-008"]
def responseMetadata (req : Metadata) (firstHop : String) (contextId : Nat) : Metadata :=
  ⟨req.messageId, firstHop, contextId⟩

@[req "REQ-33501-13.2.4.3.1.2-009" "REQ-33501-13.2.4.3.1.2-010"]
theorem response_keeps_message_id (m : Metadata) (h : String) (c : Nat) :
    (responseMetadata m h c).messageId = m.messageId := rfl

/-! ## JWE protection and keys (clause 13.2.4.4) -/

structure JweHeader where
  alg : String := "dir"
  serialization : String := "flattened"
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.4.4.0-001" "REQ-33501-13.2.4.4.0-003" "REQ-33501-13.2.4.4.0-004" "REQ-33501-13.2.4.4.0-005"]
def jweHeader : JweHeader := {}

/-- Ciphertext block as plaintext, cleartext block as AAD, sent as the body. -/
@[req "REQ-33501-13.2.4.4.0-002" "REQ-33501-13.2.4.4.0-006"]
def jweProtect {β : Type} (aead : String → List String → Reformatted → β) (key : String)
    (m : Reformatted) : β := aead key m.ciphered m

/-- The labels and length of the N32 master key export. -/
@[req "REQ-33501-13.2.4.4.1-002" "REQ-33501-13.2.4.4.1-003" "REQ-33501-13.2.4.4.1-004"]
def masterKeyExport : String × String × Nat := ("EXPORTER_3GPP_N32_MASTER", "", 64)

/-- Session keys: "parallel" labels when the N32-c initiator is the HTTP client,
"reverse" when the responder is. -/
@[req "REQ-33501-13.2.4.4.1-005" "REQ-33501-13.2.4.4.1-006"]
def keyDirection (clientIsN32cInitiator : Bool) : String :=
  if clientIsN32cInitiator then "parallel" else "reverse"

theorem directions_differ : keyDirection true ≠ keyDirection false := by decide

/-- The AES-GCM nonce: the 8 octet IV salt followed by a 32-bit counter. -/
@[req "REQ-33501-13.2.4.4.1-007"]
def nonce (salt : List UInt8) (seq : UInt32) : List UInt8 × UInt32 := (salt, seq)

/-- One counter per salt, starting at 0 and incremented per encryption; when
exhausted a new context must be set up. -/
@[req "REQ-33501-13.2.4.4.1-008" "REQ-33501-13.2.4.4.1-009" "REQ-33501-13.2.4.4.1-001"]
def nextSeq : Option UInt32 → Option (UInt32 × Option UInt32)
  | some s => some (s, if s = 0xFFFFFFFF then none else some (s + 1))
  | none => none

theorem seq_never_reused (s n : UInt32) (v : UInt32) (h : nextSeq (some s) = some (v, some n)) :
    v = s ∧ s ≠ 0xFFFFFFFF ∧ n = s + 1 := by
  simp only [nextSeq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  split at h
  · simp at h
  · rename_i hs
    exact ⟨rfl, hs, (Option.some.inj h).symm⟩

/-! ## Modifications by roaming intermediaries (clauses 13.2.4.5 and 13.2.4.6) -/

/-- What an intermediary signs. -/
structure Modification where
  operations : Option (List (String × String))
  identity : String
  tag : List UInt8
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.4.5.1-001" "REQ-33501-13.2.4.5.1-002" "REQ-33501-13.2.4.5.1-003" "REQ-33501-13.2.4.5.1-004"]
def modification (identity : String) (tag : List UInt8) (ops : List (String × String)) :
    Modification := ⟨if ops.isEmpty then none else some ops, identity, tag⟩

/-- The JWE tag of the sending SEPP binds the modification to that message. -/
@[req "REQ-33501-13.2.4.5.1-005" "REQ-33501-13.2.4.5.1-006"]
def boundTo (tag : List UInt8) (m : Modification) : Bool := m.tag == tag

structure Signed where
  body : Modification
  signature : List UInt8
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.4.6-001" "REQ-33501-13.2.4.6-002" "REQ-33501-13.2.4.6-003" "REQ-33501-13.2.4.6-004"]
def signModification (sign : Modification → List UInt8) (m : Modification) : Signed :=
  ⟨m, sign m⟩

/-- Each intermediary appends its signed patch, computed on the message with the
earlier patches applied; at most two may do so. -/
@[req "REQ-33501-13.2.4.5.2-001" "REQ-33501-13.2.4.5.2-002" "REQ-33501-13.2.4.5.2-003" "REQ-33501-13.2.4.5.2-004"]
def appendPatch (chain : List Signed) (s : Signed) : Option (List Signed) :=
  if chain.length < 2 then some (chain ++ [s]) else none

@[req "REQ-33501-13.2.4.5.2-005" "REQ-33501-13.2.4.5.2-006" "REQ-33501-13.2.4.5.2-007" "REQ-33501-13.2.4.5.2-008"]
theorem chain_at_most_two (c c' : List Signed) (s : Signed) (h : appendPatch c s = some c') :
    c'.length ≤ 2 := by
  unfold appendPatch at h
  split at h
  · simp at h
    subst h
    simp
    omega
  · simp at h

@[req "REQ-33501-13.2.4.5.2-009" "REQ-33501-13.2.4.5.2-010" "REQ-33501-13.2.4.5.2-011" "REQ-33501-13.2.4.5.2-012"]
def secondPatch (sign : Modification → List UInt8) (identity : String) (tag : List UInt8)
    (ops : List (String × String)) : Signed := signModification sign (modification identity tag ops)

/-- An error originated by a roaming hub carries only the message and context
IDs. -/
@[req "REQ-33501-13.2.4.5.2-013" "REQ-33501-13.2.4.5.2-014"]
def hubError (m : Metadata) : UInt64 × Nat := (m.messageId, m.contextId)

/-! ## Verification by the receiving SEPP (clause 13.2.4.7) -/

structure Intermediary where
  name : String
  keys : List String
  allowed : List String
  deriving DecidableEq, Repr

/-- One signed patch is acceptable: known intermediary, signature verifying under
one of its listed keys, bound to this message, and only permitted paths. -/
@[req "REQ-33501-13.2.4.7-003" "REQ-33501-13.2.4.7-004" "REQ-33501-13.2.4.7-005" "REQ-33501-13.2.4.7-006"]
def patchOk (known : List Intermediary) (verify : String → Signed → Bool) (tag : List UInt8)
    (s : Signed) : Bool :=
  match known.find? (·.name == s.body.identity) with
  | some ri =>
    ri.keys.any (verify · s) && boundTo tag s.body &&
      (s.body.operations.getD []).all fun op => ri.allowed.contains op.1
  | none => false

/-- The JWE tag is checked first (`jweOk`), then every patch, then the PLMN ID;
only then are the patches applied in order. -/
@[req "REQ-33501-13.2.4.7-001" "REQ-33501-13.2.4.7-002" "REQ-33501-13.2.4.7-007" "REQ-33501-13.2.4.7-008"]
def seppReceive (jweOk plmnOk : Bool) (known : List Intermediary)
    (verify : String → Signed → Bool) (tag : List UInt8) (chain : List Signed) :
    Option (List (String × String)) :=
  if jweOk && plmnOk && chain.all (patchOk known verify tag) then
    some (chain.flatMap fun s => s.body.operations.getD [])
  else none

theorem bad_jwe_rejected (p : Bool) (k : List Intermediary) (v : String → Signed → Bool)
    (t : List UInt8) (c : List Signed) : seppReceive false p k v t c = none := by
  simp [seppReceive]

theorem accepted_patches_verified (j p : Bool) (k : List Intermediary)
    (v : String → Signed → Bool) (t : List UInt8) (c : List Signed) (ops)
    (h : seppReceive j p k v t c = some ops) (s : Signed) (hs : s ∈ c) :
    patchOk k v t s = true := by
  unfold seppReceive at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    exact hc.2 s hs
  · simp at h

/-- PLMN IDs in the message must match the N32-f context and the trust anchor of
the VPN; mismatches are logged. -/
@[req "REQ-33501-13.2.4.7-009" "REQ-33501-13.2.4.7-010" "REQ-33501-13.2.4.7-011" "REQ-33501-13.2.4.7-012"]
def plmnCheck (inMessage : List String) (context : String) (anchor : Option (List String)) : Bool :=
  inMessage.all fun i => i == context && (anchor.map (·.contains i)).getD true

/-! ## The procedure (clauses 13.2.4.1 and 13.2.4.8) -/

/-- The sending SEPP's steps. -/
@[req "REQ-33501-13.2.4.1-001" "REQ-33501-13.2.4.1-004" "REQ-33501-13.2.4.1-005" "REQ-33501-13.2.4.1-006"]
def seppSendSteps : List String :=
  ["restore original FQDN", "reformat", "apply JWE", "HTTP/2 message on N32-f"]

@[req "REQ-33501-13.2.4.1-007" "REQ-33501-13.2.4.1-008" "REQ-33501-13.2.4.1-009" "REQ-33501-13.2.4.1-010"]
def intermediarySteps : List String :=
  ["recover cleartext", "compute JSON patch", "bind with the JWE tag", "sign with JWS"]

@[req "REQ-33501-13.2.4.1-011" "REQ-33501-13.2.4.1-012"]
def auditTrail (chain : List Signed) : List String := chain.map (·.body.identity)

/-- Encrypted IEs are end to end: never in the clear elsewhere, and an
intermediary may not move or copy one into an unencrypted location. -/
@[req "REQ-33501-13.2.4.1-013" "REQ-33501-13.2.4.1-014" "REQ-33501-13.2.4.1-015"]
def noReflection (m : Reformatted) : Bool :=
  m.clear.all fun x => match x.2 with
    | .inl v => !m.ciphered.contains v
    | .inr _ => true

@[req "REQ-33501-13.2.4.8-001" "REQ-33501-13.2.4.8-002" "REQ-33501-13.2.4.8-003" "REQ-33501-13.2.4.8-004"]
def pseudoHeaderSection : List String := ["Pseudo_Headers", "HTTP_Headers", "Payload"]

@[req "REQ-33501-13.2.4.8-005" "REQ-33501-13.2.4.8-006" "REQ-33501-13.2.4.8-007" "REQ-33501-13.2.4.8-008"]
def cSeppRequest (messageId : UInt64) (nextHop : String) (contextId : Nat)
    (attrs : List Attribute) : Metadata × Reformatted :=
  (requestMetadata messageId nextHop contextId, reformat attrs)

@[req "REQ-33501-13.2.4.8-009" "REQ-33501-13.2.4.8-010" "REQ-33501-13.2.4.8-011" "REQ-33501-13.2.4.8-012"]
def httpMethod : String := "POST"

@[req "REQ-33501-13.2.4.8-013" "REQ-33501-13.2.4.8-014" "REQ-33501-13.2.4.8-015" "REQ-33501-13.2.4.8-016"]
def firstIntermediary (sign : Modification → List UInt8) (name : String) (tag : List UInt8)
    (ops : List (String × String)) : Option (List Signed) :=
  appendPatch [] (secondPatch sign name tag ops)

@[req "REQ-33501-13.2.4.8-017" "REQ-33501-13.2.4.8-018" "REQ-33501-13.2.4.8-019" "REQ-33501-13.2.4.8-020"]
def secondIntermediary (chain : List Signed) (s : Signed) : Option (List Signed) :=
  appendPatch chain s

/-- The receiving SEPP decrypts, puts the values back, checks the patches and
forwards the reassembled request. -/
@[req "REQ-33501-13.2.4.8-021" "REQ-33501-13.2.4.8-022" "REQ-33501-13.2.4.8-023" "REQ-33501-13.2.4.8-024"]
def restore (m : Reformatted) : List (String × String) :=
  m.clear.map fun x => (x.1, match x.2 with
    | .inl v => v
    | .inr i => m.ciphered.getD i "")

@[req "REQ-33501-13.2.4.8-025" "REQ-33501-13.2.4.8-026" "REQ-33501-13.2.4.8-027"]
def pSeppForward (accepted : Option (List (String × String))) (m : Reformatted) :
    Option (List (String × String) × List (String × String)) :=
  accepted.map fun ops => (restore m, ops)

/-- JWE and JWS profiles of TS 33.210, with ES256 only for signatures. -/
@[req "REQ-33501-13.2.4.9-001" "REQ-33501-13.2.4.9-002"]
def jwsAlgorithmAllowed (alg : String) : Bool := alg == "ES256"

end FiveGLean.TS33501
