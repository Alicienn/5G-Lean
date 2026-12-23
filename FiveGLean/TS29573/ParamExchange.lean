/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Negotiation

/-!
# TS 29.573 clauses 5.2.3 and 6.1.5.2.4 to 6.1.5.2.9: parameter exchange on N32-c

Three exchanges run after PRINS has been selected: cipher suites, protection policies and
roaming intermediary (RI) security information. Each side gives the other the N32-f context
identifier to use towards it, and each exchange overwrites what was agreed before only when
it succeeds.
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571

/-- The parameter exchange runs exactly when PRINS was selected. -/
@[req "REQ-29573-5.2.3.1-001" "REQ-29573-5.2.3.2-001"]
def parameterExchangeRequired (selected : SecurityCapability) : Bool := selected == .prins

theorem tls_needs_no_parameters : parameterExchangeRequired .tls = false := rfl

/-! ## Cipher suites (clause 5.2.3.2) -/

/-- The mandatory suites all appear, before any other suite. -/
@[req "REQ-29573-5.2.3.2-003" "REQ-29573-5.2.3.2-005"]
def mandatoryFirst (mandatory offered : List String) : Bool :=
  mandatory.all offered.contains &&
    (offered.dropWhile mandatory.contains).all (fun s => !mandatory.contains s)

theorem mandatoryFirst_of_append (m rest : List String) (h : ∀ s ∈ rest, s ∉ m) :
    mandatoryFirst m (m ++ rest) = true := by
  have hm : (m ++ rest).dropWhile m.contains = rest.dropWhile m.contains :=
    List.dropWhile_append_of_pos (fun a ha => by simpa using ha)
  simp only [mandatoryFirst, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun x hx => by simp [hx], ?_⟩
  intro x hx
  rw [hm] at hx
  have := h x ((List.dropWhile_suffix _).subset hx)
  simpa using this

/-- The responder selects, in its order of preference, a suite the initiator offered. -/
@[req "REQ-29573-5.2.3.2-004" "REQ-29573-6.1.4.3.2-003" "REQ-29573-6.1.5.2.5-007" "REQ-29573-6.1.5.2.5-009"]
def selectCipher (responder offered : List String) : Option String :=
  responder.find? offered.contains

theorem selectCipher_mutual (r o : List String) (c : String) (h : selectCipher r o = some c) :
    c ∈ r ∧ c ∈ o := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

/-- Two SEPPs offering the mandatory suites always find one. -/
theorem selectCipher_mandatory (r o : List String) (s : String) (hr : s ∈ r) (ho : s ∈ o) :
    (selectCipher r o).isSome = true := by
  unfold selectCipher
  rw [List.find?_isSome]
  exact ⟨s, hr, by simpa using ho⟩

/-- A newly agreed value overwrites the previous one, and a failed exchange keeps it. -/
@[req "REQ-29573-5.2.3.2-002" "REQ-29573-5.2.3.2-006" "REQ-29573-5.2.3.2-008"]
def keepOrOverwrite {α : Type} (previous agreed : Option α) : Option α := agreed.or previous

theorem failure_keeps_previous {α : Type} (p : Option α) : keepOrOverwrite p none = p := by
  simp [keepOrOverwrite]

theorem success_overwrites {α : Type} (p : Option α) (a : α) :
    keepOrOverwrite p (some a) = some a := by
  simp [keepOrOverwrite]

/-! ## Protection policy (clause 5.2.3.3) -/

/-- What an API signature names: an API URI or a callback type. -/
inductive ApiSignature where
  | uri (apiUri : String)
  | callback (callbackType : String)
  deriving DecidableEq, Repr

/-- `IeInfo` (clause 6.1.5.2.8). -/
structure IeInfo where
  ieLoc : IeLocation
  ieType : IeType
  reqIe : Option String := none
  rspIe : Option String := none
  isModifiable : Option Bool := none
  isModifiableByIpx : Option (List (String × Bool)) := none
  ancestorIe : Option String := none
  deriving DecidableEq, Repr

/-- The location and the type are mandatory fields; the IE name is given for requests or for
responses. -/
@[req "REQ-29573-6.1.5.2.8-001" "REQ-29573-6.1.5.2.8-002" "REQ-29573-6.1.5.2.8-003" "REQ-29573-6.1.5.2.8-006"]
def IeInfo.named (i : IeInfo) : Bool := i.reqIe.isSome || i.rspIe.isSome

/-- JSON pointer of a binary part referenced by a `RefToBinaryData` attribute. -/
@[req "REQ-29573-6.1.5.2.8-005" "REQ-29573-6.1.5.2.8-008"]
def binaryDataPointer (pointer : String) : String := pointer ++ "/data"

/-- A name fits its location: pointers for bodies and binary parts, plain names elsewhere;
URI locations only exist in requests. -/
@[req "REQ-29573-6.1.5.2.8-004" "REQ-29573-6.1.5.2.8-007"]
def IeInfo.nameFits (i : IeInfo) : Bool :=
  let pointer (s : String) : Bool := s.startsWith "/"
  match i.ieLoc with
  | .body => i.reqIe.all pointer && i.rspIe.all pointer
  | .multipartBinary => i.reqIe.all (fun s => pointer s && s.endsWith "/data") &&
      i.rspIe.all (fun s => pointer s && s.endsWith "/data")
  | .header => true
  | .uriParam | .uriPath => i.rspIe.isNone

/-- `isModifiable` and `isModifiableByIpx` are not both present. -/
@[req "REQ-29573-6.1.5.2.8-009" "REQ-29573-6.1.5.2.8-011"]
def IeInfo.modificationShapeOk (i : IeInfo) : Bool :=
  !(i.isModifiable.isSome && i.isModifiableByIpx.isSome)

/-- May the RI operator `ipx` modify this IE? Absent attributes mean no. -/
@[req "REQ-29573-6.1.5.2.8-010" "REQ-29573-6.1.5.2.8-012" "REQ-29573-5.2.3.3-007"]
def IeInfo.modifiableBy (i : IeInfo) (ipx : String) : Bool :=
  i.isModifiable == some true ||
    (i.isModifiableByIpx.getD []).any (fun e => e.1 == ipx && e.2)

theorem modifiableBy_default (i : IeInfo) (ipx : String) (h1 : i.isModifiable = none)
    (h2 : i.isModifiableByIpx = none) : i.modifiableBy ipx = false := by
  simp [IeInfo.modifiableBy, h1, h2]

/-- A recursive non-leaf IE names its ancestor with a JSON pointer. -/
@[req "REQ-29573-6.1.5.2.8-013" "REQ-29573-6.1.5.2.8-014"]
def IeInfo.ancestorOk (i : IeInfo) : Bool :=
  (i.ieType != .recursiveNonLeaf) || i.ancestorIe.any (·.startsWith "/")

/-- `ApiIeMapping` (clause 6.1.5.2.7). -/
structure ApiIeMapping where
  apiSignature : ApiSignature
  apiMethod : HttpMethod
  ieList : List IeInfo
  deriving DecidableEq, Repr

/-- Signature, method and at least one IE. -/
@[req "REQ-29573-6.1.5.2.7-001" "REQ-29573-6.1.5.2.7-002" "REQ-29573-6.1.5.2.7-003"]
def ApiIeMapping.wellFormed (m : ApiIeMapping) : Bool :=
  !m.ieList.isEmpty && m.ieList.all IeInfo.named

/-- `ProtectionPolicy` (clause 6.1.5.2.6). -/
structure ProtectionPolicy where
  apiIeMappingList : List ApiIeMapping
  dataTypeEncPolicy : Option (List IeType) := none
  deriving DecidableEq, Repr

@[req "REQ-29573-6.1.5.2.6-001" "REQ-29573-6.1.5.2.6-002"]
def ProtectionPolicy.wellFormed (needEncryptionPolicy : Bool) (p : ProtectionPolicy) : Bool :=
  !p.apiIeMappingList.isEmpty && p.apiIeMappingList.all ApiIeMapping.wellFormed &&
    (!needEncryptionPolicy || p.dataTypeEncPolicy.isSome) &&
    p.dataTypeEncPolicy.all (!·.isEmpty)

/-- The data type encryption policy: an IE is ciphered when its type is listed. -/
@[req "REQ-29573-5.2.3.3-010" "REQ-29573-5.2.3.3-018"]
def encrypts (encPolicy : List IeType) (i : IeInfo) : Bool :=
  i.ieType != .nonsensitive && encPolicy.contains i.ieType

theorem nonsensitive_never_encrypted (p : List IeType) (i : IeInfo)
    (h : i.ieType = .nonsensitive) : encrypts p i = false := by
  simp [encrypts, h]

/-- The names of an IE list, as JSON pointers. -/
def IeInfo.names (i : IeInfo) : List String := i.reqIe.toList ++ i.rspIe.toList

/-- `child` lies strictly below the pointer `parent`. -/
def isChildPointer (parent child : String) : Bool := child.startsWith (parent ++ "/")

/-- The protection of a recursive non-leaf IE is that of its ancestor, so the IE list does
not repeat the children of a recursive non-leaf IE. -/
@[req "REQ-29573-5.2.3.3-012" "REQ-29573-5.2.3.3-013"]
def noRepeatedChildren (l : List IeInfo) : Bool :=
  l.all fun i =>
    (i.ieType != .recursiveNonLeaf) ||
      i.names.all fun p => l.all fun j => j.names.all fun c => !isChildPointer p c

/-- The IE type that governs a pointer: its own entry, or else the ancestor of a recursive
non-leaf entry below which it lies. -/
@[req "REQ-29573-5.2.3.3-012"]
def effectiveType (l : List IeInfo) (pointer : String) : Option IeType :=
  match l.find? (fun i => i.names.contains pointer) with
  | some i => some i.ieType
  | none =>
    (l.find? (fun i => i.ieType == .recursiveNonLeaf &&
      i.names.any (isChildPointer · pointer))).bind fun i =>
        (l.find? (fun a => i.ancestorIe.any a.names.contains)).map (·.ieType)

/-- Is the parameter exchange for protection policy exchange acceptable: policy or security
profiles, at most 256 profiles. -/
@[req "REQ-29573-6.1.5.2.4-010" "REQ-29573-6.1.5.2.4-012" "REQ-29573-6.1.5.2.4-014" "REQ-29573-6.1.5.2.5-013"]
def policyChoiceOk (info : Option ProtectionPolicy) (profiles : List String) : Bool :=
  (info.isSome != !profiles.isEmpty) && profiles.length ≤ 256

/-- Security profiles replace the policy information only when both sides support PSEPRO. -/
@[req "REQ-29573-5.2.3.3-005" "REQ-29573-5.2.3.3-011" "REQ-29573-6.1.7-006" "REQ-29573-6.1.5.2.4-013"]
def mayUseProfiles (mine peer : List Feature) : Bool :=
  mine.contains .psepro && peer.contains .psepro

/-- The responder picks the offered profiles it supports. -/
@[req "REQ-29573-5.2.3.3-011" "REQ-29573-6.1.5.2.5-012"]
def selectProfiles (responder offered : List String) : List String :=
  offered.filter responder.contains

theorem selectProfiles_subset (r o : List String) : selectProfiles r o ⊆ o :=
  fun _ h => (List.mem_filter.mp h).1

/-- What each SEPP holds after the exchange. -/
structure PolicyStore where
  /-- IE types ciphered, from the selected policy information; both directions. -/
  encryption : Option (List IeType) := none
  /-- Modification policy of the RIs on the peer's side. -/
  peerModification : Option (List ApiIeMapping) := none
  /-- Modification policy of the RIs on my side, which I sent to the peer. -/
  ownModification : Option (List ApiIeMapping) := none
  deriving DecidableEq, Repr

/-- The initiator stores the policy selected by the responder, the responder the one sent by
the initiator; a failed exchange keeps the previous store. -/
@[req "REQ-29573-5.2.3.3-008" "REQ-29573-5.2.3.3-014" "REQ-29573-5.2.3.3-017" "REQ-29573-5.2.3.3-003"]
def PolicyStore.update (old : PolicyStore) (own : Option (List ApiIeMapping))
    (peer : Option ProtectionPolicy) : PolicyStore :=
  match peer with
  | some p => ⟨p.dataTypeEncPolicy.or old.encryption, some p.apiIeMappingList,
      own.or old.ownModification⟩
  | none => old

theorem failed_policy_exchange_keeps (old : PolicyStore) (own : Option (List ApiIeMapping)) :
    old.update own none = old := rfl

/-- The policy exchange is optional: without it policies are configured out of band. -/
@[req "REQ-29573-5.2.3.3-001" "REQ-29573-5.2.3.3-004"]
def effectivePolicy (exchanged outOfBand : Option (List IeType)) : List IeType :=
  (exchanged.or outOfBand).getD []

/-- The HTTP/2 connection for the handshake is opened when it does not exist, and may be
closed once the exchange is complete. -/
@[req "REQ-29573-5.2.3.3-002" "REQ-29573-5.2.3.3-015"]
def connectionActions (exists_ : Bool) (keepOpen : Bool) : List String :=
  (if exists_ then [] else ["open"]) ++ ["post /exchange-params"] ++
    (if keepOpen then [] else ["close"])

/-! ## Security information lists (clause 5.2.3.4) -/

/-- `IpxProviderSecInfo` (clause 6.1.5.2.15): keys or certificates of one RI node. -/
structure IpxProviderSecInfo where
  ipxProviderId : Fqdn
  rawPublicKeyList : List String := []
  certificateList : List String := []
  deriving DecidableEq, Repr

/-- The node is identified, and either raw public keys or certificates are listed. -/
@[req "REQ-29573-6.1.5.2.15-001" "REQ-29573-6.1.5.2.15-002" "REQ-29573-6.1.5.2.15-003" "REQ-29573-5.2.3.4-005"]
def IpxProviderSecInfo.wellFormed (i : IpxProviderSecInfo) : Bool :=
  !i.ipxProviderId.isEmpty && (!i.rawPublicKeyList.isEmpty || !i.certificateList.isEmpty) &&
    i.rawPublicKeyList.all (·.startsWith "-----BEGIN ") &&
    i.certificateList.all (·.startsWith "-----BEGIN ")

/-- Both sides give the list of the RIs they are connected to. -/
@[req "REQ-29573-5.2.3.4-001" "REQ-29573-5.2.3.4-003" "REQ-29573-5.2.3.4-004" "REQ-29573-5.2.3.4-002"]
def securityInfoExchange (mine theirs : List IpxProviderSecInfo) :
    List IpxProviderSecInfo × List IpxProviderSecInfo :=
  (theirs, mine)

/-- A new list overwrites, a failure keeps the old one. -/
@[req "REQ-29573-5.2.3.4-006" "REQ-29573-5.2.3.4-008"]
def securityInfoStore (old : List IpxProviderSecInfo) (received : Option (List IpxProviderSecInfo)) :
    List IpxProviderSecInfo :=
  received.getD old

/-! ## The messages (clauses 6.1.5.2.4 and 6.1.5.2.5) -/

/-- `SecParamExchReqData`. -/
structure SecParamExchReqData where
  n32fContextId : String
  jweCipherSuiteList : Option (List String) := none
  jwsCipherSuiteList : Option (List String) := none
  protectionPolicyInfo : Option ProtectionPolicy := none
  secProfiles : List String := []
  ipxProviderSecInfoList : List IpxProviderSecInfo := []
  sender : Option Fqdn := none
  deriving DecidableEq, Repr

/-- `SecParamExchRspData`. -/
structure SecParamExchRspData where
  n32fContextId : String
  selectedJweCipherSuite : Option String := none
  selectedJwsCipherSuite : Option String := none
  selProtectionPolicyInfo : Option ProtectionPolicy := none
  selSecProfiles : List String := []
  ipxProviderSecInfoList : List IpxProviderSecInfo := []
  sender : Option Fqdn := none
  deriving DecidableEq, Repr

/-- Context identifier the initiator wants the responder to use towards it. -/
@[req "REQ-29573-6.1.5.2.4-001" "REQ-29573-6.1.5.2.4-003" "REQ-29573-6.1.5.2.4-004" "REQ-29573-6.1.5.2.4-005"]
def SecParamExchReqData.contextIdOk (r : SecParamExchReqData) : Bool := isId64 r.n32fContextId

/-- Context identifier the responder wants the initiator to use towards it. -/
@[req "REQ-29573-6.1.5.2.5-001" "REQ-29573-6.1.5.2.5-003" "REQ-29573-6.1.5.2.5-004" "REQ-29573-6.1.5.2.5-005"]
def SecParamExchRspData.contextIdOk (r : SecParamExchRspData) : Bool := isId64 r.n32fContextId

/-- During cipher suite negotiation both ordered lists are present. -/
@[req "REQ-29573-6.1.5.2.4-006" "REQ-29573-6.1.5.2.4-007" "REQ-29573-6.1.5.2.4-008" "REQ-29573-6.1.5.2.4-009"]
def SecParamExchReqData.cipherPhaseOk (r : SecParamExchReqData) : Bool :=
  r.jweCipherSuiteList.any (!·.isEmpty) && r.jwsCipherSuiteList.any (!·.isEmpty)

/-- The response of the cipher phase carries the selected suites. -/
@[req "REQ-29573-6.1.5.2.5-006" "REQ-29573-6.1.5.2.5-008"]
def SecParamExchRspData.cipherPhaseOk (r : SecParamExchRspData) : Bool :=
  r.selectedJweCipherSuite.isSome && r.selectedJwsCipherSuite.isSome

/-- A request with policy information gets selected policy information back. -/
@[req "REQ-29573-6.1.5.2.5-010" "REQ-29573-6.1.5.2.5-011" "REQ-29573-5.2.3.3-006" "REQ-29573-6.1.5.2.4-011"]
def policyAnswerOk (req : SecParamExchReqData) (rsp : SecParamExchRspData) : Bool :=
  !req.protectionPolicyInfo.isSome || rsp.selProtectionPolicyInfo.isSome

/-- The sender is stated when the exchange runs on another connection than the capability
negotiation. -/
@[req "REQ-29573-6.1.5.2.4-015" "REQ-29573-6.1.5.2.4-016" "REQ-29573-6.1.5.2.4-017"]
def reqSenderOk (newConnection : Bool) (r : SecParamExchReqData) : Bool :=
  !newConnection || r.sender.any (!·.isEmpty)

@[req "REQ-29573-6.1.5.2.5-014" "REQ-29573-6.1.5.2.5-015" "REQ-29573-6.1.5.2.5-016"]
def rspSenderOk (newConnection : Bool) (r : SecParamExchRspData) : Bool :=
  !newConnection || r.sender.any (!·.isEmpty)

/-- The responding SEPP's answer to a cipher suite request: the selected suites and its own
context identifier, or a conflict. -/
@[req "REQ-29573-5.2.3.2-007" "REQ-29573-6.1.4.3.2-001" "REQ-29573-6.1.4.3.2-002" "REQ-29573-6.1.4.3.2-004"]
def respondCipher (jwe jws : List String) (myContextId : UInt64) (req : SecParamExchReqData) :
    Except (Nat × String) SecParamExchRspData :=
  if !req.contextIdOk || !req.cipherPhaseOk then .error (400, "MANDATORY_IE_INCORRECT")
  else
    match selectCipher jwe (req.jweCipherSuiteList.getD []),
        selectCipher jws (req.jwsCipherSuiteList.getD []) with
    | some e, some s =>
      .ok { n32fContextId := encodeId64 myContextId, selectedJweCipherSuite := some e,
            selectedJwsCipherSuite := some s }
    | _, _ => .error (409, "REQUESTED_PARAM_MISMATCH")

/-- A failed parameter exchange is answered with a 4xx or 5xx status code. -/
@[req "REQ-29573-5.2.3.3-016" "REQ-29573-5.2.3.4-007"]
theorem respondCipher_error (jwe jws : List String) (i : UInt64) (req : SecParamExchReqData)
    (e : Nat × String) (h : respondCipher jwe jws i req = .error e) :
    400 ≤ e.1 ∧ e.1 < 600 := by
  unfold respondCipher at h
  split at h
  · injection h with h
    subst h
    decide
  · split at h
    · simp at h
    · injection h with h
      subst h
      decide

theorem respondCipher_ok (jwe jws : List String) (i : UInt64) (req : SecParamExchReqData)
    (rsp : SecParamExchRspData) (h : respondCipher jwe jws i req = .ok rsp) :
    rsp.contextIdOk = true ∧ rsp.cipherPhaseOk = true ∧
      (∀ e, rsp.selectedJweCipherSuite = some e → e ∈ req.jweCipherSuiteList.getD []) := by
  unfold respondCipher at h
  split at h
  · simp at h
  · split at h
    · rename_i e s he _
      injection h with h
      subst h
      refine ⟨by simp [SecParamExchRspData.contextIdOk, isId64, decodeId64_encodeId64], rfl, ?_⟩
      intro e' he'
      simp only [Option.some.injEq] at he'
      subst he'
      exact (selectCipher_mutual _ _ _ he).2
    · simp at h

/-- Collision of two parameter exchanges, with the same ordering rule as for the capability
negotiation. -/
@[req "REQ-29573-5.2.3.2-010"]
def onIncomingParamsDuringOwn (mine peer : Fqdn) : Option (Nat × String) :=
  if rejectsIncoming mine peer then some (409, "SECURITY_PARAM_EXCHANGE_COLLISION") else none

theorem param_collision_one_winner (a b : Fqdn) (h : a ≠ b) :
    (onIncomingParamsDuringOwn a b).isSome = !(onIncomingParamsDuringOwn b a).isSome := by
  have := collision_one_winner a b h
  unfold onIncomingParamsDuringOwn
  cases hx : rejectsIncoming b a <;> simp [hx] at this <;> simp [this]

end FiveGLean.TS29573
