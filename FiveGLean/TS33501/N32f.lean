/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.SbaTls

/-!
# TS 33.501 clause 13.2.4: application layer security on N32-f (PRINS)

AEAD, JWS, HKDF-Expand and the TLS exporter are parameters; the correctness laws
of AEAD and JWS are fields of their structures. The model is the message path: the
sending SEPP reformats and protects an HTTP request, up to two Roaming
Intermediaries append signed patches, and the receiving SEPP decrypts, verifies
and applies them.

The JWE profile of TS 33.210 [3] is not modelled.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf (natBE utf8)

/-! ## Reformatting (clause 13.2.4.3) -/

/-- One attribute of the original HTTP message. -/
structure Attribute where
  path : String
  value : String
  sensitive : Bool
  deriving DecidableEq, Repr

/-- The two blocks: every attribute has an entry in the cleartext block, either
its value or the index of its value in the second block. -/
structure Reformatted where
  clear : List (String × (String ⊕ Nat))
  ciphered : List String
  deriving DecidableEq, Repr

/-- A value to encrypt is moved to the second block and replaced by its index
(`encBlockIdx`); any other value stays in place. -/
def reformatStep (acc : Reformatted) (a : Attribute) : Reformatted :=
  if a.sensitive then
    ⟨acc.clear ++ [(a.path, .inr acc.ciphered.length)], acc.ciphered ++ [a.value]⟩
  else ⟨acc.clear ++ [(a.path, .inl a.value)], acc.ciphered⟩

/-- A value that requires encryption goes into the block to encrypt, and its place in the other
block holds the index it has there. -/
@[req "REQ-33501-13.2.4.3.1.1-002"]
theorem value_to_encrypt_moved_and_replaced_by_index (acc : Reformatted) (a : Attribute)
    (encrypt : a.sensitive = true) :
    (reformatStep acc a).ciphered = acc.ciphered ++ [a.value] ∧
      (reformatStep acc a).clear = acc.clear ++ [(a.path, .inr acc.ciphered.length)] := by
  simp [reformatStep, encrypt]

def reformat (attrs : List Attribute) : Reformatted := attrs.foldl reformatStep ⟨[], []⟩

private theorem foldl_names (attrs : List Attribute) (acc : Reformatted) :
    (attrs.foldl reformatStep acc).clear.map (·.1) =
      acc.clear.map (·.1) ++ attrs.map (·.path) := by
  induction attrs generalizing acc with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih]
    cases h : a.sensitive <;> simp [reformatStep, h]

/-- Each attribute forms exactly one entry of the cleartext block, in order. -/
@[req "REQ-33501-13.2.4.3.1.1-001"]
theorem reformat_one_entry_per_attribute (attrs : List Attribute) :
    (reformat attrs).clear.map (·.1) = attrs.map (·.path) := by
  simp [reformat, foldl_names]

/-- The second block holds one entry per value that needs encryption. -/
@[req "REQ-33501-13.2.4.3.2-002"]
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

/-- The values put back in place of their indices. -/
def restore (m : Reformatted) : List (String × String) :=
  m.clear.map fun x => (x.1, match x.2 with
    | .inl v => v
    | .inr i => m.ciphered.getD i "")

private theorem restore_step (acc : Reformatted) (a : Attribute)
    (h : ∀ x ∈ acc.clear, ∀ i, x.2 = .inr i → i < acc.ciphered.length) :
    restore (reformatStep acc a) = restore acc ++ [(a.path, a.value)] ∧
      ∀ x ∈ (reformatStep acc a).clear, ∀ i, x.2 = .inr i →
        i < (reformatStep acc a).ciphered.length := by
  have old : ∀ v : String, acc.clear.map (fun x => (x.1, match x.2 with
      | .inl v => v
      | .inr i => (acc.ciphered ++ [v]).getD i "")) = restore acc := by
    intro v
    unfold restore
    apply List.map_congr_left
    intro x hx
    rcases hx2 : x.2 with w | i
    · rfl
    · have hi := h x hx i hx2
      simp [List.getElem?_append_left hi]
  cases hs : a.sensitive
  · constructor
    · simp [reformatStep, hs, restore]
    · intro x hx i hi
      simp only [reformatStep, hs, Bool.false_eq_true, ite_false, List.mem_append,
        List.mem_singleton] at hx ⊢
      rcases hx with hx | rfl
      · exact h x hx i hi
      · simp at hi
  · constructor
    · have := old a.value
      unfold restore at this ⊢
      simp only [reformatStep, hs, ite_true, List.map_append, List.map_cons, List.map_nil]
      rw [this]
      simp
    · intro x hx i hi
      simp only [reformatStep, hs, ite_true, List.mem_append, List.mem_singleton,
        List.length_append, List.length_cons, List.length_nil] at hx ⊢
      rcases hx with hx | rfl
      · have := h x hx i hi; omega
      · simp at hi; omega

private theorem restore_foldl (attrs : List Attribute) (acc : Reformatted)
    (h : ∀ x ∈ acc.clear, ∀ i, x.2 = .inr i → i < acc.ciphered.length) :
    restore (attrs.foldl reformatStep acc) =
      restore acc ++ attrs.map fun a => (a.path, a.value) := by
  induction attrs generalizing acc with
  | nil => simp
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := restore_step acc a h
    rw [List.foldl_cons, ih _ h2, h1]
    simp

/-- Reassembly gives back every original value: the indices point at the right
entries of the second block, which then appear in cleartext. -/
@[req "REQ-33501-13.2.4.8-022" "REQ-33501-13.2.4.8-023"]
theorem restore_reformat (attrs : List Attribute) :
    restore (reformat attrs) = attrs.map fun a => (a.path, a.value) := by
  have := restore_foldl attrs ⟨[], []⟩ (by simp)
  simpa [reformat, restore] using this

/-! ### The parts of an HTTP message -/

structure HttpMessage where
  pseudoHeaders : List Attribute
  headers : List Attribute
  payload : List Attribute
  deriving DecidableEq, Repr

def HttpMessage.attributes (m : HttpMessage) : List Attribute :=
  m.pseudoHeaders ++ m.headers ++ m.payload

/-- Values to encrypt may come from the pseudo headers, the headers or the
payload. -/
@[req "REQ-33501-13.2.4.3.2-001"]
theorem ciphered_from_every_part (m : HttpMessage) :
    (reformat m.attributes).ciphered =
      (m.pseudoHeaders.filter (·.sensitive)).map (·.value) ++
      (m.headers.filter (·.sensitive)).map (·.value) ++
      (m.payload.filter (·.sensitive)).map (·.value) := by
  simp [ciphered_are_the_sensitive, HttpMessage.attributes]

/-- The three child objects of `clearTextEncapsulatedMessage`. -/
structure Encapsulated where
  pseudoHeaders : List (String × (String ⊕ Nat))
  httpHeaders : List (String × (String ⊕ Nat))
  payload : List (String × (String ⊕ Nat))

def encapsulate (m : HttpMessage) : Encapsulated :=
  let c := (reformat m.attributes).clear
  ⟨c.take m.pseudoHeaders.length, (c.drop m.pseudoHeaders.length).take m.headers.length,
    c.drop (m.pseudoHeaders.length + m.headers.length)⟩

/-- `Pseudo_Headers`, `HTTP_Headers` with one element per header of the request,
and `Payload` with its body; together they are the cleartext block. -/
@[req "REQ-33501-13.2.4.8-003" "REQ-33501-13.2.4.8-004" "REQ-33501-13.2.4.8-005"
  "REQ-33501-13.2.4.8-006"]
theorem encapsulate_parts (m : HttpMessage) :
    (encapsulate m).pseudoHeaders.map (·.1) = m.pseudoHeaders.map (·.path) ∧
    (encapsulate m).httpHeaders.map (·.1) = m.headers.map (·.path) ∧
    (encapsulate m).payload.map (·.1) = m.payload.map (·.path) ∧
    (encapsulate m).pseudoHeaders ++ (encapsulate m).httpHeaders ++ (encapsulate m).payload =
      (reformat m.attributes).clear := by
  have h : (reformat m.attributes).clear.map (·.1) =
      m.pseudoHeaders.map (·.path) ++ (m.headers.map (·.path) ++ m.payload.map (·.path)) := by
    rw [reformat_one_entry_per_attribute]
    simp [HttpMessage.attributes]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [encapsulate, List.map_take, h]
    exact List.take_left' (by simp)
  · simp only [encapsulate, List.map_take, List.map_drop, h]
    rw [List.drop_left' (by simp)]
    exact List.take_left' (by simp)
  · simp only [encapsulate, List.map_drop, h]
    rw [← List.append_assoc]
    exact List.drop_left' (by simp)
  · simp only [encapsulate]
    rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-! ### No cleartext copy of an encrypted IE (clause 13.2.4.1) -/

/-- A value encrypted anywhere is encrypted everywhere it occurs. -/
def closeSensitive (attrs : List Attribute) : List Attribute :=
  attrs.map fun a =>
    { a with sensitive := a.sensitive || attrs.any fun b => b.sensitive && b.value == a.value }

private theorem mem_clear_value (attrs : List Attribute) (acc : Reformatted) (p v : String)
    (h : (p, Sum.inl v) ∈ (attrs.foldl reformatStep acc).clear) :
    (p, Sum.inl v) ∈ acc.clear ∨ ∃ a ∈ attrs, a.sensitive = false ∧ a.value = v := by
  induction attrs generalizing acc with
  | nil => exact .inl h
  | cons a t ih =>
    rcases ih (reformatStep acc a) h with h1 | ⟨b, hb, hs, hv⟩
    · cases hs : a.sensitive
      · simp only [reformatStep, hs, Bool.false_eq_true, ite_false, List.mem_append,
          List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq] at h1
        rcases h1 with h1 | ⟨_, rfl⟩
        · exact .inl h1
        · exact .inr ⟨a, List.mem_cons_self, hs, rfl⟩
      · simp only [reformatStep, hs, ite_true, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, reduceCtorEq, and_false, or_false] at h1
        exact .inl h1
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hs, hv⟩

/-- No value of the second block also appears in the clear. -/
@[req "REQ-33501-13.2.4.1-014"]
theorem no_clear_copy (attrs : List Attribute) (p v : String)
    (h : (p, Sum.inl v) ∈ (reformat (closeSensitive attrs)).clear) :
    v ∉ (reformat (closeSensitive attrs)).ciphered := by
  rcases mem_clear_value _ _ _ _ h with h0 | ⟨a, ha, hs, hv⟩
  · simp at h0
  intro hc
  rw [ciphered_are_the_sensitive] at hc
  obtain ⟨b, hb, hbv⟩ := List.mem_map.mp hc
  obtain ⟨hb, hbs⟩ := List.mem_filter.mp hb
  have orig : ∃ c ∈ attrs, c.sensitive = true ∧ c.value = v := by
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbs hbv
    rcases hbs with hbs | ⟨c, hc, hcs, hcv⟩
    · exact ⟨b0, hb0, hbs, hbv⟩
    · exact ⟨c, hc, hcs, hcv.trans hbv⟩
  obtain ⟨c, hc, hcs, hcv⟩ := orig
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
    not_and] at hs hv
  exact hs.2 c hc hcs (hcv.trans hv.symm)

/-! ## Metadata (clause 13.2.4.3.1.2) -/

/-- The metadata block. `authorizedIpxId` is always present and is null when no
RI is authorized to update the message. -/
structure Metadata where
  messageId : UInt64
  authorizedIpxId : Option String
  contextId : Nat
  deriving DecidableEq, Repr

/-- What the two SEPPs exchanged over N32-c. -/
structure N32fParameters where
  contextId : Nat
  ipxList : List String
  deriving DecidableEq, Repr

/-- The sending SEPP picks one RI provider of the exchanged list. -/
def authorizedIpx (p : N32fParameters) : Option String := p.ipxList.head?

theorem authorizedIpx_listed (p : N32fParameters) (r : String) (h : authorizedIpx p = some r) :
    r ∈ p.ipxList := List.mem_of_head? h

def requestMetadata (messageId : UInt64) (p : N32fParameters) : Metadata :=
  ⟨messageId, authorizedIpx p, p.contextId⟩

/-- The metadata of a request contains its message ID, the authorized RI and the context ID. -/
@[req "REQ-33501-13.2.4.3.1.2-001" "REQ-33501-13.2.4.3.1.2-005"]
theorem request_metadata_contents (i : UInt64) (p : N32fParameters) :
    (requestMetadata i p).messageId = i ∧
      (requestMetadata i p).authorizedIpxId = authorizedIpx p ∧
      (requestMetadata i p).contextId = p.contextId :=
  ⟨rfl, rfl, rfl⟩

/-- The authorized IPX ID is that of the first-hop RI, taken from the exchanged list. -/
@[req "REQ-33501-13.2.4.3.1.2-006"]
theorem authorized_ipx_id_names_first_hop_ri (i : UInt64) (p : N32fParameters) (ri : String)
    (others : List String) (exchanged : p.ipxList = ri :: others) :
    (requestMetadata i p).authorizedIpxId = some ri := by
  simp [requestMetadata, authorizedIpx, exchanged]

/-- Without an RI that may update the message the field is still there, with the value null. -/
@[req "REQ-33501-13.2.4.3.1.2-007"]
theorem authorized_ipx_id_null_without_ri (i : UInt64) (p : N32fParameters)
    (noRi : p.ipxList = []) : (requestMetadata i p).authorizedIpxId = none := by
  simp [requestMetadata, authorizedIpx, noRi]

/-- When RI providers were exchanged over N32-c, the sending SEPP selects one of them and
puts its identifier into the `authorizedIPX ID` field. -/
@[req "REQ-33501-13.2.4.3.1.2-008"]
theorem request_names_listed_ipx (messageId : UInt64) (p : N32fParameters) (h : p.ipxList ≠ []) :
    ∃ r ∈ p.ipxList, (requestMetadata messageId p).authorizedIpxId = some r := by
  cases hl : p.ipxList with
  | nil => exact absurd hl h
  | cons a t => exact ⟨a, List.mem_cons_self, by simp [requestMetadata, authorizedIpx, hl]⟩

/-- The context ID is the one exchanged over N32-c for the context that protects
the message. -/
@[req "REQ-33501-13.2.4.3.1.2-009" "REQ-33501-13.2.2.4.1-005"]
theorem requestMetadata_context (i : UInt64) (p : N32fParameters) :
    (requestMetadata i p).contextId = p.contextId := rfl

/-- The context ID that a SEPP puts in the metadata is the one the other SEPP chose and sent
during the parameter exchange over N32-c. -/
@[req "REQ-33501-13.2.4.3.1.2-010" "REQ-33501-13.2.2.4.1-001"]
theorem metadata_context_from_n32c (i r : SeppConfig) (a b : N32cState) (messageId : UInt64)
    (ipx : List String) (h : negotiateN32c i r = some (a, b)) :
    (requestMetadata messageId ⟨a.peerContextId, ipx⟩).contextId = r.contextId :=
  (n32c_contexts i r a b h).2.2.1

def responseMetadata (req : Metadata) (p : N32fParameters) : Metadata :=
  ⟨req.messageId, authorizedIpx p, p.contextId⟩

@[req "REQ-33501-13.2.4.3.1.2-004"]
theorem response_keeps_message_id (m : Metadata) (p : N32fParameters) :
    (responseMetadata m p).messageId = m.messageId := rfl

/-- The message ID counter of a sending SEPP. -/
structure SeppSender where
  nextId : UInt64 := 0
  used : List UInt64 := []

def newMessageId (s : SeppSender) : Option (UInt64 × SeppSender) :=
  if s.used.contains s.nextId then none
  else some (s.nextId, ⟨s.nextId + 1, s.nextId :: s.used⟩)

/-- A message ID identifies one transaction: it was never used before, and is
recorded as used. -/
@[req "REQ-33501-13.2.4.3.1.2-002"]
theorem newMessageId_unique (s s' : SeppSender) (i : UInt64)
    (h : newMessageId s = some (i, s')) : i ∉ s.used ∧ i ∈ s'.used := by
  unfold newMessageId at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using hc, List.mem_cons_self⟩

/-! ## Keys, nonces and JWE (clause 13.2.4.4) -/

/-- A new N32-f context ID when the exported master secret is used again. -/
def newContextId (used : List Nat) : Nat := used.foldr max 0 + 1

private theorem le_foldr_max (used : List Nat) : ∀ x ∈ used, x ≤ used.foldr max 0 := by
  induction used with
  | nil => simp
  | cons a t ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x hx) (Nat.le_max_right _ _)

theorem newContextId_fresh (used : List Nat) : newContextId used ∉ used := by
  intro h
  have := le_foldr_max used _ h
  unfold newContextId at this
  omega

/-- The N32-f context ID for an HTTP session: a new one when the exported master secret is
reused to set up a further session, or a new one on stream ID exhaustion, so that no key and IV
pair is used twice. -/
@[req "REQ-33501-13.2.4.4.1-001"]
def contextIdForSession (furtherSession streamIdsExhausted : Bool) (used : List Nat)
    (current : Nat) : Nat :=
  if furtherSession || streamIdsExhausted then newContextId used else current

#guard contextIdForSession false false [1, 2] 2 == 2
#guard contextIdForSession false true [1, 2] 2 == 3

/-- The master key comes from the TLS exporter with the registered label, an
empty context and length 64. -/
@[req "REQ-33501-13.2.4.4.1-002"]
def n32MasterKey (exporter : String → List UInt8 → Nat → List UInt8) : List UInt8 :=
  exporter "EXPORTER_3GPP_N32_MASTER" [] 64

/-- The three arguments of the TLS export function. -/
structure ExportArguments where
  label : String
  context : List UInt8
  length : Nat
  deriving DecidableEq, Repr

/-- The arguments with which the N32 master key is exported. -/
@[req "REQ-33501-13.2.4.4.1-003"]
def n32MasterKeyArguments : ExportArguments :=
  { label := "EXPORTER_3GPP_N32_MASTER", context := [], length := 64 }

/-- N32-KDF: HKDF-Expand only, on `"N32" || N32-Context-ID || label`. -/
@[req "REQ-33501-13.2.4.4.1-004"]
def n32Kdf (hkdfExpand : List UInt8 → List UInt8 → Nat → List UInt8)
    (master contextId : List UInt8) (label : String) (len : Nat) : List UInt8 :=
  hkdfExpand master (utf8 "N32" ++ contextId ++ utf8 label) len

/-- The label of a session key or IV salt. -/
def n32fLabel (clientIsN32cInitiator request salt : Bool) : String :=
  (if clientIsN32cInitiator then "parallel" else "reverse") ++
  (if request then "_request" else "_response") ++ (if salt then "_iv_salt" else "_key")

/-- The session in which the N32-c initiator is the client uses the `parallel`
labels, the one in which the responder is the client the `reverse` labels. -/
theorem labels_by_client (request salt : Bool) :
    n32fLabel true request salt ∈ ["parallel_request_key", "parallel_response_key",
      "parallel_request_iv_salt", "parallel_response_iv_salt"] ∧
    n32fLabel false request salt ∈ ["reverse_request_key", "reverse_response_key",
      "reverse_request_iv_salt", "reverse_response_iv_salt"] := by
  cases request <;> cases salt <;> decide

/-- In the session with the N32-c initiating SEPP as client the labels start with
`parallel`. -/
@[req "REQ-33501-13.2.4.4.1-005"]
theorem parallel_labels_when_initiator_is_client (request salt : Bool) :
    n32fLabel (clientIsN32cInitiator := true) request salt ∈
      ["parallel_request_key", "parallel_response_key", "parallel_request_iv_salt",
        "parallel_response_iv_salt"] := by
  cases request <;> cases salt <;> decide

/-- In the session with the N32-c responding SEPP as client the labels start with `reverse`. -/
@[req "REQ-33501-13.2.4.4.1-006"]
theorem reverse_labels_when_responder_is_client (request salt : Bool) :
    n32fLabel (clientIsN32cInitiator := false) request salt ∈
      ["reverse_request_key", "reverse_response_key", "reverse_request_iv_salt",
        "reverse_response_iv_salt"] := by
  cases request <;> cases salt <;> decide

/-- The AES-GCM nonce: IV salt then the 32-bit sequence counter. -/
@[req "REQ-33501-13.2.4.4.1-007"]
def gcmNonce (salt : List UInt8) (seq : UInt32) : List UInt8 := salt ++ natBE 4 seq.toNat

theorem gcmNonce_length (salt : List UInt8) (seq : UInt32) (h : salt.length = 8) :
    (gcmNonce salt seq).length = 12 := by
  simp [gcmNonce, natBE, h]

/-- The sequence counters, one per IV salt; `none` once exhausted. -/
abbrev SeqCounters := List (List UInt8 × Option UInt32)

/-- A salt never used starts at zero. -/
def counterOf (c : SeqCounters) (salt : List UInt8) : Option UInt32 :=
  match c.find? (·.1 == salt) with
  | some e => e.2
  | none => some 0

/-- Take the counter value for one encryption under `salt` and increment it. -/
@[req "REQ-33501-13.2.4.4.1-009"]
def useSeq (c : SeqCounters) (salt : List UInt8) : Option (UInt32 × SeqCounters) :=
  (counterOf c salt).map fun s =>
    (s, (salt, if s = 0xFFFFFFFF then none else some (s + 1)) :: c)

/-- The 32-bit sequence counter of an IV salt starts at zero and is one more at the next
encryption. -/
@[req "REQ-33501-13.2.4.4.1-008"]
theorem sequence_counter_starts_at_zero_and_increments (salt : List UInt8) :
    (useSeq [] salt).map (·.1) = some (0 : UInt32) ∧
      ∀ (c next : SeqCounters) (seq : UInt32), useSeq c salt = some (seq, next) →
        seq ≠ 0xFFFFFFFF → (useSeq next salt).map (·.1) = some (seq + 1) := by
  refine ⟨by simp [useSeq, counterOf], fun c next seq used notLast => ?_⟩
  simp only [useSeq, Option.map_eq_some_iff, Prod.mk.injEq] at used
  obtain ⟨x, _, rfl, rfl⟩ := used
  have last : ¬ x = 0xFFFFFFFF := notLast
  simp [useSeq, counterOf, last]

theorem useSeq_other_salt (c c' : SeqCounters) (salt other : List UInt8) (s : UInt32)
    (h : useSeq c salt = some (s, c')) (hne : salt ≠ other) :
    counterOf c' other = counterOf c other := by
  simp only [useSeq, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨a, _, _, rfl⟩ := h
  have : (salt == other) = false := by simpa using hne
  simp [counterOf, this]

theorem useSeq_advances (c c' : SeqCounters) (salt : List UInt8) (s : UInt32)
    (h : useSeq c salt = some (s, c')) :
    counterOf c salt = some s ∧
      counterOf c' salt = if s = 0xFFFFFFFF then none else some (s + 1) := by
  simp only [useSeq, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨a, ha, rfl, rfl⟩ := h
  exact ⟨ha, by simp [counterOf]⟩

/-- `dataToIntegrityProtect`: the cleartext block and the metadata. -/
structure IntegrityProtected where
  clear : List (String × (String ⊕ Nat))
  metadata : Metadata
  deriving DecidableEq, Repr

/-- An authenticated encryption algorithm: decryption returns the plaintext of
what was encrypted. -/
structure Aead where
  encrypt : List UInt8 → List UInt8 → IntegrityProtected → List String → List String × List UInt8
  decrypt : List UInt8 → List UInt8 → IntegrityProtected → List String → List UInt8 →
    Option (List String)
  decrypt_encrypt : ∀ k iv a p, decrypt k iv a (encrypt k iv a p).1 (encrypt k iv a p).2 = some p

/-- The members of the Flattened JWE JSON Serialization of a message with one
recipient. -/
structure JweObject where
  alg : String
  enc : String
  iv : List UInt8
  aad : IntegrityProtected
  ciphertext : List String
  tag : List UInt8
  deriving DecidableEq, Repr

/-- The Flattened JWE JSON Serialization: one JSON object with the members `protected` (the
`alg` and `enc` header), `iv`, `aad`, `ciphertext` and `tag`, each base64url encoded. -/
@[req "REQ-33501-13.2.4.4.0-003"]
def flattenedJwe (base64url : List UInt8 → String) (header : String → String → List UInt8)
    (aadBytes : IntegrityProtected → List UInt8) (cipherBytes : List String → List UInt8)
    (j : JweObject) : List (String × String) :=
  [("protected", base64url (header j.alg j.enc)), ("iv", base64url j.iv),
    ("aad", base64url (aadBytes j.aad)), ("ciphertext", base64url (cipherBytes j.ciphertext)),
    ("tag", base64url j.tag)]

/-- JWE with the session key used directly as content encryption key (`alg` is
`dir`), the encrypted block as plaintext and the other block as AAD. -/
@[req "REQ-33501-13.2.4.4.0-001" "REQ-33501-13.2.4.4.0-002" "REQ-33501-13.2.4.4.0-004"]
def jweSeal (aead : Aead) (sessionKey : List UInt8) (enc : String) (iv : List UInt8)
    (md : Metadata) (m : Reformatted) : JweObject :=
  let a : IntegrityProtected := ⟨m.clear, md⟩
  let c := aead.encrypt sessionKey iv a m.ciphered
  ⟨"dir", enc, iv, a, c.1, c.2⟩

/-- The `alg` parameter of the JOSE header is `dir`. -/
@[req "REQ-33501-13.2.4.4.0-005"]
theorem jwe_key_exchange_method_is_direct (aead : Aead) (sessionKey : List UInt8) (enc : String)
    (iv : List UInt8) (md : Metadata) (m : Reformatted) :
    (jweSeal aead sessionKey enc iv md m).alg = "dir" :=
  rfl

/-! ## Modifications by Roaming Intermediaries (clauses 13.2.4.5 and 13.2.4.6) -/

/-- `modifiedDataToIntegrityProtect`. `operations` holds the value changes of the
JSON patch and `copies` its `move` and `copy` operations (from, to): the changes that a Roaming
Intermediary makes to the message. -/
@[req "REQ-33501-13.2.4.5.1-002" "REQ-33501-13.2.4.8-028"]
structure Modification where
  operations : Option (List (String × String))
  identity : String
  tag : List UInt8
  copies : List (String × String) := []
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.4.5.1-001" "REQ-33501-13.2.4.5.1-004"]
def modification (identity : String) (tag : List UInt8) (ops : List (String × String)) :
    Modification :=
  { operations := if ops.isEmpty then none else some ops, identity, tag }

theorem modification_without_patch (identity : String) (tag : List UInt8) :
    (modification identity tag []).operations = none := rfl

/-- When no patch is required the operations element is null. -/
@[req "REQ-33501-13.2.4.5.1-003"]
theorem operations_null_when_no_patch_required (identity : String) (tag : List UInt8) :
    (modification identity tag (ops := [])).operations = none :=
  rfl

/-- Replay protection: the modification carries the tag of this JWE object. -/
@[req "REQ-33501-13.2.4.5.1-006"]
def boundTo (tag : List UInt8) (m : Modification) : Bool := m.tag == tag

/-- The members of the Flattened JWS JSON Serialization. -/
structure Signed where
  body : Modification
  signature : List UInt8
  alg : String := "ES256"
  deriving DecidableEq, Repr

/-- A signature scheme: what is signed with a private key verifies with its
public key. -/
structure Jws where
  publicKey : String → String
  sign : String → Modification → List UInt8
  verify : String → Signed → Bool
  verify_sign : ∀ sk m, verify (publicKey sk) { body := m, signature := sign sk m } = true

/-- The RI signs its `modifiedDataToIntegrityProtect` object with its private
key, producing a flattened JWS object. -/
@[req "REQ-33501-13.2.4.6-001" "REQ-33501-13.2.4.6-002" "REQ-33501-13.2.4.6-003"]
def signModification (jws : Jws) (privateKey : String) (m : Modification) : Signed :=
  { body := m, signature := jws.sign privateKey m }

/-- The Flattened JWS JSON Serialization: one JSON object with the members `protected` (the
`alg` header), `payload` and `signature`, each base64url encoded. -/
@[req "REQ-33501-13.2.4.6-004"]
def flattenedJws (base64url : List UInt8 → String) (header : String → List UInt8)
    (payload : Modification → List UInt8) (j : Signed) : List (String × String) :=
  [("protected", base64url (header j.alg)), ("payload", base64url (payload j.body)),
    ("signature", base64url j.signature)]

/-- One JSON patch applied to the cleartext block: copies first, then values. -/
def applyModification (c : List (String × (String ⊕ Nat))) (m : Modification) :
    List (String × (String ⊕ Nat)) :=
  let copied := m.copies.foldl (fun c x =>
    match c.find? (·.1 == x.1) with
    | some e => c.filter (·.1 != x.2) ++ [(x.2, e.2)]
    | none => c) c
  (m.operations.getD []).foldl
    (fun c op => c.filter (·.1 != op.1) ++ [(op.1, .inl op.2)]) copied

/-- The HTTP/2 message between SEPPs, possibly through RIs. -/
structure N32fMessage where
  method : String
  nextHop : String
  jwe : JweObject
  mods : List Signed := []

/-- The cleartext block with the patches received so far applied in order. -/
def currentClear (m : N32fMessage) : List (String × (String ⊕ Nat)) :=
  m.mods.foldl (fun c s => applyModification c s.body) m.jwe.aad.clear

structure RiAgent where
  name : String
  privateKey : String
  nextHop : String
  /-- The changes this RI wants, given the message as modified so far. -/
  changes : List (String × (String ⊕ Nat)) → List (String × String)

/-- The `operations` an RI calculates: the changes it wants to the cleartext part that it
recovers from the JWE object, restricted to those its modification policy allows, never on
encrypted values. -/
@[req "REQ-33501-13.2.4.1-008"]
def riOperations (r : RiAgent) (policy : ModificationPolicy) (encrypted : List String)
    (m : N32fMessage) : List (String × String) :=
  (r.changes (currentClear m)).filter fun op => modificationAllowed policy encrypted op.1

/-- An RI takes the cleartext part, computes its patch, binds it to the JWE tag,
signs it, appends it and sends the message to the next hop. -/
@[req "REQ-33501-13.2.4.1-009" "REQ-33501-13.2.4.1-010" "REQ-33501-13.2.4.1-011"]
def riProcess (jws : Jws) (r : RiAgent) (m : N32fMessage) : N32fMessage :=
  { m with
    nextHop := r.nextHop
    mods := m.mods ++ [signModification jws r.privateKey
      (modification r.name m.jwe.tag (r.changes (currentClear m)))] }

@[req "REQ-33501-13.2.4.5.2-002" "REQ-33501-13.2.4.5.2-003" "REQ-33501-13.2.4.5.2-005"
  "REQ-33501-13.2.4.5.2-006"]
theorem first_ri (jws : Jws) (r : RiAgent) (m : N32fMessage) (h : m.mods = []) :
    (riProcess jws r m).mods = [signModification jws r.privateKey
      (modification r.name m.jwe.tag (r.changes m.jwe.aad.clear))] ∧
    (riProcess jws r m).nextHop = r.nextHop := by
  simp [riProcess, currentClear, h]

/-- The object carries the identity of the RI and the tag of the sending SEPP's
JWE object. -/
@[req "REQ-33501-13.2.4.5.2-004" "REQ-33501-13.2.4.5.1-005" "REQ-33501-13.2.4.8-012"
  "REQ-33501-13.2.4.8-013"]
theorem ri_object (jws : Jws) (r : RiAgent) (m : N32fMessage) :
    ∀ s ∈ (riProcess jws r m).mods, s ∈ m.mods ∨
      (s.body.identity = r.name ∧ s.body.tag = m.jwe.tag) := by
  intro s hs
  simp only [riProcess, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · exact .inl hs
  · exact .inr ⟨rfl, rfl⟩

/-- An RI creates a new object with its operations, its identity and the copied
tag, signs it, appends the JWS object and sends the request on, still as POST. -/
@[req "REQ-33501-13.2.4.8-011" "REQ-33501-13.2.4.8-014"]
theorem ri_appends_and_sends (jws : Jws) (r : RiAgent) (m : N32fMessage) :
    (∃ ops, (riProcess jws r m).mods = m.mods ++
      [signModification jws r.privateKey (modification r.name m.jwe.tag ops)]) ∧
    (riProcess jws r m).nextHop = r.nextHop ∧ (riProcess jws r m).method = m.method :=
  ⟨⟨_, rfl⟩, rfl, rfl⟩

/-- The second RI computes its patch against the result of the first one. -/
@[req "REQ-33501-13.2.4.5.2-007" "REQ-33501-13.2.4.5.2-008"]
theorem second_ri_on_patched (jws : Jws) (r : RiAgent) (m : N32fMessage) (a : Signed)
    (h : m.mods = [a]) :
    (riProcess jws r m).mods = [a, signModification jws r.privateKey
      (modification r.name m.jwe.tag
        (r.changes (applyModification m.jwe.aad.clear a.body)))] := by
  simp [riProcess, currentClear, h]

/-- Passage through the RIs of the route. -/
@[req "REQ-33501-13.2.4.1-006" "REQ-33501-13.2.4.1-007"]
def relay (jws : Jws) (route : List RiAgent) (m : N32fMessage) : N32fMessage :=
  route.foldl (fun m r => riProcess jws r m) m

/-- RIs never touch the JWE object. -/
theorem relay_keeps_jwe (jws : Jws) (route : List RiAgent) (m : N32fMessage) :
    (relay jws route m).jwe = m.jwe ∧ (relay jws route m).method = m.method := by
  unfold relay
  induction route generalizing m with
  | nil => simp
  | cons r t ih => simpa [riProcess] using ih (riProcess jws r m)

/-- Through two RIs, the second appends its own identity, bound to the same tag
and signed with its key, and the message goes on to the receiving SEPP. -/
@[req "REQ-33501-13.2.4.5.2-009" "REQ-33501-13.2.4.5.2-010" "REQ-33501-13.2.4.5.2-011"]
theorem two_ris (jws : Jws) (r1 r2 : RiAgent) (m : N32fMessage) (h : m.mods = []) :
    ∃ s1 s2, (relay jws [r1, r2] m).mods = [s1, s2] ∧ s2.body.identity = r2.name ∧
      s2.body.tag = m.jwe.tag ∧ s2.signature = jws.sign r2.privateKey s2.body ∧
      (relay jws [r1, r2] m).nextHop = r2.nextHop := by
  have a := (first_ri jws r1 m h).1
  have b := second_ri_on_patched jws r2 (riProcess jws r1 m) _ a
  exact ⟨_, _, b, rfl, rfl, rfl, rfl⟩

/-- The second RI: it appends its own modification and sends the message to the receiving
SEPP. -/
def secondRiForward (jws : Jws) (r : RiAgent) (receivingSepp : String) (m : N32fMessage) :
    N32fMessage :=
  { riProcess jws r m with nextHop := receivingSepp }

/-- The second RI appends its JWS object after the one of the first RI and sends the message to
the receiving SEPP. -/
@[req "REQ-33501-13.2.4.5.2-012"]
theorem second_ri_appends_and_sends_to_receiving_sepp (jws : Jws) (r : RiAgent)
    (receivingSepp : String) (m : N32fMessage) (first : Signed) (h : m.mods = [first]) :
    (secondRiForward jws r receivingSepp m).mods = [first, signModification jws r.privateKey
      (modification r.name m.jwe.tag
        (r.changes (applyModification m.jwe.aad.clear first.body)))] ∧
    (secondRiForward jws r receivingSepp m).nextHop = receivingSepp :=
  ⟨second_ri_on_patched jws r m first h, rfl⟩

/-- The second RI adds its own modifications, signs and appends them, and sends
the message on to the receiving SEPP as the first RI did. -/
@[req "REQ-33501-13.2.4.8-016" "REQ-33501-13.2.4.8-017"]
theorem second_ri_sends (jws : Jws) (r1 r2 : RiAgent) (m : N32fMessage) :
    (∃ ops, (relay jws [r1, r2] m).mods = (riProcess jws r1 m).mods ++
      [signModification jws r2.privateKey (modification r2.name m.jwe.tag ops)]) ∧
    (relay jws [r1, r2] m).nextHop = r2.nextHop ∧
    (relay jws [r1, r2] m).method = m.method :=
  ⟨⟨_, rfl⟩, rfl, rfl⟩

/-- The first RI: it appends its own modification and sends the message to the second RI. -/
def firstRiForward (jws : Jws) (r : RiAgent) (secondRi : String) (m : N32fMessage) :
    N32fMessage :=
  { riProcess jws r m with nextHop := secondRi }

/-- The first RI sends the modified request to the second RI, with HTTP POST as the cSEPP
did. -/
@[req "REQ-33501-13.2.4.8-015"]
theorem first_ri_posts_to_second_ri (jws : Jws) (r : RiAgent) (secondRi : String)
    (m : N32fMessage) (post : m.method = "POST") :
    (firstRiForward jws r secondRi m).nextHop = secondRi ∧
      (firstRiForward jws r secondRi m).method = "POST" :=
  ⟨rfl, post⟩

/-- The second RI sends the modified message to the pSEPP, with HTTP POST. -/
@[req "REQ-33501-13.2.4.8-018"]
theorem second_ri_posts_to_receiving_sepp (jws : Jws) (r : RiAgent) (receivingSepp : String)
    (m : N32fMessage) (post : m.method = "POST") :
    (secondRiForward jws r receivingSepp m).nextHop = receivingSepp ∧
      (secondRiForward jws r receivingSepp m).method = "POST" :=
  ⟨rfl, post⟩

/-! ## Error messages of a Roaming Hub (clause 13.2.4.5.2a) -/

structure HubError where
  /-- `reformattedData`, holding the metadata only: message ID and context ID. -/
  reformattedData : UInt64 × Nat
  mods : List Signed

def hubError (jws : Jws) (hub privateKey : String) (md : Metadata)
    (ops : List (String × String)) : HubError :=
  ⟨(md.messageId, md.contextId), [signModification jws privateKey (modification hub [] ops)]⟩

/-- The error message of a Roaming Hub has a `reformattedData` element with the metadata only,
and its patch is signed over an object that names the hub. -/
@[req "REQ-33501-13.2.4.5.2-013"]
theorem hub_error_has_metadata_and_signed_patch (jws : Jws) (hub privateKey : String)
    (md : Metadata) (ops : List (String × String)) :
    (hubError jws hub privateKey md ops).reformattedData = (md.messageId, md.contextId) ∧
      (hubError jws hub privateKey md ops).mods =
        [signModification jws privateKey (modification hub (tag := []) ops)] :=
  ⟨rfl, rfl⟩

/-- The `reformattedData` element holds the N32-f message ID and the N32-f context ID. -/
@[req "REQ-33501-13.2.4.5.2-014"]
theorem hub_error_metadata_is_message_and_context_id (jws : Jws) (hub privateKey : String)
    (md : Metadata) (ops : List (String × String)) :
    (hubError jws hub privateKey md ops).reformattedData = (md.messageId, md.contextId) :=
  rfl

/-! ## Verification by the receiving SEPP (clause 13.2.4.7) -/

structure Intermediary where
  name : String
  keys : List String
  allowed : List String
  deriving DecidableEq, Repr

/-- One patch is acceptable: known RI, ES256 signature under one of its keys,
bound to this JWE tag, every written path covered by its modification policy and
none of them an encrypted IE. -/
@[req "REQ-33501-13.2.4.7-003" "REQ-33501-13.2.4.7-004" "REQ-33501-13.2.4.7-006"
  "REQ-33501-13.2.4.9-002"]
def patchOkFull (known : List Intermediary) (verify : String → Signed → Bool)
    (tag : List UInt8) (encrypted : List String) (s : Signed) : Bool :=
  match known.find? (·.name == s.body.identity) with
  | some ri =>
    s.alg == "ES256" && ri.keys.any (verify · s) && boundTo tag s.body &&
      ((s.body.operations.getD []).all fun op =>
        ri.allowed.any (pathCovers · op.1) && !encrypted.contains op.1) &&
      s.body.copies.all fun c => ri.allowed.any (pathCovers · c.2) && !encrypted.contains c.2
  | none => false

/-- An accepted patch names a known RI and verifies under one of its keys, so
the receiving SEPP can tell who changed what. -/
@[req "REQ-33501-5.9.3.2-012"]
theorem accepted_patch_identifiable (known : List Intermediary) (verify : String → Signed → Bool)
    (tag : List UInt8) (encrypted : List String) (s : Signed)
    (h : patchOkFull known verify tag encrypted s = true) :
    ∃ ri ∈ known, ri.name = s.body.identity ∧ ∃ k ∈ ri.keys, verify k s = true := by
  unfold patchOkFull at h
  split at h
  · rename_i ri hr
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    exact ⟨ri, List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr, h.1.1.1.2⟩
  · simp at h

/-- What the receiving SEPP holds: the RI security information obtained over
N32-c, the IEs of the message that are encrypted, the RI named by the sending
SEPP in the "authorizedIPX ID" field, and the second RI it has configured. -/
structure ReceiveEnv where
  known : List Intermediary
  verify : String → Signed → Bool
  tag : List UInt8
  encrypted : List String
  authorizedIpx : String
  secondRi : Option Intermediary := none

/-- The chain is empty, or one patch by the authorized RI under the exchanged
policy, or that patch followed by one of the configured second RI under the
configured policy. A longer chain is refused. -/
@[req "REQ-33501-13.2.4.7-005" "REQ-33501-13.2.4.7-007" "REQ-33501-5.9.3.2-011"]
def chainOkFull (e : ReceiveEnv) : List Signed → Bool
  | [] => true
  | [a] => a.body.identity == e.authorizedIpx && patchOkFull e.known e.verify e.tag e.encrypted a
  | [a, b] =>
    a.body.identity == e.authorizedIpx && patchOkFull e.known e.verify e.tag e.encrypted a &&
      patchOkFull e.secondRi.toList e.verify e.tag e.encrypted b
  | _ => false

/-- A message with modifications of more than two RIs is refused. -/
@[req "REQ-33501-13.2.4.5.2-001"]
theorem more_than_two_modifications_refused (e : ReceiveEnv) (mods : List Signed)
    (tooMany : 2 < mods.length) : chainOkFull e mods = false := by
  match mods, tooMany with
  | _ :: _ :: _ :: _, _ => rfl

/-- Operations of an acceptable chain, after the JWE check (`jweOk`) and the
PLMN check (`plmnOk`). -/
def seppReceiveFull (e : ReceiveEnv) (jweOk plmnOk : Bool) (chain : List Signed) :
    Option (List (String × String)) :=
  if jweOk && plmnOk && chainOkFull e chain then
    some (chain.flatMap fun s => s.body.operations.getD [])
  else none

theorem full_bad_jwe_rejected (e : ReceiveEnv) (p : Bool) (c : List Signed) :
    seppReceiveFull e false p c = none := by
  simp [seppReceiveFull]

theorem full_bad_plmn_rejected (e : ReceiveEnv) (c : List Signed) :
    seppReceiveFull e true false c = none := by
  simp [seppReceiveFull]

theorem chainOkFull_length (e : ReceiveEnv) (c : List Signed) (h : chainOkFull e c = true) :
    c.length ≤ 2 := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp
  · simp
  · simp
  · simp [chainOkFull] at h

theorem chainOkFull_patches (e : ReceiveEnv) (c : List Signed) (h : chainOkFull e c = true)
    (s : Signed) (hs : s ∈ c) :
    ∃ l, (l = e.known ∨ l = e.secondRi.toList) ∧
      patchOkFull l e.verify e.tag e.encrypted s = true := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp at hs
  · simp only [chainOkFull, Bool.and_eq_true] at h
    simp at hs
    subst hs
    exact ⟨_, .inl rfl, h.2⟩
  · simp only [chainOkFull, Bool.and_eq_true] at h
    simp at hs
    rcases hs with hs | hs
    · subst hs
      exact ⟨_, .inl rfl, h.1.2⟩
    · subst hs
      exact ⟨_, .inr rfl, h.2⟩
  · simp [chainOkFull] at h

theorem chainOkFull_first (e : ReceiveEnv) (a : Signed) (t : List Signed)
    (h : chainOkFull e (a :: t) = true) : a.body.identity = e.authorizedIpx := by
  rcases t with _ | ⟨b, _ | ⟨d, l⟩⟩
  · simp only [chainOkFull, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  · simp only [chainOkFull, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  · simp [chainOkFull] at h

/-- A patch accepted by `patchOkFull` never writes an encrypted IE. -/
theorem patchOkFull_not_encrypted (known : List Intermediary) (v : String → Signed → Bool)
    (tag : List UInt8) (enc : List String) (s : Signed)
    (h : patchOkFull known v tag enc s = true) (op : String × String)
    (hop : op ∈ s.body.operations.getD []) : op.1 ∉ enc := by
  unfold patchOkFull at h
  split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.2 op hop
    simpa using this.2
  · simp at h

/-- A patch accepted by `patchOkFull` comes from a known RI, is bound to the JWE
tag and carries a signature that verifies under one of the keys of that RI. -/
theorem patchOkFull_signed (known : List Intermediary) (v : String → Signed → Bool)
    (tag : List UInt8) (enc : List String) (s : Signed)
    (h : patchOkFull known v tag enc s = true) :
    s.body.tag = tag ∧ ∃ ri ∈ known, ri.name = s.body.identity ∧ ∃ k ∈ ri.keys, v k s = true := by
  unfold patchOkFull at h
  split at h
  · rename_i ri hf
    simp only [Bool.and_eq_true] at h
    refine ⟨by simpa [boundTo] using h.1.1.2, ri, List.mem_of_find?_eq_some hf, ?_, ?_⟩
    · simpa using List.find?_some hf
    · simpa using h.1.1.1.2
  · simp at h

/-- Operations are released only for an acceptable chain: none writes an
encrypted IE. -/
theorem accepted_ops_not_encrypted (e : ReceiveEnv) (j p : Bool) (c : List Signed)
    (ops : List (String × String)) (h : seppReceiveFull e j p c = some ops)
    (op : String × String) (hop : op ∈ ops) : op.1 ∉ e.encrypted := by
  unfold seppReceiveFull at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨s, hs, hops⟩ := List.mem_flatMap.mp hop
    obtain ⟨l, _, hl⟩ := chainOkFull_patches e c hc.2 s hs
    exact patchOkFull_not_encrypted l e.verify e.tag e.encrypted s hl op hops
  · simp at h

/-- The IEs that the sending SEPP encrypted. -/
def encryptedPaths (c : List (String × (String ⊕ Nat))) : List String :=
  c.filterMap fun x => match x.2 with
    | .inr _ => some x.1
    | .inl _ => none

/-- No encrypted IE was moved or copied elsewhere: every reference to the
encrypted block sits where the sending SEPP put it. -/
@[req "REQ-33501-13.2.4.1-015" "REQ-33501-13.2.3.4-010"]
def encRefsInPlace (sent patched : List (String × (String ⊕ Nat))) : Bool :=
  patched.all fun x => match x.2 with
    | .inr i => sent.contains (x.1, .inr i)
    | .inl _ => true

/-- PLMN IDs of the message that differ from the N32-f context or from the trust
anchor of the VPN. They are what the SEPP logs. -/
@[req "REQ-33501-13.2.4.7-009" "REQ-33501-13.2.4.7-010"]
def plmnMismatches (inMessage : List String) (context : String)
    (anchor : Option (List String)) : List String :=
  inMessage.filter fun i => i != context || !(anchor.map (·.contains i)).getD true

theorem no_plmn_mismatch_iff (inMessage : List String) (context : String)
    (anchor : Option (List String)) :
    plmnMismatches inMessage context anchor = [] ↔
      ∀ i ∈ inMessage, i = context ∧ (anchor.map (·.contains i)).getD true = true := by
  simp [plmnMismatches, List.filter_eq_nil_iff]

/-- What the receiving SEPP sends to the network function, and what it logs. -/
structure ToNf where
  request : List (String × String)
  log : List String
  deriving DecidableEq, Repr

structure ReceivingSepp where
  aead : Aead
  /-- Session key of each N32-f context, by the context ID this SEPP chose. -/
  contexts : List (Nat × List UInt8)
  env : ReceiveEnv
  plausible : List (String × (String ⊕ Nat)) → Bool := fun _ => true
  /-- PLMN IDs found in the headers and JSON elements. -/
  plmnIds : List (String × String) → List String := fun _ => []
  contextPlmn : String
  anchorPlmns : Option (List String) := none

/-- The environment for one message: the tag, the encrypted IEs and the
authorized RI come from the JWE object. -/
def ReceivingSepp.envFor (s : ReceivingSepp) (m : N32fMessage) : ReceiveEnv :=
  { s.env with
    tag := m.jwe.tag
    encrypted := encryptedPaths m.jwe.aad.clear
    authorizedIpx := m.jwe.aad.metadata.authorizedIpxId.getD "" }

/-- The receiving SEPP takes the JWE components, decrypts, verifies the patches,
applies them in order, puts the values back and forwards the request to the home
network function. -/
@[req "REQ-33501-13.2.4.8-026"]
def pSeppReceive (s : ReceivingSepp) (m : N32fMessage) : Option ToNf :=
  ((s.contexts.lookup m.jwe.aad.metadata.contextId).bind fun key =>
    s.aead.decrypt key m.jwe.iv m.jwe.aad m.jwe.ciphertext m.jwe.tag).bind fun plain =>
    if (m.mods.isEmpty || m.jwe.aad.metadata.authorizedIpxId.isSome) &&
        chainOkFull (s.envFor m) m.mods && encRefsInPlace m.jwe.aad.clear (currentClear m) &&
        s.plausible (currentClear m) then
      let request := restore ⟨currentClear m, plain⟩
      some ⟨request, plmnMismatches (s.plmnIds request) s.contextPlmn s.anchorPlmns⟩
    else none

/-- The receiving SEPP rejects a message in which a reference to the encrypted block sits
where the sending SEPP did not put it, whether it was inserted or moved there. -/
@[req "REQ-33501-5.9.3.2-017"]
theorem pSeppReceive_rejects_moved_refs (s : ReceivingSepp) (m : N32fMessage)
    (x : String × (String ⊕ Nat)) (i : Nat) (hx : x ∈ currentClear m) (hr : x.2 = .inr i)
    (hm : (x.1, .inr i) ∉ m.jwe.aad.clear) : pSeppReceive s m = none := by
  have hrefs : encRefsInPlace m.jwe.aad.clear (currentClear m) = false := by
    unfold encRefsInPlace
    refine List.all_eq_false.mpr ⟨x, hx, ?_⟩
    simp [hr, hm]
  unfold pSeppReceive
  rcases hp : (s.contexts.lookup m.jwe.aad.metadata.contextId).bind fun key =>
      s.aead.decrypt key m.jwe.iv m.jwe.aad m.jwe.ciphertext m.jwe.tag with _ | plain
  · simp
  · simp [hrefs]

/-- A forwarded message is logged with every PLMN ID of it that does not match the N32-f
context or the trust anchor of the VPN. -/
@[req "REQ-33501-13.2.4.7-011" "REQ-33501-5.9.3.2-010"]
theorem mismatches_logged (s : ReceivingSepp) (m : N32fMessage) (o : ToNf)
    (h : pSeppReceive s m = some o) :
    o.log = plmnMismatches (s.plmnIds o.request) s.contextPlmn s.anchorPlmns := by
  unfold pSeppReceive at h
  obtain ⟨plain, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · cases h

/-- The serialized values of the members of a flattened JWE object. -/
structure JweValues where
  protectedHeader : List UInt8
  iv : List UInt8
  aad : List UInt8
  ciphertext : List UInt8
  tag : List UInt8
  deriving DecidableEq, Repr

/-- The receiving SEPP takes each member of the JWE object by name and decodes it. A missing
or undecodable member gives nothing. -/
@[req "REQ-33501-13.2.4.8-020"]
def extractJwe (decode : String → Option (List UInt8)) (o : List (String × String)) :
    Option JweValues := do
  let value name := (o.lookup name).bind decode
  some ⟨← value "protected", ← value "iv", ← value "aad", ← value "ciphertext", ← value "tag"⟩

/-- Extraction gives back the values the sender serialized. -/
theorem extract_flattened (base64url : List UInt8 → String) (decode : String → Option (List UInt8))
    (h : ∀ b, decode (base64url b) = some b) (header : String → String → List UInt8)
    (aadBytes : IntegrityProtected → List UInt8) (cipherBytes : List String → List UInt8)
    (j : JweObject) :
    extractJwe decode (flattenedJwe base64url header aadBytes cipherBytes j) =
      some ⟨header j.alg j.enc, j.iv, aadBytes j.aad, cipherBytes j.ciphertext, j.tag⟩ := by
  simp [extractJwe, flattenedJwe, List.lookup, h]

/-- The request goes to the network function named by its authority. -/
@[req "REQ-33501-13.2.4.8-027"]
def pSeppForward (s : ReceivingSepp) (m : N32fMessage) :
    Option (String × List (String × String)) :=
  (pSeppReceive s m).bind fun o =>
    (o.request.lookup ":authority").map fun nf => (nf, o.request)

/-- What a SEPP keeps for one N32-f context: the key, and the RI security information and
modification policies exchanged for it. -/
structure ReceiverContext where
  id : Nat
  key : List UInt8
  env : ReceiveEnv

/-- The context ID of the message selects the context, whose key and parameters are then used
to decrypt and validate it. An unknown context ID rejects the message. -/
@[req "REQ-33501-13.2.2.4.1-006"]
def pSeppReceiveInContext (s : ReceivingSepp) (contexts : List ReceiverContext) (m : N32fMessage) :
    Option ToNf :=
  (contexts.find? (·.id == m.jwe.aad.metadata.contextId)).bind fun c =>
    pSeppReceive { s with contexts := [(c.id, c.key)], env := c.env } m

/-- Nothing is accepted unless the JWE tag verifies: the plaintext is only
returned by a successful AEAD check. -/
theorem pSeppReceive_needs_jwe (s : ReceivingSepp) (m : N32fMessage)
    (h : ∀ key, s.aead.decrypt key m.jwe.iv m.jwe.aad m.jwe.ciphertext m.jwe.tag = none) :
    pSeppReceive s m = none := by
  have : ((s.contexts.lookup m.jwe.aad.metadata.contextId).bind fun key =>
      s.aead.decrypt key m.jwe.iv m.jwe.aad m.jwe.ciphertext m.jwe.tag) = none := by
    cases s.contexts.lookup m.jwe.aad.metadata.contextId <;> simp [h]
  simp [pSeppReceive, this]

/-- An accepted message was decrypted, its tag verified, with the session key of the context
it names and the IV, AAD, ciphertext and tag of its JWE object. -/
@[req "REQ-33501-13.2.4.7-001" "REQ-33501-13.2.4.7-002" "REQ-33501-13.2.4.8-021"]
theorem accepted_only_after_decryption_with_context_key (s : ReceivingSepp) (m : N32fMessage)
    (o : ToNf) (h : pSeppReceive s m = some o) :
    ∃ sessionKey plain,
      s.contexts.lookup m.jwe.aad.metadata.contextId = some sessionKey ∧
      s.aead.decrypt sessionKey m.jwe.iv m.jwe.aad m.jwe.ciphertext m.jwe.tag = some plain := by
  unfold pSeppReceive at h
  obtain ⟨plain, decrypted, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sessionKey, context, opened⟩ := Option.bind_eq_some_iff.mp decrypted
  exact ⟨sessionKey, plain, context, opened⟩

/-- The context ID of the metadata selects the key with which the message is
decrypted and checked. -/
theorem pSeppReceive_context (s : ReceivingSepp) (m : N32fMessage) (o : ToNf)
    (h : pSeppReceive s m = some o) :
    ∃ key, s.contexts.lookup m.jwe.aad.metadata.contextId = some key ∧
      (s.aead.decrypt key m.jwe.iv m.jwe.aad m.jwe.ciphertext m.jwe.tag).isSome = true := by
  unfold pSeppReceive at h
  obtain ⟨plain, hp, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨key, hk, hd⟩ := Option.bind_eq_some_iff.mp hp
  exact ⟨key, hk, by simp [hd]⟩

/-- An accepted message has a verified chain of patches, applied in order to the
cleartext block, with no encrypted IE moved. -/
@[req "REQ-33501-13.2.4.8-024"
  "REQ-33501-13.2.4.8-025"]
theorem pSeppReceive_verified (s : ReceivingSepp) (m : N32fMessage) (o : ToNf)
    (h : pSeppReceive s m = some o) :
    chainOkFull (s.envFor m) m.mods = true ∧
    encRefsInPlace m.jwe.aad.clear (currentClear m) = true ∧
    s.plausible (currentClear m) = true ∧
    ∃ plain, o.request = restore ⟨currentClear m, plain⟩ := by
  unfold pSeppReceive at h
  obtain ⟨plain, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hc.1.1.2, hc.1.2, hc.2, plain, rfl⟩
  · simp at h

/-- The new request of an accepted message is the cleartext block to which the patches were
applied one after the other, in their order, and it passed the plausibility checks. -/
@[req "REQ-33501-13.2.4.7-008"]
theorem accepted_request_has_patches_applied_in_order (s : ReceivingSepp) (m : N32fMessage)
    (o : ToNf) (h : pSeppReceive s m = some o) :
    s.plausible (m.mods.foldl (fun clear a => applyModification clear a.body)
        m.jwe.aad.clear) = true ∧
      ∃ plain, o.request =
        restore ⟨m.mods.foldl (fun clear a => applyModification clear a.body) m.jwe.aad.clear,
          plain⟩ :=
  ⟨(pSeppReceive_verified s m o h).2.2.1, (pSeppReceive_verified s m o h).2.2.2⟩

/-- A patch that passes the checks only writes where the modification policy of its RI allows
it. -/
theorem patchOkFull_conforms (known : List Intermediary) (verify : String → Signed → Bool)
    (tag : List UInt8) (encrypted : List String) (a : Signed)
    (h : patchOkFull known verify tag encrypted a = true) :
    ∃ ri ∈ known, ri.name = a.body.identity ∧
      (∀ op ∈ a.body.operations.getD [], ri.allowed.any (pathCovers · op.1) = true) ∧
      ∀ c ∈ a.body.copies, ri.allowed.any (pathCovers · c.2) = true := by
  unfold patchOkFull at h
  split at h
  · rename_i ri hr
    simp only [Bool.and_eq_true] at h
    refine ⟨ri, List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr,
      fun op hop => ?_, fun c hc => ?_⟩
    · have := List.all_eq_true.mp h.1.2 op hop
      simp only [Bool.and_eq_true] at this
      exact this.1
    · have := List.all_eq_true.mp h.2 c hc
      simp only [Bool.and_eq_true] at this
      exact this.1
  · simp at h

/-- In an accepted message every patch of the chain writes only where the modification policy of
a known or configured RI allows it, and the patched cleartext is what is restored. -/
@[req "REQ-33501-13.2.4.1-012"]
theorem accepted_chain_conforms_to_modification_policy (s : ReceivingSepp) (m : N32fMessage)
    (o : ToNf) (h : pSeppReceive s m = some o) :
    (∀ a ∈ m.mods, ∃ ri, (ri ∈ s.env.known ∨ ri ∈ s.env.secondRi.toList) ∧
      ri.name = a.body.identity ∧
      (∀ op ∈ a.body.operations.getD [], ri.allowed.any (pathCovers · op.1) = true) ∧
      ∀ c ∈ a.body.copies, ri.allowed.any (pathCovers · c.2) = true) ∧
    ∃ plain, o.request = restore ⟨currentClear m, plain⟩ := by
  obtain ⟨chain, _, _, applied⟩ := pSeppReceive_verified s m o h
  refine ⟨fun a ha => ?_, applied⟩
  have first : ∀ b : Signed, patchOkFull s.env.known s.env.verify (s.envFor m).tag
      (s.envFor m).encrypted b = true → ∃ ri, (ri ∈ s.env.known ∨ ri ∈ s.env.secondRi.toList) ∧
        ri.name = b.body.identity ∧
        (∀ op ∈ b.body.operations.getD [], ri.allowed.any (pathCovers · op.1) = true) ∧
        ∀ c ∈ b.body.copies, ri.allowed.any (pathCovers · c.2) = true := by
    intro b hb
    obtain ⟨ri, hri, rest⟩ := patchOkFull_conforms _ _ _ _ _ hb
    exact ⟨ri, Or.inl hri, rest⟩
  have second : ∀ b : Signed, patchOkFull s.env.secondRi.toList s.env.verify (s.envFor m).tag
      (s.envFor m).encrypted b = true → ∃ ri, (ri ∈ s.env.known ∨ ri ∈ s.env.secondRi.toList) ∧
        ri.name = b.body.identity ∧
        (∀ op ∈ b.body.operations.getD [], ri.allowed.any (pathCovers · op.1) = true) ∧
        ∀ c ∈ b.body.copies, ri.allowed.any (pathCovers · c.2) = true := by
    intro b hb
    obtain ⟨ri, hri, rest⟩ := patchOkFull_conforms _ _ _ _ _ hb
    exact ⟨ri, Or.inr hri, rest⟩
  match hm : m.mods with
  | [] => simp [hm] at ha
  | [x] =>
    rw [hm] at chain ha
    simp only [chainOkFull, Bool.and_eq_true] at chain
    rw [List.mem_singleton] at ha
    subst ha
    exact first _ chain.2
  | [x, y] =>
    rw [hm] at chain ha
    simp only [chainOkFull, Bool.and_eq_true] at chain
    rcases List.mem_cons.mp ha with rfl | ha
    · exact first _ chain.1.2
    · rw [List.mem_singleton] at ha
      subst ha
      exact second _ chain.2
  | x :: y :: z :: rest =>
    rw [hm] at chain
    simp [chainOkFull] at chain

/-- An error of a Roaming Hub is accepted only with a signature of the adjacent
Roaming Hub. -/
@[req "REQ-33501-13.2.4.7-012"]
def acceptHubError (adjacent : Intermediary) (verify : String → Signed → Bool)
    (e : HubError) : Bool :=
  !e.mods.isEmpty &&
    e.mods.all fun s => s.body.identity == adjacent.name && adjacent.keys.any (verify · s)

/-- How a SEPP handles an error message of a Roaming Hub: with the signature of the adjacent
Hub, it gives up the pending request that the error answers, named by message ID and context
ID; otherwise nothing changes. -/
@[req "REQ-33501-5.9.3.2-035"]
def handleHubError (adjacent : Intermediary) (verify : String → Signed → Bool)
    (pending : List (UInt64 × Nat)) (e : HubError) : List (UInt64 × Nat) :=
  if acceptHubError adjacent verify e then pending.filter (· != e.reformattedData) else pending

/-! ## The sending SEPP (clauses 13.2.4.1 and 13.2.4.8) -/

def restoreFqdn (delimiter : Char) (ownDomain : String) (m : HttpMessage) : HttpMessage :=
  { m with pseudoHeaders := m.pseudoHeaders.map fun a =>
      if a.path == ":authority" then
        { a with value := originalFqdn delimiter ownDomain a.value }
      else a }

structure SendingSepp where
  aead : Aead
  sessionKey : List UInt8
  enc : String
  domain : String
  /-- Stands for the periods in the label of a telescopic FQDN. -/
  delimiter : Char
  params : N32fParameters
  /-- The SEPP of the other PLMN, used when no RI is authorized. -/
  peer : String

/-- The blocks the sending SEPP protects for a request. -/
def SendingSepp.blocks (s : SendingSepp) (m : HttpMessage) : Reformatted :=
  reformat (closeSensitive (restoreFqdn s.delimiter s.domain m).attributes)

/-- The sending SEPP restores the original FQDN, reformats the request and
applies JWE before anything leaves on N32-f. -/
@[req "REQ-33501-13.2.4.1-004"]
def seppSend (s : SendingSepp) (ids : SeppSender) (iv : List UInt8) (m : HttpMessage) :
    Option (N32fMessage × SeppSender) :=
  (newMessageId ids).map fun x =>
    let md := requestMetadata x.1 s.params
    ({ method := "POST"
       nextHop := md.authorizedIpxId.getD s.peer
       jwe := jweSeal s.aead s.sessionKey s.enc iv md (s.blocks m) }, x.2)

/-- Every attribute of a request is integrity protected: its path and value come back from the
block that the JWE takes as additional authenticated data together with the block that it
encrypts, and the authentication tag covers both. -/
@[req "REQ-33501-5.9.3.3-001"]
theorem all_attributes_authenticated (s : SendingSepp) (md : Metadata) (iv : List UInt8)
    (m : HttpMessage) :
    let j := jweSeal s.aead s.sessionKey s.enc iv md (s.blocks m)
    restore ⟨j.aad.clear, (s.blocks m).ciphered⟩ =
        (restoreFqdn s.delimiter s.domain m).attributes.map (fun a => (a.path, a.value)) ∧
      (j.ciphertext, j.tag) = s.aead.encrypt s.sessionKey iv j.aad (s.blocks m).ciphered := by
  refine ⟨?_, rfl⟩
  show restore (reformat (closeSensitive (restoreFqdn s.delimiter s.domain m).attributes)) = _
  rw [restore_reformat]
  simp [closeSensitive]

/-- The protected blocks and the metadata (context ID, message ID, next hop) are
one JWE object. -/
@[req "REQ-33501-13.2.4.8-008"]
theorem seppSend_protects (s : SendingSepp) (ids ids' : SeppSender) (iv : List UInt8)
    (m : HttpMessage) (w : N32fMessage) (h : seppSend s ids iv m = some (w, ids')) :
    ∃ i, w.jwe = jweSeal s.aead s.sessionKey s.enc iv (requestMetadata i s.params) (s.blocks m) := by
  simp only [seppSend, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, _, rfl, _⟩ := h
  exact ⟨x.1, rfl⟩

/-- The sending SEPP makes a block that is only integrity protected and a block that is also
encrypted from the message, and protects both. -/
@[req "REQ-33501-13.2.4.8-002"]
theorem sent_message_protects_integrity_and_encrypted_blocks (s : SendingSepp)
    (ids ids' : SeppSender) (iv : List UInt8) (m : HttpMessage) (w : N32fMessage)
    (h : seppSend s ids iv m = some (w, ids')) :
    w.jwe.aad.clear =
        (reformat (closeSensitive (restoreFqdn s.delimiter s.domain m).attributes)).clear ∧
      (w.jwe.ciphertext, w.jwe.tag) = s.aead.encrypt s.sessionKey iv w.jwe.aad
        (reformat (closeSensitive (restoreFqdn s.delimiter s.domain m).attributes)).ciphered := by
  simp only [seppSend, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, _, rfl, _⟩ := h
  exact ⟨rfl, rfl⟩

/-- The JWE object is the body of a new HTTP/2 POST request, sent towards the
first RI (the peer SEPP when there is none). -/
@[req "REQ-33501-13.2.4.8-010"]
theorem seppSend_post (s : SendingSepp) (ids ids' : SeppSender) (iv : List UInt8)
    (m : HttpMessage) (w : N32fMessage) (h : seppSend s ids iv m = some (w, ids')) :
    w.method = "POST" ∧ w.mods = [] ∧ w.nextHop = (authorizedIpx s.params).getD s.peer := by
  simp only [seppSend, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, _, rfl, _⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- What leaves on N32-f seals the reformatting of the message in which the original FQDN of the
receiving NF has been put back in place of the telescopic one. -/
@[req "REQ-33501-13.2.4.1-002" "REQ-33501-13.2.4.1-003"]
theorem sent_jwe_seals_reformatted_original_message (s : SendingSepp) (ids ids' : SeppSender)
    (iv : List UInt8) (m : HttpMessage) (w : N32fMessage)
    (h : seppSend s ids iv m = some (w, ids')) :
    ∃ messageId, w.jwe =
      jweSeal s.aead s.sessionKey s.enc iv (requestMetadata messageId s.params)
        (reformat (closeSensitive (restoreFqdn s.delimiter s.domain m).attributes)) := by
  simp only [seppSend, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, _, rfl, _⟩ := h
  exact ⟨x.1, rfl⟩

/-- The JWE object is the body of an HTTP/2 POST request, sent towards the first RI or, without
one, the SEPP of the other PLMN. -/
@[req "REQ-33501-13.2.4.1-005"]
theorem jwe_object_is_sent_as_post_body (s : SendingSepp) (ids ids' : SeppSender)
    (iv : List UInt8) (m : HttpMessage) (w : N32fMessage)
    (h : seppSend s ids iv m = some (w, ids')) :
    ∃ messageId,
      w.jwe = jweSeal s.aead s.sessionKey s.enc iv (requestMetadata messageId s.params)
        (s.blocks m) ∧
      w.method = "POST" ∧ w.nextHop = (authorizedIpx s.params).getD s.peer := by
  simp only [seppSend, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, _, rfl, _⟩ := h
  exact ⟨x.1, rfl, rfl, rfl⟩

/-- The SEPP to SEPP HTTP/2 message on N32-f: its payload body is the JWE object. -/
structure N32fHttpRequest where
  method : String
  target : String
  body : List (String × String)
  deriving DecidableEq, Repr

/-- The JWE object, serialized, becomes the payload body of the HTTP message sent to the
next hop. -/
@[req "REQ-33501-13.2.4.4.0-006" "REQ-33501-13.2.4.8-009"]
def n32fHttpRequest (base64url : List UInt8 → String) (header : String → String → List UInt8)
    (aadBytes : IntegrityProtected → List UInt8) (cipherBytes : List String → List UInt8)
    (w : N32fMessage) : N32fHttpRequest :=
  ⟨w.method, w.nextHop, flattenedJwe base64url header aadBytes cipherBytes w.jwe⟩

/-- The sending SEPP generates the message ID, not used before, and puts it in
the request. -/
@[req "REQ-33501-13.2.4.3.1.2-003"]
theorem seppSend_message_id (s : SendingSepp) (ids ids' : SeppSender) (iv : List UInt8)
    (m : HttpMessage) (w : N32fMessage) (h : seppSend s ids iv m = some (w, ids')) :
    w.jwe.aad.metadata.messageId ∉ ids.used ∧ w.jwe.aad.metadata.messageId ∈ ids'.used := by
  simp only [seppSend, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, hx, rfl, rfl⟩ := h
  exact newMessageId_unique ids x.2 x.1 hx

/-- The metadata block holds the N32-f context ID, a message ID that the SEPP generates for the
transaction, and the identity of the next hop. -/
@[req "REQ-33501-13.2.4.8-007"]
theorem sent_metadata_has_context_message_and_next_hop (s : SendingSepp)
    (ids ids' : SeppSender) (iv : List UInt8) (m : HttpMessage) (w : N32fMessage)
    (h : seppSend s ids iv m = some (w, ids')) :
    w.jwe.aad.metadata.contextId = s.params.contextId ∧
      w.jwe.aad.metadata.messageId ∉ ids.used ∧
      w.jwe.aad.metadata.authorizedIpxId = authorizedIpx s.params := by
  refine ⟨?_, (seppSend_message_id s ids ids' iv m w h).1, ?_⟩ <;>
  · simp only [seppSend, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, _, rfl, _⟩ := h
    rfl

/-- What leaves the sending SEPP on N32-f is sealed with the session key of the
two SEPPs, and no value it encrypts is also in the clear. -/
@[req "REQ-33501-5.9.3.2-004"]
theorem seppSend_confidential (s : SendingSepp) (ids ids' : SeppSender) (iv : List UInt8)
    (m : HttpMessage) (w : N32fMessage) (h : seppSend s ids iv m = some (w, ids')) :
    (∃ md, w.jwe = jweSeal s.aead s.sessionKey s.enc iv md (s.blocks m)) ∧
      ∀ p v, (p, Sum.inl v) ∈ (s.blocks m).clear → v ∉ (s.blocks m).ciphered := by
  obtain ⟨i, hi⟩ := seppSend_protects s ids ids' iv m w h
  exact ⟨⟨_, hi⟩, fun p v hc => no_clear_copy _ p v hc⟩

/-- Sent and received with no RI change, a request arrives as the sending SEPP
reformatted it, every value restored. -/
theorem send_receive (s : SendingSepp) (r : ReceivingSepp) (ids ids' : SeppSender)
    (iv : List UInt8) (m : HttpMessage) (w : N32fMessage)
    (h : seppSend s ids iv m = some (w, ids')) (ha : r.aead = s.aead)
    (hk : r.contexts.lookup s.params.contextId = some s.sessionKey) (hp : ∀ c, r.plausible c = true) :
    ∃ o, pSeppReceive r w = some o ∧
      o.request = (closeSensitive (restoreFqdn s.delimiter s.domain m).attributes).map
        fun a => (a.path, a.value) := by
  simp only [seppSend, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, _, rfl, _⟩ := h
  have hrefs : ∀ c : List (String × (String ⊕ Nat)), encRefsInPlace c c = true := by
    intro c
    unfold encRefsInPlace
    rw [List.all_eq_true]
    rintro ⟨p, v⟩ hx
    cases v <;> simp [hx]
  have hr := restore_reformat (closeSensitive (restoreFqdn s.delimiter s.domain m).attributes)
  simp [pSeppReceive, ha, hk, jweSeal, requestMetadata, s.aead.decrypt_encrypt, currentClear, chainOkFull, hrefs, hp,
    SendingSepp.blocks, hr]

/-- Encryption of the IEs is end to end between the two SEPPs: the sending SEPP encrypts them
with the session key it shares with the receiving SEPP, no RI on the route changes the
ciphertext, and with that key the receiving SEPP recovers exactly those IEs. -/
@[req "REQ-33501-13.2.4.1-013" "REQ-33501-5.9.3.1-003"]
theorem encryption_end_to_end (jws : Jws) (route : List RiAgent) (s : SendingSepp)
    (r : ReceivingSepp) (ids ids' : SeppSender) (iv : List UInt8) (m : HttpMessage)
    (w : N32fMessage) (h : seppSend s ids iv m = some (w, ids')) (ha : r.aead = s.aead) :
    let j := (relay jws route w).jwe
    (j.ciphertext, j.tag) = s.aead.encrypt s.sessionKey iv j.aad (s.blocks m).ciphered ∧
      r.aead.decrypt s.sessionKey j.iv j.aad j.ciphertext j.tag = some (s.blocks m).ciphered := by
  obtain ⟨i, hw⟩ := seppSend_protects s ids ids' iv m w h
  simp only [(relay_keeps_jwe jws route w).1, hw, ha]
  exact ⟨rfl, s.aead.decrypt_encrypt _ _ _ _⟩

/-- The session keys of a context come from the exported N32-f master key. -/
def n32fSessionKey (exporter : String → List UInt8 → Nat → List UInt8)
    (hkdfExpand : List UInt8 → List UInt8 → Nat → List UInt8) (contextId : List UInt8)
    (clientIsN32cInitiator request : Bool) (len : Nat) : List UInt8 :=
  n32Kdf hkdfExpand (n32MasterKey exporter) contextId
    (n32fLabel clientIsN32cInitiator request false) len

/-- To secure the messages of an N32-f connection the SEPP sets up, from the exported master
key, the two pairs of session keys and the two pairs of IV salts: one entry per label, with
keys of `keyLength` octets and salts of 8 octets. -/
@[req "REQ-33501-5.9.3.2-007" "REQ-33501-13.2.2.2-019"]
def n32fKeyMaterial (exporter : String → List UInt8 → Nat → List UInt8)
    (hkdfExpand : List UInt8 → List UInt8 → Nat → List UInt8) (contextId : List UInt8)
    (keyLength : Nat) : List (String × List UInt8) :=
  [true, false].flatMap fun client =>
    [true, false].flatMap fun request =>
      [false, true].map fun salt =>
        (n32fLabel client request salt,
          n32Kdf hkdfExpand (n32MasterKey exporter) contextId (n32fLabel client request salt)
            (if salt then 8 else keyLength))

#guard (n32fKeyMaterial (fun _ _ _ => []) (fun _ _ _ => []) [] 32).length == 8

/-- The error message for failed N32-f messages carries the message IDs read
from their metadata. -/
@[req "REQ-33501-13.2.2.3-005"]
def n32fErrorMessage {ε : Type} (causeOf : ε → String) (e : ε) (failed : List N32fMessage) :
    N32Error := errorMessage causeOf e (failed.map (·.jwe.aad.metadata.messageId))

/-! ### A run through one RI -/

private def toyAead : Aead where
  encrypt k _ _ p := (p, k)
  decrypt k _ _ c t := if t == k then some c else none
  decrypt_encrypt k iv a p := by simp

private def toyJws : Jws where
  publicKey sk := sk
  sign sk _ := utf8 sk
  verify pk s := s.signature == utf8 pk
  verify_sign sk m := by simp

private def toyRequest : HttpMessage :=
  { pseudoHeaders := [⟨":authority", "nrf-home.sepp.visited", false⟩]
    headers := [⟨"/x-user", "supi-1", false⟩]
    payload := [⟨"/supi", "supi-1", true⟩, ⟨"/priority", "1", false⟩] }

private def toyRun (ri : RiAgent) : Option (List (String × String)) :=
  let sender : SendingSepp :=
    ⟨toyAead, [1], "A128GCM", "sepp.visited", '-', ⟨7, ["cipx"]⟩, "psepp"⟩
  let receiver : ReceivingSepp :=
    { aead := toyAead, contexts := [(7, [1])], contextPlmn := "00101"
      env := { known := [⟨"cipx", ["k"], ["/priority", "/x-user"]⟩], verify := toyJws.verify
               tag := [], encrypted := [], authorizedIpx := "" } }
  (seppSend sender {} [0] toyRequest).bind fun x =>
    (pSeppReceive receiver (relay toyJws [ri] x.1)).map (·.request)

/-- The authorized RI changes a permitted element: accepted, and the SUPI that
also appeared in a header was encrypted there too. -/
private def honestRi : RiAgent := ⟨"cipx", "k", "psepp", fun _ => [("/priority", "2")]⟩

#guard toyRun honestRi ==
  some [(":authority", "nrf.home"), ("/x-user", "supi-1"), ("/supi", "supi-1"),
    ("/priority", "2")]

/-- A change to the encrypted IE, or an RI that is not the authorized one, is
refused. -/
private def rewritingRi : RiAgent := ⟨"cipx", "k", "psepp", fun _ => [("/supi", "supi-2")]⟩
private def otherRi : RiAgent := ⟨"pipx", "k", "psepp", fun _ => []⟩

#guard toyRun rewritingRi == none
#guard toyRun otherRi == none
-- A reference copied to another path is detected.
#guard !encRefsInPlace [("/supi", .inr 0)] [("/supi", .inr 0), ("/priority", .inr 0)]

end FiveGLean.TS33501
