/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.N32f

/-!
# TS 33.501 clause 5.9.3.3: protection of attributes on N32-f

Integrity protection applies to all attributes; confidentiality applies to the data types of
the SEPP's Data-type Encryption Policy and, irrespective of that policy, to authentication
vectors, cryptographic material, location data, the content of SMS over SBI and
authorization tokens. SUPI is only "should" and is left to the policy.
-/

namespace FiveGLean.TS33501

/-- Data types protected whatever the policy says. -/
def alwaysConfidential : List DataType :=
  [.authenticationVector, .cryptographicMaterial, .location, .smsContent, .authorizationToken]

/-- The policy as enforced: the configured types plus the fixed list. -/
def effectiveEncrypt (p : EncryptionPolicy) : List DataType := alwaysConfidential ++ p.encrypt

/-- IEs of one API that must be encrypted under the enforced policy. -/
def mustEncryptEff (p : EncryptionPolicy) (m : PlacementMapping) : List String :=
  mustEncrypt { p with encrypt := effectiveEncrypt p } m

/-- No configured policy can remove a type of the fixed list. -/
theorem policy_cannot_drop_mandatory (p : EncryptionPolicy) (t : DataType)
    (h : t ∈ alwaysConfidential) : t ∈ effectiveEncrypt p := by
  simp [effectiveEncrypt, h]

/-- A policy that lists more data types never encrypts fewer IEs. -/
theorem effective_monotone (p q : EncryptionPolicy) (m : PlacementMapping)
    (h : ∀ t ∈ p.encrypt, t ∈ q.encrypt) (ie : String) (hie : ie ∈ mustEncryptEff p m) :
    ie ∈ mustEncryptEff q m := by
  unfold mustEncryptEff mustEncrypt effectiveEncrypt at *
  simp only [List.mem_map, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hie ⊢
  obtain ⟨x, ⟨hx, hc⟩, rfl⟩ := hie
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  rcases List.mem_append.mp hc with h1 | h1
  · exact List.mem_append.mpr (Or.inl h1)
  · exact List.mem_append.mpr (Or.inr (h x.2 h1))

/-- The IEs that hold one of the listed data types are to be encrypted under every Data-type
Encryption Policy. -/
theorem listed_types_always_encrypted (p : EncryptionPolicy) (m : PlacementMapping)
    (ie : String) (t : DataType) (ht : t ∈ alwaysConfidential)
    (hie : (ie, t) ∈ m.ies) : ie ∈ mustEncryptEff p m := by
  have listed : t ∈ effectiveEncrypt p := policy_cannot_drop_mandatory p t ht
  unfold mustEncryptEff mustEncrypt
  simp only [List.mem_map, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨(ie, t), ⟨hie, listed⟩, rfl⟩

/-- The IEs that hold an authentication vector are encrypted under every policy. -/
theorem auth_vector_always_encrypted (p : EncryptionPolicy) (m : PlacementMapping)
    (ie : String) (hie : (ie, DataType.authenticationVector) ∈ m.ies) :
    ie ∈ mustEncryptEff p m := by
  unfold mustEncryptEff mustEncrypt effectiveEncrypt alwaysConfidential
  simp only [List.mem_map, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨(ie, DataType.authenticationVector), ⟨hie, by simp⟩, rfl⟩

/-- Mark each attribute as sensitive when its path is to be encrypted. -/
def classify (p : EncryptionPolicy) (m : PlacementMapping) (raw : List (String × String)) :
    List Attribute :=
  raw.map fun x => ⟨x.1, x.2, (mustEncryptEff p m).contains x.1⟩

/-- To protect a message on N32-f the SEPP applies both policies of the suite: the encryption
policy decides which values go into the block to encrypt, and the modification policy which
IEs a Roaming Intermediary may modify. -/
@[req "REQ-33501-13.2.3.1-002"]
def seppApplyPolicies (s : ProtectionSuite) (m : PlacementMapping)
    (raw : List (String × String)) : Reformatted × List String :=
  (reformat (classify s.encryption m raw),
    (raw.map (·.1)).filter fun ie =>
      s.modification.any fun p => modificationAllowed p (mustEncryptEff s.encryption m) ie)

/-- Every attribute is integrity protected: the cleartext block, which is the
authenticated data of the JWE, has one entry for each attribute. -/
theorem reformat_clear_length (attrs : List Attribute) :
    (reformat attrs).clear.length = attrs.length := by
  have h : ∀ (acc : Reformatted), (attrs.foldl reformatStep acc).clear.length =
      acc.clear.length + attrs.length := by
    induction attrs with
    | nil => simp
    | cons a t ih =>
      intro acc
      rw [List.foldl_cons, ih]
      cases hs : a.sensitive <;> simp [reformatStep, hs] <;> omega
  simpa [reformat] using h ⟨[], []⟩

/-- The value of every attribute whose path must be encrypted ends up in the
ciphered block. -/
theorem must_encrypt_ends_up_ciphered (p : EncryptionPolicy) (m : PlacementMapping)
    (raw : List (String × String)) (x : String × String) (hx : x ∈ raw)
    (hs : (mustEncryptEff p m).contains x.1 = true) :
    x.2 ∈ (reformat (classify p m raw)).ciphered := by
  rw [ciphered_are_the_sensitive]
  refine List.mem_map.mpr ⟨⟨x.1, x.2, true⟩, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, ?_⟩, rfl⟩, rfl⟩
  show Attribute.mk x.1 x.2 ((mustEncryptEff p m).contains x.1) = Attribute.mk x.1 x.2 true
  rw [hs]

/-! ## What the sending SEPP puts on N32-f -/

/-- The attribute, marked as to be encrypted when the enforced policy lists its path. -/
def markByPolicy (p : EncryptionPolicy) (m : PlacementMapping) (a : Attribute) : Attribute :=
  { a with sensitive := a.sensitive || (mustEncryptEff p m).contains a.path }

/-- The request with every attribute marked that the enforced policy lists. -/
def underPolicy (p : EncryptionPolicy) (m : PlacementMapping) (msg : HttpMessage) :
    HttpMessage :=
  ⟨msg.pseudoHeaders.map (markByPolicy p m), msg.headers.map (markByPolicy p m),
    msg.payload.map (markByPolicy p m)⟩

/-- The sending SEPP applies its Data-type Encryption Policy and the fixed list before it
protects and sends the request. -/
def seppSendUnderPolicy (s : SendingSepp) (p : EncryptionPolicy) (m : PlacementMapping)
    (ids : SeppSender) (iv : List UInt8) (msg : HttpMessage) :
    Option (N32fMessage × SeppSender) :=
  seppSend s ids iv (underPolicy p m msg)

private theorem restoreFqdn_underPolicy (d : Char) (dom : String) (p : EncryptionPolicy)
    (m : PlacementMapping) (msg : HttpMessage) :
    (restoreFqdn d dom (underPolicy p m msg)).attributes =
      (restoreFqdn d dom msg).attributes.map (markByPolicy p m) := by
  simp only [restoreFqdn, underPolicy, HttpMessage.attributes, List.map_append, List.map_map]
  congr 2
  refine List.map_congr_left fun a _ => ?_
  by_cases h : a.path == ":authority" <;> simp [Function.comp, markByPolicy, h]

private theorem clear_entry_not_sensitive (attrs : List Attribute) (acc : Reformatted)
    (path v : String) (h : (path, Sum.inl v) ∈ (attrs.foldl reformatStep acc).clear) :
    (path, Sum.inl v) ∈ acc.clear ∨ ∃ a ∈ attrs, a.sensitive = false ∧ a.path = path := by
  induction attrs generalizing acc with
  | nil => exact .inl h
  | cons a t ih =>
    rcases ih (reformatStep acc a) h with h1 | ⟨b, hb, hs, hp⟩
    · cases hs : a.sensitive
      · simp only [reformatStep, hs, Bool.false_eq_true, ite_false, List.mem_append,
          List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq] at h1
        rcases h1 with h1 | ⟨hp, _⟩
        · exact .inl h1
        · exact .inr ⟨a, List.mem_cons_self, hs, hp.symm⟩
      · simp only [reformatStep, hs, ite_true, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, reduceCtorEq, and_false, or_false] at h1
        exact .inl h1
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hs, hp⟩

/-- An IE that the enforced policy lists leaves the sending SEPP with no cleartext value, and
each of its values is in the block that is encrypted. -/
theorem listed_path_sent_encrypted (s : SendingSepp) (p : EncryptionPolicy)
    (m : PlacementMapping) (ids ids' : SeppSender) (iv : List UInt8) (msg : HttpMessage)
    (w : N32fMessage) (path : String) (hl : path ∈ mustEncryptEff p m)
    (hs : seppSendUnderPolicy s p m ids iv msg = some (w, ids')) :
    (∀ v, (path, Sum.inl v) ∉ w.jwe.aad.clear) ∧
      ∀ a ∈ (restoreFqdn s.delimiter s.domain msg).attributes, a.path = path →
        a.value ∈ (s.blocks (underPolicy p m msg)).ciphered := by
  have listed : (mustEncryptEff p m).contains path = true := by simpa using hl
  obtain ⟨i, hj⟩ := seppSend_protects s ids ids' iv (underPolicy p m msg) w hs
  have marked : ∀ b ∈ closeSensitive
      (restoreFqdn s.delimiter s.domain (underPolicy p m msg)).attributes,
      b.path = path → b.sensitive = true := by
    intro b hb hp
    rw [restoreFqdn_underPolicy] at hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    have : a.path = path := hp
    simp [markByPolicy, this, hl]
  refine ⟨fun v hv => ?_, fun a ha hp => ?_⟩
  · rw [hj] at hv
    change (path, Sum.inl v) ∈ (reformat (closeSensitive
      (restoreFqdn s.delimiter s.domain (underPolicy p m msg)).attributes)).clear at hv
    rcases clear_entry_not_sensitive _ _ _ _ hv with h0 | ⟨b, hb, hbs, hbp⟩
    · simp at h0
    · rw [marked b hb hbp] at hbs
      exact Bool.noConfusion hbs
  · unfold SendingSepp.blocks
    rw [ciphered_are_the_sensitive, restoreFqdn_underPolicy]
    refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨markByPolicy p m a, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩, ?_⟩, rfl⟩
    simp [markByPolicy, hp, hl]

/-- Every IE of a data type that the SEPP's Data-type Encryption Policy specifies is sent with
confidentiality protection. -/
@[req "REQ-33501-5.9.3.3-002"]
theorem policy_types_sent_encrypted (s : SendingSepp) (p : EncryptionPolicy)
    (m : PlacementMapping) (ids ids' : SeppSender) (iv : List UInt8) (msg : HttpMessage)
    (w : N32fMessage) (ie : String) (t : DataType) (ht : t ∈ p.encrypt) (hie : (ie, t) ∈ m.ies)
    (hs : seppSendUnderPolicy s p m ids iv msg = some (w, ids')) :
    (∀ v, (ie, Sum.inl v) ∉ w.jwe.aad.clear) ∧
      ∀ a ∈ (restoreFqdn s.delimiter s.domain msg).attributes, a.path = ie →
        a.value ∈ (s.blocks (underPolicy p m msg)).ciphered := by
  refine listed_path_sent_encrypted s p m ids ids' iv msg w ie ?_ hs
  unfold mustEncryptEff mustEncrypt effectiveEncrypt
  simp only [List.mem_map, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨(ie, t), ⟨hie, List.mem_append.mpr (.inr ht)⟩, rfl⟩

/-- Irrespective of the policy, no IE of the fixed list is sent in the clear. -/
@[req "REQ-33501-5.9.3.3-003"]
theorem fixed_list_sent_encrypted (s : SendingSepp) (p : EncryptionPolicy)
    (m : PlacementMapping) (ids ids' : SeppSender) (iv : List UInt8) (msg : HttpMessage)
    (w : N32fMessage) (ie : String) (t : DataType) (ht : t ∈ alwaysConfidential)
    (hie : (ie, t) ∈ m.ies)
    (hs : seppSendUnderPolicy s p m ids iv msg = some (w, ids')) :
    (∀ v, (ie, Sum.inl v) ∉ w.jwe.aad.clear) ∧
      ∀ a ∈ (restoreFqdn s.delimiter s.domain msg).attributes, a.path = ie →
        a.value ∈ (s.blocks (underPolicy p m msg)).ciphered :=
  listed_path_sent_encrypted s p m ids ids' iv msg w ie
    (listed_types_always_encrypted p m ie t ht hie) hs

/-- Authentication vectors, cryptographic material, location data and the content of SMS are
not sent in the clear, whatever the policy says. -/
@[req "REQ-33501-5.9.3.3-004" "REQ-33501-5.9.3.3-005" "REQ-33501-5.9.3.3-006"
  "REQ-33501-5.9.3.3-007"]
theorem vectors_keys_location_sms_sent_encrypted (s : SendingSepp) (p : EncryptionPolicy)
    (m : PlacementMapping) (ids ids' : SeppSender) (iv : List UInt8) (msg : HttpMessage)
    (w : N32fMessage) (ie : String) (t : DataType)
    (ht : t ∈ [DataType.authenticationVector, .cryptographicMaterial, .location, .smsContent])
    (hie : (ie, t) ∈ m.ies)
    (hs : seppSendUnderPolicy s p m ids iv msg = some (w, ids')) :
    (∀ v, (ie, Sum.inl v) ∉ w.jwe.aad.clear) ∧
      ∀ a ∈ (restoreFqdn s.delimiter s.domain msg).attributes, a.path = ie →
        a.value ∈ (s.blocks (underPolicy p m msg)).ciphered := by
  refine fixed_list_sent_encrypted s p m ids ids' iv msg w ie t ?_ hie hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp [alwaysConfidential]

/-- Authorization tokens are not sent in the clear, whatever the policy says. -/
@[req "REQ-33501-5.9.3.3-008"]
theorem authorization_token_sent_encrypted (s : SendingSepp) (p : EncryptionPolicy)
    (m : PlacementMapping) (ids ids' : SeppSender) (iv : List UInt8) (msg : HttpMessage)
    (w : N32fMessage) (ie : String) (hie : (ie, DataType.authorizationToken) ∈ m.ies)
    (hs : seppSendUnderPolicy s p m ids iv msg = some (w, ids')) :
    (∀ v, (ie, Sum.inl v) ∉ w.jwe.aad.clear) ∧
      ∀ a ∈ (restoreFqdn s.delimiter s.domain msg).attributes, a.path = ie →
        a.value ∈ (s.blocks (underPolicy p m msg)).ciphered :=
  fixed_list_sent_encrypted s p m ids ids' iv msg w ie .authorizationToken
    (by simp [alwaysConfidential]) hie hs

end FiveGLean.TS33501
