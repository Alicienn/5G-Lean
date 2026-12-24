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
@[req "REQ-33501-5.9.3.3-003" "REQ-33501-5.9.3.3-008"]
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

/-- The IEs that hold an authentication vector, cryptographic material, location data or the
content of an SMS are encrypted under every Data-type Encryption Policy. -/
@[req "REQ-33501-5.9.3.3-004" "REQ-33501-5.9.3.3-005" "REQ-33501-5.9.3.3-006"
  "REQ-33501-5.9.3.3-007"]
theorem listed_types_always_encrypted (p : EncryptionPolicy) (m : PlacementMapping)
    (ie : String) (t : DataType)
    (ht : t ∈ [DataType.authenticationVector, .cryptographicMaterial, .location, .smsContent])
    (hie : (ie, t) ∈ m.ies) : ie ∈ mustEncryptEff p m := by
  have listed : t ∈ effectiveEncrypt p := by
    refine policy_cannot_drop_mandatory p t ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [alwaysConfidential]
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
@[req "REQ-33501-5.9.3.3-002"]
theorem must_encrypt_ends_up_ciphered (p : EncryptionPolicy) (m : PlacementMapping)
    (raw : List (String × String)) (x : String × String) (hx : x ∈ raw)
    (hs : (mustEncryptEff p m).contains x.1 = true) :
    x.2 ∈ (reformat (classify p m raw)).ciphered := by
  rw [ciphered_are_the_sensitive]
  refine List.mem_map.mpr ⟨⟨x.1, x.2, true⟩, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, ?_⟩, rfl⟩, rfl⟩
  show Attribute.mk x.1 x.2 ((mustEncryptEff p m).contains x.1) = Attribute.mk x.1 x.2 true
  rw [hs]

end FiveGLean.TS33501
