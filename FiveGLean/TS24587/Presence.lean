/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.Authentication
import FiveGLean.TS24587.Keepalive
import FiveGLean.TS24587.Rekeying

/-!
# TS 24.587 clause 7.3: when a conditional IE is present

Each theorem states the presence condition of an IE of clause 7.3 for the function that builds
the message.
-/

namespace FiveGLean.TS24587.Link

/-! ## DIRECT LINK KEEPALIVE REQUEST (clause 7.3.8) -/

/-- The sender's maximum inactivity period may be included: the request carries what the UE
chose. -/
@[req "REQ-24587-7.3.8.2-001"]
theorem keepalive_inactivity_optional (s s' : Keepalive) (m : Option Nat) (t : KeepaliveTrigger)
    (r : KeepaliveRequest) (h : startKeepalive s m t = some (s', r)) : r.maxInactivity = m := by
  unfold startKeepalive at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rfl
  · simp at h

/-! ## DIRECT LINK SECURITY MODE COMMAND (clause 7.3.13) -/

@[req "REQ-24587-7.3.13.2-001" "REQ-24587-7.3.13.3-001"]
theorem command_session_material (c : SmContext) :
    ((buildCommand c).nonce2.isSome = true ↔ c.algorithms.integrity ≠ 0) ∧
    ((buildCommand c).lsbSessId.isSome = true ↔ c.algorithms.integrity ≠ 0) :=
  ⟨(command_carries c).2.2.2, command_has_lsb c⟩

@[req "REQ-24587-7.3.13.4-001" "REQ-24587-7.3.13.5-001"]
theorem command_key_material (c : SmContext) :
    ((buildCommand c).keyContainer = true ↔
      c.msbKnrpId.isSome = true ∧ c.containerNeeded = true) ∧
    (buildCommand c).msbKnrpId = c.msbKnrpId := by
  simp [buildCommand]

/-- The policy of the establishment request is echoed, against bidding down. -/
@[req "REQ-24587-7.3.13.6-001"]
theorem command_policy_present (c : SmContext) :
    (buildCommand c).policy.isSome = true ↔ c.establishment = true := by
  cases h : c.establishment <;> simp [buildCommand, h]

/-! ## DIRECT LINK SECURITY MODE COMPLETE (clause 7.3.14) -/

@[req "REQ-24587-7.3.14.2-001" "REQ-24587-7.3.14.3-001"]
theorem complete_ip_ies (t : SmTarget) (m : SmCommand) (i : SmCompleteInputs) :
    ((buildComplete t m i).ipConfig.isSome = true ↔
      i.ipData = true ∧ t.duringEstablishment = true) ∧
    ((buildComplete t m i).linkLocal.isSome = true ↔
      i.ipData = true ∧ t.duringEstablishment = true ∧ i.ipv6Router = false) := by
  cases h₁ : t.duringEstablishment <;> cases h₂ : i.ipData <;> cases h₃ : i.ipv6Router <;>
    simp [buildComplete, h₁, h₂, h₃]

@[req "REQ-24587-7.3.14.4-001"]
theorem complete_lsb_knrp (t : SmTarget) (m : SmCommand) (i : SmCompleteInputs)
    (k : BitVec 16) (hf : freshMsb t.usedKnrpLsbs = some k) :
    (buildComplete t m i).lsbKnrpId.isSome = true ↔ m.msbKnrpId.isSome = true := by
  cases h : m.msbKnrpId <;> simp [buildComplete, h, hf]

/-! ## DIRECT LINK REKEYING REQUEST (clause 7.3.16) -/

@[req "REQ-24587-7.3.16.2-001" "REQ-24587-7.3.16.3-001" "REQ-24587-7.3.16.4-001"
  "REQ-24587-7.3.16.5-001"]
theorem rekey_ies (s : RekeyState) (c n m : Nat) (k : Bool) :
    ((buildRekeyRequest s c n m k).keyContainer = true ↔ s.nullIntegrity = false) ∧
    ((buildRekeyRequest s c n m k).nonce1.isSome = true ↔ s.nullIntegrity = false) ∧
    ((buildRekeyRequest s c n m k).msbSessId.isSome = true ↔ s.nullIntegrity = false) ∧
    ((buildRekeyRequest s c n m k).reauthentication = true ↔ k = true) := by
  cases h : s.nullIntegrity <;> simp [buildRekeyRequest, h]

/-! ## DIRECT LINK AUTHENTICATION FAILURE (clause 7.3.24) -/

/-- The container is included when the upper layers provide one. -/
@[req "REQ-24587-7.3.24.2-001"]
theorem failure_container (s : AuthInitiator) (c : Option (List UInt8)) :
    (onBadResponse s c).2.keyContainer = c := rfl

end FiveGLean.TS24587.Link
