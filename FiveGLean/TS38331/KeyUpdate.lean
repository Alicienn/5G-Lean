/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.7: AS security key update

The UE actions that renew the AS keys during a reconfiguration: the secondary
key from `sk-Counter` (EN-DC, NGEN-DC, NR-DC, NE-DC), `KgNB` from
`masterKeyUpdate` (vertical derivation from `KAMF`, or from the current `KgNB`
or the Next Hop with `nextHopChainingCount`), and the LTM cell switch case. Key
derivation functions belong to TS 33.501 (`FiveGLean.TS33501`); here a step
says which key is derived from what, and the order of the steps.
-/

namespace FiveGLean.TS38331.KeyUpdate

open FiveGLean.Spec

/-- The keys that protect the access stratum, under one master or secondary
key. -/
inductive AsKey where
  | rrcEnc
  | upEnc
  | rrcInt
  | upInt
  deriving Repr, DecidableEq

/-- Which ciphering and integrity algorithms the AS keys are bound to. -/
inductive Algorithms where
  /-- The algorithms of `securityAlgorithmConfig` in `SecurityConfig`. -/
  | signalled
  | current
  /-- The algorithms of the `RadioBearerConfig` for the secondary key. -/
  | ofRadioBearerConfig
  deriving Repr, DecidableEq

/-- Instructions of the key update. -/
inductive Action where
  | forwardNasContainer
  | updateSKgNBFromKeNB (skCounter : Nat)
  | updateSecondaryKey (skCounter : Nat)
  | deriveKgNBFromKamf
  | deriveKgNBFromKgNBOrNh (ncc : Nat)
  | storeNcc (ncc : Nat)
  | derive (key : AsKey) (algorithms : Algorithms)
  deriving Repr, DecidableEq

/-- What started the key update. -/
inductive Trigger where
  /-- The UE is connected to E-UTRA/EPC or E-UTRA/5GC and receives
  `sk-Counter`. -/
  | eutraSkCounter (skCounter : Nat)
  | masterKeyUpdate (nasContainer keySetChange : Bool) (ncc : Nat) (algorithmsSignalled : Bool)
  /-- An LTM cell switch that updates the master key with the NCC of lower
  layers. -/
  | ltmSwitch (ncc : Nat)
  /-- `sk-Counter` received in NE-DC, NR-DC or with SN terminated bearers, or
  an sk-Counter selected for conditional or LTM procedures. -/
  | skCounter (value : Nat)
  deriving Repr, DecidableEq

/-- The ciphering keys for RRC and user plane, bound to `a`. -/
def deriveEncryption (a : Algorithms) : List Action := [.derive .rrcEnc a, .derive .upEnc a]

/-- The integrity keys for RRC and user plane, bound to `a`. -/
def deriveIntegrity (a : Algorithms) : List Action := [.derive .rrcInt a, .derive .upInt a]

/-- EN-DC and NGEN-DC: update `S-KgNB` from `KeNB` and `sk-Counter`, then
derive the keys of the secondary node. -/
@[req "REQ-38331-5.3.5.7-002" "REQ-38331-5.3.5.7-003" "REQ-38331-5.3.5.7-004"]
def eutraUpdate (sk : Nat) : List Action :=
  .updateSKgNBFromKeNB sk ::
    (deriveEncryption .ofRadioBearerConfig ++ deriveIntegrity .ofRadioBearerConfig)

/-- `KgNB` for a master key update: from `KAMF` when `keySetChangeIndicator`
is true, otherwise from the current `KgNB` or the NH, and the NCC is stored. -/
@[req "REQ-38331-5.3.5.7-005" "REQ-38331-5.3.5.7-006" "REQ-38331-5.3.5.7-007"
  "REQ-38331-5.3.5.7-008"]
def masterRootKey (nasContainer keySetChange : Bool) (ncc : Nat) : List Action :=
  (if nasContainer then [.forwardNasContainer] else []) ++
  [if keySetChange then .deriveKgNBFromKamf else .deriveKgNBFromKgNBOrNh ncc, .storeNcc ncc]

/-- The AS keys under the new `KgNB`, with the signalled algorithms when
`securityAlgorithmConfig` is included and the current ones otherwise. -/
@[req "REQ-38331-5.3.5.7-009" "REQ-38331-5.3.5.7-010" "REQ-38331-5.3.5.7-011"
  "REQ-38331-5.3.5.7-012"]
def masterAsKeys (signalled : Bool) : List Action :=
  let a : Algorithms := if signalled then .signalled else .current
  deriveEncryption a ++ deriveIntegrity a

/-- An LTM cell switch that updates the master key: `KgNB` from the current one
or the NH with the NCC of lower layers, which replaces the stored one, and the
AS keys with the current algorithms. -/
@[req "REQ-38331-5.3.5.7-013" "REQ-38331-5.3.5.7-014" "REQ-38331-5.3.5.7-015"
  "REQ-38331-5.3.5.7-016"]
def ltmMasterUpdate (ncc : Nat) : List Action :=
  [.deriveKgNBFromKgNBOrNh ncc, .storeNcc ncc] ++ deriveEncryption .current ++
    deriveIntegrity .current

/-- The secondary key from `KgNB` and `sk-Counter`, and its keys with the
algorithms of the `RadioBearerConfig` associated with it. -/
@[req "REQ-38331-5.3.5.7-017" "REQ-38331-5.3.5.7-018" "REQ-38331-5.3.5.7-019"]
def secondaryUpdate (sk : Nat) : List Action :=
  .updateSecondaryKey sk ::
    (deriveEncryption .ofRadioBearerConfig ++ deriveIntegrity .ofRadioBearerConfig)

/-- The key update procedure (5.3.5.7). -/
def keyUpdate : Trigger → List Action
  | .eutraSkCounter sk => eutraUpdate sk
  | .masterKeyUpdate nas kamf ncc alg => masterRootKey nas kamf ncc ++ masterAsKeys alg
  | .ltmSwitch ncc => ltmMasterUpdate ncc
  | .skCounter sk => secondaryUpdate sk

/-- Every trigger renews all four AS keys. -/
theorem keyUpdate_all_keys (t : Trigger) (k : AsKey) :
    ∃ a, Action.derive k a ∈ keyUpdate t := by
  cases t with
  | eutraSkCounter sk =>
    refine ⟨.ofRadioBearerConfig, ?_⟩
    cases k <;> simp [keyUpdate, eutraUpdate, deriveEncryption, deriveIntegrity]
  | masterKeyUpdate n ks ncc alg =>
    refine ⟨if alg then .signalled else .current, ?_⟩
    cases k <;> simp [keyUpdate, masterAsKeys, deriveEncryption, deriveIntegrity]
  | ltmSwitch ncc =>
    refine ⟨.current, ?_⟩
    cases k <;> simp [keyUpdate, ltmMasterUpdate, deriveEncryption, deriveIntegrity]
  | skCounter sk =>
    refine ⟨.ofRadioBearerConfig, ?_⟩
    cases k <;> simp [keyUpdate, secondaryUpdate, deriveEncryption, deriveIntegrity]

/-- Only a master key update and an LTM master key switch change the NCC. -/
theorem storeNcc_only_master (t : Trigger) (n : Nat) (h : Action.storeNcc n ∈ keyUpdate t) :
    (∃ nas ks alg, t = .masterKeyUpdate nas ks n alg) ∨ t = .ltmSwitch n := by
  cases t with
  | eutraSkCounter sk =>
    simp [keyUpdate, eutraUpdate, deriveEncryption, deriveIntegrity] at h
  | masterKeyUpdate nas ks ncc alg =>
    cases nas <;> cases ks <;>
      simp [keyUpdate, masterRootKey, masterAsKeys, deriveEncryption, deriveIntegrity] at h <;>
      exact Or.inl ⟨_, _, _, by rw [h]⟩
  | ltmSwitch ncc =>
    simp [keyUpdate, ltmMasterUpdate, deriveEncryption, deriveIntegrity] at h
    exact Or.inr (by rw [h])
  | skCounter sk => simp [keyUpdate, secondaryUpdate, deriveEncryption, deriveIntegrity] at h

#guard keyUpdate (.masterKeyUpdate false true 2 false) ==
  [.deriveKgNBFromKamf, .storeNcc 2, .derive .rrcEnc .current, .derive .upEnc .current,
    .derive .rrcInt .current, .derive .upInt .current]

end FiveGLean.TS38331.KeyUpdate
