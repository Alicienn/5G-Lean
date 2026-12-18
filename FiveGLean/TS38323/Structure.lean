/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Conformance
import FiveGLean.TS38323.Daps
import FiveGLean.TS38323.Dsr
import FiveGLean.TS38323.HeaderComp

/-!
# TS 38.323 clause 4 and clauses 5.8, 5.9: structure of the sublayer, sidelink security

In plain words: a UE has one PDCP entity per radio bearer, and several of them at once. (The
sentences saying that the figures of the sublayer "should not restrict implementation" are
informative and are waived: `docs/TS38323-waivers.md`.) For NR sidelink the ciphering and integrity
algorithms and keys are given by upper layers (TS 24.587) and the methods are those of
TS 33.536; `slSecurity` builds the entity's security configuration from them.
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Several PDCP entities in a UE (4.2.2) -/

/-- The PDCP entities of a UE, one per radio bearer (4.2.2: "Several PDCP entities may be
defined for a UE. Each PDCP entity is carrying the data of one radio bearer"): the receiving
side of the bearer with identity `n` is the `n`:th instance. Each input addresses one entity. -/
@[req "REQ-38323-4.2.2-001"]
def ueRxEntities (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hc : HeaderCompression) (sec : SecurityConfig) (order : ExpiryOrder RxTimer) :=
  ((rxMachine cfg init dir hc sec).toMachine order).family

/-- Several entities are independent: an input for one entity leaves the others unchanged. -/
theorem ueRxEntities_independent (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hc : HeaderCompression) (sec : SecurityConfig) (order : ExpiryOrder RxTimer)
    (u : Nat → TState RxState RxTimer) (i : Nat × TInput RxInput) (n : Nat) (h : n ≠ i.1) :
    ((ueRxEntities cfg init dir hc sec order).step u i).1 n = u n :=
  Machine.family_other _ u i n h

/-! ## NR sidelink security (5.8, 5.9) -/

/-- What upper layers provide for the security of a PC5 unicast link (TS 24.587): the
algorithms, the ciphering key NRPEK and the integrity protection key NRPIK, and the logical
channel identity of the bearer. -/
structure SlSecurity where
  cipher : Option CipherAlg := none
  nrpek : Bytes := []
  integrity : Option IntegAlg := none
  nrpik : Bytes := []
  /-- LCID (1 to 19) associated with the PDCP entity. -/
  lcid : Nat
  deriving Repr

/-- The security configuration of a sidelink PDCP entity: the algorithms and keys are those
configured by upper layers (5.8, 5.9), the BEARER input is the LSB 5 bits of the LCID and the
algorithms are applied as for Uu (`cipherWith`, `macWith`, with the DIRECTION value of
TS 33.536 passed by the caller). -/
@[req "REQ-38323-5.8-004" "REQ-38323-5.9-004"]
def SlSecurity.toConfig (s : SlSecurity) (active : Bool := true) : SecurityConfig where
  cipher := s.cipher
  cipherKey := s.nrpek
  integrity := s.integrity
  integrityKey := s.nrpik
  bearer := s.lcid % 32
  active := active

/-- The sidelink entity uses exactly the algorithms and keys given by upper layers. -/
theorem SlSecurity.toConfig_upperLayers (s : SlSecurity) (a : Bool) :
    (s.toConfig a).cipher = s.cipher ∧ (s.toConfig a).cipherKey = s.nrpek ∧
    (s.toConfig a).integrity = s.integrity ∧ (s.toConfig a).integrityKey = s.nrpik :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The BEARER input of sidelink security fits in 5 bits. -/
theorem SlSecurity.bearer_lt (s : SlSecurity) (a : Bool) : (s.toConfig a).bearer < 32 :=
  Nat.mod_lt _ (by decide)

end FiveGLean.TS38323
