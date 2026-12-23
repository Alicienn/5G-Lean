/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.AlgNegotiation
import FiveGLean.TS36413.Basic

/-!
# UE security capabilities and algorithm checks (clauses 8.3.1, 8.4.2 and 9.2.1.40)

The `UE Security Capabilities` IE carries two bit strings; bit `i` (from the first) stands for
algorithm `i + 1`, the null algorithms having no bit because every UE supports them. The eNB
checks them against its configured lists with the selection rule of TS 33.401
(`FiveGLean.TS33401.enbSelect`).
-/

namespace FiveGLean.TS36413

open FiveGLean.TS33501 (AlgId UeSecurityCapabilities AlgorithmLists ChosenAlgs selectAlg
  selectAlg_none_iff)
open FiveGLean.TS33401 (enbSelect)

/-- The two bit strings of the `UE Security Capabilities` IE, kept bit for bit. -/
structure CapabilityBits where
  encryption : List Bool
  integrity : List Bool
  deriving DecidableEq, Repr

/-- The algorithms 1 to 7 whose bit is set. -/
def algorithmsOf (bits : List Bool) : List AlgId :=
  [1, 2, 3, 4, 5, 6, 7].filter fun a : AlgId => bits[a.val - 1]? == some true

/-- The algorithms the eNB considers supported: those of the IE plus the null algorithm, which
every UE supports (EEA0 and EIA0 are mandatory). -/
def supportedBy (c : CapabilityBits) : UeSecurityCapabilities :=
  { ciphering := 0 :: algorithmsOf c.encryption, integrity := 0 :: algorithmsOf c.integrity }

/-- The capabilities received from NAS signalling are forwarded and stored without
modification or truncation. -/
@[req "REQ-36413-9.2.1.40-001" "REQ-36413-9.2.1.127-001"]
def forwardCapabilities (c : CapabilityBits) : CapabilityBits := c

theorem forward_lossless (c : CapabilityBits) :
    (forwardCapabilities c).encryption = c.encryption ∧
      (forwardCapabilities c).integrity = c.integrity := ⟨rfl, rfl⟩

/-- The capabilities carry no other integrity algorithm than EIA0. -/
def eia0Only (c : CapabilityBits) : Bool := (algorithmsOf c.integrity).isEmpty

/-- What the eNB does with the received keys. -/
inductive KeyUse where
  | derive
  /-- EIA0 is taken into use and the received keys are ignored. -/
  | ignoreKeys
  deriving DecidableEq, Repr

/-- UE capabilities with only EIA0, and EIA0 allowed by the eNB configuration: EIA0 is used
and the Security Key (or Security Context) keys are ignored. -/
@[req "REQ-36413-8.3.1.2-037" "REQ-36413-8.4.2.2-034"]
def keyUse (allowed : AlgorithmLists) (c : CapabilityBits) : KeyUse :=
  if eia0Only c && allowed.integrity.contains 0 then .ignoreKeys else .derive

/-- The algorithms in use, `none` when the supported ones match no allowed encryption or no
allowed integrity algorithm, in which case the eNB rejects the procedure. -/
@[req "REQ-36413-8.3.1.4-003" "REQ-36413-8.3.1.4-004"
  "REQ-36413-8.4.2.4-004" "REQ-36413-8.4.2.4-005"]
def selectSecurity (allowed : AlgorithmLists) (c : CapabilityBits) : Option ChosenAlgs :=
  enbSelect allowed (supportedBy c)

/-- The procedure is rejected exactly when one of the two lists has no common algorithm. -/
theorem selectSecurity_none_iff (allowed : AlgorithmLists) (c : CapabilityBits) :
    selectSecurity allowed c = none ↔
      (∀ a ∈ allowed.ciphering, a ∉ (supportedBy c).ciphering) ∨
      (∀ a ∈ allowed.integrity, a ∉ (supportedBy c).integrity) := by
  rw [← selectAlg_none_iff, ← selectAlg_none_iff]
  unfold selectSecurity enbSelect FiveGLean.TS33501.chooseAlgs
  cases selectAlg allowed.ciphering (supportedBy c).ciphering <;>
    cases selectAlg allowed.integrity (supportedBy c).integrity <;> simp

/-- An eNB that allows EEA0 and EIA0 rejects no UE. -/
theorem null_allowed_accepts (allowed : AlgorithmLists) (c : CapabilityBits)
    (he : (0 : AlgId) ∈ allowed.ciphering) (hi : (0 : AlgId) ∈ allowed.integrity) :
    selectSecurity allowed c ≠ none := by
  intro h
  rcases (selectSecurity_none_iff allowed c).mp h with h | h
  · exact h 0 he (by simp [supportedBy])
  · exact h 0 hi (by simp [supportedBy])

/-! ## Security Context ({NH, NCC}) -/

/-- The `Security Context` IE: next hop chaining count and next hop key. -/
structure SecurityContextIe where
  ncc : Fin 8
  nh : List UInt8
  deriving DecidableEq, Repr

/-- The pairs the eNB holds: the received one and possibly older unused ones. -/
abbrev NhStore := List SecurityContextIe

/-- The received Security Context is stored and any other unused {NH, NCC} is removed. -/
@[req "REQ-36413-8.3.7.2-006" "REQ-36413-8.3.8.2-005" "REQ-36413-8.4.4.2-011"]
def storeSecurityContext (_old : NhStore) (new : SecurityContextIe) : NhStore := [new]

theorem store_keeps_only_new (old : NhStore) (new : SecurityContextIe) :
    storeSecurityContext old new = [new] := rfl

end FiveGLean.TS36413
