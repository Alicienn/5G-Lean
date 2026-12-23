/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.5.8: reconfiguration with `fullConfig`

What survives a full configuration, what happens to the application layer
measurement configuration, and which bearers are released.
-/

namespace FiveGLean.TS36331.FullConfig

/-- A part of the dedicated configuration. -/
inductive Item
  | mcgCRnti
  | mcgSecurity
  | bearerConfigs
  | loggedMeasConfig
  | serviceType
  | other (n : Nat)
  deriving Repr, DecidableEq

/-- Kept when connected to EPC. -/
@[req "REQ-36331-5.3.5.8-002" "REQ-36331-5.3.5.8-003" "REQ-36331-5.3.5.8-004"
  "REQ-36331-5.3.5.8-005"]
def keptEpc : List Item :=
  [.mcgCRnti, .mcgSecurity, .bearerConfigs, .loggedMeasConfig, .serviceType]

/-- Kept when connected to 5GC, without the service type. -/
@[req "REQ-36331-5.3.5.8-007" "REQ-36331-5.3.5.8-008" "REQ-36331-5.3.5.8-009"
  "REQ-36331-5.3.5.8-010"]
def kept5gc : List Item := [.mcgCRnti, .mcgSecurity, .bearerConfigs, .loggedMeasConfig]

/-- The configuration after the release. -/
@[req "REQ-36331-5.3.5.8-006"]
def release (on5gc : Bool) (configured : List Item) : List Item :=
  configured.filter fun i => (if on5gc then kept5gc else keptEpc).contains i

/-- Nothing else than the listed items survives. -/
theorem release_other (on5gc : Bool) (c : List Item) (n : Nat) : .other n ∉ release on5gc c := by
  intro h
  have := (List.mem_filter.mp h).2
  cases on5gc <;> simp [keptEpc, kept5gc] at this

/-- The application layer measurement configuration after a full
configuration. -/
structure AppLayer where
  serviceType : Option Nat
  /-- A received `measConfigAppLayer` is treated as not received. -/
  ignored : Bool := false
  /-- Upper layers are told to clear the configuration and their reports are
  discarded. -/
  cleared : Bool := false
  deriving Repr, DecidableEq

/-- A setup for the stored service type is ignored; otherwise a stored service
type is released. -/
@[req "REQ-36331-5.3.5.8-011" "REQ-36331-5.3.5.8-012" "REQ-36331-5.3.5.8-013"
  "REQ-36331-5.3.5.8-014"]
def appLayer (stored setup : Option Nat) : AppLayer :=
  if stored.isSome && setup == stored then ⟨stored, true, false⟩
  else if stored.isSome then ⟨none, false, true⟩
  else ⟨none, false, false⟩

/-- A cleared configuration leaves no service type. -/
@[req "REQ-36331-5.3.5.8-015" "REQ-36331-5.3.5.8-016"]
theorem cleared_no_service (s n : Option Nat) (h : (appLayer s n).cleared = true) :
    (appLayer s n).serviceType = none := by
  unfold appLayer at h ⊢
  split
  · next h1 => rw [ite_eq_left h1] at h; cases h
  · split <;> rfl

/-- Where the values of T301, T310, T311, N310 and N311 come from. -/
inductive TimerSource
  | default925
  | sib2
  deriving Repr, DecidableEq

/-- With mobility the common configuration is released and the defaults are
used, else the broadcast values. -/
@[req "REQ-36331-5.3.5.8-017" "REQ-36331-5.3.5.8-018" "REQ-36331-5.3.5.8-019"]
def timers (mobility : Bool) : Bool × TimerSource :=
  if mobility then (true, .default925) else (false, .sib2)

/-- The default bearers released for a PDU session or EPS bearer. -/
structure Release where
  pdcp : List Nat
  indicate : List Nat
  indicateAfterHandover : Bool
  deriving Repr, DecidableEq

/-- Bearers named again are released and set up anew; those not named again are
indicated to upper layers as released. On 5GC after a handover the indication
waits for its success. -/
@[req "REQ-36331-5.3.5.8-042" "REQ-36331-5.3.5.8-043" "REQ-36331-5.3.5.8-048"
  "REQ-36331-5.3.5.8-036"]
def bearers (on5gc handover : Bool) (current added : List Nat) : Release :=
  ⟨current, current.filter fun b => !added.contains b, on5gc && handover⟩

/-- A bearer that is added again is not reported released. -/
theorem kept_not_indicated (g h : Bool) (c a : List Nat) (b : Nat) (hb : b ∈ a) :
    b ∉ (bearers g h c a).indicate := by
  intro hm
  have := (List.mem_filter.mp hm).2
  simp [hb] at this

end FiveGLean.TS36331.FullConfig
