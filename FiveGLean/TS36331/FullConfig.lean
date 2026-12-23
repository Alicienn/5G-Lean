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

/-- What it keeps with 5GC. -/
def kept5gc : List Item := [.mcgCRnti, .mcgSecurity, .bearerConfigs, .loggedMeasConfig]

/-- The MCG C-RNTI, security and bearer configurations are kept. -/
@[req "REQ-36331-5.3.5.8-002" "REQ-36331-5.3.5.8-003" "REQ-36331-5.3.5.8-004"]
def keptConnection : Item → Bool
  | .mcgCRnti | .mcgSecurity | .bearerConfigs => true
  | _ => false

/-- With EPC the logged measurement configuration and the service type are kept
as well. -/
@[req "REQ-36331-5.3.5.8-005" "REQ-36331-5.3.5.8-006"]
def keptExtraEpc : Item → Bool
  | .loggedMeasConfig | .serviceType => true
  | _ => false

/-- With EPC everything but the listed items is released. -/
def releaseEpc (configured : List Item) : List Item :=
  configured.filter fun i => keptConnection i || keptExtraEpc i

/-- With 5GC the service type is released too. -/
@[req "REQ-36331-5.3.5.8-007" "REQ-36331-5.3.5.8-008" "REQ-36331-5.3.5.8-009"
  "REQ-36331-5.3.5.8-010"]
def release5gc (configured : List Item) : List Item := configured.filter kept5gc.contains

/-- The configuration after the release. -/
def release (on5gc : Bool) (configured : List Item) : List Item :=
  if on5gc then release5gc configured else releaseEpc configured

/-- Nothing else than the listed items survives. -/
theorem release_other (on5gc : Bool) (c : List Item) (n : Nat) : .other n ∉ release on5gc c := by
  intro h
  cases on5gc <;> simp [release, releaseEpc, release5gc, keptConnection, keptExtraEpc, kept5gc] at h

/-- The application layer measurement configuration after a full
configuration. -/
structure AppLayer where
  serviceType : Option Nat
  /-- A received `measConfigAppLayer` is treated as not received. -/
  ignored : Bool := false
  /-- Upper layers are told to clear the configuration. -/
  cleared : Bool := false
  /-- Reports received from upper layers are discarded. -/
  discardReports : Bool := false
  /-- The UE considers itself configured to send reports. -/
  reporting : Bool := false

/-- A setup for the stored service type is discarded and treated as not
received. -/
@[req "REQ-36331-5.3.5.8-011" "REQ-36331-5.3.5.8-012"]
def ignoreSetup (a : AppLayer) (setup : Option Nat) : AppLayer :=
  if a.serviceType.isSome && setup == a.serviceType then { a with ignored := true } else a

/-- The stored service type is released: upper layers clear the configuration,
reports are discarded and reporting stops. -/
@[req "REQ-36331-5.3.5.8-013" "REQ-36331-5.3.5.8-014" "REQ-36331-5.3.5.8-015"
  "REQ-36331-5.3.5.8-016"]
def dropServiceType (a : AppLayer) (setup : Option Nat) : AppLayer :=
  if a.serviceType.isSome && setup != a.serviceType then
    { a with serviceType := none, cleared := true, discardReports := true, reporting := false }
  else a

/-- A setup for the stored service type is ignored; otherwise a stored service
type is released. -/
def appLayer (stored setup : Option Nat) (reporting : Bool) : AppLayer :=
  dropServiceType (ignoreSetup { serviceType := stored, reporting } setup) setup

/-- Where the values of T301, T310, T311, N310 and N311 come from. -/
inductive TimerSource
  | default925
  | sib2
  deriving Repr, DecidableEq

/-- What becomes of the common radio configurations. -/
inductive CommonConfig
  | released
  | kept
  deriving Repr, DecidableEq

/-- With `mobilityControlInfo` the common radio configurations are released. -/
@[req "REQ-36331-5.3.5.8-017"]
def commonRadio (mobility : Bool) : CommonConfig := if mobility then .released else .kept

/-- With mobility the common configuration is released and the defaults are
used, else the broadcast values. -/
@[req "REQ-36331-5.3.5.8-018" "REQ-36331-5.3.5.8-019"]
def timers (mobility : Bool) : Bool × TimerSource :=
  if mobility then (true, .default925) else (false, .sib2)

/-- What happens to the bearers or PDU sessions of the current configuration. -/
structure Release where
  /-- Released and set up anew. -/
  pdcp : List Nat
  /-- EPC: DRB release of clause 5.3.10.2. -/
  drbRelease : List Nat
  /-- 5GC: release of the user plane resources indicated to upper layers. -/
  indicate : List Nat
  indicateAfterHandover : Bool

/-- Bearers named again are set up anew; the others are released with EPC and
indicated to upper layers with 5GC, after a successful handover if the message
is one. NB-IoT indicates at once. -/
@[req "REQ-36331-5.3.5.8-036" "REQ-36331-5.3.5.8-042" "REQ-36331-5.3.5.8-043"
  "REQ-36331-5.3.5.8-048"]
def bearers (on5gc nbIot handover : Bool) (current added : List Nat) : Release :=
  let gone := current.filter fun b => !added.contains b
  { pdcp := current
    drbRelease := if on5gc then [] else gone
    indicate := if on5gc then gone else []
    indicateAfterHandover := on5gc && !nbIot && handover }

/-- A bearer that is added again is not reported released. -/
theorem kept_not_indicated (g n h : Bool) (c a : List Nat) (b : Nat) (hb : b ∈ a) :
    b ∉ (bearers g n h c a).indicate := by
  cases g <;> simp [bearers, hb]

end FiveGLean.TS36331.FullConfig
