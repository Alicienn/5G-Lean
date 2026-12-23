/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.11: clean-up on going to RRC_IDLE

Application layer measurement configurations, stored segments and logged
entries, and the selection the UE performs afterwards.
-/

namespace FiveGLean.TS38331.IdleCleanup

open FiveGLean.Spec

structure Context where
  appLayerConfigs : List Nat := []
  visibleConfigs : List Nat := []
  appLayerReports : List Nat := []
  segments : List Nat := []
  csiLog : List Nat := []
  deriving Repr, DecidableEq

inductive Selection where
  | cell
  /-- Cell selection, relay selection, or both. -/
  | cellOrRelay
  deriving Repr, DecidableEq

structure Indications where
  releaseCause : String
  releasedAppLayer : List Nat
  releasedVisible : List Nat
  deriving Repr, DecidableEq

/-- What upper layers hear: the release with its cause, and each released
application layer measurement configuration. -/
@[req "REQ-38331-5.3.11-033" "REQ-38331-5.3.11-034" "REQ-38331-5.3.11-038"]
def indications (cause : String) (c : Context) : Indications :=
  { releaseCause := cause, releasedAppLayer := c.appLayerConfigs,
    releasedVisible := c.visibleConfigs }

@[req "REQ-38331-5.3.11-035" "REQ-38331-5.3.11-036" "REQ-38331-5.3.11-037"
  "REQ-38331-5.3.11-039"]
def releaseAppLayer (c : Context) : Context :=
  { c with appLayerConfigs := [], visibleConfigs := [], appLayerReports := [] }

@[req "REQ-38331-5.3.11-041" "REQ-38331-5.3.11-044"]
def clean (c : Context) : Context := { releaseAppLayer c with segments := [], csiLog := [] }

theorem nothing_left (c : Context) : clean c = {} := rfl

/-- A UE that had a sidelink relay path may also select a relay. -/
@[req "REQ-38331-5.3.11-042" "REQ-38331-5.3.11-043"]
def selection (remoteUe : Bool) : Selection := if remoteUe then .cellOrRelay else .cell

/-- Where application layer configurations were kept in idle, procedure
5.5b.1.2 starts. -/
@[req "REQ-38331-5.3.11-040"]
def startsIdleAppLayer (idleConfigured : Bool) : Bool := idleConfigured

/-! ## Examples -/

#guard (indications "other" { appLayerConfigs := [1] }).releasedAppLayer = [1]
#guard selection false = .cell

end FiveGLean.TS38331.IdleCleanup
