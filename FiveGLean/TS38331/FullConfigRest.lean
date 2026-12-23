/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.FullConfig

/-!
# TS 38.331 clause 5.3.5.11: the rest of the full configuration

The timers and constants used after it, the release of application layer
measurements, the lower layer and SRB defaults and the release of the user
plane.
-/

namespace FiveGLean.TS38331.FullConfigRest

open FiveGLean.Spec

structure Ctx where
  /-- The `spCellConfig` of the MCG includes `reconfigurationWithSync`. -/
  syncReconfiguration : Bool := false
  /-- `sl-PathSwitchConfig` was included in it. -/
  pathSwitch : Bool := false
  /-- The UE is acting as L2 U2N Remote UE. -/
  remoteUe : Bool := false
  /-- It acts so at the target side of the reconfiguration with sync, after
  re-establishment or during resume. -/
  remoteAtTargetOrResume : Bool := false
  deriving Repr, DecidableEq

/-! ## Common configuration, timers and constants -/

inductive Timer where
  | t301 | t310 | t311 | n310 | n311
  deriving Repr, DecidableEq

inductive Source where
  /-- The default values of 9.2.3. -/
  | specified
  /-- `ue-TimersAndConstants` received in SIB1. -/
  | sib1
  deriving Repr, DecidableEq

/-- With a reconfiguration with sync the common configuration goes too. -/
@[req "REQ-38331-5.3.5.11-008"]
def releasesCommon (c : Ctx) : Bool := c.syncReconfiguration

/-- With a reconfiguration with sync the specified defaults are used, for T311
alone on a path switch. -/
@[req "REQ-38331-5.3.5.11-009" "REQ-38331-5.3.5.11-010"]
def specifiedTimers (c : Ctx) : List Timer :=
  if c.pathSwitch then [.t311] else [.t310, .t311, .n310, .n311]

/-- Otherwise the values of SIB1 are used, for T311 alone by a remote UE. -/
@[req "REQ-38331-5.3.5.11-011" "REQ-38331-5.3.5.11-012"]
def sib1Timers (c : Ctx) : List Timer :=
  if c.remoteUe then [.t311] else [.t301, .t310, .t311, .n310, .n311]

def timers (c : Ctx) : List (Timer × Source) :=
  if c.syncReconfiguration then (specifiedTimers c).map (·, .specified)
  else (sib1Timers c).map (·, .sib1)

/-- T311 gets a value from exactly one source, whatever the case. -/
theorem t311_from_one_source (c : Ctx) :
    ∃ s, (.t311, s) ∈ timers c ∧ ∀ s', (.t311, s') ∈ timers c → s' = s := by
  obtain ⟨sync, path, remote, tgt⟩ := c
  cases sync <;> cases path <;> cases remote <;>
    simp [timers, specifiedTimers, sib1Timers]

/-! ## Application layer measurements -/

structure AppLayer where
  /-- The `measConfigAppLayerId`s configured. -/
  configs : List Nat := []
  idleConfig : Option Nat := none
  plmnListConfig : Option Nat := none
  /-- Reports received from upper layers and not yet sent. -/
  reports : List Nat := []
  mayReport : Bool := true
  deriving Repr, DecidableEq

/-- Without any `measConfigAppLayerId` in the message, every application layer
measurement configuration is released, upper layers are told, pending reports
are discarded and the UE is no longer configured to report. The second
component lists the configurations upper layers are told about. -/
@[req "REQ-38331-5.3.5.11-013" "REQ-38331-5.3.5.11-014" "REQ-38331-5.3.5.11-015"
  "REQ-38331-5.3.5.11-016"]
def releaseAppLayer (idIncluded : Bool) (a : AppLayer) : AppLayer × List Nat :=
  if idIncluded then (a, [])
  else ({ configs := [], idleConfig := none, plmnListConfig := none, reports := [],
          mayReport := false }, a.configs)

theorem releaseAppLayer_empty (a : AppLayer) :
    (releaseAppLayer false a).1.configs = [] ∧ (releaseAppLayer false a).1.reports = [] ∧
      (releaseAppLayer false a).1.mayReport = false := ⟨rfl, rfl, rfl⟩

/-! ## Lower layer and SRB defaults -/

inductive Step where
  /-- The default configuration of SL-RLC1, associated with SRB1. -/
  | defaultSlRlc1
  | defaultL1 (parameter : Nat)
  | defaultMacCellGroup
  | establishSrbRlc (srb : Nat)
  | defaultSrbConfig (srb : Nat)
  deriving Repr, DecidableEq

/-- A remote UE applies the default SL-RLC1 for SRB1. -/
@[req "REQ-38331-5.3.5.11-017"]
def remoteDefaults : List Step := [.defaultSlRlc1]

/-- Another UE applies the specified L1 parameter values, except those SIB1
provides, and the default MAC cell group. -/
@[req "REQ-38331-5.3.5.11-018" "REQ-38331-5.3.5.11-019"]
def radioDefaults (l1 sib1Provided : List Nat) : List Step :=
  (l1.filter (· ∉ sib1Provided)).map .defaultL1 ++ [.defaultMacCellGroup]

/-- Each SRB of `srb-ToAddModList` starts from a known state. -/
@[req "REQ-38331-5.3.5.11-020" "REQ-38331-5.3.5.11-021"]
def srbDefaults (srbs : List Nat) : List Step :=
  srbs.flatMap fun s => [.establishSrbRlc s, .defaultSrbConfig s]

/-- The defaults: the SRB ones belong to the branch of a UE that is not a
remote UE. -/
def lowerDefaults (c : Ctx) (l1 sib1Provided srbs : List Nat) : List Step :=
  if c.remoteAtTargetOrResume then remoteDefaults
  else radioDefaults l1 sib1Provided ++ srbDefaults srbs

theorem every_srb_established (c : Ctx) (l1 sib1 srbs : List Nat) (s : Nat)
    (hr : c.remoteAtTargetOrResume = false) (h : s ∈ srbs) :
    .establishSrbRlc s ∈ lowerDefaults c l1 sib1 srbs := by
  simp only [lowerDefaults, hr, Bool.false_eq_true, ite_false, List.mem_append]
  exact Or.inr (List.mem_flatMap.2 ⟨s, h, by simp⟩)

theorem sib1_parameters_not_overwritten (l1 sib1 : List Nat) (p : Nat) (h : p ∈ sib1) :
    .defaultL1 p ∉ radioDefaults l1 sib1 := by
  simp [radioDefaults, h]

/-! ## User plane -/

/-- A PDU session with its DRBs, or an MBS session with its multicast MRBs. -/
structure Session where
  id : Nat
  bearers : List Nat
  deriving Repr, DecidableEq

inductive Release where
  | sdap (session : Nat)
  | bearer (bearer : Nat)
  deriving Repr, DecidableEq

/-- Every PDU session of the current configuration loses its SDAP entity and
each of its DRBs. -/
@[req "REQ-38331-5.3.5.11-022" "REQ-38331-5.3.5.11-023"]
def releasePduSessions (current : List Session) : List Release :=
  current.flatMap fun s => .sdap s.id :: s.bearers.map .bearer

/-- So does every MBS session associated with a multicast MRB. -/
@[req "REQ-38331-5.3.5.11-024" "REQ-38331-5.3.5.11-025"]
def releaseMulticastSessions (current : List Session) : List Release :=
  (current.filter (!·.bearers.isEmpty)).flatMap fun s => .sdap s.id :: s.bearers.map .bearer

theorem every_drb_released (current : List Session) (s : Session) (b : Nat)
    (hs : s ∈ current) (hb : b ∈ s.bearers) : .bearer b ∈ releasePduSessions current :=
  List.mem_flatMap.2 ⟨s, hs, by simp [hb]⟩

inductive When where
  | immediately
  | afterSuccessfulSync
  deriving Repr, DecidableEq

def indicationTime (c : Ctx) : When :=
  if c.syncReconfiguration then .afterSuccessfulSync else .immediately

/-- A PDU session not added again by `drb-ToAddModList` is reported to upper
layers, after the reconfiguration with sync succeeds if there is one. -/
@[req "REQ-38331-5.3.5.11-026" "REQ-38331-5.3.5.11-027"]
def pduSessionIndications (c : Ctx) (current : List Session) (added : List Nat) :
    List (Nat × When) :=
  (FullConfig.releasedSessions (current.map (·.id)) added).map (·, indicationTime c)

/-- The same for an MBS session not added again by `mrb-ToAddModList`. -/
@[req "REQ-38331-5.3.5.11-028" "REQ-38331-5.3.5.11-029"]
def mbsSessionIndications (c : Ctx) (current : List Session) (added : List Nat) :
    List (Nat × When) :=
  (FullConfig.releasedSessions (current.map (·.id)) added).map (·, indicationTime c)

theorem readded_not_reported (c : Ctx) (current : List Session) (added : List Nat)
    (i : Nat) (t : When) (h : i ∈ added) : (i, t) ∉ pduSessionIndications c current added := by
  simp only [pduSessionIndications, List.mem_map, Prod.mk.injEq]
  rintro ⟨x, hx, rfl, -⟩
  exact FullConfig.releasedSessions_disjoint _ _ x hx h

/-! ## Examples -/

#guard timers { syncReconfiguration := true, pathSwitch := true } = [(.t311, .specified)]
#guard timers { remoteUe := true } = [(.t311, .sib1)]
#guard lowerDefaults {} [1, 2] [2] [1] =
  [.defaultL1 1, .defaultMacCellGroup, .establishSrbRlc 1, .defaultSrbConfig 1]
#guard releasePduSessions [⟨1, [4, 5]⟩] = [.sdap 1, .bearer 4, .bearer 5]
#guard pduSessionIndications { syncReconfiguration := true } [⟨1, []⟩, ⟨2, []⟩] [2] =
  [(1, .afterSuccessfulSync)]

end FiveGLean.TS38331.FullConfigRest
