/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.11: the rest of the full configuration

What survives a full configuration, the timers and constants used after it,
the release of application layer measurements, the SRB defaults and the
release of the user plane.
-/

namespace FiveGLean.TS38331.FullConfigRest

open FiveGLean.Spec

structure Ctx where
  syncReconfiguration : Bool := false
  pathSwitch : Bool := false
  remoteUe : Bool := false
  remoteAtTargetOrResume : Bool := false
  appLayerIdIncluded : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.11-005" "REQ-38331-5.3.5.11-006" "REQ-38331-5.3.5.11-007"]
def alsoKept : List String :=
  ["logged measurement configuration", "successHO-Config", "successPSCell-Config"]

/-- With a reconfiguration with sync the common configuration goes too, and
specification defaults are used for the timers; a path switch needs only
T311. -/
@[req "REQ-38331-5.3.5.11-008" "REQ-38331-5.3.5.11-009" "REQ-38331-5.3.5.11-010"]
def syncDefaults (c : Ctx) : List String :=
  if c.syncReconfiguration then
    ["release common radio configurations",
      if c.pathSwitch then "default T311" else "default T310, T311, N310, N311"]
  else []

@[req "REQ-38331-5.3.5.11-011" "REQ-38331-5.3.5.11-012"]
def sib1Timers (c : Ctx) : List String :=
  if c.syncReconfiguration then []
  else if c.remoteUe then ["T311 from SIB1"]
  else ["T301, T310, T311, N310, N311 from SIB1"]

theorem timers_from_one_source (c : Ctx) : syncDefaults c = [] ∨ sib1Timers c = [] := by
  unfold syncDefaults sib1Timers
  cases c.syncReconfiguration <;> simp

@[req "REQ-38331-5.3.5.11-013" "REQ-38331-5.3.5.11-014" "REQ-38331-5.3.5.11-015"
  "REQ-38331-5.3.5.11-016"]
def appLayerRelease (c : Ctx) : List String :=
  if c.appLayerIdIncluded then []
  else
    ["inform upper layers of release", "release application layer configurations",
      "discard reports", "not configured to send reports"]

@[req "REQ-38331-5.3.5.11-017" "REQ-38331-5.3.5.11-018" "REQ-38331-5.3.5.11-019"]
def lowerDefaults (c : Ctx) : List String :=
  if c.remoteAtTargetOrResume then ["default SL-RLC1 for SRB1"]
  else ["default L1 parameters not given by SIB1", "default MAC cell group"]

/-- Each reconfigured SRB starts from a known state. -/
@[req "REQ-38331-5.3.5.11-020" "REQ-38331-5.3.5.11-021"]
def srbDefaults (srbs : List Nat) : List (Nat × String) :=
  srbs.flatMap fun s => [(s, "establish RLC"), (s, "default SRB configuration")]

theorem every_srb_established (srbs : List Nat) (s : Nat) (h : s ∈ srbs) :
    (s, "establish RLC") ∈ srbDefaults srbs := by
  simp only [srbDefaults, List.mem_flatMap]
  exact ⟨s, h, by simp⟩

inductive Kind where
  | pduSession
  | mbsSession
  deriving Repr, DecidableEq

structure Session where
  kind : Kind
  id : Nat
  readded : Bool := false
  deriving Repr, DecidableEq

inductive Release where
  | sdap (kind : Kind) (id : Nat)
  | bearers (kind : Kind) (id : Nat)
  | indicate (kind : Kind) (id : Nat) (afterSync : Bool)
  deriving Repr, DecidableEq

/-- Every session loses its SDAP entity and bearers. -/
@[req "REQ-38331-5.3.5.11-022" "REQ-38331-5.3.5.11-023" "REQ-38331-5.3.5.11-024"
  "REQ-38331-5.3.5.11-025"]
def releaseBearers (sessions : List Session) : List Release :=
  sessions.flatMap fun s => [.sdap s.kind s.id, .bearers s.kind s.id]

/-- A session not set up again is reported to upper layers, after the
reconfiguration with sync succeeds if there is one. -/
@[req "REQ-38331-5.3.5.11-026" "REQ-38331-5.3.5.11-027" "REQ-38331-5.3.5.11-028"
  "REQ-38331-5.3.5.11-029"]
def indications (withSync : Bool) (sessions : List Session) : List Release :=
  (sessions.filter (!·.readded)).map fun s => .indicate s.kind s.id withSync

theorem readded_not_reported (w : Bool) (k : Kind) (i : Nat) (a : Bool) (ss : List Session)
    (h : ∀ s ∈ ss, s.kind = k → s.id = i → s.readded = true) :
    .indicate k i a ∉ indications w ss := by
  intro m
  simp only [indications, List.mem_map, List.mem_filter, Bool.not_eq_true'] at m
  obtain ⟨s, ⟨hs, hr⟩, e⟩ := m
  injection e with e1 e2 _
  simp [h s hs e1 e2] at hr

/-! ## Examples -/

#guard syncDefaults { syncReconfiguration := true, pathSwitch := true } =
  ["release common radio configurations", "default T311"]
#guard indications true [⟨.pduSession, 1, false⟩, ⟨.pduSession, 2, true⟩] =
  [.indicate .pduSession 1 true]

end FiveGLean.TS38331.FullConfigRest
