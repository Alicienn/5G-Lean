/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.8.8 and 5.8.13.3: sidelink resource allocation mode

The same choice applies to sidelink communication and to sidelink discovery,
which looks at the discovery pool before the normal one.
-/

namespace FiveGLean.TS38331.SidelinkMode

open FiveGLean.Spec

inductive Source where
  | dedicated
  | sib12
  | preconfiguration
  deriving Repr, DecidableEq

inductive Mode where
  /-- Mode 1, scheduled by the network. -/
  | scheduled
  /-- Mode 2 by random selection on the exceptional pool. -/
  | exceptional
  /-- Mode 2 by resource selection on a selected pool. -/
  | selection (from_ : Source) (discoveryPool : Bool)
  | none
  deriving Repr, DecidableEq

structure Pools where
  exceptional : Bool := false
  normal : Bool := false
  /-- Discovery only. -/
  discovery : Bool := false
  /-- A sensing result or allowed random selection on the selected pool. -/
  available : Bool := true
  deriving Repr, DecidableEq

structure Connected where
  scheduledConfig : Bool
  /-- T310, T311, T301 or T304 is running and an exceptional pool is given for
  that situation. -/
  recovering : Bool := false
  pools : Pools
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.8-003" "REQ-38331-5.8.8-004" "REQ-38331-5.8.13.3-002"
  "REQ-38331-5.8.13.3-003"]
def scheduled (c : Connected) : Mode :=
  if c.recovering then .exceptional else .scheduled

@[req "REQ-38331-5.8.8-005" "REQ-38331-5.8.8-006" "REQ-38331-5.8.13.3-004"]
def ueSelected (p : Pools) : Mode :=
  if !p.available && p.exceptional then .exceptional
  else if p.discovery then .selection .dedicated true
  else if p.normal then .selection .dedicated false
  else .none

@[req "REQ-38331-5.8.13.3-005" "REQ-38331-5.8.13.3-006"]
def connected (c : Connected) : Mode :=
  if c.scheduledConfig then scheduled c else ueSelected c.pools

/-- On the pools of SIB12; `establishing` covers the time from the start of a
connection establishment or resumption until the dedicated configuration. -/
@[req "REQ-38331-5.8.8-007" "REQ-38331-5.8.8-008" "REQ-38331-5.8.8-009"
  "REQ-38331-5.8.13.3-009"]
def camped (establishing : Bool) (p : Pools) : Mode :=
  let selectable := (p.discovery || p.normal) && p.available
  if selectable then .selection .sib12 p.discovery
  else if p.exceptional && (establishing || !p.available) then .exceptional
  else .none

@[req "REQ-38331-5.8.13.3-007" "REQ-38331-5.8.13.3-008"]
theorem camped_prefers_selected_pool (e : Bool) (p : Pools) (h : p.available = true)
    (d : (p.discovery || p.normal) = true) : camped e p = .selection .sib12 p.discovery := by
  simp only [camped, d, h, Bool.and_self, ite_true]

/-- Camped without a usable selected pool, the exceptional pool serves. -/
@[req "REQ-38331-5.8.13.3-010"]
theorem camped_falls_back_to_exceptional (e : Bool) (p : Pools) (h : p.available = false)
    (x : p.exceptional = true) : camped e p = .exceptional := by
  simp [camped, h, x]

theorem mode1_only_when_scheduled (c : Connected) (h : connected c = .scheduled) :
    c.scheduledConfig = true ∧ c.recovering = false := by
  unfold connected scheduled ueSelected at h
  split at h
  · next s =>
    split at h
    · simp at h
    · next r => exact ⟨s, by simpa using r⟩
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h <;> simp at h

/-- Where the frequency used for the sidelink is configured, and in which state. -/
inductive Situation where
  /-- RRC_CONNECTED on a frequency of the dedicated configuration. -/
  | connected (c : Connected)
  /-- On a frequency of SIB12, with a cell that provides it. -/
  | camped (establishing : Bool) (p : Pools)
  /-- Out of coverage on the frequency. -/
  | outOfCoverage (discoveryPool : Bool)
  deriving Repr, DecidableEq

/-- Out of coverage, the preconfigured pool is used. -/
@[req "REQ-38331-5.8.8-010" "REQ-38331-5.8.13.3-011"]
def allocation : Situation → Mode
  | .connected c => connected c
  | .camped e p => camped e p
  | .outOfCoverage d => .selection .preconfiguration d

theorem mode1_only_in_connected (s : Situation) (h : allocation s = .scheduled) :
    ∃ c, s = .connected c ∧ c.scheduledConfig = true := by
  cases s with
  | connected c => exact ⟨c, rfl, (mode1_only_when_scheduled c h).1⟩
  | camped e p =>
    simp only [allocation, camped] at h
    split at h
    · cases h
    · split at h <;> cases h
  | outOfCoverage d => cases h

/-! ## Examples -/

#guard connected { scheduledConfig := true, recovering := true, pools := {} } = .exceptional
#guard camped false { normal := true } = .selection .sib12 false
#guard camped false { exceptional := true } = .none
#guard camped true { exceptional := true } = .exceptional

end FiveGLean.TS38331.SidelinkMode
