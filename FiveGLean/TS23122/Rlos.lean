/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Selection

/-!
# TS 23.122 clause 4.4.3.1: access to restricted local operator services (RLOS)

When registration cannot be achieved and the MS is in limited service, an MS
supporting RLOS selects a PLMN that offers it: a preferred one (from the RLOS
preferred PLMN list, in priority order) first, then any other, both restricted to
the MCCs of the "RLOS allowed MCC list".

Status: formalized. Level target: N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

/-- RLOS configuration of the USIM or the ME. -/
structure RlosConfig where
  /-- "RLOS preferred PLMN list", in priority order. -/
  preferred : List PlmnId := []
  /-- "RLOS allowed MCC list" (MCC values). -/
  allowedMcc : List Nat := []
  deriving Repr

/-- The MCC of the PLMN is in the allowed list. -/
def RlosConfig.allowed (c : RlosConfig) (p : PlmnId) : Bool := c.allowedMcc.contains p.mcc.value

/-- The order in which PLMNs offering RLOS are used (and presented in manual
mode): the preferred ones in priority order, then the others. -/
@[req "REQ-23122-4.4.3.1.1-053" "REQ-23122-4.4.3.1.1-054" "REQ-23122-4.4.3.1.1-055"
  "REQ-23122-4.4.3.1.1-056"]
def rlosOrder (c : RlosConfig) (offering : List PlmnId) : List PlmnId :=
  (c.preferred.filter fun p => offering.contains p && c.allowed p) ++
    (offering.filter fun p => !c.preferred.contains p && c.allowed p)

theorem rlosOrder_allowed (c : RlosConfig) (offering : List PlmnId) (p : PlmnId)
    (h : p ∈ rlosOrder c offering) : c.allowed p = true ∧ p ∈ offering := by
  unfold rlosOrder at h
  rw [List.mem_append, List.mem_filter, List.mem_filter] at h
  rcases h with ⟨_, h⟩ | ⟨hm, h⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨h.2, by simpa using h.1⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨h.2, hm⟩

/-- A preferred PLMN that offers RLOS and is allowed comes before every other. -/
theorem rlosOrder_preferred_first (c : RlosConfig) (offering : List PlmnId) (p : PlmnId)
    (hp : p ∈ c.preferred) (ho : p ∈ offering) (ha : c.allowed p = true) :
    ∃ q rest, rlosOrder c offering = q :: rest ∧ q ∈ c.preferred := by
  have hm : p ∈ c.preferred.filter fun p => offering.contains p && c.allowed p :=
    List.mem_filter.mpr ⟨hp, by simp [ho, ha]⟩
  unfold rlosOrder
  cases h : c.preferred.filter fun p => offering.contains p && c.allowed p with
  | nil => rw [h] at hm; simp at hm
  | cons q rest =>
    refine ⟨q, rest ++ _, rfl, ?_⟩
    have : q ∈ c.preferred.filter fun p => offering.contains p && c.allowed p := by
      rw [h]; exact List.mem_cons_self
    exact (List.mem_filter.mp this).1

end FiveGLean.TS23122
