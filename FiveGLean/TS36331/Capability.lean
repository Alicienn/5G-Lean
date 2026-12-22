/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.6.3: UE capability transfer (LTE, NR and EN-DC)

The network lists the RAT types whose capabilities it wants; the UE answers
with one `ue-CapabilityRAT-Container` per requested RAT type that it supports.
In EN-DC the eNB asks for `eutra`, `nr` and `eutra-nr`.
-/

namespace FiveGLean.TS36331.Capability

inductive RatType where
  | eutra
  | nr
  | eutraNr
  deriving Repr, DecidableEq

/-- What the UE supports beyond E-UTRA. -/
structure Support where
  nr : Bool
  /-- (NG)EN-DC or NE-DC. -/
  mrdc : Bool
  deriving Repr, DecidableEq

def Support.has (s : Support) : RatType → Bool
  | .eutra => true
  | .nr => s.nr
  | .eutraNr => s.mrdc

/-- The containers of `UECapabilityInformation`, in the order of the
request. -/
@[req "REQ-36331-5.6.3.3-004" "REQ-36331-5.6.3.3-005"]
def containers (s : Support) (request : List RatType) : List RatType :=
  request.filter s.has

/-- A container is sent exactly when its RAT type is requested and
supported. -/
theorem mem_containers (s : Support) (request : List RatType) (r : RatType) :
    r ∈ containers s request ↔ r ∈ request ∧ s.has r = true := by
  simp [containers]

/-- An LTE-only UE never reports NR capabilities, whatever is asked. -/
theorem lte_only (request : List RatType) (r : RatType)
    (h : r ∈ containers ⟨false, false⟩ request) : r = .eutra := by
  rw [mem_containers] at h
  cases r <;> simp_all [Support.has]

end FiveGLean.TS36331.Capability
