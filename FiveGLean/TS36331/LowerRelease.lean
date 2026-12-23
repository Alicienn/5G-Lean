/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.13: release requests from lower layers

PUCCH, SRS, SR and PUR resources that the lower layers ask RRC to release.
-/

namespace FiveGLean.TS36331.LowerRelease

/-- The request from lower layers. -/
inductive Request
  | pucch
  | spucch
  | srs
  | sr
  | pur
  deriving Repr, DecidableEq

/-- A dedicated configuration field affected. -/
inductive Field
  | cqiReport
  | schedulingRequest
  | schedulingRequestSpucch
  | soundingRs
  | srWithHarqAck
  | srWithoutHarqAck
  | srSpsBsr
  | purConfig
  | other (n : Nat)
  deriving Repr, DecidableEq

/-- PUCCH and sPUCCH release: the CQI and scheduling request go to defaults. -/
@[req "REQ-36331-5.3.13-002" "REQ-36331-5.3.13-003" "REQ-36331-5.3.13-005"]
def pucchFields : Request → List Field
  | .pucch => [.cqiReport, .schedulingRequest]
  | .spucch => [.schedulingRequestSpucch]
  | _ => []

/-- SRS and SR release. -/
@[req "REQ-36331-5.3.13-007" "REQ-36331-5.3.13-009" "REQ-36331-5.3.13-010"
  "REQ-36331-5.3.13-011"]
def srFields : Request → List Field
  | .srs => [.soundingRs]
  | .sr => [.srWithHarqAck, .srWithoutHarqAck, .srSpsBsr]
  | _ => []

/-- Every field affected by a request. -/
@[req "REQ-36331-5.3.13-013" "REQ-36331-5.3.13-014"]
def affected (r : Request) : List Field :=
  pucchFields r ++ srFields r ++ (if r = .pur then [.purConfig] else [])

/-- The configured dedicated fields after the request. -/
def apply (r : Request) (configured : List Field) : List Field :=
  configured.filter fun f => !(affected r).contains f

theorem apply_releases (r : Request) (c : List Field) : ∀ f ∈ affected r, f ∉ apply r c := by
  intro f hf h
  have h2 := (List.mem_filter.mp h).2
  rw [List.contains_iff_mem.mpr hf] at h2
  cases h2

theorem others_kept (r : Request) (c : List Field) (n : Nat) (h : Field.other n ∈ c) :
    Field.other n ∈ apply r c := by
  refine List.mem_filter.mpr ⟨h, ?_⟩
  cases r <;> simp [affected, pucchFields, srFields]

end FiveGLean.TS36331.LowerRelease
