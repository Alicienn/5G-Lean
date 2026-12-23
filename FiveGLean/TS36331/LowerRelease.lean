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
  /-- `cqi-ReportConfigSCell` of an SCell. -/
  | cqiReportScell (scell : Nat)
  | schedulingRequest
  | schedulingRequestSpucch (cell : Nat)
  | soundingRs
  | srWithHarqAck
  | srWithoutHarqAck
  | srSpsBsr
  | purConfig
  /-- The previously stored `pur-Config`. -/
  | storedPurConfig
  | other (n : Nat)
  deriving Repr, DecidableEq

/-- The serving cells concerned: all of them, and the SCells that send HARQ
feedback on the indicated serving cell. -/
structure Cells where
  serving : List Nat
  harqOnIndicated : List Nat

/-- PUCCH and sPUCCH release: the CQI and scheduling request go to defaults. -/
@[req "REQ-36331-5.3.13-002" "REQ-36331-5.3.13-003" "REQ-36331-5.3.13-005"]
def pucchFields (c : Cells) : Request → List Field
  | .pucch => [.cqiReport, .schedulingRequest] ++ c.harqOnIndicated.map .cqiReportScell
  | .spucch => c.serving.map .schedulingRequestSpucch
  | _ => []

/-- SRS and SR release. -/
@[req "REQ-36331-5.3.13-007" "REQ-36331-5.3.13-009" "REQ-36331-5.3.13-010" "REQ-36331-5.3.13-011"]
def srFields : Request → List Field
  | .srs => [.soundingRs]
  | .sr => [.srWithHarqAck, .srWithoutHarqAck, .srSpsBsr]
  | _ => []

/-- Every field affected by a request. -/
@[req "REQ-36331-5.3.13-013" "REQ-36331-5.3.13-014"]
def affected (c : Cells) (r : Request) : List Field :=
  pucchFields c r ++ srFields r ++ (if r = .pur then [.purConfig, .storedPurConfig] else [])

/-- The configured dedicated fields after the request. -/
def apply (c : Cells) (r : Request) (configured : List Field) : List Field :=
  configured.filter fun f => !(affected c r).contains f

theorem apply_releases (cs : Cells) (r : Request) (c : List Field) :
    ∀ f ∈ affected cs r, f ∉ apply cs r c := by
  intro f hf h
  have h2 := (List.mem_filter.mp h).2
  rw [List.contains_iff_mem.mpr hf] at h2
  cases h2

theorem others_kept (cs : Cells) (r : Request) (c : List Field) (n : Nat)
    (h : Field.other n ∈ c) : Field.other n ∈ apply cs r c := by
  refine List.mem_filter.mpr ⟨h, ?_⟩
  cases r <;> simp [affected, pucchFields, srFields]

end FiveGLean.TS36331.LowerRelease
