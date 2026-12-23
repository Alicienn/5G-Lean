/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.13.3: bearers of a resume request

SRB1 is always restored; with small data transmission the radio bearers
configured for SDT are resumed as well.
-/

namespace FiveGLean.TS38331.ResumeBearers

open FiveGLean.Spec

structure Bearer where
  id : Nat
  srb1 : Bool := false
  sdt : Bool := false
  ethernetCompression : Bool := false
  uplinkCompression : Bool := false
  continueRohc : Bool := false
  deriving Repr, DecidableEq

inductive Indication where
  | noEthernetCompression (bearer : Nat)
  | noUplinkCompression (bearer : Nat)
  | continueRohc (bearer : Nat) (configured : Bool)
  deriving Repr, DecidableEq

/-- What lower layers are told about the compression of a bearer resumed for
SDT. -/
@[req "REQ-38331-5.3.13.3-021" "REQ-38331-5.3.13.3-022" "REQ-38331-5.3.13.3-023"
  "REQ-38331-5.3.13.3-024"]
def indications (b : Bearer) : List Indication :=
  (if b.ethernetCompression then [] else [.noEthernetCompression b.id]) ++
    (if b.uplinkCompression then [] else [.noUplinkCompression b.id]) ++
    [.continueRohc b.id b.continueRohc]

structure Resumption where
  /-- PDCP re-established. -/
  reestablished : List Nat
  resumed : List Nat
  /-- RLC and PDCP configuration restored from the inactive AS context. -/
  restored : List Nat
  /-- No PDCP status report is triggered. -/
  statusReport : Bool := false
  deriving Repr, DecidableEq

/-- Without SDT only SRB1 is resumed. -/
@[req "REQ-38331-5.3.13.3-018" "REQ-38331-5.3.13.3-019" "REQ-38331-5.3.13.3-020"]
def resume (sdt : Bool) (bearers : List Bearer) : Resumption :=
  let used := bearers.filter fun b => b.srb1 || (sdt && b.sdt)
  { reestablished := used.map (·.id), resumed := used.map (·.id),
    restored := used.map (·.id) }

theorem without_sdt_only_srb1 (bs : List Bearer) :
    (resume false bs).resumed = (bs.filter (·.srb1)).map (·.id) ∧
      (resume false bs).statusReport = false := by
  simp [resume]

/-- Every bearer configured for SDT is re-established without a status report
and resumed. -/
@[req "REQ-38331-5.3.13.3-025" "REQ-38331-5.3.13.3-026"]
theorem sdt_bearers_resumed (bs : List Bearer) (b : Bearer) (h : b ∈ bs) (k : b.sdt = true) :
    b.id ∈ (resume true bs).reestablished ∧ b.id ∈ (resume true bs).resumed ∧
      (resume true bs).statusReport = false := by
  have m : b ∈ bs.filter (fun b => b.srb1 || (true && b.sdt)) :=
    List.mem_filter.mpr ⟨h, by simp [k]⟩
  exact ⟨List.mem_map_of_mem m, List.mem_map_of_mem m, rfl⟩

/-- The request message chosen is the one submitted. -/
@[req "REQ-38331-5.3.13.3-027"]
def request (useLongIdentity : Bool) : String :=
  if useLongIdentity then "RRCResumeRequest1" else "RRCResumeRequest"

/-! ## Examples -/

#guard (resume true [{ id := 1, srb1 := true }, { id := 5, sdt := true }, { id := 6 }]).resumed =
  [1, 5]

end FiveGLean.TS38331.ResumeBearers
