/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.13.3: bearers of a resume request

PDCP of SRB1 is always re-established and SRB1 resumed. With small data
transmission the radio bearers configured for SDT are restored and resumed as
well, and lower layers are told how to treat their header and data compression.
-/

namespace FiveGLean.TS38331.ResumeBearers

open FiveGLean.Spec

/-- Where `sdt-DRB-ContinueROHC` lets header compression go on. -/
inductive ContinueRohc where
  | cell
  | rna
  deriving Repr, DecidableEq

structure Bearer where
  id : Nat
  srb1 : Bool := false
  sdt : Bool := false
  ethernetCompression : Bool := false
  uplinkCompression : Bool := false
  rohc : Bool := false
  continueRohc : Option ContinueRohc := none
  deriving Repr, DecidableEq

/-- Where the resume is initiated, compared with the PCell of the
`RRCRelease`. -/
structure Place where
  sameCell : Bool := false
  sameRna : Bool := false
  deriving Repr, DecidableEq

inductive Indication where
  | reestablishPdcp (bearer : Nat) (statusReport : Bool)
  | resume (bearer : Nat)
  /-- Restore the RLC bearer and PDCP configuration from the context. -/
  | restore (bearer : Nat)
  | noEthernetCompression (bearer : Nat)
  | noUplinkCompression (bearer : Nat)
  | continueRohc (bearer : Nat) (configured : Bool)
  deriving Repr, DecidableEq

/-- Whether header compression continues at this place. -/
def rohcContinues (p : Place) : Option ContinueRohc → Bool
  | some .cell => p.sameCell
  | some .rna => p.sameRna
  | none => false

/-- What lower layers are told about the compression of a DRB resumed for SDT:
a configured Ethernet or uplink data compression is not to be considered
configured. -/
@[req "REQ-38331-5.3.13.3-021" "REQ-38331-5.3.13.3-022" "REQ-38331-5.3.13.3-023"
  "REQ-38331-5.3.13.3-024"]
def indications (p : Place) (b : Bearer) : List Indication :=
  (if b.ethernetCompression then [.noEthernetCompression b.id] else []) ++
    (if b.uplinkCompression then [.noUplinkCompression b.id] else []) ++
    (if b.rohc then [.continueRohc b.id (rohcContinues p b.continueRohc)] else [])

/-- The steps for one bearer resumed for SDT: SRB1 is re-established and
resumed with the others. -/
def sdtSteps (p : Place) (b : Bearer) : List Indication :=
  .restore b.id :: (if b.srb1 then [] else indications p b ++ [.reestablishPdcp b.id false])

/-- The bearers that the resume request resumes. -/
def used (sdt : Bool) (bearers : List Bearer) : List Bearer :=
  bearers.filter fun b => b.srb1 || (sdt && b.sdt)

/-- The steps of the resume request on the bearers. -/
@[req "REQ-38331-5.3.13.3-018" "REQ-38331-5.3.13.3-019" "REQ-38331-5.3.13.3-020"]
def steps (p : Place) (sdt : Bool) (srb1 : Nat) (bearers : List Bearer) : List Indication :=
  [.reestablishPdcp srb1 false, .resume srb1]
  ++ (if sdt then
      (used true bearers).flatMap (sdtSteps p)
        ++ ((used true bearers).filter (!·.srb1)).map (.resume ·.id)
    else [])

/-- Without SDT only SRB1 is touched. -/
theorem without_sdt_only_srb1 (p : Place) (s : Nat) (bs : List Bearer) :
    steps p false s bs = [.reestablishPdcp s false, .resume s] := by
  simp [steps]

/-- Every bearer configured for SDT is re-established without a status report
and resumed. -/
@[req "REQ-38331-5.3.13.3-025" "REQ-38331-5.3.13.3-026"]
theorem sdt_bearers_resumed (p : Place) (s : Nat) (bs : List Bearer) (b : Bearer) (h : b ∈ bs)
    (k : b.sdt = true) (n : b.srb1 = false) :
    .reestablishPdcp b.id false ∈ steps p true s bs ∧ .resume b.id ∈ steps p true s bs := by
  have m : b ∈ used true bs := List.mem_filter.mpr ⟨h, by simp [k]⟩
  refine ⟨?_, ?_⟩
  · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, m, ?_⟩))
    simp [sdtSteps, n]
  · exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨m, by simp [n]⟩, rfl⟩))

/-! ## Examples -/

#guard indications {} { id := 5, ethernetCompression := true } = [.noEthernetCompression 5]
#guard indications { sameRna := true } { id := 5, rohc := true, continueRohc := some .cell }
  = [.continueRohc 5 false]
#guard (steps {} true 1 [{ id := 5, sdt := true }, { id := 6 }]).contains (.resume 5)

end FiveGLean.TS38331.ResumeBearers
