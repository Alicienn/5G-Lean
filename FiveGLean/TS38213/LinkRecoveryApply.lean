/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.LinkRecovery

/-!
# TS 38.213 clause 6: beams after a link recovery

What the UE applies 28 symbols after the response of the network: the quasi co-location of DL
receptions, the spatial filter and the path loss reference of UL transmissions and the power
control parameters.
-/

namespace FiveGLean.TS38213.Recovery

/-- A reference for reception or transmission: a beam (an RS index). -/
abbrev Beam := Nat

/-- The application symbol: 28 symbols after the last symbol of the PDCCH reception, the last
of the two candidates when they are linked. -/
@[req "REQ-38213-6-046" "REQ-38213-6-047" "REQ-38213-6-035" "REQ-38213-6-038"]
def applicationSymbol (candidateEnds : List Nat) : Option Nat :=
  candidateEnds.max?.map newBeamSymbol

theorem applicationSymbol_after (l : List Nat) (a e : Nat) (h : applicationSymbol l = some a)
    (he : e ∈ l) : e + 28 ≤ a := by
  unfold applicationSymbol at h
  cases hm : l.max? with
  | none => rw [hm] at h; cases h
  | some m =>
    rw [hm] at h
    injection h with h
    have hle : e ≤ m := (List.max?_eq_some_iff.1 hm).2 e he
    subst h
    simp only [newBeamSymbol]
    omega

/-- The SCS of the 28 symbols: the smallest of the PDCCH reception BWP and of the other DL
BWPs involved. -/
@[req "REQ-38213-6-069" "REQ-38213-6-081" "REQ-38213-6-095" "REQ-38213-6-109"]
def applicationMu (pdcchMu : Nat) (others : List Nat) : Nat := others.foldl min pdcchMu

theorem applicationMu_le (m : Nat) (l : List Nat) : applicationMu m l ≤ m := by
  unfold applicationMu
  induction l generalizing m with
  | nil => exact Nat.le_refl _
  | cons a t ih => exact Nat.le_trans (ih (min m a)) (Nat.min_le_left _ _)

/-- What is in use: the DL reception quasi co-location, the UL spatial filter and the RS of the
path loss. -/
structure Beams where
  dlQcl : Beam
  ulFilter : Beam
  plRs : Beam
  deriving DecidableEq, Repr

/-- After the application symbol all three follow `q_new`, the UL filter being that of the last
PRACH for a PCell. -/
@[req "REQ-38213-6-039" "REQ-38213-6-040" "REQ-38213-6-041" "REQ-38213-6-042"]
def pcellBeams (before : Beams) (qNew lastPrachFilter : Beam) (now application : Nat) : Beams :=
  if application ≤ now then ⟨qNew, lastPrachFilter, qNew⟩ else before

theorem pcellBeams_before (b : Beams) (q f : Beam) (now a : Nat) (h : now < a) :
    pcellBeams b q f now a = b := by
  simp [pcellBeams, Nat.not_le.2 h]

/-- On an SCell of a MAC CE recovery the UL filter and the path loss follow `q_new`. -/
@[req "REQ-38213-6-063" "REQ-38213-6-064" "REQ-38213-6-072" "REQ-38213-6-073"]
def scellBeams (before : Beams) (qNew : Option Beam) (now application : Nat) : Beams :=
  match qNew with
  | some q => if application ≤ now then ⟨q, q, q⟩ else before
  | none => before

/-- With two TRPs each set of CORESETs follows its own `q_new`; a set without one keeps its
beam. -/
@[req "REQ-38213-6-078" "REQ-38213-6-079" "REQ-38213-6-080" "REQ-38213-6-082"]
def trpBeams (first second : Beams) (q1 q2 : Option Beam) (now application : Nat) :
    Beams × Beams :=
  (scellBeams first q1 now application, scellBeams second q2 now application)

theorem trpBeams_no_q (a b : Beams) (now ap : Nat) : trpBeams a b none none now ap = (a, b) := rfl

/-- The CORESETs of a TRP use their own `TCI-State` and `q_new`. -/
@[req "REQ-38213-6-083" "REQ-38213-6-084" "REQ-38213-6-097" "REQ-38213-6-098"]
def trpRxBeam (firstCoresets : Bool) (q1 q2 current : Option Beam) : Option Beam :=
  if firstCoresets then q1.or current else q2.or current

/-- The UL power control parameters after recovery: `q_u = 0`, `q_d = q_new`, `l = 0` for the
PUCCH of the response. -/
structure PucchParams where
  qu : Nat
  qd : Beam
  l : Nat
  deriving DecidableEq, Repr

/-- PUCCH power parameters of clause 7.2.1 after a recovery. -/
@[req "REQ-38213-6-036" "REQ-38213-6-037" "REQ-38213-6-049" "REQ-38213-6-050"]
def pucchAfterRecovery (qNew : Beam) : PucchParams := ⟨0, qNew, 0⟩

/-- The power control sets indexed by `ul-powercontrolId`: the smallest id is used. -/
@[req "REQ-38213-6-101" "REQ-38213-6-102" "REQ-38213-6-103" "REQ-38213-6-106"]
def smallestControlId (ids : List Nat) : Option Nat := ids.min?

/-- The `p0Alpha` set for PUSCH, the SBFD one when configured for the SBFD symbols. -/
@[req "REQ-38213-6-043" "REQ-38213-6-044" "REQ-38213-6-045" "REQ-38213-6-055"]
def p0AlphaSet {α : Type} (common : α) (sbfd : Option α) (inSbfd : Bool) : α :=
  if inSbfd then sbfd.getD common else common

/-- The new beam is used for the RS set of the CORESET with index 0 and for the PDCCH of the
recovery search space. -/
@[req "REQ-38213-6-033" "REQ-38213-6-034"]
def recoverySpaceBeam (qNew : Beam) (afterDetection : Bool) (current : Beam) : Beam :=
  if afterDetection then qNew else current

/-- A LRR on PUCCH is used for the SCell unless the PUCCH on the PCell was not transmitted. -/
@[req "REQ-38213-6-065" "REQ-38213-6-066" "REQ-38213-6-067" "REQ-38213-6-068"]
def pucchScellUsesNewBeam (spatialRelationProvided lrrNotSentOrOnPcell scellIndicated : Bool) :
    Bool :=
  !spatialRelationProvided && lrrNotSentOrOnPcell && scellIndicated

end FiveGLean.TS38213.Recovery
