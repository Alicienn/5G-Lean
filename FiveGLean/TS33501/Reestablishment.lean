/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.DualConnectivity

/-!
# TS 33.501 clause 6.11: security of RRC connection re-establishment

The source gNB prepares K_NG-RAN* keys and 16-bit tokens for several candidate
cells; the UE shows the token of the cell it picks. The integrity algorithm is a
parameter.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-- A cell that may receive the re-establishment request. -/
structure CandidateCell where
  cellId : Octets
  target : TargetCell
  deriving DecidableEq, Repr

/-- Inputs of the token: K_RRCint of the source cell, BEARER, DIRECTION and COUNT
all ones, over source C-RNTI, source PCI and target cell identity. -/
structure TokenInput where
  key : Octets
  bearer : BitVec 5
  direction : Bool
  count : BitVec 32
  cRnti : Octets
  sourcePci : Octets
  targetCellId : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.11-006" "REQ-33501-6.11-007" "REQ-33501-6.11-008" "REQ-33501-6.11-009"]
def tokenInput (krrcInt cRnti sourcePci targetCellId : Octets) : TokenInput :=
  { key := krrcInt, bearer := BitVec.allOnes 5, direction := true, count := BitVec.allOnes 32,
    cRnti, sourcePci, targetCellId }

/-- The token is the 16 least significant bits of the MAC. -/
@[req "REQ-33501-6.11-005" "REQ-33501-6.11-010"]
def token (mac : TokenInput → BitVec 32) (i : TokenInput) : BitVec 16 :=
  (mac i).truncate 16

/-- A prepared entry: the cell, its K_NG-RAN* and its token. -/
structure Prepared where
  cellId : Octets
  kngranStar : Octets
  token : BitVec 16
  deriving DecidableEq, Repr

/-- The source gNB prepares one entry per cell (of the target gNB or its own). -/
@[req "REQ-33501-6.11-002" "REQ-33501-6.11-003" "REQ-33501-6.11-004" "REQ-33501-6.11-001"]
def prepare (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci base : Octets)
    (cells : List CandidateCell) : List Prepared :=
  cells.map fun c =>
    { cellId := c.cellId, kngranStar := kngStar base c.target,
      token := token mac (tokenInput krrcInt cRnti sourcePci c.cellId) }

/-- The UE keeps the source K_gNB until the procedure completes. -/
structure UeReestablishment where
  sourceKgnb : Option Octets
  completed : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-33501-6.11-011"]
def UeReestablishment.release (idle : Bool) (s : UeReestablishment) : UeReestablishment :=
  if s.completed || idle then { s with sourceKgnb := none } else s

/-- The request carries the token of the chosen cell. -/
@[req "REQ-33501-6.11-013"]
def ueRequestToken (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci cellId : Octets) :
    BitVec 16 := token mac (tokenInput krrcInt cRnti sourcePci cellId)

/-- The target's answer. -/
inductive ReestablishmentReply where
  | reestablishment (kgnb : Octets) (ncc : Nat)
  | rrcSetup
  deriving DecidableEq, Repr

/-- A target that holds an entry for the cell validates the token; it
re-establishes only when the token matches and the source algorithms are
supported, else it falls back to RRCSetup. -/
@[req "REQ-33501-6.11-012" "REQ-33501-6.11-014" "REQ-33501-6.11-016" "REQ-33501-6.11-018"]
def targetReestablish (prepared : List Prepared) (cellId : Octets) (tok : BitVec 16)
    (supportsSourceAlgs : Bool) (ncc : Nat) : ReestablishmentReply :=
  match prepared.find? (·.cellId == cellId) with
  | some p =>
    if p.token == tok && supportsSourceAlgs then .reestablishment p.kngranStar ncc else .rrcSetup
  | none => .rrcSetup

/-- A wrong token never re-establishes. -/
theorem wrong_token_setup (p : List Prepared) (c : Octets) (t : BitVec 16) (a : Bool) (n : Nat)
    (h : ∀ x ∈ p, x.cellId = c → x.token ≠ t) : targetReestablish p c t a n = .rrcSetup := by
  unfold targetReestablish
  split
  · rename_i x e
    have hm := List.mem_of_find?_eq_some e
    have hc : x.cellId = c := by simpa using List.find?_some e
    simp [h x hm hc]
  · rfl

/-- The retrieved context and the NCC of the preparation or context fetch go into
the RRCReestablishment. -/
@[req "REQ-33501-6.11-015" "REQ-33501-6.11-017"]
def targetAfterFetch (ctx : RetrievedAsContext) : ReestablishmentReply :=
  .reestablishment ctx.kngranStar ctx.ncc

/-- UE side: synchronize NH when the NCC differs, derive K_NG-RAN* for the chosen
cell and use it as K_gNB with the source algorithms. -/
@[req "REQ-33501-6.11-019" "REQ-33501-6.11-020" "REQ-33501-6.11-021" "REQ-33501-6.11-022"]
def ueReestablishmentKey (kamf : Octets) (current nh : Chain) (ncc : Fin 8) (t : TargetCell) :
    Chain := ueHandover kamf current nh ncc t

/-- The UE and a source that prepared the cell hold the same K_gNB after a
horizontal preparation. -/
theorem reestablishment_keys_agree (kamf : Octets) (current nh : Chain) (c : CandidateCell) :
    (ueReestablishmentKey kamf current nh current.ncc c.target).key =
      kngStar current.key c.target := by
  simp [ueReestablishmentKey, ueHandover]

/-- The UE answers a verified RRCReestablishment with a protected Complete, and
starts again on RRCSetup. -/
inductive UeReaction where
  | completeProtected
  | rejectUnverified
  | setupAsIdle
  deriving DecidableEq, Repr

@[req "REQ-33501-6.11-023" "REQ-33501-6.11-024" "REQ-33501-6.11-025" "REQ-33501-6.11-026"]
def ueOnReply (macOk : Bool) : ReestablishmentReply → UeReaction
  | .reestablishment _ _ => if macOk then .completeProtected else .rejectUnverified
  | .rrcSetup => .setupAsIdle

/-! ## Request handling with and without a prepared cell (clause 6.11) -/

/-- What the target gNB does with an RRCReestablishmentRequest: validate the token
itself when it prepared the cell, otherwise ask the source gNB (Xn-AP Retrieve UE
Context Request with C-RNTI, PCI, token and target Cell-ID). -/
inductive TargetDecision where
  | validateLocally (p : Prepared)
  | retrieveFromSource
  deriving DecidableEq, Repr

@[req "REQ-33501-6.11-012" "REQ-33501-6.11-014" "REQ-33501-6.11-015"]
def targetOnRequest (prepared : List Prepared) (cellId : Octets) : TargetDecision :=
  match prepared.find? (·.cellId == cellId) with
  | some p => .validateLocally p
  | none => .retrieveFromSource

/-- The source gNB verifies the token with its own K_RRCint; on success it derives
K_NG-RAN* for the target cell (vertical with an unused pair, else horizontal) and
returns the context. -/
@[req "REQ-33501-6.11-016" "REQ-33501-6.11-017" "REQ-33501-6.11-018"]
def sourceOnRetrieve (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci : Octets)
    (current : Chain) (unused : Option Chain) (targetCellId : Octets) (t : TargetCell)
    (tok : BitVec 16) : Option Chain :=
  if tok == token mac (tokenInput krrcInt cRnti sourcePci targetCellId) then
    some (sourceDerive current unused t)
  else none

/-- The UE's token is accepted by the source. -/
theorem source_accepts_ue_token (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci : Octets)
    (current : Chain) (unused : Option Chain) (cellId : Octets) (t : TargetCell) :
    sourceOnRetrieve mac krrcInt cRnti sourcePci current unused cellId t
        (ueRequestToken mac krrcInt cRnti sourcePci cellId) =
      some (sourceDerive current unused t) := by
  simp [sourceOnRetrieve, ueRequestToken]

/-- A token for another cell, as the mac outputs differ, is refused. -/
theorem source_refuses_wrong_token (mac : TokenInput → BitVec 32)
    (krrcInt cRnti sourcePci : Octets) (current : Chain) (unused : Option Chain)
    (cellId : Octets) (t : TargetCell) (tok : BitVec 16)
    (h : tok ≠ token mac (tokenInput krrcInt cRnti sourcePci cellId)) :
    sourceOnRetrieve mac krrcInt cRnti sourcePci current unused cellId t tok = none := by
  simp [sourceOnRetrieve, h]

/-- At N2 handover the target gNB discards the keys prepared by the source and
derives them from the fresh {NH, NCC} of the AMF; at Xn handover it uses them. -/
@[req "REQ-33501-6.11-004"]
def targetPrepared (n2 : Bool) (fromSource : List Prepared) : List Prepared :=
  if n2 then [] else fromSource

theorem n2_discards_prepared (l : List Prepared) : targetPrepared true l = [] := rfl

/-- Completeness: a UE that picks a prepared cell and shows its token is
re-established with the prepared key when the source algorithms are supported. -/
theorem prepared_cell_accepted (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci base : Octets)
    (cells : List CandidateCell) (c : CandidateCell) (hc : c ∈ cells)
    (hu : (cells.map (·.cellId)).Nodup) (ncc : Nat) :
    targetReestablish (prepare mac krrcInt cRnti sourcePci base cells) c.cellId
        (ueRequestToken mac krrcInt cRnti sourcePci c.cellId) true ncc =
      .reestablishment (kngStar base c.target) ncc := by
  have hf : (prepare mac krrcInt cRnti sourcePci base cells).find? (·.cellId == c.cellId) =
      some { cellId := c.cellId, kngranStar := kngStar base c.target,
             token := token mac (tokenInput krrcInt cRnti sourcePci c.cellId) } := by
    unfold prepare
    induction cells with
    | nil => simp at hc
    | cons x xs ih =>
      rw [List.map_cons, List.find?_cons]
      by_cases hx : x = c
      · subst hx; simp
      · have hne : (x.cellId == c.cellId) = false := by
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hu
          have hcx : c ∈ xs := by simpa [Ne.symm hx] using hc
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun e => hu.1 ⟨c, hcx, e.symm⟩
        simp only [hne]
        exact ih (by simpa [Ne.symm hx] using hc) (by simp only [List.map_cons, List.nodup_cons] at hu; exact hu.2)
  unfold targetReestablish
  rw [hf]
  simp [ueRequestToken]

end FiveGLean.TS33501
