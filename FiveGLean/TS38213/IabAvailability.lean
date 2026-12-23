/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import Mathlib.Data.Nat.Log

/-!
# TS 38.213 clause 14: hard, soft and unavailable resources of an IAB-DU

The type of a symbol (or RB set) of an IAB-DU cell, when a soft resource may be used, the
availability indication of DCI format 2_5 (Table 14-3) and the restriction of simultaneous
transmission.
-/

namespace FiveGLean.TS38213.Iab

/-- The configured type of a symbol or RB set of an IAB-DU cell. -/
inductive Avail | hard | soft | unavailable
  deriving DecidableEq, Repr

/-- What the IAB-MT does during a soft symbol of the IAB-DU cell, per serving cell. -/
structure MtUse where
  transmitsOrReceives : Bool
  changedByDu : Bool

/-- The IAB-MT is not disturbed: it does nothing on every serving cell, or its transmission
or reception does not change because the IAB-DU uses the symbol. -/
@[req "REQ-38213-14-634" "REQ-38213-14-635" "REQ-38213-14-639" "REQ-38213-14-640"]
def mtUndisturbed (cells : List MtUse) : Bool :=
  cells.all fun c => !c.transmitsOrReceives || !c.changedByDu

/-- A soft symbol indicated available by a DCI format 2_5, from the MCG and/or the SCG. -/
structure Indications where
  scgConfigured : Bool
  mcg : Bool
  scg : Bool

/-- Availability from DCI format 2_5: without an SCG one indication is enough; with an SCG
both cell groups indicate it, or one does and the IAB-MT is undisturbed on the cells of the
other. -/
@[req "REQ-38213-14-636" "REQ-38213-14-637" "REQ-38213-14-638"]
def indicatedAvailable (i : Indications) (otherGroup : List MtUse) : Bool :=
  if !i.scgConfigured then i.mcg
  else (i.mcg && i.scg) || ((i.mcg || i.scg) && mtUndisturbed otherGroup)

/-- Whether the IAB-DU may use a symbol of the given type. -/
@[req "REQ-38213-14-631" "REQ-38213-14-633" "REQ-38213-14-642"]
def duMayUse (t : Avail) (cells : List MtUse) (i : Indications) (other : List MtUse) : Bool :=
  match t with
  | .hard => true
  | .unavailable => false
  | .soft => mtUndisturbed cells || indicatedAvailable i other

theorem duMayUse_hard (c o : List MtUse) (i : Indications) : duMayUse .hard c i o = true := rfl

theorem duMayUse_unavailable (c o : List MtUse) (i : Indications) :
    duMayUse .unavailable c i o = false := rfl

/-- A silent IAB-MT leaves every soft symbol usable. -/
theorem duMayUse_soft_silent (i : Indications) (o : List MtUse) (cells : List MtUse)
    (h : ∀ c ∈ cells, c.transmitsOrReceives = false) : duMayUse .soft cells i o = true := by
  have hu : mtUndisturbed cells = true := by
    unfold mtUndisturbed
    rw [List.all_eq_true]
    intro c hc
    simp [h c hc]
  simp [duMayUse, hu]

/-- Symbols carrying SS/PBCH blocks, Type0-PDCCH CSS, periodic CSI-RS, PRACH or SR are
treated as hard. -/
@[req "REQ-38213-14-632" "REQ-38213-14-649"]
def effectiveType (carriesCommonOrPrachOrSr : Bool) (configured : Avail) : Avail :=
  if carriesCommonOrPrachOrSr then .hard else configured

/-- The DCI format 2_5 of a cell group applies to all its serving cells. -/
@[req "REQ-38213-14-641"]
def groupIndication (perCell : List Bool) : Bool := perCell.any id

/-- The type of an RB set: the frequency domain list overrides the slot list, except where the
slot list says soft and the IAB-DU can use the symbol. -/
@[req "REQ-38213-14-643" "REQ-38213-14-646" "REQ-38213-14-647"]
def rbSetType (slotList : Avail) (freqList : Option Avail) (duCanUseSymbol : Bool) : Avail :=
  match freqList with
  | none => slotList
  | some t => if slotList = .soft ∧ duCanUseSymbol then slotList else t

theorem rbSetType_none (s : Avail) (b : Bool) : rbSetType s none b = s := rfl

/-- On an RB set the IAB-MT is also undisturbed when nothing changes on the unavailable or not
indicated soft RB sets. -/
@[req "REQ-38213-14-650" "REQ-38213-14-651" "REQ-38213-14-652" "REQ-38213-14-656"]
def rbSetMayUse (t : Avail) (cells : List MtUse) (i : Indications) (other : List MtUse) : Bool :=
  duMayUse t cells i other

/-- The availability indications of the RB set clause are those of the symbol clause. -/
@[req "REQ-38213-14-648" "REQ-38213-14-653" "REQ-38213-14-654" "REQ-38213-14-655"]
theorem rbSetMayUse_eq (t : Avail) (c o : List MtUse) (i : Indications) :
    rbSetMayUse t c i o = duMayUse t c i o := rfl

/-! ### DCI format 2_5 -/

/-- Size of an AI index field: `max(ceil(log2(maxAIindex + 1)), 1)` bits. -/
@[req "REQ-38213-14-670"]
def aiFieldBits (maxAiIndex : Nat) : Nat := max (Nat.clog 2 (maxAiIndex + 1)) 1

/-- Every index up to the maximum fits in the field. -/
theorem aiIndex_fits (m i : Nat) (h : i ≤ m) : i < 2 ^ aiFieldBits m := by
  have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by omega) _
  have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ aiFieldBits m :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  omega

/-- The soft resource types of Table 14-3. -/
inductive SoftDir | dl | ul | flexible
  deriving DecidableEq, Repr

/-- Table 14-3: bit 0 of the value indicates downlink, bit 1 uplink, bit 2 flexible soft
resources available. -/
@[req "REQ-38213-14-671" "REQ-38213-14-675" "REQ-38213-14-676" "REQ-38213-14-677"]
def resourceAvailability (value : Nat) (d : SoftDir) : Bool :=
  value.testBit (match d with | .dl => 0 | .ul => 1 | .flexible => 2)

/-- The table rows: each value indicates exactly the listed types. -/
@[req "REQ-38213-14-678" "REQ-38213-14-680" "REQ-38213-14-682" "REQ-38213-14-684"]
theorem resourceAvailability_rows :
    (List.range 8).map (fun v => [SoftDir.dl, .ul, .flexible].filter (resourceAvailability v)) =
      [[], [.dl], [.ul], [.dl, .ul], [.flexible], [.dl, .flexible], [.ul, .flexible],
        [.dl, .ul, .flexible]] := by
  decide

/-- Indications of one combination in a slot must agree across the DCI formats. -/
@[req "REQ-38213-14-689"]
def combinationConsistent (values : List Nat) : Bool := values.eraseDups.length ≤ 1

/-! ### Simultaneous operation -/

/-- The conditions under which a restricted beam is not used by the IAB-DU. -/
@[req "REQ-38213-14-694" "REQ-38213-14-695" "REQ-38213-14-696" "REQ-38213-14-698"]
def duDoesNotTransmit (restrictedBeam softNotIndicated carrierUsed tciUsed : Bool) : Bool :=
  restrictedBeam && softNotIndicated && carrierUsed && tciUsed

end FiveGLean.TS38213.Iab
