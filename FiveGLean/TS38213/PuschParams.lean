/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 7.1.1: the parameter set of a PUSCH

Which index `j` a PUSCH transmission uses, and where its `P_O` and `α` come from:

* `P_O_NOMINAL` for `j = 0, 1` and `j ≥ 2`, `α(0)`;
* one or two SRS resource sets: which configured grant value, `P0-PUSCH-AlphaSet` or
  `P0-PUSCH-Set` entry applies to each set;
* the mapping from the SRI field(s) to parameter set identifiers;
* which `P_O`, `α` and state the transmission towards each of two path loss RS uses.

Powers are in mdBm / milli-dB and `α` in percent.
-/

namespace FiveGLean.TS38213.PuschParam

/-! ### The index `j` -/

/-- What determines `j` for a PUSCH transmission. -/
structure JCtx where
  /-- connected through a Type-1 (resp. Type-2) random access procedure and not provided
  `P0-PUSCH-AlphaSet` -/
  initialViaType1 : Bool := false
  initialViaType2 : Bool := false
  /-- (re)transmission of a RAR UL grant PUSCH -/
  rarGrant : Bool := false
  /-- PUSCH of the Type-2 random access procedure -/
  msgA : Bool := false
  /-- configured by `ConfiguredGrantConfig` -/
  configured : Bool := false
  /-- two SRS resource sets with usage codebook or nonCodebook -/
  twoSrsSets : Bool := false
  /-- the scheduling DCI format has an SRI field -/
  hasSri : Bool := false
  /-- `SRI-PUSCH-PowerControl` provided -/
  sriPc : Bool := false
  deriving Repr

/-- `j = 0`: Type-1 based initial access or a RAR UL grant (re)transmission. -/
@[req "REQ-38213-7.1.1-016" "REQ-38213-7.1.1-017"]
def usesType1Set (c : JCtx) : Bool := c.initialViaType1 || c.rarGrant

/-- `j = 0` with the MsgA values: Type-2 based initial access or the MsgA PUSCH. -/
@[req "REQ-38213-7.1.1-019" "REQ-38213-7.1.1-020"]
def usesType2Set (c : JCtx) : Bool := c.initialViaType2 || c.msgA

/-- `j = 2`: not two SRS resource sets and no SRI field (RAR retransmissions excluded), or no
`SRI-PUSCH-PowerControl`. -/
@[req "REQ-38213-7.1.1-048"]
def usesDefaultSet (c : JCtx) : Bool := !c.twoSrsSets && ((!c.hasSri && !c.rarGrant) || !c.sriPc)

/-- The index `j`: 0 for random access, 1 for a configured grant, 2 by default, otherwise
`sriJ`, the value of `{2, …, J − 1}` selected by the SRI field. -/
@[req "REQ-38213-7.1.1-022"]
def jOf (c : JCtx) (sriJ : Nat) : Nat :=
  if usesType1Set c || usesType2Set c then 0
  else if c.configured then 1
  else if usesDefaultSet c then 2
  else sriJ

/-- A configured grant PUSCH has `j = 1`. -/
theorem jOf_configured (c : JCtx) (s : Nat) (h : c.configured = true)
    (h1 : usesType1Set c = false) (h2 : usesType2Set c = false) : jOf c s = 1 := by
  simp [jOf, h, h1, h2]

/-! ### `P_O_NOMINAL` and `α(0)` -/

/-- `P_O_NOMINAL(0)` after Type-1 access: `preambleReceivedTargetPower` plus `Δ_PREAMBLE_Msg3`
(0 dB if `msg3-DeltaPreamble` and `deltaPreamble` are absent). -/
@[req "REQ-38213-7.1.1-017" "REQ-38213-7.1.1-018"]
def nominal0 (preambleTarget : Int) (deltaPreambleMsg3 : Option Int) : Int :=
  preambleTarget + deltaPreambleMsg3.getD 0

/-- `P_O_NOMINAL(0)` for Type-2 access: the MsgA target (else the preamble target) plus
`Δ_MsgA_PUSCH` (else `Δ_PREAMBLE_Msg3`). -/
@[req "REQ-38213-7.1.1-020" "REQ-38213-7.1.1-021"]
def nominal0MsgA (msgATarget : Option Int) (preambleTarget : Int) (msgADelta : Option Int)
    (deltaPreambleMsg3 : Option Int) : Int :=
  msgATarget.getD preambleTarget + msgADelta.getD (deltaPreambleMsg3.getD 0)

/-- `P_O_NOMINAL(1)`: `p0-NominalWithoutGrant`, else `P_O_NOMINAL(0)`. -/
@[req "REQ-38213-7.1.1-022"]
def nominal1 (withoutGrant : Option Int) (nom0 : Int) : Int := withoutGrant.getD nom0

/-- `P_O_NOMINAL(j)` for `j ≥ 2`: `p0-NominalWithGrant`, else `P_O_NOMINAL(0)`. -/
@[req "REQ-38213-7.1.1-033"]
def nominalGrant (withGrant : Option Int) (nom0 : Int) : Int := withGrant.getD nom0

/-- `P_O(j)` is the sum of the nominal and the UE component. -/
@[req "REQ-38213-7.1.1-015"]
def p0Sum (nominal ue : Int) : Int := nominal + ue

/-- `α(0)`: `msgA-Alpha` when `P_O_NOMINAL` uses the MsgA delta, else `msg3-Alpha` (its SBFD
variant in SBFD symbols), else 1. -/
@[req "REQ-38213-7.1.1-074" "REQ-38213-7.1.1-075" "REQ-38213-7.1.1-076"]
def alpha0 (nominalIsMsgA : Bool) (msgAAlpha msg3Alpha msg3AlphaSbfd : Option Int)
    (sbfd : Bool) : Int :=
  match (if nominalIsMsgA then msgAAlpha else none) with
  | some a => a
  | none =>
    match msg3Alpha with
    | some a => if sbfd then msg3AlphaSbfd.getD a else a
    | none => 100

theorem alpha0_default (m s : Bool) : alpha0 m none none none s = 100 := by
  cases m <;> cases s <;> rfl

/-! ### Two SRS resource sets -/

/-- The SRS resource set indicator field of a DCI format. -/
inductive SetIndicator
  | i00 | i01 | i10 | i11
  deriving Repr, DecidableEq

/-- The SRS resource sets the indicator selects: set 1 for `00`, set 2 for `01`, both for
`10` and `11`. -/
def selectedSets : SetIndicator → List Nat
  | .i00 => [1]
  | .i01 => [2]
  | .i10 | .i11 => [1, 2]

/-- The first of the two values for set 1, the second for set 2. -/
def pick {α : Type} (first second : α) (set : Nat) : α := if set = 2 then second else first

/-- Configured grant scheduled with an indicator: `P_O_UE(1)` from `p0-PUSCH-Alpha` for set 1
and from `p0-PUSCH-Alpha2` for set 2. -/
@[req "REQ-38213-7.1.1-024" "REQ-38213-7.1.1-025" "REQ-38213-7.1.1-026"]
def cgP0 (ind : SetIndicator) (alpha1 alpha2 : Int) : List Int :=
  (selectedSets ind).map (pick alpha1 alpha2)

/-- The `α(1)` values of the same transmissions. -/
@[req "REQ-38213-7.1.1-079" "REQ-38213-7.1.1-080" "REQ-38213-7.1.1-081"]
def cgAlpha (ind : SetIndicator) (alpha1 alpha2 : Int) : List Int :=
  (selectedSets ind).map (pick alpha1 alpha2)

/-- The loop indexes of the same transmissions: `powerControlLoopToUse` for set 1 and
`powerControlLoopToUse2` for set 2. -/
@[req "REQ-38213-7.1.1-161" "REQ-38213-7.1.1-162" "REQ-38213-7.1.1-163"]
def cgLoop (ind : SetIndicator) (loop1 loop2 : Nat) : List Nat :=
  (selectedSets ind).map (pick loop1 loop2)

theorem cgP0_length (i : SetIndicator) (a b : Int) :
    (cgP0 i a b).length = (selectedSets i).length := by
  simp [cgP0]

/-- Configured grant Type 1 with two sets: a first value associated with the first
`srs-ResourceIndicator` and a second with the second one. -/
@[req "REQ-38213-7.1.1-028" "REQ-38213-7.1.1-029"]
def cgType1P0 (p0a p0b : Int) : Int × Int := (p0a, p0b)

@[req "REQ-38213-7.1.1-083" "REQ-38213-7.1.1-084"]
def cgType1Alpha (a b : Int) : Int × Int := (a, b)

@[req "REQ-38213-7.1.1-165" "REQ-38213-7.1.1-166"]
def cgType1Loop (l1 l2 : Nat) : Nat × Nat := (l1, l2)

/-- Retransmission or activation by DCI format 0_0: only the first value. -/
@[req "REQ-38213-7.1.1-031"]
def cgDci00P0 (p0a _p0b : Int) : Int := p0a

@[req "REQ-38213-7.1.1-086"]
def cgDci00Alpha (a _b : Int) : Int := a

@[req "REQ-38213-7.1.1-168"]
def cgDci00Loop (l1 _l2 : Nat) : Nat := l1

/-! ### Open-loop parameter set indication -/

/-- Where a `P_O_UE(j)` value comes from for SRS resource set `set`. -/
inductive P0Source
  /-- the `P0-PUSCH-AlphaSet` at this (1-based) position of `p0-AlphaSets` -/
  | alphaSet (pos : Nat)
  /-- the first or second value of the `P0-PUSCH-Set` with the lowest identifier of
  `p0-PUSCH-SetList` (set 1) or `p0-PUSCH-SetList2` (set 2) -/
  | p0Set (set value : Nat)
  deriving Repr, DecidableEq

/-- The value selected by the open-loop power control parameter set indication field `olpc`
(`none` when `P0-PUSCH-Set` or the field is absent) for SRS resource set `set`: `0`/`00` the
alpha set, `1`/`01` the first and `10`/`11` the second value of the `P0-PUSCH-Set`. -/
@[req "REQ-38213-7.1.1-050" "REQ-38213-7.1.1-051" "REQ-38213-7.1.1-052"
  "REQ-38213-7.1.1-053"]
def olpcSource (olpc : Option Nat) (set : Nat) : P0Source :=
  match olpc with
  | none | some 0 => .alphaSet set
  | some 1 => .p0Set set 1
  | some _ => .p0Set set 2

/-- No SRI field and two SRS resource sets with indicator `10`/`11`: one source per set. -/
@[req "REQ-38213-7.1.1-056" "REQ-38213-7.1.1-057" "REQ-38213-7.1.1-058"
  "REQ-38213-7.1.1-059"]
def olpcBoth (olpc : Option Nat) : P0Source × P0Source := (olpcSource olpc 1, olpcSource olpc 2)

/-- Indicator `00`: only the first set. -/
@[req "REQ-38213-7.1.1-062" "REQ-38213-7.1.1-063" "REQ-38213-7.1.1-064"
  "REQ-38213-7.1.1-065"]
def olpcFirstOnly (olpc : Option Nat) : P0Source := olpcSource olpc 1

/-- Indicator `01`: only the second set. -/
@[req "REQ-38213-7.1.1-068" "REQ-38213-7.1.1-069" "REQ-38213-7.1.1-070"
  "REQ-38213-7.1.1-071"]
def olpcSecondOnly (olpc : Option Nat) : P0Source := olpcSource olpc 2

theorem olpcSource_absent (s : Nat) : olpcSource none s = .alphaSet s := rfl

/-- `α(j)` without SRI field: the alpha sets at the positions of the selected SRS sets; a
single alpha set when there is only one SRS resource set. -/
@[req "REQ-38213-7.1.1-096" "REQ-38213-7.1.1-097" "REQ-38213-7.1.1-098"]
def defaultAlphaPositions (twoSets : Bool) (ind : SetIndicator) : List Nat :=
  if twoSets then selectedSets ind else [1]

/-! ### SRI field mapping -/

/-- `sri-PUSCH-PowerControl`: the `p0-PUSCH-AlphaSetId` mapped to each SRI field value. -/
abbrev SriMap := List (Nat × Nat)

/-- The set identifier mapped to an SRI field value. -/
@[req "REQ-38213-7.1.1-034" "REQ-38213-7.1.1-095"]
def setOfSri (m : SriMap) (sri : Nat) : Option Nat := (m.find? fun e => e.1 == sri).map (·.2)

/-- Two SRI fields (codebook sets): the first and second set identifiers. -/
@[req "REQ-38213-7.1.1-036" "REQ-38213-7.1.1-090" "REQ-38213-7.1.1-091"]
def setsOfTwoSri (m : SriMap) (sri1 sri2 : Nat) : Option Nat × Option Nat :=
  (setOfSri m sri1, setOfSri m sri2)

/-- Non-codebook sets: the second SRI field is read, through TS 38.212 Tables 7.3.1.1.2-28
to -31 (`second`), as a value for the number of layers of the first field. -/
@[req "REQ-38213-7.1.1-038" "REQ-38213-7.1.1-039" "REQ-38213-7.1.1-093"
  "REQ-38213-7.1.1-094"]
def setsOfTwoSriNonCodebook (m : SriMap) (second : Nat → Nat → Nat) (sri1 field2 : Nat) :
    Option Nat × Option Nat :=
  (setOfSri m sri1, setOfSri m (second sri1 field2))

/-- With the open-loop field equal to 1 and an SRI field, `P_O_UE` is the first value of the
`P0-PUSCH-Set` whose identifier is mapped to the SRI value. -/
@[req "REQ-38213-7.1.1-040"]
def p0OfSriOlpc (p0Sets : List (Nat × List Int)) (m : SriMap) (sri : Nat) : Option Int :=
  (setOfSri m sri).bind fun id => (p0Sets.find? fun s => s.1 == id).bind fun s => s.2.head?

/-- Two SRI fields and the open-loop field: `0` uses the alpha sets, `1` the first values of
the `P0-PUSCH-Set`s of the two lists. -/
@[req "REQ-38213-7.1.1-043" "REQ-38213-7.1.1-044"]
def twoSriOlpc (olpcOne : Bool) (fromAlphaSet fromP0Set : Int × Int) : Int × Int :=
  if olpcOne then fromP0Set else fromAlphaSet

/-- The non-codebook variant of the same choice. -/
@[req "REQ-38213-7.1.1-046" "REQ-38213-7.1.1-047"]
def twoSriOlpcNonCodebook (olpcOne : Bool) (fromAlphaSet fromP0Set : Int × Int) : Int × Int :=
  twoSriOlpc olpcOne fromAlphaSet fromP0Set

/-! ### Two path loss reference signals -/

/-- The values used towards one of two path loss RS. -/
structure PerRs where
  p0 : Int
  alphaPct : Int
  f : Int
  deriving Repr, DecidableEq

/-- Towards the first RS: the first `P_O_UE`, `α` and the state of loop `l`. -/
@[req "REQ-38213-7.1.1-206"]
def firstRs (p0 alpha f : Int × Int) : PerRs := ⟨p0.1, alpha.1, f.1⟩

/-- Towards the second RS: the second values, with its own state only when two adjustment
states are provided, otherwise the state of loop 0. -/
@[req "REQ-38213-7.1.1-207"]
def secondRs (p0 alpha f : Int × Int) (twoStates : Bool) (f0 : Int) : PerRs :=
  ⟨p0.2, alpha.2, if twoStates then f.2 else f0⟩

theorem secondRs_one_state (p0 alpha f : Int × Int) (f0 : Int) :
    (secondRs p0 alpha f false f0).f = f0 := rfl

end FiveGLean.TS38213.PuschParam
