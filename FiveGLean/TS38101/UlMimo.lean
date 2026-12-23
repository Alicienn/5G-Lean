/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.MimoConfig
import FiveGLean.TS38101.Mpr
import FiveGLean.TS38101.Windows

/-!
# TS 38.101-1: maximum output power with UL MIMO (clauses 6.2D, 6.2F.xD,
6.2G.3, 6.2G.4, 6.2H.1)

* `mimoMprRef` picks the MPR table of clause 6.2D.2 from the power class, the
  number of Tx antennas and the uplink full power features. It is `none` where
  the clause names no table; `mimoMprRef_threeTx_gap` shows one such case.
* The measured power windows reuse the single antenna bounds of clause 6.2.4
  with the tolerance table of the number of Tx antennas.
* The test configurations named by the clauses are in `Data.MimoConfig`.
-/

namespace FiveGLean.TS38101

/-! ## Test configurations -/

/-- The UL MIMO configuration tables a clause refers to. -/
inductive MimoSetup
  | codebook
  | codebookAndFullPower
  | atgCodebookAndFullPower
  deriving DecidableEq, Repr

/-- The codebook configurations of a setup. -/
def MimoSetup.codebookConfigs : MimoSetup → List CodebookConfig
  | .atgCodebookAndFullPower => atgUlMimoConfigs
  | _ => ulMimoConfigs

/-- The full power configurations of a setup. -/
def MimoSetup.fullPowerConfigs : MimoSetup → List FullPowerConfig
  | .codebook => []
  | .codebookAndFullPower => ulfptxConfigs
  | .atgCodebookAndFullPower => atgUlfptxConfigs

/-- UL MIMO maximum output power tests. -/
@[req "REQ-38101-1-6.2D.1-001" "REQ-38101-1-6.2D.1-005"]
def ulMimoPowerSetup : MimoSetup := .codebookAndFullPower

/-- UL MIMO MPR tests. -/
@[req "REQ-38101-1-6.2D.2-001"]
def ulMimoMprSetup : MimoSetup := .codebook

/-- UL MIMO A-MPR tests. -/
@[req "REQ-38101-1-6.2D.3-002" "REQ-38101-1-6.2D.3-005"]
def ulMimoAmprSetup : MimoSetup := .codebookAndFullPower

/-- UL MIMO configured power tests. -/
@[req "REQ-38101-1-6.2D.4-003" "REQ-38101-1-6.2D.4-004"]
def ulMimoPcmaxSetup : MimoSetup := .codebookAndFullPower

/-- Shared spectrum UL MIMO MPR and A-MPR tests. -/
@[req "REQ-38101-1-6.2F.2D-001" "REQ-38101-1-6.2F.3D-002" "REQ-38101-1-6.2F.3D-004"]
def sharedMimoSetup : MimoSetup := .codebookAndFullPower

/-- Shared spectrum UL MIMO configured power tests. -/
@[req "REQ-38101-1-6.2F.4D-003" "REQ-38101-1-6.2F.4D-004"]
def sharedMimoPcmaxSetup : MimoSetup := .codebookAndFullPower

/-- Intra-band contiguous CA with UL MIMO: 2 layer configurations. -/
@[req "REQ-38101-1-6.2H.1.1-002" "REQ-38101-1-6.2H.1.2-001" "REQ-38101-1-6.2H.1.3-002"]
def caMimoSetup : MimoSetup := .codebookAndFullPower

/-- Air to ground UL MIMO configured power tests. -/
@[req "REQ-38101-1-6.2J.2D-003" "REQ-38101-1-6.2J.2D-004"]
def atgMimoSetup : MimoSetup := .atgCodebookAndFullPower

/-- The precoders of the UL MIMO test configurations (layers and TPMI index),
all scheduled by DCI format 0_1. -/
@[req "REQ-38101-1-6.2D.1-003" "REQ-38101-1-6.2D.1-004"]
def ulMimoPrecoders : List (Nat × Nat) := ulMimoConfigs.map fun c => (c.layers, c.tpmi)

/-- Each test precoder has TPMI index 0, for 2, 3 and 4 layers. -/
theorem ulMimoPrecoders_eq : ulMimoPrecoders = [(2, 0), (3, 0), (4, 0)] := rfl

/-- Power is measured over at least one subframe (1 ms). -/
@[req "REQ-38101-1-6.2D.1-002" "REQ-38101-1-6.2D.1-006" "REQ-38101-1-6.2H.1.1-001"]
def mimoPeriodAccepted (periodUs : Nat) : Bool := decide (1000 ≤ periodUs)

/-- A UE with 2Tx and uplink full power scheduled for single antenna port
transmission meets the requirement if one of its connectors does. -/
@[req "REQ-38101-1-6.2D.1-007" "REQ-38101-1-6.2D.2-005" "REQ-38101-1-6.2D.3-006"]
def singlePortMet (connectorMeets : List Bool) : Bool := connectorMeets.any id

/-! ## MPR (clause 6.2D.2) -/

/-- The uplink full power features a UE indicates for a band. -/
structure FullPowerCaps where
  fullPwrMode : Bool := false
  mode1 : Bool := false
  mode2Tpmi : Bool := false
  deriving DecidableEq, Repr

/-- The inputs of the table choice of clause 6.2D.2. `txd` is the Tx diversity
indication, `modifiedBit` bit of Table L.1-1 for the band, `isolation20dB` the
form factor of the 4Tx tables and `limitedToPc2` a power class 1.5 UE limited
to power class 2 by clause 6.2.1. -/
structure MimoUe where
  cls : PowerClass
  tx : Nat
  caps : FullPowerCaps := {}
  txd : Bool := false
  modifiedBit : Bool := false
  isolation20dB : Bool := false
  limitedToPc2 : Bool := false
  deriving DecidableEq, Repr

/-- The MPR tables named by clause 6.2D.2. -/
inductive MimoMprRef
  | pc3
  | pc2Single
  | pc2Mimo
  | pc15TwoTx
  | pc15TwoTxFwa
  | pc15FourTx
  | pc15FourTxFwa
  deriving DecidableEq, Repr

/-- The values of a referenced table. -/
def MimoMprRef.table : MimoMprRef → List MprRow
  | .pc3 => mprPc3
  | .pc2Single => mprPc2
  | .pc2Mimo => mprMimoPc2
  | .pc15TwoTx => mprMimoPc15TwoTx
  | .pc15TwoTxFwa => mprMimoPc15TwoTxFwa
  | .pc15FourTx => mprMimoPc15FourTx
  | .pc15FourTxFwa => mprMimoPc15FourTxFwa

-- see AMB-3810103
/-- The table of the allowed MPR with UL MIMO, including uplink full power
modes. Where the two paragraphs of the clause disagree (2Tx power class 2 in
full power mode 1 without Tx diversity) the more specific ULFPTx one applies
(AMB-3810103). -/
@[req "REQ-38101-1-6.2D.2-002" "REQ-38101-1-6.2D.2-003"]
def mimoMprRef (u : MimoUe) : Option MimoMprRef :=
  if u.limitedToPc2 then some .pc2Single else
  match u.cls with
  | .pc3 => some .pc3
  | .pc2 =>
    if u.tx = 2 then
      if u.caps.fullPwrMode || u.caps.mode2Tpmi || (u.caps.mode1 && !u.txd) then
        some .pc2Single
      else some .pc2Mimo
    else if u.tx = 3 then
      if u.caps.fullPwrMode then some .pc2Single
      else if u.caps.mode1 || u.caps.mode2Tpmi then none
      else some .pc2Mimo
    else none
  | .pc1_5 =>
    if u.tx = 2 then some (if u.modifiedBit then .pc15TwoTxFwa else .pc15TwoTx)
    else if u.tx = 4 then some (if u.isolation20dB then .pc15FourTxFwa else .pc15FourTx)
    else none
  | _ => none

/-- The same MPR applies to 1-layer and 2-layer UL MIMO transmissions. -/
@[req "REQ-38101-1-6.2D.2-004" "REQ-38101-1-6.2F.2D-003"]
def mimoMprRefLayers (_layers : Nat) (u : MimoUe) : Option MimoMprRef := mimoMprRef u

theorem mimoMprRefLayers_one_two (u : MimoUe) : mimoMprRefLayers 1 u = mimoMprRefLayers 2 u := rfl

/-- A 3Tx power class 2 UE indicating full power mode 1 or mode 2 but not
full power mode gets no table: clause 6.2D.2 excludes it from Table 6.2D.2-1
and gives Table 6.2.2-2 only to `ul-FullPwrMode-r16` (AMB-3810103). -/
theorem mimoMprRef_threeTx_gap (u : MimoUe) (hc : u.cls = .pc2) (ht : u.tx = 3)
    (hl : u.limitedToPc2 = false) (hf : u.caps.fullPwrMode = false)
    (hm : u.caps.mode1 = true ∨ u.caps.mode2Tpmi = true) : mimoMprRef u = none := by
  rcases hm with hm | hm <;> simp [mimoMprRef, hc, ht, hl, hf, hm]

/-- A table is at most another one, region by region, for the same waveform and
modulation rows. -/
def tableLe (a b : List MprRow) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (x, y) =>
    x.waveform == y.waveform && x.modulation == y.modulation &&
    [Region.edge, .outer, .inner].all fun r =>
      match x.value r, y.value r with
      | some u, some v => decide (u ≤ v)
      | _, _ => false

/-- Setting the modified behaviour bit never increases the allowed MPR of a
2Tx power class 1.5 UE. -/
theorem mimo_modified_bit_le : tableLe mprMimoPc15TwoTxFwa mprMimoPc15TwoTx = true := by
  decide +kernel

/-- The large form factor 4Tx table allows at most the MPR of the vehicular
one. -/
theorem mimo_isolation_le : tableLe mprMimoPc15FourTxFwa mprMimoPc15FourTx = true := by
  decide +kernel

/-! ## A-MPR with several antennas -/

/-- The A-MPR of clause 6.2.3 (or its variant for the feature) applies as is,
and is 0 dB where none is specified. -/
@[req "REQ-38101-1-6.2D.3-001" "REQ-38101-1-6.2D.3-003" "REQ-38101-1-6.2D.3-004"]
def mimoAmpr (ampr : Option Db) : Db := ampr.getD 0

/-- With Tx diversity the A-MPR of clause 6.2.3 applies. -/
@[req "REQ-38101-1-6.2G.3-001" "REQ-38101-1-6.2G.3-002"]
def txdAmpr : Option Db → Db := mimoAmpr

/-- Shared spectrum with UL MIMO: the A-MPR of clause 6.2F.3 applies. -/
@[req "REQ-38101-1-6.2F.3D-001" "REQ-38101-1-6.2F.3D-003"]
def sharedMimoAmpr : Option Db → Db := mimoAmpr

/-- V2X sidelink with two antenna connectors. -/
@[req "REQ-38101-1-6.2E.3.1-001" "REQ-38101-1-6.2E.3.1-002"]
def v2xMimoAmpr : Option Db → Db := mimoAmpr

/-- Intra-band contiguous CA with UL MIMO: the A-MPR of clause 6.2A.3.1.1. -/
@[req "REQ-38101-1-6.2H.1.3-001"]
def caMimoAmpr : Option Db → Db := mimoAmpr

/-- The P_CMAX parameters of a UE with UL MIMO: those of clause 6.2.4 with the
A-MPR of the feature. -/
def mimoPcmax (i : PcmaxInput) (ampr : Option Db) : PcmaxInput := { i with aMpr := mimoAmpr ampr }

/-! ## Measured maximum output power -/

/-- The tolerance table of closed loop spatial multiplexing by number of Tx. -/
def mimoToleranceOf : Nat → List ToleranceRow
  | 3 => mimoTolerance3Tx
  | 4 => mimoTolerance4Tx
  | _ => mimoTolerance2Tx

/-- `P_UMAX` of a UL MIMO UE: bounds of clause 6.2.4, tolerances of the number
of Tx antennas, `tl` from Table 6.2D.1-1. -/
@[req "REQ-38101-1-6.2D.4-001" "REQ-38101-1-6.2D.4-002"]
def mimoPumaxWithin (i : PcmaxInput) (tx : Nat) (tl pumax : Db) : Bool :=
  windowWithin (mimoToleranceOf tx) i.low i.high tl pumax

/-- Shared spectrum access with UL MIMO: Table 6.2F.4D-1, `tl` from Table
6.2F.1D-1. -/
@[req "REQ-38101-1-6.2F.4D-001" "REQ-38101-1-6.2F.4D-002"]
def sharedMimoPumaxWithin (i : PcmaxInput) (tl pumax : Db) : Bool :=
  windowWithin sharedMimoTolerance i.low i.high tl pumax

/-- Tx diversity with 2Tx or 4Tx: Tables 6.2G.4-1 and 6.2G.4-2. -/
@[req "REQ-38101-1-6.2G.4-001" "REQ-38101-1-6.2G.4-002"]
def txdPumaxWithin (i : PcmaxInput) (tx : Nat) (tl pumax : Db) : Bool :=
  windowWithin (if tx = 4 then txdTolerance4Tx else txdTolerance2Tx) i.low i.high tl pumax

/-- Intra-band contiguous CA with UL MIMO: the bounds of clause 6.2A.4.1.1 in
dBm, the tolerances of Table 6.2H.1.4-1. -/
@[req "REQ-38101-1-6.2H.1.4-001" "REQ-38101-1-6.2H.1.4-002"]
def caMimoPumaxWithin (low high tl pumax : Db) : Bool :=
  windowWithin caMimoTolerance low high tl pumax

theorem mimoTolerance_nonneg (tx : Nat) :
    ∀ r ∈ mimoToleranceOf tx, 0 ≤ r.low ∧ 0 ≤ r.high := by
  have h : ∀ t ∈ [mimoTolerance2Tx, mimoTolerance3Tx, mimoTolerance4Tx],
      ∀ r ∈ t, 0 ≤ r.low ∧ 0 ≤ r.high := by decide
  intro r hr
  unfold mimoToleranceOf at hr
  split at hr
  · exact h _ (by simp) r hr
  · exact h _ (by simp) r hr
  · exact h _ (by simp) r hr

/-- A power between the two bounds is always accepted, for bounds within the
table. -/
theorem mimoPumaxWithin_of_between (i : PcmaxInput) (tx : Nat) (tl pumax : Db)
    (hl : (toleranceRow (mimoToleranceOf tx) i.low).isSome)
    (hh : (toleranceRow (mimoToleranceOf tx) i.high).isSome)
    (h1 : i.low ≤ pumax) (h2 : pumax ≤ i.high) : mimoPumaxWithin i tx tl pumax = true :=
  windowWithin_of_between _ (mimoTolerance_nonneg tx) _ _ _ _ hl hh h1 h2

end FiveGLean.TS38101
