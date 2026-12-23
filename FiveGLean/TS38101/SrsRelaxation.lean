/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# TS 38.101-1 clause 6.2.4: ∆T_RxSRS

The additional relaxation on antenna switching SRS transmission occasions
depends on the `SRS-TxSwitch` and `srs-AntennaSwitchingBeyond4RX-r17`
capabilities, on where the band lies relative to n79 and n104, and on whether
the UE takes the base value or the value of power class 2 with a single SRS
port (3 dB higher, `deltaTrxSrs_singlePort`).

The text does not give a value for a power class 1.5 UE without Tx diversity in
four of its cases (AMB-3810102), so `deltaTrxSrs` returns `none` there.
-/

namespace FiveGLean.TS38101

/-- The capabilities that select a case. `legacy` stands for any of 't1r2',
't1r1-t1r2', 't1r4', 't1r4-t2r4', 't1r1-t1r2-t1r4', 't2r4' and its variants. -/
structure SrsCaps where
  t1r8 : Bool := false
  t2r8 : Bool := false
  t4r8 : Bool := false
  legacy : Bool := false
  t1r6 : Bool := false
  t2r6 : Bool := false
  t3r6 : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Position of the band: its F_UL_high relative to F_UL_low of n79 and n104. -/
inductive BandPosition
  | belowN79
  | aboveN79
  | aboveN104
  deriving DecidableEq, Repr, Inhabited

/-- The UE situation in the band. `singlePort` says that the SRS resources of the
occasion have one SRS port. -/
structure SrsSituation where
  cls : PowerClass
  dPClass : Db
  txDiversity : Bool
  singlePort : Bool
  deriving DecidableEq, Repr

/-- The cases, in the order in which the clause tests them. -/
inductive SrsCase
  | t1r8t4r8
  | t1r8t2r8
  | oneOfT1r8T2r8
  | legacy
  | t1r6t2r6t3r6
  | t1r6t2r6
  | t1r6t3r6
  | t2r6t3r6
  | t3r6
  | t2r6
  | t1r6
  deriving DecidableEq, Repr

/-- The case that applies, if any; other SRS transmissions have ∆T_RxSRS = 0. -/
def srsCase (c : SrsCaps) : Option SrsCase :=
  if c.t1r8 && c.t4r8 then some .t1r8t4r8
  else if c.t1r8 && c.t2r8 then some .t1r8t2r8
  else if c.t1r8 || c.t2r8 then some .oneOfT1r8T2r8
  else if c.legacy || c.t4r8 then some .legacy
  else match c.t1r6, c.t2r6, c.t3r6 with
    | true, true, true => some .t1r6t2r6t3r6
    | true, true, false => some .t1r6t2r6
    | true, false, true => some .t1r6t3r6
    | false, true, true => some .t2r6t3r6
    | false, false, true => some .t3r6
    | false, true, false => some .t2r6
    | true, false, false => some .t1r6
    | false, false, false => none

/-- The base value of a case (tenths of dB) by band position. -/
def srsBase : SrsCase → BandPosition → Db
  | .t1r8t4r8, .belowN79 => 58
  | .t1r8t4r8, _ => 73
  | .t1r8t2r8, .belowN79 => 45
  | .t1r8t2r8, _ => 60
  | .oneOfT1r8T2r8, .belowN79 => 40
  | .oneOfT1r8T2r8, _ => 55
  | .legacy, .belowN79 => 30
  | .legacy, _ => 45
  | .t1r6t2r6t3r6, .aboveN104 => 80
  | .t1r6t2r6t3r6, .aboveN79 => 70
  | .t1r6t2r6t3r6, .belowN79 => 55
  | .t1r6t2r6, .aboveN104 => 70
  | .t1r6t2r6, .aboveN79 => 60
  | .t1r6t2r6, .belowN79 => 45
  | .t1r6t3r6, .aboveN104 => 70
  | .t1r6t3r6, .aboveN79 => 60
  | .t1r6t3r6, .belowN79 => 45
  | .t2r6t3r6, .aboveN104 => 60
  | .t2r6t3r6, .aboveN79 => 55
  | .t2r6t3r6, .belowN79 => 40
  | .t3r6, .aboveN104 => 50
  | .t3r6, .aboveN79 => 45
  | .t3r6, .belowN79 => 30
  | .t2r6, .aboveN104 => 55
  | .t2r6, .aboveN79 => 50
  | .t2r6, .belowN79 => 35
  | .t1r6, .aboveN104 => 65
  | .t1r6, .aboveN79 => 55
  | .t1r6, .belowN79 => 40

/-- The value of the second bullet of each case: power class 2 with
∆P_PowerClass = 0, no Tx diversity, single port. -/
def srsSinglePort : SrsCase → BandPosition → Db
  | .t1r8t4r8, .belowN79 => 88
  | .t1r8t4r8, _ => 103
  | .t1r8t2r8, .belowN79 => 75
  | .t1r8t2r8, _ => 90
  | .oneOfT1r8T2r8, .belowN79 => 70
  | .oneOfT1r8T2r8, _ => 85
  | .legacy, .belowN79 => 60
  | .legacy, _ => 75
  | .t1r6t2r6t3r6, .aboveN104 => 110
  | .t1r6t2r6t3r6, .aboveN79 => 100
  | .t1r6t2r6t3r6, .belowN79 => 85
  | .t1r6t2r6, .aboveN104 => 100
  | .t1r6t2r6, .aboveN79 => 90
  | .t1r6t2r6, .belowN79 => 75
  | .t1r6t3r6, .aboveN104 => 100
  | .t1r6t3r6, .aboveN79 => 90
  | .t1r6t3r6, .belowN79 => 75
  | .t2r6t3r6, .aboveN104 => 90
  | .t2r6t3r6, .aboveN79 => 85
  | .t2r6t3r6, .belowN79 => 70
  | .t3r6, .aboveN104 => 80
  | .t3r6, .aboveN79 => 75
  | .t3r6, .belowN79 => 60
  | .t2r6, .aboveN104 => 85
  | .t2r6, .aboveN79 => 80
  | .t2r6, .belowN79 => 65
  | .t1r6, .aboveN104 => 95
  | .t1r6, .aboveN79 => 85
  | .t1r6, .belowN79 => 70

/-- In every case the second value is exactly 3 dB above the base value. -/
theorem srsSinglePort_eq_base_add (c : SrsCase) (p : BandPosition) :
    srsSinglePort c p = srsBase c p + 30 := by
  cases c <;> cases p <;> decide

/-- Whether the first bullet of a case lists power class 1.5. -/
def listsPc15 : SrsCase → Bool
  | .t1r6t2r6t3r6 | .t1r6t3r6 | .t2r6t3r6 | .t3r6 => false
  | _ => true

/-- The first bullet of a case covers the UE. -/
def srsBaseApplies (c : SrsCase) (s : SrsSituation) : Bool :=
  s.cls == .pc3 || s.cls == .pc5 || (s.cls == .pc1_5 && listsPc15 c) ||
  (s.cls == .pc2 && s.dPClass == 30) || s.txDiversity

/-- The second bullet of a case covers the UE. -/
def srsSinglePortApplies (s : SrsSituation) : Bool :=
  s.cls == .pc2 && s.dPClass == 0 && !s.txDiversity && s.singlePort

-- see AMB-3810102
/-- ∆T_RxSRS for an antenna switching SRS occasion; 0 when no capability case
applies and `none` where neither bullet of the applicable case covers the UE. -/
def deltaTrxSrs (caps : SrsCaps) (s : SrsSituation) (p : BandPosition) : Option Db :=
  match srsCase caps with
  | none => some 0
  | some c =>
    if srsSinglePortApplies s then some (srsSinglePort c p)
    else if srsBaseApplies c s then some (srsBase c p)
    else none

/-- AMB-3810102: with `t3r6` a power class 1.5 UE without Tx diversity is
covered by neither bullet. -/
theorem deltaTrxSrs_pc15_gap (p : BandPosition) (b : Bool) :
    deltaTrxSrs { t3r6 := true } ⟨.pc1_5, 0, false, b⟩ p = none := by
  cases p <;> cases b <;> decide

/-- A power class 3 or power class 5 UE always gets a value. -/
theorem deltaTrxSrs_total_pc3_pc5 (caps : SrsCaps) (s : SrsSituation) (p : BandPosition)
    (h : s.cls = .pc3 ∨ s.cls = .pc5) : (deltaTrxSrs caps s p).isSome = true := by
  unfold deltaTrxSrs
  cases srsCase caps with
  | none => rfl
  | some c =>
    have hb : srsBaseApplies c s = true := by
      rcases h with h | h <;> simp [srsBaseApplies, h]
    simp only [hb, ite_true]
    split <;> rfl

end FiveGLean.TS38101
