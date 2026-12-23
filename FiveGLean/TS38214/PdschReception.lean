/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.1: which PDSCHs a UE receives together

Frequency multiplexed broadcast, multicast and system information PDSCHs that the UE is not
expected to receive together, multiple `coresetPoolIndex` values, and the repetition schemes
with two TCI states.
-/

namespace FiveGLean.TS38214.PdschReception

/-! ### Frequency multiplexed PDSCHs -/

/-- The kinds of PDSCH these restrictions distinguish. -/
inductive Kind where
  | broadcastMcch | broadcastMtch | multicast | multicastMcch | multicastMtch | sib | paging
  deriving DecidableEq, Repr

/-- The pairs that the UE is not expected to receive frequency multiplexed in connected state. -/
def connectedExcluded : Kind → Kind → Bool
  | .broadcastMcch, .broadcastMtch | .broadcastMtch, .broadcastMcch => true
  | .broadcastMtch, .broadcastMtch => true
  | .multicast, .multicast => true
  | .multicast, .broadcastMcch | .multicast, .broadcastMtch
  | .broadcastMcch, .multicast | .broadcastMtch, .multicast => true
  | .sib, .broadcastMcch | .sib, .broadcastMtch | .sib, .multicast
  | .broadcastMcch, .sib | .broadcastMtch, .sib | .multicast, .sib => true
  | .paging, .broadcastMcch | .paging, .broadcastMtch | .paging, .multicast
  | .broadcastMcch, .paging | .broadcastMtch, .paging | .multicast, .paging => true
  | _, _ => false

@[req "REQ-38214-5.1-047" "REQ-38214-5.1-048" "REQ-38214-5.1-050" "REQ-38214-5.1-051"]
theorem connected_multicast_mbs :
    connectedExcluded .broadcastMcch .broadcastMtch = true ∧
      connectedExcluded .broadcastMtch .broadcastMtch = true ∧
      connectedExcluded .multicast .multicast = true ∧
      connectedExcluded .multicast .broadcastMcch = true ∧
      connectedExcluded .multicast .broadcastMtch = true := by decide

@[req "REQ-38214-5.1-049" "REQ-38214-5.1-052"]
theorem connected_sib_paging_excluded (k : Kind)
    (h : k = .broadcastMcch ∨ k = .broadcastMtch ∨ k = .multicast) :
    connectedExcluded k .sib = true ∧ connectedExcluded k .paging = true := by
  rcases h with h | h | h <;> subst h <;> decide

theorem connectedExcluded_comm (a b : Kind) :
    connectedExcluded a b = connectedExcluded b a := by
  cases a <;> cases b <;> rfl

/-- The additional exclusions of inactive state, on the PCell. -/
@[req "REQ-38214-5.1-054" "REQ-38214-5.1-055" "REQ-38214-5.1-056" "REQ-38214-5.1-058"]
def inactiveExcluded : Kind → Kind → Bool
  | .multicastMcch, .multicastMtch | .multicastMtch, .multicastMcch => true
  | .multicastMtch, .multicastMtch => true
  | .sib, .broadcastMcch | .sib, .broadcastMtch | .sib, .multicastMcch | .sib, .multicastMtch
  | .broadcastMcch, .sib | .broadcastMtch, .sib | .multicastMcch, .sib | .multicastMtch, .sib =>
    true
  | .paging, .multicastMcch | .paging, .multicastMtch
  | .multicastMcch, .paging | .multicastMtch, .paging => true
  | .multicastMcch, .broadcastMcch | .multicastMcch, .broadcastMtch
  | .multicastMtch, .broadcastMcch | .multicastMtch, .broadcastMtch
  | .broadcastMcch, .multicastMcch | .broadcastMtch, .multicastMcch
  | .broadcastMcch, .multicastMtch | .broadcastMtch, .multicastMtch => true
  | _, _ => false

theorem inactiveExcluded_comm (a b : Kind) : inactiveExcluded a b = inactiveExcluded b a := by
  cases a <;> cases b <;> rfl

/-- A reduced capability (eRedCap) UE must decode both frequency multiplexed PDSCHs only up to 25
PRBs at 15 kHz or 12 PRBs at 30 kHz. -/
@[req "REQ-38214-5.1-042" "REQ-38214-5.1-043" "REQ-38214-5.1-044"]
def mayDropOne (narrowERedCap fdmCapability : Bool) (mu totalPrbs : Nat) : Bool :=
  narrowERedCap && fdmCapability &&
    decide ((mu = 0 ∧ 25 < totalPrbs) ∨ (mu = 1 ∧ 12 < totalPrbs))

/-- During P-RNTI triggered SI acquisition the UE has to decode the C-RNTI PDSCH and the
overlapping SI-RNTI PDSCH only in FR1, and not when the former needs processing capability 2. -/
@[req "REQ-38214-5.1-034" "REQ-38214-5.1-035"]
def bothDuringSiAcquisition (fr1 capability2 : Bool) : Bool := fr1 && !capability2

/-! ### Two `coresetPoolIndex` values -/

/-- A CORESET without `coresetPoolIndex` has index 0. -/
@[req "REQ-38214-5.1-061"]
def poolOf (configured : Option Nat) : Nat := configured.getD 0

/-- Two PDSCHs overlapping in time are expected only when their PDCCHs are in CORESETs of
different pool indices. -/
@[req "REQ-38214-5.1-060"]
def overlapExpected (pool1 pool2 : Option Nat) : Bool := poolOf pool1 != poolOf pool2

theorem overlapExpected_irrefl (p : Option Nat) : overlapExpected p p = false := by
  simp [overlapExpected]

/-- At most two codewords are scheduled at once. -/
@[req "REQ-38214-5.1-064"]
def codewordsValid (codewords : List Nat) : Bool := decide (codewords.sum ≤ 2)

/-! ### Repetition schemes with two TCI states -/

inductive Scheme where
  | fdmA | fdmB | tdmA
  deriving DecidableEq, Repr

/-- The number of transmission occasions of the transport block. -/
@[req "REQ-38214-5.1-007"]
def Scheme.occasions : Scheme → Nat
  | .fdmA => 1
  | .fdmB | .tdmA => 2

/-- `repetitionScheme` and `repetitionNumber` are not configured together. -/
@[req "REQ-38214-5.1-069"]
def repetitionConfigValid (scheme : Option Scheme) (repetitionNumber : Option Nat) : Bool :=
  !(scheme.isSome && repetitionNumber.isSome)

/-- The TCI state of each of the `n` slot level occasions is one of the indicated ones, and with
at least as many occasions as indicated states every indicated state is used. -/
@[req "REQ-38214-5.1-075" "REQ-38214-5.1-076"]
def statesValid (indicated perOccasion : List Nat) (n : Nat) : Bool :=
  decide (perOccasion.length = n ∧ 1 ≤ indicated.length ∧ indicated.length ≤ 2) &&
    perOccasion.all indicated.contains &&
    (decide (n < indicated.length) || indicated.all perOccasion.contains)

/-- SFN schemes of PDSCH and PDCCH. -/
inductive Sfn where
  | a | b
  deriving DecidableEq, Repr

/-- When both channels are SFN, it is the same scheme. -/
@[req "REQ-38214-5.1-084"]
def sfnSame (pdsch pdcch : Option Sfn) : Bool :=
  match pdsch, pdcch with
  | some x, some y => x == y
  | _, _ => true

/-- With `sfnSchemeB` on PDCCH, PDSCH uses `sfnSchemeB` as well. -/
def sfnBRequiresPdsch (pdsch pdcch : Option Sfn) : Bool := pdcch != some .b || pdsch == some .b

/-! ### Tests -/

example : connectedExcluded .multicast .sib = true := by decide
example : inactiveExcluded .multicastMtch .broadcastMcch = true := by decide
example : mayDropOne true true 1 13 = true := by decide
example : mayDropOne false true 1 13 = false := by decide
example : bothDuringSiAcquisition true true = false := by decide
example : statesValid [1, 2] [1, 1] 2 = false := by decide
example : statesValid [1, 2] [1, 2] 2 = true := by decide
example : overlapExpected none (some 1) = true := by decide

end FiveGLean.TS38214.PdschReception
