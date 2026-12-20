/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Timer

/-!
# TS 38.322 clauses 4, 7: RLC modes, configuration, state variables, modulus arithmetic

* Modes (clause 4.2): transparent (TM), unacknowledged (UM), acknowledged (AM).
* Sequence number lengths: UM 6 or 12 bits, AM 12 or 18 bits (clauses 6.2.3.3, 7.1).
* Constants `UM_Window_Size`, `AM_Window_Size` (clause 7.2).
* Configuration structures that RRC (TS 38.331) fills later (clause 7.3, 7.4): timers
  are in milliseconds and the models count one tick per millisecond.
* State variables, counters and their initial values (clause 7.1).
* The modulus arithmetic of clause 7.1: every comparison of state variables or SNs is
  made after subtracting a modulus base, modulo `2 ^ sn-FieldLength`.
-/

namespace FiveGLean.TS38322

open FiveGLean.Core

/-! ## Modes and sequence number lengths -/

/-- The three RLC modes (clause 4.2). -/
inductive Mode where
  | tm
  | um
  | am
  deriving Repr, DecidableEq, Inhabited

/-- `sn-FieldLength` of an UM RLC entity: 6 or 12 bits (clause 6.2.2.3). -/
inductive UmSn where
  | six
  | twelve
  deriving Repr, DecidableEq, Inhabited

/-- `sn-FieldLength` of an AM RLC entity: 12 or 18 bits (clause 6.2.2.4). -/
inductive AmSn where
  | twelve
  | eighteen
  deriving Repr, DecidableEq, Inhabited

namespace UmSn

/-- Number of bits of the SN field. -/
def bits : UmSn → Nat
  | six => 6
  | twelve => 12

/-- The UM modulus `2 ^ sn-FieldLength` (clause 7.1). -/
def modulus (l : UmSn) : Nat := 2 ^ l.bits

/-- `UM_Window_Size` (clause 7.2): 32 for a 6 bit SN, 2048 for a 12 bit SN. -/
def windowSize : UmSn → Nat
  | six => 32
  | twelve => 2048

theorem modulus_pos (l : UmSn) : 0 < l.modulus := Nat.two_pow_pos _

theorem windowSize_mul_two (l : UmSn) : 2 * l.windowSize = l.modulus := by
  cases l <;> decide

end UmSn

namespace AmSn

/-- Number of bits of the SN field. -/
def bits : AmSn → Nat
  | twelve => 12
  | eighteen => 18

/-- The AM modulus `2 ^ sn-FieldLength` (clause 7.1): 4096 or 262144. -/
def modulus (l : AmSn) : Nat := 2 ^ l.bits

/-- `AM_Window_Size` (clause 7.2): 2048 for a 12 bit SN, 131072 for an 18 bit SN. -/
def windowSize : AmSn → Nat
  | twelve => 2048
  | eighteen => 131072

theorem modulus_pos (l : AmSn) : 0 < l.modulus := Nat.two_pow_pos _

theorem windowSize_mul_two (l : AmSn) : 2 * l.windowSize = l.modulus := by
  cases l <;> decide

theorem windowSize_pos (l : AmSn) : 0 < l.windowSize := by
  cases l <;> decide

end AmSn

/-! ## Modulus arithmetic (clause 7.1) -/

-- Modular arithmetic on sequence numbers, for a modulus `m`. All values are
-- first reduced modulo `m`.
namespace Modular

/-- `(a + b) mod m`. -/
def add (m a b : Nat) : Nat := (a + b) % m

/-- `(a - b) mod m`, the distance from `b` forward to `a`. -/
def sub (m a b : Nat) : Nat := (a % m + (m - b % m)) % m

theorem sub_lt {m : Nat} (hm : 0 < m) (a b : Nat) : sub m a b < m := Nat.mod_lt _ hm

theorem sub_self {m : Nat} (hm : 0 < m) (a : Nat) : sub m a a = 0 := by
  unfold sub
  have h := Nat.mod_lt a hm
  have : a % m + (m - a % m) = m := by omega
  rw [this, Nat.mod_self]

theorem sub_mod_left (m a b : Nat) : sub m (a % m) b = sub m a b := by
  unfold sub; rw [Nat.mod_mod]

/-- Going `k` steps forward from `b` and measuring the distance gives `k mod m`. -/
theorem sub_add_left {m : Nat} (hm : 0 < m) (b k : Nat) : sub m (b + k) b = k % m := by
  unfold sub
  have hb := Nat.mod_lt b hm
  have hk := Nat.mod_lt k hm
  have h1 : (b + k) % m = (b % m + k % m) % m := Nat.add_mod _ _ _
  rw [h1]
  by_cases hc : b % m + k % m < m
  · rw [Nat.mod_eq_of_lt hc]
    have : b % m + k % m + (m - b % m) = k % m + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hc' : (b % m + k % m) % m = b % m + k % m - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hc']
    have : b % m + k % m - m + (m - b % m) = k % m := by omega
    rw [this, Nat.mod_eq_of_lt hk]

/-- Distance and addition are inverse: `b + (a - b) = a` modulo `m`. -/
theorem add_sub {m : Nat} (hm : 0 < m) (a b : Nat) : add m b (sub m a b) = a % m := by
  unfold add sub
  have hb := Nat.mod_lt b hm
  have ha := Nat.mod_lt a hm
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases hc : b % m ≤ a % m
  · have hx : (a % m + (m - b % m)) % m = a % m - b % m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hx]
    rw [show b % m + (a % m - b % m) = a % m by omega, Nat.mod_eq_of_lt ha]
  · have hx : (a % m + (m - b % m)) % m = a % m + m - b % m := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hx]
    rw [show b % m + (a % m + m - b % m) = a % m + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]

/-- `a` lies in the window `base ≤ a < base + size`, evaluated after subtracting the
modulus base: `[a - base] mod m < [size] mod m`... for `size ≤ m` this is exactly
`(a - base) mod m < size`. -/
@[req "REQ-38322-7.1-001"]
def inWindow (m base size a : Nat) : Bool := decide (sub m a base < size)

/-- `a ≤ b` seen from the modulus base `base`: both are reduced to their distance
from `base` and compared as natural numbers. -/
@[req "REQ-38322-7.1-001"]
def le (m base a b : Nat) : Bool := decide (sub m a base ≤ sub m b base)

/-- `a < b` seen from the modulus base `base`. -/
@[req "REQ-38322-7.1-001"]
def lt (m base a b : Nat) : Bool := decide (sub m a base < sub m b base)

theorem le_refl (m base a : Nat) : le m base a a = true := by simp [le]

theorem le_trans {m base a b c : Nat} (h₁ : le m base a b = true) (h₂ : le m base b c = true) :
    le m base a c = true := by
  simp only [le, decide_eq_true_eq] at *; omega

theorem lt_iff_le_not_le {m base a b : Nat} :
    lt m base a b = true ↔ le m base a b = true ∧ le m base b a = false := by
  simp only [lt, le, decide_eq_true_eq, decide_eq_false_iff_not]; omega

theorem le_total (m base a b : Nat) : le m base a b = true ∨ le m base b a = true := by
  simp only [le, decide_eq_true_eq]; omega

/-- The base itself is the minimum of every window. -/
theorem le_base {m : Nat} (hm : 0 < m) (base a : Nat) : le m base base a = true := by
  simp [le, sub_self hm]

/-- The SN reached from `b` by `e < size` steps lies in the window starting at `b`. -/
theorem inWindow_of_lt {m : Nat} (hm : 0 < m) {b size e : Nat} (he : e < size) (hsm : size ≤ m) :
    inWindow m b size ((b + e) % m) = true := by
  have : e % m = e := Nat.mod_eq_of_lt (by omega)
  simp [inWindow, sub_mod_left, sub_add_left hm, this, he]

theorem inWindow_base {m : Nat} (hm : 0 < m) {size : Nat} (hs : 0 < size) (base : Nat) :
    inWindow m base size base = true := by
  simp [inWindow, sub_self hm, hs]

/-- A SN reached from the base by `k` steps is in the window iff `k mod m < size`. -/
theorem inWindow_add {m : Nat} (hm : 0 < m) (base size k : Nat) :
    inWindow m base size (base + k) = decide (k % m < size) := by
  simp [inWindow, sub_add_left hm]

/-- The window of size `size ≤ m` does not contain the SN just behind the base when
`size < m`: SNs just before the base are outside the window. -/
theorem not_inWindow_behind {m : Nat} (hm : 0 < m) {base size : Nat} (hs : size < m)
    (k : Nat) (hk : k < m - size) (hk0 : 0 < k) :
    inWindow m base size (base + (m - k)) = false := by
  rw [inWindow_add hm]
  have : (m - k) % m = m - k := Nat.mod_eq_of_lt (by omega)
  simp [this]; omega

end Modular

/-! ## Configuration filled by RRC (clauses 7.3, 7.4) -/

/-- Configuration of an UM RLC entity. Timer values are in ticks (milliseconds). -/
structure UmConfig where
  /-- `sn-FieldLength`. -/
  snLen : UmSn
  /-- `t-Reassembly`. -/
  tReassembly : Nat
  deriving Repr, DecidableEq

/-- Configuration of an AM RLC entity. Timer values are in ticks (milliseconds);
`none` stands for `infinity` or "not configured". -/
structure AmConfig where
  /-- `sn-FieldLength`. -/
  snLen : AmSn
  /-- `t-Reassembly`. -/
  tReassembly : Nat
  /-- `t-PollRetransmit`. -/
  tPollRetransmit : Nat
  /-- `t-StatusProhibit`. -/
  tStatusProhibit : Nat
  /-- `t-RxDiscard`, only maintained when configured (clause 7.1). -/
  tRxDiscard : Option Nat := none
  /-- `pollPDU` (`none` = infinity). -/
  pollPDU : Option Nat := none
  /-- `pollByte` in bytes (`none` = infinity). -/
  pollByte : Option Nat := none
  /-- `maxRetxThreshold`. -/
  maxRetxThreshold : Nat
  /-- `stopReTxDiscardedSDU`. -/
  stopReTxDiscardedSDU : Bool := false
  deriving Repr, DecidableEq

/-! ## Timers (clause 7.3) -/

/-- Timers of a UM RLC entity. -/
inductive UmTimer where
  | reassembly
  deriving Repr, DecidableEq

instance : Enum UmTimer where
  all := [.reassembly]
  complete t := by cases t; simp
  nodup := by simp

/-- Timers of an AM RLC entity. -/
inductive AmTimer where
  | pollRetransmit
  | reassembly
  | statusProhibit
  | rxDiscard
  deriving Repr, DecidableEq

instance : Enum AmTimer where
  all := [.pollRetransmit, .reassembly, .statusProhibit, .rxDiscard]
  complete t := by cases t <;> simp
  nodup := by simp

/-! ## State variables and counters (clause 7.1) -/

/-- State variables and counters of the transmitting side of an AM RLC entity. -/
structure AmTxVars where
  /-- `TX_Next_Ack`: lower edge of the transmitting window. -/
  txNextAck : Nat := 0
  /-- `TX_Next`: the SN to be assigned to the next new AMD PDU. -/
  txNext : Nat := 0
  /-- `POLL_SN`. -/
  pollSn : Nat := 0
  /-- `PDU_WITHOUT_POLL`. -/
  pduWithoutPoll : Nat := 0
  /-- `BYTE_WITHOUT_POLL`. -/
  byteWithoutPoll : Nat := 0
  deriving Repr, DecidableEq

/-- State variables of the receiving side of an AM RLC entity. -/
structure AmRxVars where
  /-- `RX_Next`: lower edge of the receiving window. -/
  rxNext : Nat := 0
  /-- `RX_Next_Status_Trigger`: state variable of `t-Reassembly`. -/
  rxNextStatusTrigger : Nat := 0
  /-- `RX_Highest_Status`: the highest value `ACK_SN` can take. -/
  rxHighestStatus : Nat := 0
  /-- `RX_Next_Highest`. -/
  rxNextHighest : Nat := 0
  /-- `RX_Next_Discard_Trigger`: state variable of `t-RxDiscard`. -/
  rxNextDiscardTrigger : Nat := 0
  deriving Repr, DecidableEq

/-- State variable of a transmitting UM RLC entity. -/
structure UmTxVars where
  /-- `TX_Next`. -/
  txNext : Nat := 0
  deriving Repr, DecidableEq

/-- State variables of a receiving UM RLC entity. -/
structure UmRxVars where
  /-- `RX_Next_Reassembly`. -/
  rxNextReassembly : Nat := 0
  /-- `RX_Timer_Trigger`. -/
  rxTimerTrigger : Nat := 0
  /-- `RX_Next_Highest`. -/
  rxNextHighest : Nat := 0
  deriving Repr, DecidableEq

/-- Initial values of the AM transmitting state variables (clause 7.1 a-b-c and the
counters: all initially zero). -/
@[req "REQ-38322-7.1-004" "REQ-38322-7.1-005" "REQ-38322-7.1-006" "REQ-38322-7.1-007"]
def AmTxVars.init : AmTxVars := {}

/-- Initial values of the AM receiving state variables (all initially zero). -/
@[req "REQ-38322-7.1-008" "REQ-38322-7.1-009" "REQ-38322-7.1-010"]
def AmRxVars.init : AmRxVars := {}

/-- Initial value of the UM transmitting state variable. -/
@[req "REQ-38322-7.1-011" "REQ-38322-7.1-012"]
def UmTxVars.init : UmTxVars := {}

/-- Initial values of the UM receiving state variables. -/
@[req "REQ-38322-7.1-013" "REQ-38322-7.1-014"]
def UmRxVars.init : UmRxVars := {}

/-! ## Window predicates (clauses 5.2.2.2.1, 5.2.3.1.1, 5.2.3.2.1) -/

/-- The AM transmitting window: `TX_Next_Ack ≤ SN < TX_Next_Ack + AM_Window_Size`,
evaluated with `TX_Next_Ack` as modulus base. -/
@[req "REQ-38322-5.2.3.1.1-003" "REQ-38322-5.2.3.1.1-004" "REQ-38322-5.2.3.1.1-005"]
def AmTxVars.inTxWindow (l : AmSn) (v : AmTxVars) (sn : Nat) : Bool :=
  Modular.inWindow l.modulus v.txNextAck l.windowSize sn

/-- The AM receiving window: `RX_Next ≤ SN < RX_Next + AM_Window_Size`, evaluated with
`RX_Next` as modulus base. -/
@[req "REQ-38322-5.2.3.2.1-001" "REQ-38322-5.2.3.2.1-002" "REQ-38322-5.2.3.2.1-003"]
def AmRxVars.inRxWindow (l : AmSn) (v : AmRxVars) (sn : Nat) : Bool :=
  Modular.inWindow l.modulus v.rxNext l.windowSize sn

/-- The UM reassembly window: `(RX_Next_Highest - UM_Window_Size) ≤ SN < RX_Next_Highest`,
with `RX_Next_Highest - UM_Window_Size` as modulus base. -/
@[req "REQ-38322-5.2.2.2.1-001" "REQ-38322-5.2.2.2.1-002" "REQ-38322-5.2.2.2.1-003"]
def UmRxVars.inReassemblyWindow (l : UmSn) (v : UmRxVars) (sn : Nat) : Bool :=
  Modular.inWindow l.modulus (Modular.sub l.modulus v.rxNextHighest l.windowSize)
    l.windowSize sn

/-! ## Properties of initial values and window predicates -/

/-- The initial AM transmitting state variables and poll counters are all zero. -/
@[req "REQ-38322-7.1-004" "REQ-38322-7.1-005" "REQ-38322-7.1-006" "REQ-38322-7.1-007"]
theorem AmTxVars.init_values :
    AmTxVars.init.txNextAck = 0 ∧ AmTxVars.init.txNext = 0 ∧
      AmTxVars.init.pollSn = 0 ∧ AmTxVars.init.pduWithoutPoll = 0 ∧
      AmTxVars.init.byteWithoutPoll = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The initial AM receiving state variables are all zero. -/
@[req "REQ-38322-7.1-008" "REQ-38322-7.1-009"]
theorem AmRxVars.init_values :
    AmRxVars.init.rxNext = 0 ∧ AmRxVars.init.rxNextStatusTrigger = 0 ∧
      AmRxVars.init.rxHighestStatus = 0 ∧ AmRxVars.init.rxNextHighest = 0 ∧
      AmRxVars.init.rxNextDiscardTrigger = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The initial UM transmitting state variable `TX_Next` is zero. -/
@[req "REQ-38322-7.1-011" "REQ-38322-7.1-012"]
theorem UmTxVars.init_txNext : UmTxVars.init.txNext = 0 := rfl

/-- The initial UM receiving state variables are all zero. -/
@[req "REQ-38322-7.1-013" "REQ-38322-7.1-014"]
theorem UmRxVars.init_values :
    UmRxVars.init.rxNextReassembly = 0 ∧ UmRxVars.init.rxTimerTrigger = 0 ∧
      UmRxVars.init.rxNextHighest = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Window membership and exclusion for the AM transmitting window, using `TX_Next_Ack` as
the modulus base (clauses 5.2.3.1.1, 7.1). -/
@[req "REQ-38322-5.2.3.1.1-004" "REQ-38322-5.2.3.1.1-005" "REQ-38322-7.1-001"
  "REQ-38322-7.1-002"]
theorem AmTxVars.inTxWindow_iff (l : AmSn) (v : AmTxVars) (sn : Nat) :
    v.inTxWindow l sn = true ↔ Modular.sub l.modulus sn v.txNextAck < l.windowSize := by
  simp [inTxWindow, Modular.inWindow]

/-- An SN whose distance from `TX_Next_Ack` is at least `AM_Window_Size` falls outside the
AM transmitting window. -/
@[req "REQ-38322-5.2.3.1.1-005"]
theorem AmTxVars.inTxWindow_outside (l : AmSn) (v : AmTxVars) (sn : Nat)
    (h : l.windowSize ≤ Modular.sub l.modulus sn v.txNextAck) :
    v.inTxWindow l sn = false := by
  simp only [inTxWindow, Modular.inWindow, decide_eq_false_iff_not]
  omega

/-- Window membership and exclusion for the AM receiving window, using `RX_Next` as the
modulus base (clauses 5.2.3.2.1, 7.1). -/
@[req "REQ-38322-5.2.3.2.1-002" "REQ-38322-5.2.3.2.1-003" "REQ-38322-7.1-001"
  "REQ-38322-7.1-002"]
theorem AmRxVars.inRxWindow_iff (l : AmSn) (v : AmRxVars) (sn : Nat) :
    v.inRxWindow l sn = true ↔ Modular.sub l.modulus sn v.rxNext < l.windowSize := by
  simp [inRxWindow, Modular.inWindow]

/-- An SN whose distance from `RX_Next` is at least `AM_Window_Size` falls outside the AM
receiving window. -/
@[req "REQ-38322-5.2.3.2.1-003"]
theorem AmRxVars.inRxWindow_outside (l : AmSn) (v : AmRxVars) (sn : Nat)
    (h : l.windowSize ≤ Modular.sub l.modulus sn v.rxNext) :
    v.inRxWindow l sn = false := by
  simp only [inRxWindow, Modular.inWindow, decide_eq_false_iff_not]
  omega

/-- Window membership and exclusion for the UM reassembly window, using
`RX_Next_Highest - UM_Window_Size` as the modulus base (clauses 5.2.2.2.1, 7.1). -/
@[req "REQ-38322-5.2.2.2.1-002" "REQ-38322-5.2.2.2.1-003" "REQ-38322-7.1-001"
  "REQ-38322-7.1-003"]
theorem UmRxVars.inReassemblyWindow_iff (l : UmSn) (v : UmRxVars) (sn : Nat) :
    v.inReassemblyWindow l sn = true ↔
      Modular.sub l.modulus sn (Modular.sub l.modulus v.rxNextHighest l.windowSize) <
        l.windowSize := by
  simp [inReassemblyWindow, Modular.inWindow]

/-- An SN whose distance from `RX_Next_Highest - UM_Window_Size` is at least `UM_Window_Size`
falls outside the UM reassembly window. -/
@[req "REQ-38322-5.2.2.2.1-003"]
theorem UmRxVars.inReassemblyWindow_outside (l : UmSn) (v : UmRxVars) (sn : Nat)
    (h : l.windowSize ≤
      Modular.sub l.modulus sn (Modular.sub l.modulus v.rxNextHighest l.windowSize)) :
    v.inReassemblyWindow l sn = false := by
  simp only [inReassemblyWindow, Modular.inWindow, decide_eq_false_iff_not]
  omega

end FiveGLean.TS38322
