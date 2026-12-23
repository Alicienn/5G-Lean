/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 31.102: service tables (UST, EST, ProSe, 5G ProSe, MCS, V2X, A2X, MexE)

Every service table of the USIM uses the same coding (clause 4.2.8): one bit per service,
service `n` in bit `(n-1) mod 8` of byte `(n-1) / 8`. A table is a list of bytes, so the
rule "a later byte implies all bytes before it" holds by construction. This module gives the
coding, its round trip, the selection rule and the coherence constraints between services.
-/

namespace FiveGLean.TS31102

/-- Contents of a service table file: one byte per eight services. -/
abbrev ServiceTable := List UInt8

/-- Is service `n` (numbered from 1) marked in the table? Services beyond the last byte are
not available. -/
def avail (t : ServiceTable) (n : Nat) : Bool :=
  n != 0 && (t.getD ((n - 1) / 8) 0).toNat.testBit ((n - 1) % 8)

/-- A byte from its bits, `b0` being the least significant one. -/
def byteOfBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : UInt8 :=
  UInt8.ofNat (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat +
    32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat)

theorem testBit_byteOfBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (j : Fin 8) :
    (byteOfBits b0 b1 b2 b3 b4 b5 b6 b7).toNat.testBit j.val =
      [b0, b1, b2, b3, b4, b5, b6, b7].getD j.val false := by
  revert b0 b1 b2 b3 b4 b5 b6 b7 j; decide

/-- The byte that codes services `8i+1` to `8i+8` of a set of services. -/
def serviceByte (f : Nat → Bool) (i : Nat) : UInt8 :=
  byteOfBits (f (8 * i + 1)) (f (8 * i + 2)) (f (8 * i + 3)) (f (8 * i + 4))
    (f (8 * i + 5)) (f (8 * i + 6)) (f (8 * i + 7)) (f (8 * i + 8))

theorem testBit_serviceByte (f : Nat → Bool) (i : Nat) (j : Nat) (hj : j < 8) :
    (serviceByte f i).toNat.testBit j = f (8 * i + j + 1) := by
  have h := testBit_byteOfBits (f (8 * i + 1)) (f (8 * i + 2)) (f (8 * i + 3)) (f (8 * i + 4))
    (f (8 * i + 5)) (f (8 * i + 6)) (f (8 * i + 7)) (f (8 * i + 8)) ⟨j, hj⟩
  refine h.trans ?_
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- Codes a set of services on `k` bytes. -/
def tableOf (k : Nat) (f : Nat → Bool) : ServiceTable := (List.range k).map (serviceByte f)

@[simp] theorem tableOf_length (k : Nat) (f : Nat → Bool) : (tableOf k f).length = k := by
  simp [tableOf]

/-- Round trip of the coding: the table of `k` bytes gives back `f` on its `8k` services and
"not available" beyond. -/
theorem avail_tableOf (k : Nat) (f : Nat → Bool) (n : Nat) :
    avail (tableOf k f) n = (n != 0 && decide (n ≤ 8 * k) && f n) := by
  by_cases h0 : n = 0
  · subst h0; simp [avail]
  by_cases h : n ≤ 8 * k
  · have hi : (n - 1) / 8 < k := by omega
    have hm : (n - 1) % 8 < 8 := by omega
    have hn : 8 * ((n - 1) / 8) + (n - 1) % 8 + 1 = n := by omega
    have hget : (tableOf k f).getD ((n - 1) / 8) 0 = serviceByte f ((n - 1) / 8) := by
      simp [tableOf, List.getD_eq_getElem?_getD, hi]
    have hbit : (serviceByte f ((n - 1) / 8)).toNat.testBit ((n - 1) % 8) = f n := by
      rw [testBit_serviceByte f _ _ hm]
      exact congrArg f hn
    unfold avail
    rw [hget, hbit]
    simp [h]
  · have hlen : (tableOf k f).length ≤ (n - 1) / 8 := by simp; omega
    have hget : (tableOf k f).getD ((n - 1) / 8) 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    unfold avail
    rw [hget]
    simp [h]

/-! ## Selection by the ME (clause 4.2.8 and clause 5) -/

/-- The ME selects a service only when the table marks it available. -/
@[req "REQ-31102-4.2.8-001"]
def meSelects (ust : ServiceTable) (n : Nat) : Option Nat :=
  if avail ust n then some n else none

theorem meSelects_eq_some {ust : ServiceTable} {n m : Nat} :
    meSelects ust n = some m ↔ avail ust n = true ∧ m = n := by
  unfold meSelects
  cases h : avail ust n
  · simp
  · simp
    exact eq_comm

/-- A service that is not available is not used by the user, even if the USIM is capable. -/
@[req "REQ-31102-4.2.8-009"]
def userMayUse (capable : Nat → Bool) (ust : ServiceTable) (n : Nat) : Bool :=
  capable n && avail ust n

theorem userMayUse_false_of_not_avail (capable : Nat → Bool) (ust : ServiceTable) (n : Nat)
    (h : avail ust n = false) : userMayUse capable ust n = false := by
  simp [userMayUse, h]

/-- A procedure tied to a service runs only when the service is available, and does not start
otherwise. -/
@[req "REQ-31102-5-001" "REQ-31102-5-002" "REQ-31102-5-003"]
def runProcedure {α : Type} (ust : ServiceTable) (service : Nat) (proc : Unit → α) : Option α :=
  if avail ust service then some (proc ()) else none

theorem runProcedure_none {α : Type} (ust : ServiceTable) (n : Nat) (p : Unit → α)
    (h : avail ust n = false) : runProcedure ust n p = none := by
  simp [runProcedure, h]

/-! ## Well-formed tables -/

/-- A service table contains at least one byte. -/
@[req "REQ-31102-4.2.8-004"]
def HasByte (t : ServiceTable) : Prop := 1 ≤ t.length

/-- A later byte is only present together with all the bytes before it: byte `i` exists
whenever byte `j > i` does. -/
@[req "REQ-31102-4.2.8-005"]
theorem bytes_contiguous (t : ServiceTable) (i j : Nat) (hij : i < j) (hj : j < t.length) :
    i < t.length := Nat.lt_trans hij hj

/-- Service n°33 shall be set to '1'. -/
@[req "REQ-31102-4.2.8-002"]
def Service33Set (ust : ServiceTable) : Prop := avail ust 33 = true

/-- Service n°50 is reserved and ignored by the ME. -/
@[req "REQ-31102-4.2.8-003"]
def meAvail (ust : ServiceTable) (n : Nat) : Bool := n != 50 && avail ust n

theorem meAvail_ignores_50 (ust : ServiceTable) : meAvail ust 50 = false := rfl

/-! ## Coherence of the USIM Service Table (clause 4.2.8) -/

/-- Services n°95, n°99 and n°115 are not declared available when an ISIM application is
present on the UICC. -/
@[req "REQ-31102-4.2.8-006"]
def IsimExclusion (isimPresent : Bool) (ust : ServiceTable) : Prop :=
  isimPresent = true → avail ust 95 = false ∧ avail ust 99 = false ∧ avail ust 115 = false

/-- Who computes the SUCI. -/
inductive SuciPlace where
  | me
  | usim
  | none
  deriving DecidableEq, Repr

/-- Service n°125 is taken into account only when service n°124 is available: then the SUCI is
computed by the USIM, otherwise by the ME. -/
@[req "REQ-31102-4.2.8-007"]
def suciPlace (ust : ServiceTable) : SuciPlace :=
  if !avail ust 124 then .none else if avail ust 125 then .usim else .me

theorem suciPlace_125_ignored (ust : ServiceTable) (h : avail ust 124 = false) :
    suciPlace ust = .none := by
  simp [suciPlace, h]

/-- When service n°123 is available, service n°133 is available as well. -/
@[req "REQ-31102-4.2.8-008"]
def Extended5gSecurity (ust : ServiceTable) : Prop :=
  avail ust 123 = true → avail ust 133 = true

/-! ## Enabled Services Table (clause 4.2.47) -/

/-- The EST contains at least one byte. -/
@[req "REQ-31102-4.2.47-003"]
def EstHasByte (est : ServiceTable) : Prop := HasByte est

/-- A later EST byte implies all the bytes before it. -/
@[req "REQ-31102-4.2.47-004"]
theorem est_bytes_contiguous (est : ServiceTable) (i j : Nat) (hij : i < j) (hj : j < est.length) :
    i < est.length := bytes_contiguous est i j hij hj

/-- Unused bits of the EST are '0': no service beyond the last defined one (`last`) is marked. -/
@[req "REQ-31102-4.2.47-005"]
def estOf (k last : Nat) (f : Nat → Bool) : ServiceTable :=
  tableOf k fun n => decide (n ≤ last) && f n

theorem estOf_unused_zero (k last n : Nat) (f : Nat → Bool) (h : last < n) :
    avail (estOf k last f) n = false := by
  simp [estOf, avail_tableOf, show ¬ n ≤ last by omega]

/-- A service is enabled when it is available in the UST and activated in the EST; a service not
activated in the EST is not selected. -/
@[req "REQ-31102-4.2.47-002"]
def enabled (ust est : ServiceTable) (ustN estN : Nat) : Bool := avail ust ustN && avail est estN

theorem not_enabled_of_not_activated (ust est : ServiceTable) (u e : Nat)
    (h : avail est e = false) : enabled ust est u e = false := by
  simp [enabled, h]

/-! ## Other service tables of the USIM -/

/-- ProSe Service Table: the ME selects only available services. -/
@[req "REQ-31102-4.4.8.11-002"]
def proseSelects (pst : ServiceTable) (n : Nat) : Bool := avail pst n

/-- ProSe Service Table: at least one byte, and optional bytes are contiguous. -/
@[req "REQ-31102-4.4.8.11-003" "REQ-31102-4.4.8.11-004"]
def PstWellFormed (pst : ServiceTable) : Prop := HasByte pst

/-- ProSe service n°9 requires n°8, and n°10 requires n°1. -/
@[req "REQ-31102-4.4.8.11-005" "REQ-31102-4.4.8.11-006"]
def PstCoherent (pst : ServiceTable) : Prop :=
  (avail pst 9 = true → avail pst 8 = true) ∧ (avail pst 10 = true → avail pst 1 = true)

/-- 5G ProSe Service Table: the ME selects only available services. -/
@[req "REQ-31102-4.4.13.2-002"]
def fiveGProseSelects (st : ServiceTable) (n : Nat) : Bool := avail st n

/-- 5G ProSe Service Table: at least one byte, contiguous optional bytes. -/
@[req "REQ-31102-4.4.13.2-003" "REQ-31102-4.4.13.2-004"]
def FiveGProseStWellFormed (st : ServiceTable) : Prop := HasByte st

/-- 5G ProSe service n°8 requires n°5. -/
@[req "REQ-31102-4.4.13.2-005"]
def FiveGProseStCoherent (st : ServiceTable) : Prop := avail st 8 = true → avail st 5 = true

/-- The MCS Service Table starts with the coding byte of the MCS management objects, the service
bits follow. -/
def McsSelects (mst : ServiceTable) (n : Nat) : Bool := avail (mst.drop 1) n

/-- MCS Service Table: the ME selects only available services. -/
@[req "REQ-31102-4.6.4.1-002"]
def mcsSelects (mst : ServiceTable) (n : Nat) : Bool := McsSelects mst n

/-- MCS Service Table: at least one byte for services, contiguous optional bytes. -/
@[req "REQ-31102-4.6.4.1-003" "REQ-31102-4.6.4.1-004"]
def McsStWellFormed (mst : ServiceTable) : Prop := 2 ≤ mst.length

/-- V2X Service Table: selection, at least one byte, contiguous optional bytes. -/
@[req "REQ-31102-4.6.5.2-002" "REQ-31102-4.6.5.2-003" "REQ-31102-4.6.5.2-004"]
def v2xSelects (vst : ServiceTable) (n : Nat) : Option Bool :=
  if vst.isEmpty then none else some (avail vst n)

/-- A2X Service Table: selection, at least one byte, contiguous optional bytes. -/
@[req "REQ-31102-4.6.6.2-002" "REQ-31102-4.6.6.2-003" "REQ-31102-4.6.6.2-004"]
def a2xSelects (ast : ServiceTable) (n : Nat) : Option Bool :=
  if ast.isEmpty then none else some (avail ast n)

/-- MexE Service table: the ME selects only available services. -/
@[req "REQ-31102-4.4.4.1-002"]
def mexeSelects (st : ServiceTable) (n : Nat) : Bool := avail st n

/-- Tables of at least one byte accept every service selection result. -/
theorem v2xSelects_isSome {vst : ServiceTable} (h : HasByte vst) (n : Nat) :
    (v2xSelects vst n).isSome = true := by
  unfold v2xSelects HasByte at *
  cases vst with
  | nil => simp at h
  | cons _ _ => simp

end FiveGLean.TS31102
