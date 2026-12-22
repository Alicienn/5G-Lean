/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Batteries.Data.List.Lemmas
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 13: Type0-PDCCH CSS set, CORESET 0 and monitoring occasion tables

* Tables 13-0 to 13-10A: number of RBs, number of symbols and RB offset of the CORESET of the
  Type0-PDCCH CSS set, indexed by `controlResourceSetZero`, for each {SS/PBCH block, PDCCH} SCS
  and band class, with the SS/PBCH block and CORESET multiplexing pattern (1, 2 or 3).
* Tables 13-11 to 13-12A (multiplexing pattern 1): `O`, number of search space sets per slot,
  `M` and first symbol index, indexed by `searchSpaceZero`; the monitoring slots `n_0` and
  `n_0 + 1` and the parity of the SFN of the SS/PBCH block index `i`.
* Tables 13-13 to 13-15A (patterns 2 and 3): slot and first symbol of the monitoring occasion of
  SS/PBCH block index `i` (index 0 only, the other indices are reserved).
* Tables 13-16 and 13-17: GSCN offset when no CORESET for Type0-PDCCH is present.

Row encoding: the table rows are one declaration per group of four rows, each linked to the
requirements of its rows (a `Reserved` row is `none`). The equations of the clause (`n_0`, the
SFN parity, `k_SSB` conditions of the offsets) are absent from the converted text (AMB-3821).
-/

namespace FiveGLean.TS38213.Type0Pdcch

/-! ### CORESET of the Type0-PDCCH CSS set (Tables 13-0 to 13-10A) -/

/-- One row: multiplexing pattern, number of RBs, number of symbols, and the offset in RBs
when `k_SSB = 0` (`offsetK0`) and when `k_SSB > 0` (`offsetKpos`); the two are equal except for
the rows of Tables 13-7, 13-8, 13-10 and 13-10A with a negative offset. -/
structure Coreset0Row where
  pattern : Nat
  nRb : Nat
  nSymb : Nat
  offsetK0 : Int
  offsetKpos : Int
  deriving Repr, DecidableEq

inductive Coreset0Table
  | t0 | t1 | t1A | t2 | t3 | t4 | t4A | t5 | t6 | t7 | t8 | t9 | t10 | t10A
  deriving Repr, DecidableEq

def allCoreset0Tables : List Coreset0Table :=
  [.t0, .t1, .t1A, .t2, .t3, .t4, .t4A, .t5, .t6, .t7, .t8, .t9, .t10, .t10A]

@[req "REQ-38213-13-035" "REQ-38213-13-036" "REQ-38213-13-037" "REQ-38213-13-038"]
def coreset0T0_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 12, 2, 0, 0⟩
  | 1 => some ⟨1, 12, 3, 0, 0⟩
  | 2 => some ⟨1, 24, 2, 0, 0⟩
  | 3 => some ⟨1, 24, 2, 2, 2⟩
  | _ => none

@[req "REQ-38213-13-039" "REQ-38213-13-040" "REQ-38213-13-041" "REQ-38213-13-042"]
def coreset0T0_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 24, 3, 0, 0⟩
  | 5 => some ⟨1, 24, 3, 2, 2⟩
  | 6 => some ⟨1, 24, 2, 0, 0⟩
  | 7 => some ⟨1, 24, 2, 2, 2⟩
  | _ => none

@[req "REQ-38213-13-043" "REQ-38213-13-044" "REQ-38213-13-045" "REQ-38213-13-046"]
def coreset0T0_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨1, 24, 3, 0, 0⟩
  | 9 => some ⟨1, 24, 3, 2, 2⟩
  | 10 => some ⟨1, 24, 2, 0, 0⟩
  | 11 => some ⟨1, 24, 3, 0, 0⟩
  | _ => none

@[req "REQ-38213-13-047" "REQ-38213-13-048" "REQ-38213-13-049" "REQ-38213-13-050"]
def coreset0T0_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

@[req "REQ-38213-13-053" "REQ-38213-13-054" "REQ-38213-13-055" "REQ-38213-13-056"]
def coreset0T1_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 24, 2, 0, 0⟩
  | 1 => some ⟨1, 24, 2, 2, 2⟩
  | 2 => some ⟨1, 24, 2, 4, 4⟩
  | 3 => some ⟨1, 24, 3, 0, 0⟩
  | _ => none

@[req "REQ-38213-13-057" "REQ-38213-13-058" "REQ-38213-13-059" "REQ-38213-13-060"]
def coreset0T1_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 24, 3, 2, 2⟩
  | 5 => some ⟨1, 24, 3, 4, 4⟩
  | 6 => some ⟨1, 48, 1, 12, 12⟩
  | 7 => some ⟨1, 48, 1, 16, 16⟩
  | _ => none

@[req "REQ-38213-13-061" "REQ-38213-13-062" "REQ-38213-13-063" "REQ-38213-13-064"]
def coreset0T1_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨1, 48, 2, 12, 12⟩
  | 9 => some ⟨1, 48, 2, 16, 16⟩
  | 10 => some ⟨1, 48, 3, 12, 12⟩
  | 11 => some ⟨1, 48, 3, 16, 16⟩
  | _ => none

@[req "REQ-38213-13-065" "REQ-38213-13-066" "REQ-38213-13-067" "REQ-38213-13-068"]
def coreset0T1_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => some ⟨1, 96, 1, 38, 38⟩
  | 13 => some ⟨1, 96, 2, 38, 38⟩
  | 14 => some ⟨1, 96, 3, 38, 38⟩
  | 15 => none
  | _ => none

@[req "REQ-38213-13-071" "REQ-38213-13-072" "REQ-38213-13-073" "REQ-38213-13-074"]
def coreset0T1A_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 96, 1, 10, 10⟩
  | 1 => some ⟨1, 96, 1, 12, 12⟩
  | 2 => some ⟨1, 96, 1, 14, 14⟩
  | 3 => some ⟨1, 96, 1, 16, 16⟩
  | _ => none

@[req "REQ-38213-13-075" "REQ-38213-13-076" "REQ-38213-13-077" "REQ-38213-13-078"]
def coreset0T1A_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 96, 2, 10, 10⟩
  | 5 => some ⟨1, 96, 2, 12, 12⟩
  | 6 => some ⟨1, 96, 2, 14, 14⟩
  | 7 => some ⟨1, 96, 2, 16, 16⟩
  | _ => none

@[req "REQ-38213-13-079" "REQ-38213-13-080" "REQ-38213-13-081" "REQ-38213-13-082"]
def coreset0T1A_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => none
  | 9 => none
  | 10 => none
  | 11 => none
  | _ => none

@[req "REQ-38213-13-083" "REQ-38213-13-084" "REQ-38213-13-085" "REQ-38213-13-086"]
def coreset0T1A_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

@[req "REQ-38213-13-089" "REQ-38213-13-090" "REQ-38213-13-091" "REQ-38213-13-092"]
def coreset0T2_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 24, 2, 5, 5⟩
  | 1 => some ⟨1, 24, 2, 6, 6⟩
  | 2 => some ⟨1, 24, 2, 7, 7⟩
  | 3 => some ⟨1, 24, 2, 8, 8⟩
  | _ => none

@[req "REQ-38213-13-093" "REQ-38213-13-094" "REQ-38213-13-095" "REQ-38213-13-096"]
def coreset0T2_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 24, 3, 5, 5⟩
  | 5 => some ⟨1, 24, 3, 6, 6⟩
  | 6 => some ⟨1, 24, 3, 7, 7⟩
  | 7 => some ⟨1, 24, 3, 8, 8⟩
  | _ => none

@[req "REQ-38213-13-097" "REQ-38213-13-098" "REQ-38213-13-099" "REQ-38213-13-100"]
def coreset0T2_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨1, 48, 1, 18, 18⟩
  | 9 => some ⟨1, 48, 1, 20, 20⟩
  | 10 => some ⟨1, 48, 2, 18, 18⟩
  | 11 => some ⟨1, 48, 2, 20, 20⟩
  | _ => none

@[req "REQ-38213-13-101" "REQ-38213-13-102" "REQ-38213-13-103" "REQ-38213-13-104"]
def coreset0T2_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => some ⟨1, 48, 3, 18, 18⟩
  | 13 => some ⟨1, 48, 3, 20, 20⟩
  | 14 => none
  | 15 => none
  | _ => none

@[req "REQ-38213-13-107" "REQ-38213-13-108" "REQ-38213-13-109" "REQ-38213-13-110"]
def coreset0T3_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 48, 1, 2, 2⟩
  | 1 => some ⟨1, 48, 1, 6, 6⟩
  | 2 => some ⟨1, 48, 2, 2, 2⟩
  | 3 => some ⟨1, 48, 2, 6, 6⟩
  | _ => none

@[req "REQ-38213-13-111" "REQ-38213-13-112" "REQ-38213-13-113" "REQ-38213-13-114"]
def coreset0T3_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 48, 3, 2, 2⟩
  | 5 => some ⟨1, 48, 3, 6, 6⟩
  | 6 => some ⟨1, 96, 1, 28, 28⟩
  | 7 => some ⟨1, 96, 2, 28, 28⟩
  | _ => none

@[req "REQ-38213-13-115" "REQ-38213-13-116" "REQ-38213-13-117" "REQ-38213-13-118"]
def coreset0T3_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨1, 96, 3, 28, 28⟩
  | 9 => none
  | 10 => none
  | 11 => none
  | _ => none

@[req "REQ-38213-13-119" "REQ-38213-13-120" "REQ-38213-13-121" "REQ-38213-13-122"]
def coreset0T3_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

@[req "REQ-38213-13-125" "REQ-38213-13-126" "REQ-38213-13-127" "REQ-38213-13-128"]
def coreset0T4_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 24, 2, 0, 0⟩
  | 1 => some ⟨1, 24, 2, 1, 1⟩
  | 2 => some ⟨1, 24, 2, 2, 2⟩
  | 3 => some ⟨1, 24, 2, 3, 3⟩
  | _ => none

@[req "REQ-38213-13-129" "REQ-38213-13-130" "REQ-38213-13-131" "REQ-38213-13-132"]
def coreset0T4_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 24, 2, 4, 4⟩
  | 5 => some ⟨1, 24, 3, 0, 0⟩
  | 6 => some ⟨1, 24, 3, 1, 1⟩
  | 7 => some ⟨1, 24, 3, 2, 2⟩
  | _ => none

@[req "REQ-38213-13-133" "REQ-38213-13-134" "REQ-38213-13-135" "REQ-38213-13-136"]
def coreset0T4_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨1, 24, 3, 3, 3⟩
  | 9 => some ⟨1, 24, 3, 4, 4⟩
  | 10 => some ⟨1, 48, 1, 12, 12⟩
  | 11 => some ⟨1, 48, 1, 14, 14⟩
  | _ => none

@[req "REQ-38213-13-137" "REQ-38213-13-138" "REQ-38213-13-139" "REQ-38213-13-140"]
def coreset0T4_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => some ⟨1, 48, 1, 16, 16⟩
  | 13 => some ⟨1, 48, 2, 12, 12⟩
  | 14 => some ⟨1, 48, 2, 14, 14⟩
  | 15 => some ⟨1, 48, 2, 16, 16⟩
  | _ => none

@[req "REQ-38213-13-143" "REQ-38213-13-144" "REQ-38213-13-145" "REQ-38213-13-146"]
def coreset0T4A_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 48, 1, 0, 0⟩
  | 1 => some ⟨1, 48, 1, 1, 1⟩
  | 2 => some ⟨1, 48, 1, 2, 2⟩
  | 3 => some ⟨1, 48, 1, 3, 3⟩
  | _ => none

@[req "REQ-38213-13-147" "REQ-38213-13-148" "REQ-38213-13-149" "REQ-38213-13-150"]
def coreset0T4A_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 48, 2, 0, 0⟩
  | 5 => some ⟨1, 48, 2, 1, 1⟩
  | 6 => some ⟨1, 48, 2, 2, 2⟩
  | 7 => some ⟨1, 48, 2, 3, 3⟩
  | _ => none

@[req "REQ-38213-13-151" "REQ-38213-13-152" "REQ-38213-13-153" "REQ-38213-13-154"]
def coreset0T4A_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => none
  | 9 => none
  | 10 => none
  | 11 => none
  | _ => none

@[req "REQ-38213-13-155" "REQ-38213-13-156" "REQ-38213-13-157" "REQ-38213-13-158"]
def coreset0T4A_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

@[req "REQ-38213-13-161" "REQ-38213-13-162" "REQ-38213-13-163" "REQ-38213-13-164"]
def coreset0T5_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 48, 1, 4, 4⟩
  | 1 => some ⟨1, 48, 2, 4, 4⟩
  | 2 => some ⟨1, 48, 3, 4, 4⟩
  | 3 => some ⟨1, 96, 1, 0, 0⟩
  | _ => none

@[req "REQ-38213-13-165" "REQ-38213-13-166" "REQ-38213-13-167" "REQ-38213-13-168"]
def coreset0T5_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 96, 1, 56, 56⟩
  | 5 => some ⟨1, 96, 2, 0, 0⟩
  | 6 => some ⟨1, 96, 2, 56, 56⟩
  | 7 => some ⟨1, 96, 3, 0, 0⟩
  | _ => none

@[req "REQ-38213-13-169" "REQ-38213-13-170" "REQ-38213-13-171" "REQ-38213-13-172"]
def coreset0T5_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨1, 96, 3, 56, 56⟩
  | 9 => none
  | 10 => none
  | 11 => none
  | _ => none

@[req "REQ-38213-13-173" "REQ-38213-13-174" "REQ-38213-13-175" "REQ-38213-13-176"]
def coreset0T5_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

@[req "REQ-38213-13-179" "REQ-38213-13-180" "REQ-38213-13-181" "REQ-38213-13-182"]
def coreset0T6_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 24, 2, 0, 0⟩
  | 1 => some ⟨1, 24, 2, 4, 4⟩
  | 2 => some ⟨1, 24, 3, 0, 0⟩
  | 3 => some ⟨1, 24, 3, 4, 4⟩
  | _ => none

@[req "REQ-38213-13-183" "REQ-38213-13-184" "REQ-38213-13-185" "REQ-38213-13-186"]
def coreset0T6_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 48, 1, 0, 0⟩
  | 5 => some ⟨1, 48, 1, 28, 28⟩
  | 6 => some ⟨1, 48, 2, 0, 0⟩
  | 7 => some ⟨1, 48, 2, 28, 28⟩
  | _ => none

@[req "REQ-38213-13-187" "REQ-38213-13-188" "REQ-38213-13-189" "REQ-38213-13-190"]
def coreset0T6_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨1, 48, 3, 0, 0⟩
  | 9 => some ⟨1, 48, 3, 28, 28⟩
  | 10 => none
  | 11 => none
  | _ => none

@[req "REQ-38213-13-191" "REQ-38213-13-192" "REQ-38213-13-193" "REQ-38213-13-194"]
def coreset0T6_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

def coreset0T7_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 48, 1, 0, 0⟩
  | 1 => some ⟨1, 48, 1, 8, 8⟩
  | 2 => some ⟨1, 48, 2, 0, 0⟩
  | 3 => some ⟨1, 48, 2, 8, 8⟩
  | _ => none

def coreset0T7_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 48, 3, 0, 0⟩
  | 5 => some ⟨1, 48, 3, 8, 8⟩
  | 6 => some ⟨1, 96, 1, 28, 28⟩
  | 7 => some ⟨1, 96, 2, 28, 28⟩
  | _ => none

@[req "REQ-38213-13-201" "REQ-38213-13-202" "REQ-38213-13-203" "REQ-38213-13-204"]
def coreset0T7_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨2, 48, 1, -41, -42⟩
  | 9 => some ⟨2, 48, 1, 49, 49⟩
  | 10 => some ⟨2, 96, 1, -41, -42⟩
  | 11 => some ⟨2, 96, 1, 97, 97⟩
  | _ => none

def coreset0T7_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

def coreset0T8_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 24, 2, 0, 0⟩
  | 1 => some ⟨1, 24, 2, 4, 4⟩
  | 2 => some ⟨1, 48, 1, 14, 14⟩
  | 3 => some ⟨1, 48, 2, 14, 14⟩
  | _ => none

@[req "REQ-38213-13-215" "REQ-38213-13-216" "REQ-38213-13-217" "REQ-38213-13-218"]
def coreset0T8_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨3, 24, 2, -20, -21⟩
  | 5 => some ⟨3, 24, 2, 24, 24⟩
  | 6 => some ⟨3, 48, 2, -20, -21⟩
  | 7 => some ⟨3, 48, 2, 48, 48⟩
  | _ => none

def coreset0T8_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => none
  | 9 => none
  | 10 => none
  | 11 => none
  | _ => none

def coreset0T8_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

@[req "REQ-38213-13-229" "REQ-38213-13-230" "REQ-38213-13-231" "REQ-38213-13-232"]
def coreset0T9_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 96, 1, 0, 0⟩
  | 1 => some ⟨1, 96, 1, 16, 16⟩
  | 2 => some ⟨1, 96, 2, 0, 0⟩
  | 3 => some ⟨1, 96, 2, 16, 16⟩
  | _ => none

@[req "REQ-38213-13-233" "REQ-38213-13-234" "REQ-38213-13-235" "REQ-38213-13-236"]
def coreset0T9_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => none
  | 5 => none
  | 6 => none
  | 7 => none
  | _ => none

@[req "REQ-38213-13-237" "REQ-38213-13-238" "REQ-38213-13-239" "REQ-38213-13-240"]
def coreset0T9_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => none
  | 9 => none
  | 10 => none
  | 11 => none
  | _ => none

@[req "REQ-38213-13-241" "REQ-38213-13-242" "REQ-38213-13-243" "REQ-38213-13-244"]
def coreset0T9_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

def coreset0T10_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 48, 1, 0, 0⟩
  | 1 => some ⟨1, 48, 1, 8, 8⟩
  | 2 => some ⟨1, 48, 2, 0, 0⟩
  | 3 => some ⟨1, 48, 2, 8, 8⟩
  | _ => none

@[req "REQ-38213-13-251" "REQ-38213-13-252" "REQ-38213-13-253" "REQ-38213-13-254"]
def coreset0T10_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨2, 24, 1, -41, -42⟩
  | 5 => some ⟨2, 24, 1, 25, 25⟩
  | 6 => some ⟨2, 48, 1, -41, -42⟩
  | 7 => some ⟨2, 48, 1, 49, 49⟩
  | _ => none

def coreset0T10_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => none
  | 9 => none
  | 10 => none
  | 11 => none
  | _ => none

def coreset0T10_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => none
  | 13 => none
  | 14 => none
  | 15 => none
  | _ => none

def coreset0T10A_0 (i : Nat) : Option Coreset0Row :=
  match i with
  | 0 => some ⟨1, 24, 2, 0, 0⟩
  | 1 => some ⟨1, 24, 2, 4, 4⟩
  | 2 => some ⟨1, 48, 1, 0, 0⟩
  | 3 => some ⟨1, 48, 1, 14, 14⟩
  | _ => none

def coreset0T10A_1 (i : Nat) : Option Coreset0Row :=
  match i with
  | 4 => some ⟨1, 48, 1, 28, 28⟩
  | 5 => some ⟨1, 48, 2, 0, 0⟩
  | 6 => some ⟨1, 48, 2, 14, 14⟩
  | 7 => some ⟨1, 48, 2, 28, 28⟩
  | _ => none

def coreset0T10A_2 (i : Nat) : Option Coreset0Row :=
  match i with
  | 8 => some ⟨1, 96, 1, 0, 0⟩
  | 9 => some ⟨1, 96, 1, 76, 76⟩
  | 10 => some ⟨1, 96, 2, 0, 0⟩
  | 11 => some ⟨1, 96, 2, 76, 76⟩
  | _ => none

@[req "REQ-38213-13-269" "REQ-38213-13-270" "REQ-38213-13-271" "REQ-38213-13-272"]
def coreset0T10A_3 (i : Nat) : Option Coreset0Row :=
  match i with
  | 12 => some ⟨3, 24, 2, -20, -21⟩
  | 13 => some ⟨3, 24, 2, 24, 24⟩
  | 14 => some ⟨3, 48, 2, -20, -21⟩
  | 15 => some ⟨3, 48, 2, 48, 48⟩
  | _ => none

/-- The row `i` (the value of `controlResourceSetZero`) of a table; `none` for a reserved row. -/
def coreset0Row (t : Coreset0Table) (i : Nat) : Option Coreset0Row :=
  match t with
  | .t0 => (coreset0T0_0 i <|> coreset0T0_1 i <|> coreset0T0_2 i <|> coreset0T0_3 i)
  | .t1 => (coreset0T1_0 i <|> coreset0T1_1 i <|> coreset0T1_2 i <|> coreset0T1_3 i)
  | .t1A => (coreset0T1A_0 i <|> coreset0T1A_1 i <|> coreset0T1A_2 i <|> coreset0T1A_3 i)
  | .t2 => (coreset0T2_0 i <|> coreset0T2_1 i <|> coreset0T2_2 i <|> coreset0T2_3 i)
  | .t3 => (coreset0T3_0 i <|> coreset0T3_1 i <|> coreset0T3_2 i <|> coreset0T3_3 i)
  | .t4 => (coreset0T4_0 i <|> coreset0T4_1 i <|> coreset0T4_2 i <|> coreset0T4_3 i)
  | .t4A => (coreset0T4A_0 i <|> coreset0T4A_1 i <|> coreset0T4A_2 i <|> coreset0T4A_3 i)
  | .t5 => (coreset0T5_0 i <|> coreset0T5_1 i <|> coreset0T5_2 i <|> coreset0T5_3 i)
  | .t6 => (coreset0T6_0 i <|> coreset0T6_1 i <|> coreset0T6_2 i <|> coreset0T6_3 i)
  | .t7 => (coreset0T7_0 i <|> coreset0T7_1 i <|> coreset0T7_2 i <|> coreset0T7_3 i)
  | .t8 => (coreset0T8_0 i <|> coreset0T8_1 i <|> coreset0T8_2 i <|> coreset0T8_3 i)
  | .t9 => (coreset0T9_0 i <|> coreset0T9_1 i <|> coreset0T9_2 i <|> coreset0T9_3 i)
  | .t10 => (coreset0T10_0 i <|> coreset0T10_1 i <|> coreset0T10_2 i <|> coreset0T10_3 i)
  | .t10A => (coreset0T10A_0 i <|> coreset0T10A_1 i <|> coreset0T10A_2 i <|> coreset0T10A_3 i)

/-- The offset of a row for a given `k_SSB` (`kSsbPositive` is `k_SSB > 0`). -/
def Coreset0Row.offset (r : Coreset0Row) (kSsbPositive : Bool) : Int :=
  if kSsbPositive then r.offsetKpos else r.offsetK0

/-- Band class used to select the table for `{15, 15}` and `{30, 15}` and `{30, 30}` kHz. -/
inductive BandClass
  /-- minimum channel bandwidth 3 MHz and channel bandwidth 3 or 5 MHz -/
  | minBw3Narrow
  /-- minimum channel bandwidth 5 or 10 MHz, or 3 MHz with a larger channel bandwidth -/
  | minBw5or10
  /-- minimum channel bandwidth 40 MHz, or the bands of note 17 of Table 5.2-1 of TS 38.101-1 -/
  | minBw40OrNote17
  deriving Repr, DecidableEq

/-- Selection of the table from the SCS pair `{SS/PBCH block, PDCCH}` in kHz, the band class, and
whether the operation is with shared spectrum channel access (FR1, Tables 13-1A, 13-4A) or in
FR2-2 (Table 13-10A). Pairs without a table give `none`. -/
@[req "REQ-38213-13-001"]
def coreset0Table (ssbScs pdcchScs : Nat) (band : BandClass) (shared fr22 : Bool) :
    Option Coreset0Table :=
  match ssbScs, pdcchScs with
  | 15, 15 =>
    if shared then some .t1A
    else match band with
      | .minBw3Narrow => some .t0
      | _ => some .t1
  | 15, 30 => some .t2
  | 30, 15 => if band == .minBw40OrNote17 then some .t5 else some .t3
  | 30, 30 =>
    if shared then some .t4A
    else if band == .minBw40OrNote17 then some .t6 else some .t4
  | 120, 60 => some .t7
  | 120, 120 => if fr22 then some .t10A else some .t8
  | 240, 60 => some .t9
  | 240, 120 => some .t10
  | 480, 480 => if fr22 then some .t10A else none
  | 960, 960 => if fr22 then some .t10A else none
  | _, _ => none

/-- Number of RBs and symbols of the CORESET with `controlResourceSetZero = i`. -/
def coreset0Size (t : Coreset0Table) (i : Nat) : Option (Nat × Nat) :=
  (coreset0Row t i).map fun r => (r.nRb, r.nSymb)

/-! ### Monitoring occasions for pattern 1 (Tables 13-11, 13-12, 13-12A) -/

/-- First symbol index: a fixed value, `0` for even and the number of CORESET symbols for odd
SS/PBCH block index `i`, or `0` for even and `7` for odd `i`. -/
inductive FirstSym
  | fixed (n : Nat)
  | evenOddCoreset
  | evenOdd7
  deriving Repr, DecidableEq

def FirstSym.value (f : FirstSym) (nSymbCoreset i : Nat) : Nat :=
  match f with
  | .fixed n => n
  | .evenOddCoreset => if i % 2 == 0 then 0 else nSymbCoreset
  | .evenOdd7 => if i % 2 == 0 then 0 else 7

/-- One row: `2·O` (with `O` in ms, so the half milliseconds of Table 13-12 are integers),
whether `X` is added to `O` (Table 13-12A), number of search space sets per slot, `2·M`, and the
first symbol index. -/
structure MonRow where
  o2 : Nat
  plusX : Bool
  setsPerSlot : Nat
  m2 : Nat
  firstSym : FirstSym
  deriving Repr, DecidableEq

inductive MonTable
  | m11 | m12 | m12A
  deriving Repr, DecidableEq

@[req "REQ-38213-13-275" "REQ-38213-13-276" "REQ-38213-13-277" "REQ-38213-13-278"]
def monT11_0 (i : Nat) : Option MonRow :=
  match i with
  | 0 => some ⟨0, false, 1, 2, .fixed 0⟩
  | 1 => some ⟨0, false, 2, 1, .evenOddCoreset⟩
  | 2 => some ⟨4, false, 1, 2, .fixed 0⟩
  | 3 => some ⟨4, false, 2, 1, .evenOddCoreset⟩
  | _ => none

@[req "REQ-38213-13-279" "REQ-38213-13-280" "REQ-38213-13-281" "REQ-38213-13-282"]
def monT11_1 (i : Nat) : Option MonRow :=
  match i with
  | 4 => some ⟨10, false, 1, 2, .fixed 0⟩
  | 5 => some ⟨10, false, 2, 1, .evenOddCoreset⟩
  | 6 => some ⟨14, false, 1, 2, .fixed 0⟩
  | 7 => some ⟨14, false, 2, 1, .evenOddCoreset⟩
  | _ => none

@[req "REQ-38213-13-283" "REQ-38213-13-284" "REQ-38213-13-285" "REQ-38213-13-286"]
def monT11_2 (i : Nat) : Option MonRow :=
  match i with
  | 8 => some ⟨0, false, 1, 4, .fixed 0⟩
  | 9 => some ⟨10, false, 1, 4, .fixed 0⟩
  | 10 => some ⟨0, false, 1, 2, .fixed 1⟩
  | 11 => some ⟨0, false, 1, 2, .fixed 2⟩
  | _ => none

@[req "REQ-38213-13-287" "REQ-38213-13-288" "REQ-38213-13-289" "REQ-38213-13-290"]
def monT11_3 (i : Nat) : Option MonRow :=
  match i with
  | 12 => some ⟨4, false, 1, 2, .fixed 1⟩
  | 13 => some ⟨4, false, 1, 2, .fixed 2⟩
  | 14 => some ⟨10, false, 1, 2, .fixed 1⟩
  | 15 => some ⟨10, false, 1, 2, .fixed 2⟩
  | _ => none

@[req "REQ-38213-13-293" "REQ-38213-13-294" "REQ-38213-13-295" "REQ-38213-13-296"]
def monT12_0 (i : Nat) : Option MonRow :=
  match i with
  | 0 => some ⟨0, false, 1, 2, .fixed 0⟩
  | 1 => some ⟨0, false, 2, 1, .evenOdd7⟩
  | 2 => some ⟨5, false, 1, 2, .fixed 0⟩
  | 3 => some ⟨5, false, 2, 1, .evenOdd7⟩
  | _ => none

@[req "REQ-38213-13-297" "REQ-38213-13-298" "REQ-38213-13-299" "REQ-38213-13-300"]
def monT12_1 (i : Nat) : Option MonRow :=
  match i with
  | 4 => some ⟨10, false, 1, 2, .fixed 0⟩
  | 5 => some ⟨10, false, 2, 1, .evenOdd7⟩
  | 6 => some ⟨0, false, 2, 1, .evenOddCoreset⟩
  | 7 => some ⟨5, false, 2, 1, .evenOddCoreset⟩
  | _ => none

@[req "REQ-38213-13-301" "REQ-38213-13-302" "REQ-38213-13-303" "REQ-38213-13-304"]
def monT12_2 (i : Nat) : Option MonRow :=
  match i with
  | 8 => some ⟨10, false, 2, 1, .evenOddCoreset⟩
  | 9 => some ⟨15, false, 1, 2, .fixed 0⟩
  | 10 => some ⟨15, false, 2, 1, .evenOdd7⟩
  | 11 => some ⟨15, false, 2, 1, .evenOddCoreset⟩
  | _ => none

@[req "REQ-38213-13-305" "REQ-38213-13-306" "REQ-38213-13-307" "REQ-38213-13-308"]
def monT12_3 (i : Nat) : Option MonRow :=
  match i with
  | 12 => some ⟨0, false, 1, 4, .fixed 0⟩
  | 13 => some ⟨10, false, 1, 4, .fixed 0⟩
  | 14 => none
  | 15 => none
  | _ => none

@[req "REQ-38213-13-311" "REQ-38213-13-312" "REQ-38213-13-313" "REQ-38213-13-314"]
def monT12A_0 (i : Nat) : Option MonRow :=
  match i with
  | 0 => some ⟨0, false, 1, 2, .fixed 0⟩
  | 1 => some ⟨0, false, 2, 1, .evenOdd7⟩
  | 2 => some ⟨0, true, 1, 2, .fixed 0⟩
  | 3 => some ⟨0, true, 2, 1, .evenOdd7⟩
  | _ => none

@[req "REQ-38213-13-315" "REQ-38213-13-316" "REQ-38213-13-317" "REQ-38213-13-318"]
def monT12A_1 (i : Nat) : Option MonRow :=
  match i with
  | 4 => some ⟨10, false, 1, 2, .fixed 0⟩
  | 5 => some ⟨10, false, 2, 1, .evenOdd7⟩
  | 6 => some ⟨0, false, 2, 1, .evenOddCoreset⟩
  | 7 => some ⟨0, true, 2, 1, .evenOddCoreset⟩
  | _ => none

@[req "REQ-38213-13-319" "REQ-38213-13-320" "REQ-38213-13-321" "REQ-38213-13-322"]
def monT12A_2 (i : Nat) : Option MonRow :=
  match i with
  | 8 => some ⟨10, false, 2, 1, .evenOddCoreset⟩
  | 9 => some ⟨10, true, 1, 2, .fixed 0⟩
  | 10 => some ⟨10, true, 2, 1, .evenOdd7⟩
  | 11 => some ⟨10, true, 2, 1, .evenOddCoreset⟩
  | _ => none

@[req "REQ-38213-13-323" "REQ-38213-13-324" "REQ-38213-13-325" "REQ-38213-13-326"]
def monT12A_3 (i : Nat) : Option MonRow :=
  match i with
  | 12 => some ⟨0, false, 1, 4, .fixed 0⟩
  | 13 => some ⟨10, false, 1, 4, .fixed 0⟩
  | 14 => none
  | 15 => none
  | _ => none

/-- The row `i` (the value of `searchSpaceZero`) of a monitoring occasion table. -/
def monRow (t : MonTable) (i : Nat) : Option MonRow :=
  match t with
  | .m11 => (monT11_0 i <|> monT11_1 i <|> monT11_2 i <|> monT11_3 i)
  | .m12 => (monT12_0 i <|> monT12_1 i <|> monT12_2 i <|> monT12_3 i)
  | .m12A => (monT12A_0 i <|> monT12A_1 i <|> monT12A_2 i <|> monT12A_3 i)

/-- Table of pattern 1 for the SCS configuration `mu` of the CORESET: Table 13-11 for FR1
(`μ ∈ {0, 1}`), Table 13-12 for FR2-1, FR2-NTN and 120 kHz in FR2-2 (`μ ∈ {2, 3}`), Table 13-12A
for 480 and 960 kHz (`μ ∈ {5, 6}`). -/
@[req "REQ-38213-13-016"]
def monTableFor (mu : Nat) : Option MonTable :=
  if mu ≤ 1 then some .m11
  else if mu ≤ 3 then some .m12
  else if mu == 5 || mu == 6 then some .m12A
  else none

/-- Slots per frame for the SCS configuration `mu`. -/
def slotsPerFrame (mu : Nat) : Nat := 10 * 2 ^ mu

/-- `X · 2^μ` in slots for the rows of Table 13-12A with `X`: `X = 1.25` ms for `μ = 5` and
`X = 0.625` ms for `μ = 6`, so the product is 40 in both cases. -/
def xSlots : Nat := 40

/-- The distance between the two monitoring slots of pattern 1: the slots are `n_0` and
`n_0 + 1` for `μ ≤ 3`, `n_0 + 4` for `μ = 5` and `n_0 + 8` for `μ = 6`. -/
def slotGap (mu : Nat) : Nat := if mu = 5 then 4 else if mu = 6 then 8 else 1

/-- The index `n_0` of the first monitoring slot and the parity of the SFN for the SS/PBCH block
index `i`: `t = O·2^μ + ⌊i·M⌋`, `n_0 = t mod N_slot^frame`, `SFN_C mod 2 = ⌊t / N_slot^frame⌋ mod 2`.
The rows with `X` (only used for `μ ∈ {5, 6}`) add `X` to `O`. -/
@[req "REQ-38213-13-015"]
def monitoringSlot (r : MonRow) (mu i : Nat) : Nat × Nat :=
  let t := r.o2 * 2 ^ mu / 2 + (if r.plusX then xSlots else 0) + i * r.m2 / 2
  (t % slotsPerFrame mu, (t / slotsPerFrame mu) % 2)

/-- Pattern 1: the two slots over which the UE monitors the Type0-PDCCH CSS set. -/
@[req "REQ-38213-13-014"]
def type0SlotsPattern1 (r : MonRow) (mu i : Nat) : List Nat :=
  let n0 := (monitoringSlot r mu i).1
  [n0, n0 + slotGap mu]

/-- First symbol index of the CORESET in both slots. -/
def monFirstSymbol (r : MonRow) (nSymbCoreset i : Nat) : Nat :=
  r.firstSym.value nSymbCoreset i

/-! ### Patterns 2 and 3 (Tables 13-13 to 13-15A, index 0) -/

inductive Pat23Table
  | t13 | t14 | t15 | t15A
  deriving Repr, DecidableEq

/-- Table 13-13 index 0 (`{120, 60}` kHz, pattern 2): the monitoring slot is the slot of the
SS/PBCH block and the first symbol index is `0, 1, 6, 7` for `i = 4k, 4k+1, 4k+2, 4k+3`. -/
@[req "REQ-38213-13-332"]
def pat23FirstSymbol13 (i : Nat) : Nat :=
  match i % 4 with
  | 0 => 0 | 1 => 1 | 2 => 6 | _ => 7

/-- Table 13-14 index 0 (`{240, 120}` kHz, pattern 2): first symbol `0, 1, 2, 3, 0, 1` for
`i = 8k, 8k+1, 8k+2, 8k+3, 8k+6, 8k+7` and `12, 13` for `i = 8k+4, 8k+5`. -/
@[req "REQ-38213-13-354" "REQ-38213-13-355"]
def pat23FirstSymbol14 (i : Nat) : Nat :=
  match i % 8 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 12 | 5 => 13 | 6 => 0 | _ => 1

/-- Table 13-15 index 0 (`{120, 120}` kHz, pattern 3): first symbol `4, 8, 2, 6` for
`i = 4k, 4k+1, 4k+2, 4k+3`. -/
@[req "REQ-38213-13-376"]
def pat23FirstSymbol15 (i : Nat) : Nat :=
  match i % 4 with
  | 0 => 4 | 1 => 8 | 2 => 2 | _ => 6

/-- Table 13-15A index 0 (`{480, 480}` and `{960, 960}` kHz, pattern 3): first symbol `2, 9`
for `i = 2k, 2k+1`. -/
@[req "REQ-38213-13-397"]
def pat23FirstSymbol15A (i : Nat) : Nat :=
  if i % 2 == 0 then 2 else 9

/-- First symbol index of the monitoring occasion of SS/PBCH block `i` for patterns 2 and 3. -/
def pat23FirstSymbol (t : Pat23Table) (i : Nat) : Nat :=
  match t with
  | .t13 => pat23FirstSymbol13 i
  | .t14 => pat23FirstSymbol14 i
  | .t15 => pat23FirstSymbol15 i
  | .t15A => pat23FirstSymbol15A i

/-! ### GSCN offset (Tables 13-16, 13-17) -/

/-- Table 13-16 (FR1), rows `k_SSB = 24 .. 26`: GSCN offset `1 + 256 j + x` for the group `j`,
where `x = 16 × controlResourceSetZero + searchSpaceZero ∈ [0, 255]`. -/
def gscnOffsetFr1Pos (kSsb x : Nat) : Option Int :=
  if x ≤ 255 then
    match kSsb with
    | 24 => some (x + 1) | 25 => some (x + 257) | 26 => some (x + 513)
    | _ => none
  else none

/-- Table 13-16 (FR1), rows `k_SSB = 27 .. 30`: negative offsets, `k_SSB = 30` reserved. -/
def gscnOffsetFr1Neg (kSsb x : Nat) : Option Int :=
  if x ≤ 255 then
    match kSsb with
    | 27 => some (-(x + 1 : Int)) | 28 => some (-(x + 257 : Int)) | 29 => some (-(x + 513 : Int))
    | _ => none
  else none

/-- Table 13-16: GSCN offset for FR1. -/
def gscnOffsetFr1 (kSsb x : Nat) : Option Int :=
  gscnOffsetFr1Pos kSsb x <|> gscnOffsetFr1Neg kSsb x

/-- Table 13-17 (FR2): `k_SSB = 12` gives `1 + x`, `k_SSB = 13` gives `-(1 + x)`, 14 reserved. -/
def gscnOffsetFr2 (kSsb x : Nat) : Option Int :=
  if x ≤ 255 then
    match kSsb with
    | 12 => some (x + 1)
    | 13 => some (-(x + 1 : Int))
    | _ => none
  else none

/-- The GSCN of the second SS/PBCH block: `GSCN_ref + offset` (the offset is applied to the GSCN of
the first SS/PBCH block). -/
def secondSsbGscn (gscnRef : Nat) (offset : Int) : Int := gscnRef + offset

/-! ### Properties -/

/-- Every defined row has a legal multiplexing pattern, symbol count and RB count. -/
theorem coreset0_rows_wellformed :
    allCoreset0Tables.all (fun t => (List.range 16).all fun i =>
      match coreset0Row t i with
      | none => true
      | some r => (r.pattern == 1 || r.pattern == 2 || r.pattern == 3) &&
          (r.nSymb == 1 || r.nSymb == 2 || r.nSymb == 3) &&
          (r.nRb == 12 || r.nRb == 24 || r.nRb == 48 || r.nRb == 96)) = true := by
  decide

/-- Multiplexing patterns 2 and 3 only occur in the FR2 tables 13-7, 13-8, 13-10 and 13-10A, and the
offset differs with `k_SSB` only there. -/
theorem coreset0_patterns_fr2_only :
    allCoreset0Tables.all (fun t => (List.range 16).all fun i =>
      match coreset0Row t i with
      | none => true
      | some r =>
        ((r.pattern == 1) ||
          (t == .t7 || t == .t8 || t == .t10 || t == .t10A)) &&
        (r.offsetK0 == r.offsetKpos ||
          (t == .t7 || t == .t8 || t == .t10 || t == .t10A))) = true := by
  decide

/-- Indices 12 to 15 of Table 13-0 are reserved, and no other. -/
theorem coreset0_table0_reserved :
    (List.range 16).filter (fun i => (coreset0Row .t0 i).isNone) = [12, 13, 14, 15] := by
  decide

/-- The two monitoring slots are adjacent and `n_0` lies in the frame. -/
theorem type0SlotsPattern1_adjacent (r : MonRow) (mu i : Nat) (h : mu ≤ 3) :
    type0SlotsPattern1 r mu i = [(monitoringSlot r mu i).1, (monitoringSlot r mu i).1 + 1] := by
  have h5 : mu ≠ 5 := by omega
  have h6 : mu ≠ 6 := by omega
  simp [type0SlotsPattern1, slotGap, h5, h6]

theorem monitoringSlot_lt_frame (r : MonRow) (mu i : Nat) :
    (monitoringSlot r mu i).1 < slotsPerFrame mu := by
  unfold monitoringSlot
  exact Nat.mod_lt _ (by unfold slotsPerFrame; have := Nat.two_pow_pos mu; omega)

theorem monitoringSlot_parity_lt (r : MonRow) (mu i : Nat) :
    (monitoringSlot r mu i).2 < 2 := by
  unfold monitoringSlot
  exact Nat.mod_lt _ (by omega)

/-- With `M = 1/2` (two search space sets per slot) the SS/PBCH block indices `2j` and `2j + 1`
share the same monitoring slot. -/
theorem monitoringSlot_pair (r : MonRow) (mu j : Nat) (hm : r.m2 = 1) :
    monitoringSlot r mu (2 * j) = monitoringSlot r mu (2 * j + 1) := by
  unfold monitoringSlot
  simp only [hm, Nat.mul_one]
  have : (2 * j + 1) / 2 = (2 * j) / 2 := by omega
  rw [this]

/-- The first symbol index plus the CORESET length stays inside a slot. -/
theorem FirstSym.fits (f : FirstSym) (n i : Nat) (hn : n ≤ 3) (hf : ∀ k, f = .fixed k → k ≤ 2) :
    f.value n i + n ≤ 14 := by
  cases f with
  | fixed k => have := hf k rfl; show k + n ≤ 14; omega
  | evenOddCoreset =>
    show (if i % 2 == 0 then 0 else n) + n ≤ 14
    split <;> omega
  | evenOdd7 =>
    show (if i % 2 == 0 then 0 else 7) + n ≤ 14
    split <;> omega

/-- Every fixed first symbol of the tables is at most 2. -/
theorem mon_rows_fixed_le_two :
    [MonTable.m11, .m12, .m12A].all (fun t => (List.range 16).all fun i =>
      match monRow t i with
      | none => true
      | some r => match r.firstSym with
        | .fixed k => decide (k ≤ 2)
        | _ => true) = true := by
  decide

theorem gscnOffsetFr2_range (kSsb x : Nat) (v : Int) (h : gscnOffsetFr2 kSsb x = some v) :
    1 ≤ v.natAbs ∧ v.natAbs ≤ 256 := by
  unfold gscnOffsetFr2 at h
  split at h
  · split at h
    · simp at h; subst h; omega
    · simp at h; subst h; rw [Int.natAbs_neg]; omega
    · simp at h
  · simp at h

end FiveGLean.TS38213.Type0Pdcch
