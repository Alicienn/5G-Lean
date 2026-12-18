/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38322.Segment

/-!
# Reception buffer of a receiving UM or AM RLC entity

The receiving side keeps, for each sequence number of its window, either the segments
received so far (`RxEntry.part`) or the marker `RxEntry.done` for an RLC SDU that was
completely received, reassembled and delivered to the upper layer. "Not all bytes have been
received" in the clauses 5.2.2.2 and 5.2.3.2 is "no entry, or a `part` entry".
-/

namespace FiveGLean.TS38322

open FiveGLean.Core

/-- State of one RLC SDU in the reception buffer. -/
inductive RxEntry where
  | part (b : SduBuf)
  | done
  deriving Repr, DecidableEq

/-- The reception buffer, keyed by SN. -/
abbrev RxBuf := List (Nat × RxEntry)

namespace RxBuf

/-- The entry of `sn`, if any. -/
def get (rb : RxBuf) (sn : Nat) : Option RxEntry := rb.lookup sn

/-- Whether the RLC SDU `sn` was completely received (and delivered). -/
def isDone (rb : RxBuf) (sn : Nat) : Bool :=
  match rb.get sn with
  | some .done => true
  | _ => false

/-- Replaces the entry of `sn`. -/
def set (rb : RxBuf) (sn : Nat) (e : RxEntry) : RxBuf :=
  (sn, e) :: rb.filter (fun p => p.1 != sn)

/-- The segments received for `sn` (empty if none). -/
def segs (rb : RxBuf) (sn : Nat) : SduBuf :=
  match rb.get sn with
  | some (.part b) => b
  | _ => {}

/-- Keeps the entries whose SN satisfies `f`. -/
def keep (rb : RxBuf) (f : Nat → Bool) : RxBuf := rb.filter (fun p => f p.1)

/-- Stores the segments `b` of the RLC SDU `sn`; when they are complete the SDU is reassembled,
delivered (returned) and marked as done. -/
def commit (rb : RxBuf) (sn : Nat) (b : SduBuf) : RxBuf × Option Bytes :=
  if b.complete then (rb.set sn .done, some b.reassemble) else (rb.set sn (.part b), none)

/-- Stores a segment of the RLC SDU `sn` (`last`: it contains the last byte). Returns the new
buffer and the reassembled SDU when the segment completed it. An SDU that was already delivered
is left alone. -/
def receive (rb : RxBuf) (sn so : Nat) (data : Bytes) (last : Bool) : RxBuf × Option Bytes :=
  match rb.get sn with
  | some .done => (rb, none)
  | some (.part b) => rb.commit sn (b.insert so data last)
  | none => rb.commit sn (({} : SduBuf).insert so data last)

/-- The number of consecutive SNs, starting at `sn` (modulo `m`), that are done; `fuel` bounds
the number of SNs examined. -/
def skipCount (rb : RxBuf) (m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, sn => if rb.isDone (sn % m) then 1 + skipCount rb m f (sn + 1) else 0

/-- The first SN, starting at `sn` and going up (modulo `m`), that is not done. -/
def skipDone (rb : RxBuf) (m fuel sn : Nat) : Nat := (sn + rb.skipCount m fuel sn) % m

/-- Whether some byte segment of the RLC SDU `sn` is missing before the last byte of all
received segments. -/
def hasHole (rb : RxBuf) (sn : Nat) : Bool :=
  match rb.get sn with
  | some (.part b) => b.gaps.any (fun g => g.1 < b.hiEnd)
  | _ => false

theorem isDone_set_self (rb : RxBuf) (sn : Nat) (e : RxEntry) :
    (rb.set sn e).isDone sn = (e == .done) := by
  cases e <;> simp [isDone, get, set, List.lookup]

theorem isDone_set_ne (rb : RxBuf) {sn sn' : Nat} (h : sn' ≠ sn) (e : RxEntry) :
    (rb.set sn e).isDone sn' = rb.isDone sn' := by
  have : (sn' == sn) = false := by simpa using h
  simp only [isDone, get, set, List.lookup, this]
  congr 1
  induction rb with
  | nil => rfl
  | cons p rb ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : k = sn
    · simp [hk, List.lookup, this, ih]
    · have hk' : (k != sn) = true := by simpa using hk
      simp [hk', List.lookup, ih]

end RxBuf

end FiveGLean.TS38322
