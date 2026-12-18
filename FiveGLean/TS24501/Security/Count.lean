/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.501 clause 4.4.3: NAS COUNT

Every 5G NAS security context has, per access, one uplink and one downlink
NAS COUNT. A NAS COUNT is a 24-bit value made of a 16-bit NAS overflow counter
(most significant bits) and an 8-bit NAS sequence number (least significant
bits). Only the sequence number travels in a SECURITY PROTECTED 5GS NAS
MESSAGE; the receiver estimates the overflow counter.

This module gives:

* `NasCount` and its 32-bit form used as algorithm input (`toCount32`);
* the sender side: `Tx`, the next value to use, increased by one after every
  protected message, with the wrap-around rule of clause 4.4.3.5;
* the receiver side: `Rx`, the estimation of the NAS COUNT of a received
  message (clause 4.4.3.1) and replay protection (clause 4.4.3.2);
* theorems: the sender never uses the same NAS COUNT twice for one key unless
  the null integrity algorithm allows a wrap-around (`Tx.sendAll_nodup`), and
  the receiver accepts a NAS COUNT value at most once (`Rx.accept_fresh`,
  `Rx.acceptAll_nodup`).
-/

namespace FiveGLean.TS24501.Security

/-- A NAS COUNT: NAS overflow counter (16 most significant bits) concatenated
with the NAS sequence number (8 least significant bits). -/
@[req "REQ-24501-4.4.3.1-002"]
structure NasCount where
  overflow : Fin 65536
  sqn : Fin 256
  deriving DecidableEq, Repr

namespace NasCount

/-- The 24-bit value. -/
def toNat (c : NasCount) : Nat := c.overflow.val * 256 + c.sqn.val

theorem toNat_lt (c : NasCount) : c.toNat < 2 ^ 24 := by
  unfold toNat; have := c.overflow.isLt; have := c.sqn.isLt; omega

/-- The NAS COUNT with a given 24-bit value. -/
def ofNat (n : Nat) (h : n < 2 ^ 24) : NasCount :=
  ⟨⟨n / 256, by omega⟩, ⟨n % 256, by omega⟩⟩

@[simp] theorem toNat_ofNat (n : Nat) (h : n < 2 ^ 24) : (ofNat n h).toNat = n := by
  simp only [ofNat, toNat]; omega

theorem toNat_inj {a b : NasCount} (h : a.toNat = b.toNat) : a = b := by
  obtain ⟨⟨oa, ha⟩, ⟨sa, hsa⟩⟩ := a
  obtain ⟨⟨ob, hb⟩, ⟨sb, hsb⟩⟩ := b
  simp only [toNat] at h
  have h1 : sa = sb := by omega
  have h2 : oa = ob := by omega
  subst h1; subst h2; rfl

theorem toNat_injective : Function.Injective toNat := fun _ _ h => toNat_inj h

/-- NAS COUNT zero. -/
def zero : NasCount := ⟨0, 0⟩

@[simp] theorem toNat_zero : zero.toNat = 0 := rfl

instance : LT NasCount := ⟨fun a b => a.toNat < b.toNat⟩
instance : LE NasCount := ⟨fun a b => a.toNat ≤ b.toNat⟩
instance (a b : NasCount) : Decidable (a < b) := inferInstanceAs (Decidable (a.toNat < b.toNat))
instance (a b : NasCount) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))

/-- The larger of two NAS COUNT values. -/
def max (a b : NasCount) : NasCount := if a ≤ b then b else a

/-- The 32-bit input of the NAS ciphering and integrity algorithms: the 24-bit
value padded with 8 zero bits in the most significant positions. -/
@[req "REQ-24501-4.4.3.1-003"]
def toCount32 (c : NasCount) : BitVec 32 := BitVec.ofNat 32 c.toNat

theorem toCount32_toNat (c : NasCount) : (c.toCount32).toNat = c.toNat := by
  have := c.toNat_lt
  simp only [toCount32, BitVec.toNat_ofNat]
  omega

/-- The 8 most significant bits of the 32-bit form are zero. -/
theorem toCount32_msb_zero (c : NasCount) : (c.toCount32).toNat / 2 ^ 24 = 0 := by
  rw [toCount32_toNat]; have := c.toNat_lt; omega

/-- Increase by one, as the sender does after each protected message: the
sequence number is increased by one and, if the result is zero (wrap-around),
the overflow counter is increased by one too. `none` when the 24-bit value
itself would wrap around. -/
@[req "REQ-24501-4.4.3.1-008"]
def succ? (c : NasCount) : Option NasCount :=
  if h : c.sqn.val + 1 < 256 then some ⟨c.overflow, ⟨c.sqn.val + 1, h⟩⟩
  else if h' : c.overflow.val + 1 < 65536 then some ⟨⟨c.overflow.val + 1, h'⟩, 0⟩
  else none

theorem succ?_toNat {c d : NasCount} (h : c.succ? = some d) : d.toNat = c.toNat + 1 := by
  unfold succ? at h
  split at h
  · cases h; simp [toNat]; omega
  · split at h
    · cases h; simp [toNat]; have := c.sqn.isLt; omega
    · cases h

theorem succ?_none_iff (c : NasCount) : c.succ? = none ↔ c.toNat = 2 ^ 24 - 1 := by
  have h1 := c.sqn.isLt; have h2 := c.overflow.isLt
  unfold succ?; simp only [toNat]
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

/-- The sequence number part of the increased value is the old one plus one,
modulo 256; the overflow counter is increased exactly when it wraps to zero. -/
theorem succ?_sqn {c d : NasCount} (h : c.succ? = some d) :
    d.sqn.val = (c.sqn.val + 1) % 256 ∧
      (d.overflow.val = if d.sqn.val = 0 then c.overflow.val + 1 else c.overflow.val) := by
  unfold succ? at h
  split at h
  · cases h; simp; omega
  · split at h
    · cases h; simp; omega
    · cases h

/-- Increase by one with wrap-around of the whole 24-bit value, allowed only
when the null integrity algorithm 5G-IA0 is in use (clause 4.4.3.5). -/
@[req "REQ-24501-4.4.3.5-005"]
def succWrap (c : NasCount) : NasCount := (c.succ?).getD zero

end NasCount

/-! ## Sender side -/

/-- The sender's view of a NAS COUNT: the value that shall be used in the next
protected message (clause 4.4.3.1: uplink NAS COUNT in the UE, downlink NAS
COUNT in the AMF). -/
@[req "REQ-24501-4.4.3.1-004" "REQ-24501-4.4.3.1-005"]
structure Tx where
  next : NasCount
  deriving DecidableEq, Repr

namespace Tx

/-- A fresh sender counter (NAS COUNT reset to zero). -/
def fresh : Tx := ⟨NasCount.zero⟩

/-- Outcome of an attempt to send one protected message. -/
inductive SendResult where
  /-- Send with this NAS COUNT; the stored value is increased by one. -/
  | send (used : NasCount) (tx : Tx)
  /-- The NAS COUNT would wrap around and the integrity algorithm is not the
  null one: instead of sending, the node releases the NAS signalling
  connection (clause 4.4.3.5). -/
  | release
  deriving DecidableEq, Repr

/-- Send one protected message. The sender uses its stored NAS COUNT as input
to the algorithms, then increases it by one. With a non-null integrity
algorithm (`nullIntegrity = false`) a wrap-around is not allowed: the node
releases the NAS signalling connection instead. With 5G-IA0 the wrap-around
is allowed. -/
@[req "REQ-24501-4.4.3.1-007" "REQ-24501-4.4.3.3-001" "REQ-24501-4.4.3.4-001"
  "REQ-24501-4.4.3.5-003" "REQ-24501-4.4.3.5-005" "REQ-24501-4.4.3.5-006"]
def send (nullIntegrity : Bool) (tx : Tx) : SendResult :=
  match tx.next.succ? with
  | some n => .send tx.next ⟨n⟩
  | none => if nullIntegrity then .send tx.next ⟨tx.next.succWrap⟩ else .release

/-- Initial NAS message whose RRC connection could not be established: the
NAS COUNT is not increased (clause 4.4.3.1). The message is not sent, so the
stored value is the one to use for the next attempt. -/
@[req "REQ-24501-4.4.3.1-007"]
def rrcEstablishmentFailed (txBefore : Tx) : Tx := txBefore

/-- Send `k` protected messages in a row, or stop at the first release.
Returns the NAS COUNT values used and the final state (`none` on release). -/
def sendAll (nullIntegrity : Bool) : Nat → Tx → List NasCount × Option Tx
  | 0, tx => ([], some tx)
  | k + 1, tx =>
    match send nullIntegrity tx with
    | .send u tx' => let r := sendAll nullIntegrity k tx'; (u :: r.1, r.2)
    | .release => ([], none)

theorem send_false_send {tx tx' : Tx} {u : NasCount} (h : send false tx = .send u tx') :
    u = tx.next ∧ tx.next.succ? = some tx'.next := by
  unfold send at h
  split at h
  · rename_i n hn; cases h; exact ⟨rfl, hn⟩
  · simp at h

/-- Every value used by `sendAll` is at least the starting value. -/
theorem sendAll_ge (k : Nat) (tx : Tx) :
    ∀ u ∈ (sendAll false k tx).1, tx.next.toNat ≤ u.toNat := by
  induction k generalizing tx with
  | zero => simp [sendAll]
  | succ k ih =>
    intro u hu
    simp only [sendAll] at hu
    cases h : send false tx with
    | send v tx' =>
      rw [h] at hu
      obtain ⟨rfl, hn⟩ := send_false_send h
      simp at hu
      rcases hu with rfl | hu
      · exact Nat.le_refl _
      · have := ih tx' u hu
        have := NasCount.succ?_toNat hn
        omega
    | release => rw [h] at hu; simp at hu

/-- With a non-null integrity algorithm the sender never uses the same NAS
COUNT twice for one key: the values used are strictly increasing, hence
pairwise distinct. This is the property replay protection relies on. -/
theorem sendAll_sorted (k : Nat) (tx : Tx) :
    (sendAll false k tx).1.Pairwise (fun a b => a.toNat < b.toNat) := by
  induction k generalizing tx with
  | zero => simp [sendAll]
  | succ k ih =>
    simp only [sendAll]
    cases h : send false tx with
    | send v tx' =>
      obtain ⟨rfl, hn⟩ := send_false_send h
      refine List.Pairwise.cons ?_ (ih tx')
      intro b hb
      have := sendAll_ge k tx' b hb
      have := NasCount.succ?_toNat hn
      omega
    | release => simp

theorem sendAll_nodup (k : Nat) (tx : Tx) : (sendAll false k tx).1.Nodup :=
  (sendAll_sorted k tx).imp (fun h heq => by subst heq; omega)

end Tx

/-! ## Receiver side -/

/-- How the receiver picks the estimated NAS overflow counter (clause 4.4.3.1).
`higher` (always allowed): the estimated NAS COUNT is higher than the stored
one. `lower o`: overflow counter `o`, giving a value lower than the stored one;
allowed only when the receiver can guarantee that the message was not
previously accepted. The choice is implementation-dependent and is an input of
the model. -/
inductive Estimate where
  | higher
  | lower (overflow : Fin 65536)
  deriving DecidableEq, Repr

/-- The receiver's view of a NAS COUNT: the largest NAS COUNT used in a
successfully integrity checked message (`none` while no message has been
accepted with this security context), and the values accepted so far, which
realise replay protection (any mechanism is allowed; this one is exact).
-- see AMB-0101 -/
@[req "REQ-24501-4.4.3.1-001" "REQ-24501-4.4.3.2-001"]
structure Rx where
  largest : Option NasCount
  accepted : List NasCount
  deriving DecidableEq, Repr

namespace Rx

/-- A fresh receiver counter (NAS COUNT reset to zero, nothing received). -/
def fresh : Rx := ⟨none, []⟩

/-- The smallest NAS COUNT higher than the stored one with the received
sequence number. With nothing stored, the overflow counter is zero (the
estimate for the first message after a reset of the NAS COUNT). `none` if no
such value exists in 24 bits. -- see AMB-0101 -/
def estimateHigher (stored : Option NasCount) (sqn : Fin 256) : Option NasCount :=
  match stored with
  | none => some ⟨0, sqn⟩
  | some s =>
    if s.sqn.val < sqn.val then some ⟨s.overflow, sqn⟩
    else if h : s.overflow.val + 1 < 65536 then some ⟨⟨s.overflow.val + 1, h⟩, sqn⟩
    else none

theorem estimateHigher_sqn {st : Option NasCount} {sqn : Fin 256} {e : NasCount}
    (h : estimateHigher st sqn = some e) : e.sqn = sqn := by
  unfold estimateHigher at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

theorem estimateHigher_gt {s : NasCount} {sqn : Fin 256} {e : NasCount}
    (h : estimateHigher (some s) sqn = some e) : s.toNat < e.toNat := by
  simp only [estimateHigher] at h
  split at h
  · cases h; simp [NasCount.toNat]; omega
  · split at h
    · cases h; simp [NasCount.toNat]; have := s.sqn.isLt; omega
    · cases h

/-- `estimateHigher` gives the least NAS COUNT above the stored value that has
the received sequence number. -/
theorem estimateHigher_least {s : NasCount} {sqn : Fin 256} {e c : NasCount}
    (h : estimateHigher (some s) sqn = some e) (hc : s.toNat < c.toNat) (hsqn : c.sqn = sqn) :
    e.toNat ≤ c.toNat := by
  subst hsqn
  obtain ⟨⟨so, hso⟩, ⟨ss, hss⟩⟩ := s
  obtain ⟨⟨co, hco⟩, ⟨cs, hcs⟩⟩ := c
  simp only [estimateHigher, NasCount.toNat] at h hc
  split at h
  · cases h; simp only [NasCount.toNat]; omega
  · split at h
    · cases h; simp only [NasCount.toNat]; omega
    · cases h

/-- The estimated NAS COUNT of a received message. Its sequence number part is
the received sequence number. The overflow counter makes the value higher than
the stored one, unless the receiver can guarantee that the message was not
previously accepted (`guaranteed`) and chose a lower value. -/
@[req "REQ-24501-4.4.3.1-009" "REQ-24501-4.4.3.1-010" "REQ-24501-4.4.3.3-002"
  "REQ-24501-4.4.3.4-002"]
def estimate (rx : Rx) (guaranteed : Bool) (choice : Estimate) (sqn : Fin 256) :
    Option NasCount :=
  match choice, rx.largest with
  | .lower o, some s =>
    if guaranteed ∧ (⟨o, sqn⟩ : NasCount) < s then some ⟨o, sqn⟩ else estimateHigher rx.largest sqn
  | _, _ => estimateHigher rx.largest sqn

theorem estimate_sqn {rx : Rx} {g : Bool} {ch : Estimate} {sqn : Fin 256} {e : NasCount}
    (h : estimate rx g ch sqn = some e) : e.sqn = sqn := by
  unfold estimate at h
  split at h
  · split at h
    · cases h; rfl
    · exact estimateHigher_sqn h
  · exact estimateHigher_sqn h

/-- Accept a message whose estimated NAS COUNT is `e`, after a successful
integrity check: a NAS COUNT value is accepted at most once (replay
protection); the stored value becomes the largest accepted one. Returns `none`
when the value was already accepted (replay). -/
@[req "REQ-24501-4.4.3.2-002" "REQ-24501-4.4.3.3-005"]
def accept (rx : Rx) (e : NasCount) : Option Rx :=
  if e ∈ rx.accepted then none
  else some ⟨some (match rx.largest with | none => e | some s => s.max e), e :: rx.accepted⟩

theorem accept_fresh {rx rx' : Rx} {e : NasCount} (h : rx.accept e = some rx') :
    e ∉ rx.accepted ∧ rx'.accepted = e :: rx.accepted := by
  unfold accept at h
  split at h
  · cases h
  · cases h; exact ⟨by assumption, rfl⟩

/-- Accept a sequence of NAS COUNT values (those that are not replays). The
accepted values never repeat. -/
def acceptAll : Rx → List NasCount → Rx
  | rx, [] => rx
  | rx, e :: es => acceptAll ((rx.accept e).getD rx) es

theorem accept_nodup {rx rx' : Rx} {e : NasCount} (h : rx.accept e = some rx')
    (hn : rx.accepted.Nodup) : rx'.accepted.Nodup := by
  obtain ⟨h1, h2⟩ := accept_fresh h
  rw [h2]; exact List.nodup_cons.mpr ⟨h1, hn⟩

/-- Replay protection: for a given security context, whatever the sequence of
received messages, the list of accepted NAS COUNT values has no duplicate. -/
theorem acceptAll_nodup (rx : Rx) (es : List NasCount) (hn : rx.accepted.Nodup) :
    (acceptAll rx es).accepted.Nodup := by
  induction es generalizing rx with
  | nil => exact hn
  | cons e es ih =>
    simp only [acceptAll]
    apply ih
    cases h : rx.accept e with
    | none => simpa using hn
    | some rx' => simpa using accept_nodup h hn

end Rx

end FiveGLean.TS24501.Security
