/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Advanced

/-!
# TS 29.212 clause 5.3: Gx specific AVPs on the wire

The 3GPP vendor specific AVP header (IETF RFC 6733 clause 4.1): code (4 octets), flags (1),
length (3), Vendor-Id (4), then the data, padded to a multiple of 4 octets. The layout comes
from RFC 6733, which is outside the 3GPP set; see `docs/FROM_MEMORY.md`.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The 3GPP Vendor-Id. -/
@[req "REQ-29212-5.3.0-002"]
def vendor3gpp : Nat := 10415

/-- Big endian octets of a number, `n` octets wide. -/
def beBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => beBytes n (v / 256) ++ [UInt8.ofNat (v % 256)]

/-- The number of big endian octets. -/
def beValue (l : List UInt8) : Nat := l.foldl (fun a b => a * 256 + b.toNat) 0

theorem beBytes_length (n v : Nat) : (beBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [beBytes, ih]

theorem beValue_snoc (l : List UInt8) (b : UInt8) : beValue (l ++ [b]) = beValue l * 256 + b.toNat := by
  simp [beValue, List.foldl_append]

theorem beValue_beBytes (n v : Nat) (h : v < 256 ^ n) : beValue (beBytes n v) = v := by
  induction n generalizing v with
  | zero => simp [beBytes, beValue] at *; omega
  | succ n ih =>
    have hq : v / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.pow_succ] at h
    simp only [beBytes, beValue_snoc, ih _ hq]
    have : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
      simp [UInt8.toNat_ofNat']
    omega

/-- A 3GPP vendor specific AVP. `mandatory` is the M flag, `protected_` the P flag; the V flag
is always set. -/
structure Avp where
  code : Nat
  mandatory : Bool
  protected_ : Bool
  data : List UInt8
  deriving DecidableEq, Repr

/-- The fields fit their widths. -/
def Avp.wellFormed (a : Avp) : Prop := a.code < 256 ^ 4 ∧ 12 + a.data.length < 256 ^ 3

/-- Padding length to the next multiple of 4. -/
def padding (n : Nat) : Nat := (4 - n % 4) % 4

/-- The flags octet: V (0x80), M (0x40), P (0x20). -/
def Avp.flags (a : Avp) : UInt8 :=
  128 + (if a.mandatory then 64 else 0) + (if a.protected_ then 32 else 0)

/-- Encode an AVP. -/
def Avp.encode (a : Avp) : List UInt8 :=
  beBytes 4 a.code ++ [a.flags] ++ beBytes 3 (12 + a.data.length) ++ beBytes 4 vendor3gpp ++
  a.data ++ List.replicate (padding a.data.length) 0

theorem Avp.encode_length_aligned (a : Avp) : a.encode.length % 4 = 0 := by
  simp only [Avp.encode, List.length_append, beBytes_length, List.length_cons, List.length_nil,
    List.length_replicate, padding]
  omega

/-- Decode one 3GPP AVP, returning the octets that follow. It rejects a missing V flag, another
Vendor-Id, a length below the header size and truncated input. -/
def Avp.decode (l : List UInt8) : Option (Avp × List UInt8) :=
  if l.length < 12 then none
  else
    let code := beValue (l.take 4)
    let flags := (l.drop 4).headD 0
    let len := beValue ((l.drop 5).take 3)
    let vendor := beValue ((l.drop 8).take 4)
    if flags.toNat < 128 || vendor != vendor3gpp || len < 12 || l.length < len + padding (len - 12) then
      none
    else
      some ({ code, mandatory := flags.toNat / 64 % 2 == 1, protected_ := flags.toNat / 32 % 2 == 1,
              data := (l.drop 12).take (len - 12) }, l.drop (len + padding (len - 12)))

theorem Avp.flags_toNat (a : Avp) :
    a.flags.toNat = 128 + (if a.mandatory then 64 else 0) + (if a.protected_ then 32 else 0) := by
  unfold Avp.flags
  cases a.mandatory <;> cases a.protected_ <;> rfl

/-- Round trip. -/
theorem Avp.decode_encode (a : Avp) (rest : List UInt8) (h : a.wellFormed) :
    Avp.decode (a.encode ++ rest) = some (a, rest) := by
  obtain ⟨hc, hl⟩ := h
  have e1 := beBytes_length 4 a.code
  have e2 := beBytes_length 3 (12 + a.data.length)
  have e3 := beBytes_length 4 vendor3gpp
  have v1 := beValue_beBytes 4 a.code hc
  have v2 := beValue_beBytes 3 (12 + a.data.length) hl
  have v3 := beValue_beBytes 4 vendor3gpp (by decide)
  have hf := a.flags_toNat
  have hm : (a.flags.toNat / 64 % 2 == 1) = a.mandatory := by
    rw [hf]; cases a.mandatory <;> cases a.protected_ <;> rfl
  have hp : (a.flags.toNat / 32 % 2 == 1) = a.protected_ := by
    rw [hf]; cases a.mandatory <;> cases a.protected_ <;> rfl
  have h128 : ¬ a.flags.toNat < 128 := by rw [hf]; omega
  unfold Avp.encode Avp.decode
  generalize beBytes 4 a.code = c at *
  generalize beBytes 3 (12 + a.data.length) = n at *
  generalize beBytes 4 vendor3gpp = w at *
  match c, e1 with
  | [c0, c1, c2, c3], _ =>
  match n, e2 with
  | [n0, n1, n2], _ =>
  match w, e3 with
  | [w0, w1, w2, w3], _ =>
  simp only [List.cons_append, List.nil_append, List.append_assoc, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, List.headD_cons, v1, v2, v3]
  have hsub : 12 + a.data.length - 12 = a.data.length := by omega
  have hlen : ¬ (c0 :: c1 :: c2 :: c3 :: a.flags :: n0 :: n1 :: n2 :: w0 :: w1 :: w2 :: w3 ::
      (a.data ++ (List.replicate (padding a.data.length) 0 ++ rest))).length < 12 := by
    simp
  have htot : ¬ (c0 :: c1 :: c2 :: c3 :: a.flags :: n0 :: n1 :: n2 :: w0 :: w1 :: w2 :: w3 ::
      (a.data ++ (List.replicate (padding a.data.length) 0 ++ rest))).length <
        12 + a.data.length + padding a.data.length := by
    simp; omega
  have hdrop : (c0 :: c1 :: c2 :: c3 :: a.flags :: n0 :: n1 :: n2 :: w0 :: w1 :: w2 :: w3 ::
      (a.data ++ (List.replicate (padding a.data.length) 0 ++ rest))).drop
        (12 + a.data.length + padding a.data.length) = rest := by
    have : 12 + a.data.length + padding a.data.length
        = (a.data.length + padding a.data.length) + 12 := by omega
    rw [this]
    simp only [List.drop_succ_cons]
    rw [List.drop_append, List.drop_append]
    simp
  have h4 : ¬ 12 + a.data.length < 12 := by omega
  have hcond : (decide (a.flags.toNat < 128) || vendor3gpp != vendor3gpp ||
      decide (12 + a.data.length < 12) || decide ((c0 :: c1 :: c2 :: c3 :: a.flags :: n0 :: n1 ::
        n2 :: w0 :: w1 :: w2 :: w3 :: (a.data ++ (List.replicate (padding a.data.length) 0 ++
        rest))).length < 12 + a.data.length + padding a.data.length)) = false := by
    simp only [h128, h4, htot, bne_self_eq_false, decide_false, Bool.or_self]
  rw [ite_eq_right hlen, hsub]
  rw [ite_eq_right (by rw [hcond]; decide)]
  simp [hm, hp, hdrop]

/-- Without the V flag the decoder rejects. -/
theorem Avp.decode_short (l : List UInt8) (h : l.length < 12) : Avp.decode l = none := by
  simp [Avp.decode, h]

end FiveGLean.TS29212
