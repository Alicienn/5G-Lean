/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.TS38415.Common

/-!
# TS 38.415 clause 6: PDU Set Information user plane protocol

The DL PDU SET INFORMATION frame (clause 6.5.2.1, PDU type 0 of that protocol):

1. PDU type (=0, bits 8-5), EDB (bit 4), EPDU (bit 3), PSSI (bit 2), spare (bit 1)
2. QFI (bits 8-3), PSSN high bits (bits 2-1)
3. PSSN low octet
4. spare (bits 8-5), PSI (bits 4-1)
5. PSN
6. PSSize (3 octets, iff PSSI = 1)
7. padding (0-3 octets)

The position of the spare bits in octet 4 is not visible in the converted
figure; see `ambiguities.md`.
-/

namespace FiveGLean.TS38415

open FiveGLean.Core FiveGLean.Core.Bytes

/-- A DL PDU SET INFORMATION frame. -/
structure SetInfo where
  /-- End of Data Burst (clause 5.5, 6.5.3.x): last PDU of a data burst. -/
  edb : Bool
  /-- End PDU of the PDU Set: last PDU of the PDU set. -/
  epdu : Bool
  /-- QoS Flow Identifier, 6 bits. -/
  qfi : Nat
  /-- PDU Set Sequence Number, 10 bits. -/
  pssn : Nat
  /-- PDU Set Importance, 4 bits; lower values mean a higher importance and `0` means
  that the sender cannot define the importance (clause 6.5.3.9). -/
  psi : Nat
  /-- PDU Sequence Number within the PDU Set, 1 octet (clause 6.5.3.11). -/
  psn : Nat
  /-- PDU Set Size in bytes, 24 bits, present iff PSSI = 1. -/
  pssize : Option Nat
  deriving Repr, DecidableEq

namespace SetInfo

/-- Value ranges of clause 6.5.3. -/
def wf (x : SetInfo) : Prop :=
  x.qfi < 64 ∧ x.pssn < 1024 ∧ x.psi < 16 ∧ x.psn < 256 ∧ wfOpt 3 x.pssize

/-- Defined fields. -/
def body (x : SetInfo) : Bytes :=
  [octet (8 * bnat x.edb + 4 * bnat x.epdu + 2 * bnat x.pssize.isSome),
   octet (4 * x.qfi + x.pssn / 256), octet (x.pssn % 256), octet x.psi, octet x.psn] ++
    encOpt 3 x.pssize

/-- Wire encoding with a future extension and the padding that follows it. -/
@[req "REQ-38415-6.5.3.2-001" "REQ-38415-6.5.3.13-001"]
def encodeExt (x : SetInfo) (ext : Bytes) : Bytes :=
  x.body ++ ext ++ padding (x.body.length + ext.length)

/-- Wire encoding without extension; spare bits are 0. -/
@[req "REQ-38415-6.5.3.2-001"]
def encode (x : SetInfo) : Bytes := encodeExt x []

end SetInfo

/-- Defined fields of a DL PDU SET INFORMATION frame (no padding). -/
def setBody : Decoder SetInfo := do
  let b1 ← Decoder.byte
  if field b1 5 4 ≠ 0 then Decoder.fail (.invalid "PDU type is not 0 (DL PDU SET INFORMATION)")
  else
  let b2 ← Decoder.byte
  let b3 ← Decoder.byte
  let b4 ← Decoder.byte
  let b5 ← Decoder.byte
  let pssize ← optNat (bit b1 2) 3
  pure ⟨bit b1 4, bit b1 3, field b2 3 6, field b2 1 2 * 256 + b3.toNat, field b4 1 4, b5.toNat,
    pssize⟩

/-- Decoder of a frame followed by other data. -/
def SetInfo.decode : Decoder SetInfo := padded setBody

/-- Decoder of a complete frame: removes any future extension and the padding. -/
@[req "REQ-38415-5.5.1-002"]
def SetInfo.decodeFrame (bs : Bytes) : Except DecodeError (SetInfo × Bytes) := setBody bs

theorem set_oct1 (a b c : Bool) :
    field (octet (8 * bnat a + 4 * bnat b + 2 * bnat c)) 5 4 = 0 ∧
    bit (octet (8 * bnat a + 4 * bnat b + 2 * bnat c)) 4 = a ∧
    bit (octet (8 * bnat a + 4 * bnat b + 2 * bnat c)) 3 = b ∧
    bit (octet (8 * bnat a + 4 * bnat b + 2 * bnat c)) 2 = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem set_oct2 : ∀ q, q < 64 → ∀ h, h < 4 →
    field (octet (4 * q + h)) 3 6 = q ∧ field (octet (4 * q + h)) 1 2 = h := by decide

theorem set_oct4 : ∀ p, p < 16 → field (octet p) 1 4 = p := by decide

theorem setBody_append (x : SetInfo) (hx : x.wf) (r : Bytes) :
    setBody (x.body ++ r) = .ok (x, r) := by
  obtain ⟨hq, hs, hp, hn, hz⟩ := hx
  obtain ⟨a1, a2, a3, a4⟩ := set_oct1 x.edb x.epdu x.pssize.isSome
  have hh : x.pssn / 256 < 4 := by omega
  obtain ⟨b1, b2⟩ := set_oct2 x.qfi hq (x.pssn / 256) hh
  have c4 := set_oct4 x.psi hp
  have t3 : (octet (x.pssn % 256)).toNat = x.pssn % 256 := toNat_octet (by omega)
  have t5 : (octet x.psn).toNat = x.psn := toNat_octet hn
  simp only [SetInfo.body, List.cons_append, List.nil_append]
  unfold setBody
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [a1, ne_eq, not_true_eq_false, ite_false]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [a2, a3, a4]
  rw [Decoder.bind_ok (optNat_append 3 _ hz _)]
  simp only [b1, b2, c4, t3, t5]
  have : x.pssn / 256 * 256 + x.pssn % 256 = x.pssn := by omega
  rw [this]
  cases x
  rfl

/-- Round trip of the DL PDU SET INFORMATION codec. -/
@[req "REQ-38415-6.5.3.13-001" "REQ-38415-6.5.3.2-001"]
theorem SetInfo.decode_encode (x : SetInfo) (hx : x.wf) (rest : Bytes) :
    SetInfo.decode (x.encode ++ rest) = .ok (x, rest) := by
  have e : x.encode ++ rest = x.body ++ padding x.body.length ++ rest := by
    simp [SetInfo.encode, SetInfo.encodeExt]
  rw [e]
  exact padded_append (fun r => setBody_append x hx r) rest

/-- Extension removal for the PDU Set Information frame. -/
@[req "REQ-38415-6.5.3.13-001"]
theorem SetInfo.decodeFrame_encodeExt (x : SetInfo) (hx : x.wf) (ext : Bytes) :
    SetInfo.decodeFrame (x.encodeExt ext) =
      .ok (x, ext ++ padding (x.body.length + ext.length)) := by
  simp only [SetInfo.decodeFrame, SetInfo.encodeExt, List.append_assoc]
  exact setBody_append x hx _

/-- Total length is `n * 4 - 2`. -/
@[req "REQ-38415-6.5.3.13-001"]
theorem SetInfo.length_encodeExt (x : SetInfo) (ext : Bytes) :
    (x.encodeExt ext).length % 4 = 2 := by
  have := padLen_total (x.body.length + ext.length)
  simp only [SetInfo.encodeExt, List.length_append, length_padding]
  omega

/-- A PDU Set Importance value of `0` means that the sender cannot define the importance;
otherwise a lower value is a higher importance (clause 6.5.3.9). -/
@[req "REQ-38415-6.5.3.9-001"]
def moreImportant (a b : Nat) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ a < b

/-- Sequence numbers within a PDU Set (clause 6.5.3.11): the first PDU of a set has PSN 0 and
each following PDU, in order of transmission, increments it. -/
@[req "REQ-38415-6.5.3.11-001"]
def psnSequence (n : Nat) : List Nat := List.range n

@[req "REQ-38415-6.5.3.11-001"]
theorem psnSequence_first (n : Nat) (h : 0 < n) : (psnSequence n).head? = some 0 := by
  cases n with
  | zero => omega
  | succ n => simp [psnSequence, List.range_succ_eq_map]

@[req "REQ-38415-6.5.3.11-001"]
theorem psnSequence_succ (n i : Nat) (h : i + 1 < n) :
    (psnSequence n)[i+1]? = ((psnSequence n)[i]?).map (· + 1) := by
  simp [psnSequence, h, show i < n by omega]

/-! ## Sender of the PDU Set Information frames -/

/-- What the sender decides for one PDU of a PDU Set; the PSN is not a choice. -/
structure PduReq where
  edb : Bool
  /-- This PDU is the last one of its PDU Set. -/
  epdu : Bool
  qfi : Nat
  psi : Nat
  pssize : Option Nat
  deriving Repr, DecidableEq

/-- State of the sender: the PDU Set Sequence Number of the current PDU Set and the PSN
of the next PDU in it. -/
structure SetSender where
  pssn : Nat := 0
  next : Nat := 0
  deriving Repr, DecidableEq

/-- The sender assigns the PSN: 0 for the first PDU of a PDU Set, incremented by one for each
following PDU in order of transmission; the end PDU closes the set (the next PDU belongs to
the next PDU Set and has PSN 0). A PDU that would need a PSN beyond the field range
(`{0..255}`) cannot be sent: no frame is produced. -/
@[req "REQ-38415-6.5.3.11-001"]
def SetSender.step (s : SetSender) (r : PduReq) : SetSender × List SetInfo :=
  if s.next < 256 then
    (if r.epdu then ⟨(s.pssn + 1) % 1024, 0⟩ else ⟨s.pssn, s.next + 1⟩,
     [⟨r.edb, r.epdu, r.qfi, s.pssn, r.psi, s.next, r.pssize⟩])
  else (s, [])

/-- The sender as a machine. -/
def setSender : Machine SetSender PduReq SetInfo where
  init := {}
  step := SetSender.step

/-- The first PDU of a PDU Set carries PSN 0: at the start and after an end PDU. -/
@[req "REQ-38415-6.5.3.11-001"]
theorem sender_first_psn0 (s : SetSender) (r : PduReq) (h : s.next = 0) :
    (s.step r).2.map (·.psn) = [0] := by
  simp [SetSender.step, h]

@[req "REQ-38415-6.5.3.11-001"]
theorem sender_after_epdu (s : SetSender) (r : PduReq) (hr : r.epdu = true) (h : s.next < 256) :
    (s.step r).1.next = 0 := by
  simp [SetSender.step, h, hr]

/-- Inside a PDU Set, the PSN of the next PDU is the PSN of the current one plus one. -/
@[req "REQ-38415-6.5.3.11-001"]
theorem sender_increment (s : SetSender) (r r' : PduReq) (hr : r.epdu = false) (h : s.next < 256) :
    (s.step r).2.map (·.psn) = [s.next] ∧
    ((s.step r).1.step r').2.map (·.psn) = if s.next + 1 < 256 then [s.next + 1] else [] := by
  simp [SetSender.step, h, hr]
  split <;> simp_all

/-- Every PSN the sender emits fits the field. -/
@[req "REQ-38415-6.5.3.11-001"]
theorem sender_psn_lt (s : SetSender) (r : PduReq) :
    ∀ f ∈ (s.step r).2, f.psn < 256 := by
  intro f hf
  unfold SetSender.step at hf
  split at hf
  · simp at hf; subst hf; assumption
  · simp at hf

/-- A PDU Set of `n` PDUs sent from the start of a set (all but possibly the last are not
end PDUs) is numbered `0, 1, ..., n-1`: this is `psnSequence`. -/
@[req "REQ-38415-6.5.3.11-001"]
theorem sender_set_numbering (n : Nat) (rs : List PduReq) (hn : n ≤ 256) (hl : rs.length = n)
    (hne : ∀ r ∈ rs, r.epdu = false) :
    ((setSender.run {pssn := 0, next := 0} rs).2.map (·.psn)) = psnSequence n := by
  have key : ∀ (rs : List PduReq) (m : Nat), m + rs.length ≤ 256 → (∀ r ∈ rs, r.epdu = false) →
      ∀ pssn, ((setSender.run ⟨pssn, m⟩ rs).2.map (·.psn)) = (List.range rs.length).map (m + ·) := by
    intro rs
    induction rs with
    | nil => intro m _ _ pssn; simp [Machine.run]
    | cons r rs ih =>
      intro m hm hr pssn
      have hr0 : r.epdu = false := hr r (by simp)
      have hlt : m < 256 := by simp at hm; omega
      have := ih (m + 1) (by simp at hm; omega) (fun x hx => hr x (by simp [hx])) pssn
      simp only [Machine.run, setSender, SetSender.step, hlt, hr0, ite_true, List.map_append,
        List.map_cons, List.map_nil, List.length_cons, List.range_succ_eq_map] at this ⊢
      simp only [Bool.false_eq_true, ite_false, List.singleton_append,
        List.cons.injEq, true_and, Nat.add_zero] at this ⊢
      rw [this]
      simp [List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
  subst hl
  have := key rs 0 (by omega) hne 0
  simpa [psnSequence] using this

end FiveGLean.TS38415
