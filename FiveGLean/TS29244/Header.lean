/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# TS 29.244 PFCP header and information element framing

Computable byte framing for PFCP headers, messages, bundled UDP payloads and
opaque or nested grouped information elements (TS 29.244 clause 7.2).
-/

namespace FiveGLean.TS29244

open FiveGLean.Core FiveGLean.Spec

/-! ## Big-endian reader helpers -/

/-- Read a fixed-width big-endian integer and leave the unconsumed suffix. -/
def readNat (width : Nat) (bs : List UInt8) : Option (Nat × List UInt8) :=
  if bs.length < width then none else some (Bytes.beDecode (bs.take width), bs.drop width)

theorem readNat_append_of_length {w : Nat} {xs rest : List UInt8} (h : xs.length = w) :
    readNat w (xs ++ rest) = some (Bytes.beDecode xs, rest) := by
  subst h
  simp [readNat]

theorem readNat_beEncode_append {w n : Nat} (rest : List UInt8) (h : n < 256 ^ w) :
    readNat w (Bytes.beEncode w n ++ rest) = some (n, rest) := by
  rw [readNat_append_of_length (Bytes.length_beEncode w n),
    Bytes.beDecode_beEncode_of_lt h]

theorem readNat_one_cons {n : Nat} (rest : List UInt8) (h : n < 256) :
    readNat 1 (Bytes.octet n :: rest) = some (n, rest) := by
  simp [readNat, Bytes.beDecode, Bytes.toNat_octet h]

theorem readNat_length_drop {w n : Nat} {bs rest : List UInt8}
    (h : readNat w bs = some (n, rest)) : w ≤ bs.length ∧ rest.length = bs.length - w := by
  unfold readNat at h
  split at h
  · cases h
  · cases h
    exact ⟨by omega, List.length_drop⟩

/-! ## PFCP header (clauses 7.2.2.1 – 7.2.2.3) -/

/-- PFCP header fields. `seid = none` denotes a node-related header (S = 0);
`seid = some s` denotes a session-related header (S = 1). -/
structure Header where
  /-- Message type (octet 2). -/
  messageType : Nat
  /-- Optional Session Endpoint Identifier (octets 5–12 when S = 1). -/
  seid : Option Nat := none
  /-- Three-octet PFCP sequence number. -/
  sequence : Nat
  /-- Optional message priority (bits 8–5 of octet 16 when MP = 1). -/
  priority : Option Nat := none
  /-- Follow-on flag (octet 1, bit 3) for bundled messages. -/
  followOn : Bool := false
  deriving DecidableEq, Repr

/-- Header field bounds required by the wire widths. -/
def Header.wf (h : Header) : Prop :=
  h.messageType < 256 ∧ h.sequence < 2 ^ 24 ∧
    (match h.seid with | none => True | some s => s < 2 ^ 64) ∧
    (match h.priority with | none => True | some p => p < 16)

/-- Value of octet 1: version = 1 in bits 6–8, spare = 0 in bits 4–5,
FO in bit 3, MP in bit 2, S in bit 1. -/
@[req "REQ-29244-7.2.2.1-003" "REQ-29244-7.2.2.4.1-001" "REQ-29244-7.2.2.4.1-002"]
def Header.firstOctet (h : Header) : Nat :=
  32 + (if h.priority.isSome then 2 else 0) + (if h.followOn then 4 else 0) +
    (if h.seid.isSome then 1 else 0)

theorem Header.firstOctet_lt_256 (h : Header) : h.firstOctet < 256 := by
  unfold Header.firstOctet
  cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp

@[req "REQ-29244-7.2.2.1-004" "REQ-29244-7.2.2.4.1-003"]
theorem Header.firstOctet_s_bit (h : Header) :
    Bytes.field (Bytes.octet h.firstOctet) 1 1 = if h.seid.isSome then 1 else 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold Header.firstOctet
  cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp

@[req "REQ-29244-7.2.2.1-005" "REQ-29244-7.2.2.4.1-007"]
theorem Header.firstOctet_mp_bit (h : Header) :
    Bytes.field (Bytes.octet h.firstOctet) 2 1 = if h.priority.isSome then 1 else 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold Header.firstOctet
  cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp

@[req "REQ-29244-7.2.2.1-006" "REQ-29244-7.2.2.4.1-010"]
theorem Header.firstOctet_fo_bit (h : Header) :
    Bytes.field (Bytes.octet h.firstOctet) 3 1 = if h.followOn then 1 else 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold Header.firstOctet
  cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp

@[req "REQ-29244-7.2.2.1-007" "REQ-29244-7.2.2.4.1-011" "REQ-29244-7.2.2.4.1-013"]
theorem Header.firstOctet_spare_bits (h : Header) :
    Bytes.field (Bytes.octet h.firstOctet) 4 2 = 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold Header.firstOctet
  cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp

/-- Bit 4 (spare bit) is set to 0 by the sender. -/
@[req "REQ-29244-7.2.2.4.1-011"]
theorem Header.firstOctet_spare_bit4 (h : Header) :
    Bytes.field (Bytes.octet h.firstOctet) 4 1 = 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold Header.firstOctet
  cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp

/-- Bit 5 (spare bit) is set to 0 by the sender. -/
@[req "REQ-29244-7.2.2.4.1-013"]
theorem Header.firstOctet_spare_bit5 (h : Header) :
    Bytes.field (Bytes.octet h.firstOctet) 5 1 = 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold Header.firstOctet
  cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp

@[req "REQ-29244-7.2.2.1-008" "REQ-29244-7.2.2.4.1-015"]
theorem Header.firstOctet_version_bits (h : Header) :
    Bytes.field (Bytes.octet h.firstOctet) 6 3 = 1 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold Header.firstOctet
  cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp

/-- Number of header octets after the mandatory first four octets
(12 when SEID is present, 4 otherwise). -/
def Header.length (h : Header) : Nat := if h.seid.isSome then 12 else 4

/-- Encode a PFCP header in network byte order with an explicit wire length
field (counting all octets after the first four). -/
def Header.encodeWithLength (h : Header) (len : Nat) : List UInt8 :=
  [Bytes.octet h.firstOctet, Bytes.octet h.messageType] ++ Bytes.beEncode 2 len ++
    (match h.seid with | none => [] | some s => Bytes.beEncode 8 s) ++
    Bytes.beEncode 3 h.sequence ++ [Bytes.octet (h.priority.getD 0 * 16)]

/-- Encode a standalone PFCP header (length field counts only the remaining
header octets). -/
def Header.encode (h : Header) : List UInt8 :=
  h.encodeWithLength h.length

/-- Octet 2 of an encoded PFCP header carries the message type field. -/
@[req "REQ-29244-7.2.2.4.1-016" "REQ-29244-7.2.2.4.1-017"]
theorem Header.encodeWithLength_msgType_octet (h : Header) (len : Nat) :
    ((h.encodeWithLength len).drop 1).head? = some (Bytes.octet h.messageType) := by
  simp [Header.encodeWithLength]

/-- When S = 1 (`seid = some s`), octets 5–12 carry the big-endian 8-octet SEID. -/
@[req "REQ-29244-7.2.2.1-002" "REQ-29244-7.2.2.4.1-005"]
theorem Header.encodeWithLength_seid_octets (h : Header) (len s : Nat) (hs : h.seid = some s) :
    ((h.encodeWithLength len).drop 4).take 8 = Bytes.beEncode 8 s := by
  simp [Header.encodeWithLength, hs]

/-- When S = 0 (`seid = none`), no SEID field is present and the 3-octet
sequence number immediately follows the length field at octets 5–7. -/
@[req "REQ-29244-7.2.2.4.1-004" "REQ-29244-7.2.2.2-001"]
theorem Header.encodeWithLength_node_format (h : Header) (len : Nat) (hs : h.seid = none) :
    (h.encodeWithLength len).drop 4 =
      Bytes.beEncode 3 h.sequence ++ [Bytes.octet (h.priority.getD 0 * 16)] := by
  simp [Header.encodeWithLength, hs]

/-- Session-related headers (S = 1) place the 8-octet SEID, the 3-octet
sequence number, and the trailing spare/priority octet after the first 4 octets. -/
@[req "REQ-29244-7.2.2.3-001"]
theorem Header.encodeWithLength_session_format (h : Header) (len s : Nat) (hs : h.seid = some s) :
    (h.encodeWithLength len).drop 4 =
      Bytes.beEncode 8 s ++ Bytes.beEncode 3 h.sequence ++ [Bytes.octet (h.priority.getD 0 * 16)] := by
  simp [Header.encodeWithLength, hs]

/-- When MP = 1 (`priority = some p` with `p < 16`), bits 8–5 of the trailing
octet (octet 16 for session headers) encode the 4-bit binary priority value. -/
@[req "REQ-29244-7.2.2.4.1-008" "REQ-29244-7.2.2.4.1-009"]
theorem Header.encodeWithLength_priority_bits (h : Header) (_len p : Nat)
    (hp : h.priority = some p) (hlt : p < 16) :
    Bytes.field (Bytes.octet (h.priority.getD 0 * 16)) 5 4 = p := by
  simp only [hp, Option.getD_some]
  rw [Bytes.field, Bytes.toNat_octet (by omega)]
  have h1 : p * 16 / 2 ^ 4 = p := by omega
  omega

/-- Compare two message priorities: numerically smaller values have higher
priority (0 is highest, 15 is lowest). -/
@[req "REQ-29244-7.2.2.4.1-009"]
def isHigherMessagePriority (p1 p2 : Nat) : Bool := p1 < p2

/-- When MP = 0 (`priority = none`), the trailing spare octet is zeroed by the sender. -/
@[req "REQ-29244-7.2.2.2-002" "REQ-29244-7.2.2.3-002"]
theorem Header.encodeWithLength_spare_octet_zero (h : Header) (len : Nat) (hp : h.priority = none) :
    (h.encodeWithLength len).getLast? = some (Bytes.octet 0) := by
  unfold Header.encodeWithLength
  simp only [hp, Option.getD_none, Nat.zero_mul]
  rw [List.getLast?_concat]

theorem Header.encodeWithLength_length (h : Header) (len : Nat) :
    (h.encodeWithLength len).length = 4 + h.length := by
  unfold Header.encodeWithLength Header.length
  cases h.seid <;> simp

theorem Header.encode_length (h : Header) :
    (Header.encode h).length = 4 + h.length :=
  h.encodeWithLength_length h.length

/-- Length indicator equals the number of octets following the first four. -/
@[req "REQ-29244-7.2.2.1-001" "REQ-29244-7.2.2.4.1-018" "REQ-29244-7.2.2.4.1-019"]
theorem encode_length_field (h : Header) :
    ((Header.encode h).drop 4).length = h.length := by
  rw [List.length_drop, h.encode_length]
  omega

/-- Every encoded PFCP header length is a multiple of 4 octets. -/
@[req "REQ-29244-7.2.2.1-001"]
theorem Header.encode_length_mod_four (h : Header) :
    (Header.encode h).length % 4 = 0 := by
  rw [h.encode_length]
  unfold Header.length
  cases h.seid <;> simp

/-- Decode a PFCP header and return its wire length field alongside the
unconsumed octets. Spare bits and the version field are ignored on receipt. -/
def decodeHeaderWithLength (bs : List UInt8) : Option (Header × Nat × List UInt8) := do
  let (flags, r1) ← readNat 1 bs
  let (mt, r2) ← readNat 1 r1
  let (len, r3) ← readNat 2 r2
  let session := flags % 2 == 1
  let mp := flags / 2 % 2 == 1
  let fo := flags / 4 % 2 == 1
  let (seid, r4) ← if session then do
    let (n, r) ← readNat 8 r3
    pure (some n, r)
    else pure (none, r3)
  let (seq, r5) ← readNat 3 r4
  let (prio, r6) ← readNat 1 r5
  let pval := if mp then some (prio / 16) else none
  let hdrLen := if session then 12 else 4
  if len < hdrLen then none
  else
    let h : Header := {
      messageType := mt
      seid := seid
      sequence := seq
      priority := pval
      followOn := fo
    }
    pure (h, len, r6)

/-- Decode a standalone PFCP header whose length field covers only the header. -/
def decodeHeader (bs : List UInt8) : Option (Header × List UInt8) := do
  let (h, len, rest) ← decodeHeaderWithLength bs
  if len == h.length then pure (h, rest) else none

theorem decodeHeaderWithLength_min_length {bs rest : List UInt8} {h : Header} {len : Nat}
    (hd : decodeHeaderWithLength bs = some (h, len, rest)) :
    4 ≤ len ∧ h.length ≤ len ∧ bs.length = 4 + h.length + rest.length := by
  unfold decodeHeaderWithLength at hd
  cases h1 : readNat 1 bs with
  | none => simp [h1] at hd
  | some p1 =>
    obtain ⟨flags, r1⟩ := p1
    have ⟨hl1, hr1⟩ := readNat_length_drop h1
    cases h2 : readNat 1 r1 with
    | none => simp [h1, h2] at hd
    | some p2 =>
      obtain ⟨mt, r2⟩ := p2
      have ⟨hl2, hr2⟩ := readNat_length_drop h2
      cases h3 : readNat 2 r2 with
      | none => simp [h1, h2, h3] at hd
      | some p3 =>
        obtain ⟨wlen, r3⟩ := p3
        have ⟨hl3, hr3⟩ := readNat_length_drop h3
        by_cases hS : (flags % 2 == 1) = true
        · simp only [h1, h2, h3, hS, Option.bind_eq_bind, Option.bind_some, ↓reduceIte] at hd
          cases h4 : readNat 8 r3 with
          | none => simp [h4] at hd
          | some p4 =>
            obtain ⟨s, r4⟩ := p4
            have ⟨hl4, hr4⟩ := readNat_length_drop h4
            cases h5 : readNat 3 r4 with
            | none => simp [h4, h5] at hd
            | some p5 =>
              obtain ⟨sq, r5⟩ := p5
              have ⟨hl5, hr5⟩ := readNat_length_drop h5
              cases h6 : readNat 1 r5 with
              | none => simp [h4, h5, h6] at hd
              | some p6 =>
                obtain ⟨pr, r6⟩ := p6
                have ⟨hl6, hr6⟩ := readNat_length_drop h6
                simp only [h4, h5, h6, Option.bind_some, Option.pure_def] at hd
                by_cases hlt : wlen < 12
                · simp [hlt] at hd
                · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hd
                  obtain ⟨rfl, rfl, rfl⟩ := hd
                  refine ⟨by omega, ?_, ?_⟩
                  · simp only [Header.length, Option.isSome_some, ↓reduceIte]; omega
                  · simp only [Header.length, Option.isSome_some, ↓reduceIte]; omega
        · simp only [h1, h2, h3, hS, Option.bind_eq_bind, Option.bind_some,
            Bool.false_eq_true, ↓reduceIte, Option.pure_def] at hd
          cases h5 : readNat 3 r3 with
          | none => simp [h5] at hd
          | some p5 =>
            obtain ⟨sq, r5⟩ := p5
            have ⟨hl5, hr5⟩ := readNat_length_drop h5
            cases h6 : readNat 1 r5 with
            | none => simp [h5, h6] at hd
            | some p6 =>
              obtain ⟨pr, r6⟩ := p6
              have ⟨hl6, hr6⟩ := readNat_length_drop h6
              simp only [h5, h6, Option.bind_some] at hd
              by_cases hlt : wlen < 4
              · simp [hlt] at hd
              · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hd
                obtain ⟨rfl, rfl, rfl⟩ := hd
                refine ⟨by omega, ?_, ?_⟩
                · simp only [Header.length, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [Header.length, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega

/-- Round trip for `decodeHeaderWithLength` on well-formed headers. -/
theorem decodeHeaderWithLength_encode (h : Header) (len : Nat) (rest : List UInt8)
    (hw : h.wf) (hl : h.length ≤ len) (hlb : len < 2 ^ 16) :
    decodeHeaderWithLength (h.encodeWithLength len ++ rest) = some (h, len, rest) := by
  obtain ⟨hmt, hseq, hseid, hprio⟩ := hw
  have hfirst_lt := h.firstOctet_lt_256
  have hlen_lt : len < 256 ^ 2 := by simpa using hlb
  have hseq_lt : h.sequence < 256 ^ 3 := by simpa using hseq
  have hp_lt : h.priority.getD 0 * 16 < 256 := by
    cases hpr : h.priority with
    | none => decide
    | some p => simp [hpr] at hprio; simp; omega
  have hflags_s : h.firstOctet % 2 = if h.seid.isSome then 1 else 0 := by
    unfold Header.firstOctet
    cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp
  have hflags_mp : h.firstOctet / 2 % 2 = if h.priority.isSome then 1 else 0 := by
    unfold Header.firstOctet
    cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp
  have hflags_fo : h.firstOctet / 4 % 2 = if h.followOn then 1 else 0 := by
    unfold Header.firstOctet
    cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp
  have hprio_dec : (if (h.firstOctet / 2 % 2 == 1) then some ((h.priority.getD 0 * 16) / 16) else none) =
      h.priority := by
    rw [hflags_mp]
    cases h.priority with
    | none => simp
    | some p => simp
  have hfo_dec : (h.firstOctet / 4 % 2 == 1) = h.followOn := by
    rw [hflags_fo]
    cases h.followOn <;> decide
  unfold Header.encodeWithLength decodeHeaderWithLength
  cases hs : h.seid with
  | none =>
    have hs_flag : (h.firstOctet % 2 == 1) = false := by simp [hflags_s, hs]
    have hnot_lt : ¬(len < 4) := by simp [Header.length, hs] at hl; omega
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rw [readNat_one_cons _ hfirst_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readNat_one_cons _ hmt]
    simp only [Option.bind_some]
    rw [readNat_beEncode_append _ hlen_lt]
    simp only [Option.bind_some, hs_flag, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    rw [readNat_beEncode_append _ hseq_lt]
    simp only [Option.bind_some]
    rw [readNat_one_cons _ hp_lt]
    simp only [Option.bind_some, hnot_lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    cases h
    simp only [Header.mk.injEq]
    exact ⟨trivial, by simpa using hs.symm, trivial, hprio_dec, hfo_dec⟩
  | some s =>
    have hs_lt : s < 256 ^ 8 := by simp [hs] at hseid; simpa using hseid
    have hs_flag : (h.firstOctet % 2 == 1) = true := by simp [hflags_s, hs]
    have hnot_lt : ¬(len < 12) := by simp [Header.length, hs] at hl; omega
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rw [readNat_one_cons _ hfirst_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readNat_one_cons _ hmt]
    simp only [Option.bind_some]
    rw [readNat_beEncode_append _ hlen_lt]
    simp only [Option.bind_some, hs_flag, ↓reduceIte]
    rw [readNat_beEncode_append _ hs_lt]
    simp only [Option.bind_some, Option.pure_def]
    rw [readNat_beEncode_append _ hseq_lt]
    simp only [Option.bind_some]
    rw [readNat_one_cons _ hp_lt]
    simp only [Option.bind_some, hnot_lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    cases h
    simp only [Header.mk.injEq]
    exact ⟨trivial, by simpa using hs.symm, trivial, hprio_dec, hfo_dec⟩

/-- Round trip for standalone PFCP headers on all well-formed inputs
(node-related and session-related, SEID iff S = 1, priority iff MP = 1). -/
theorem decodeHeader_encode (h : Header) (rest : List UInt8) (hw : h.wf) :
    decodeHeader (Header.encode h ++ rest) = some (h, rest) := by
  have hlen_lt : h.length < 2 ^ 16 := by
    unfold Header.length; cases h.seid <;> simp
  unfold decodeHeader Header.encode
  rw [decodeHeaderWithLength_encode h h.length rest hw (Nat.le_refl _) hlen_lt]
  simp

/-- The decoder ignores spare bit 4 (mask 8) and spare bit 5 (mask 16) in octet 1. -/
@[req "REQ-29244-7.2.2.4.1-012" "REQ-29244-7.2.2.4.1-014"]
theorem decodeHeaderWithLength_ignores_spare_bits (flags : Nat) (tl : List UInt8)
    (h4 : flags < 256) (hbit4 : flags / 8 % 2 = 0) (hbit5 : flags / 16 % 2 = 0)
    (b4 b5 : Bool) :
    let flags' := flags + (if b4 then 8 else 0) + (if b5 then 16 else 0)
    decodeHeaderWithLength (Bytes.octet flags' :: tl) =
      decodeHeaderWithLength (Bytes.octet flags :: tl) := by
  intro flags'
  have hf'_lt : flags' < 256 := by
    cases b4 <;> cases b5 <;> simp only [flags', ↓reduceIte, Bool.false_eq_true] <;> omega
  have hs_eq : flags' % 2 = flags % 2 := by
    cases b4 <;> cases b5 <;> simp only [flags', ↓reduceIte, Bool.false_eq_true] <;> omega
  have hmp_eq : flags' / 2 % 2 = flags / 2 % 2 := by
    cases b4 <;> cases b5 <;> simp only [flags', ↓reduceIte, Bool.false_eq_true] <;> omega
  have hfo_eq : flags' / 4 % 2 = flags / 4 % 2 := by
    cases b4 <;> cases b5 <;> simp only [flags', ↓reduceIte, Bool.false_eq_true] <;> omega
  unfold decodeHeaderWithLength
  rw [readNat_one_cons _ hf'_lt, readNat_one_cons _ h4]
  simp only [Option.bind_eq_bind, Option.bind_some, hs_eq, hmp_eq, hfo_eq]

/-- The decoder ignores the spare octet (when MP = 0) and low 4 spare bits (when MP = 1). -/
@[req "REQ-29244-7.2.2.2-002" "REQ-29244-7.2.2.3-002"]
theorem decodeHeaderWithLength_ignores_spare_octet (h : Header) (len : Nat) (rest : List UInt8)
    (hw : h.wf) (hl : h.length ≤ len) (hlb : len < 2 ^ 16) (spare : Nat)
    (hsp : if h.priority.isSome then spare < 16 else spare < 256) :
    let prefixBytes :=
      [Bytes.octet h.firstOctet, Bytes.octet h.messageType] ++ Bytes.beEncode 2 len ++
        (match h.seid with | none => [] | some s => Bytes.beEncode 8 s) ++
        Bytes.beEncode 3 h.sequence
    decodeHeaderWithLength (prefixBytes ++ [Bytes.octet (h.priority.getD 0 * 16 + spare)] ++ rest) =
      some (h, len, rest) := by
  intro prefixBytes
  obtain ⟨hmt, hseq, hseid, hprio⟩ := hw
  have hfirst_lt := h.firstOctet_lt_256
  have hlen_lt : len < 256 ^ 2 := by simpa using hlb
  have hseq_lt : h.sequence < 256 ^ 3 := by simpa using hseq
  have hp_lt : h.priority.getD 0 * 16 + spare < 256 := by
    cases hpr : h.priority with
    | none => simp [hpr] at hsp ⊢; exact hsp
    | some p => simp [hpr] at hprio hsp ⊢; omega
  have hflags_s : h.firstOctet % 2 = if h.seid.isSome then 1 else 0 := by
    unfold Header.firstOctet
    cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp
  have hflags_mp : h.firstOctet / 2 % 2 = if h.priority.isSome then 1 else 0 := by
    unfold Header.firstOctet
    cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp
  have hflags_fo : h.firstOctet / 4 % 2 = if h.followOn then 1 else 0 := by
    unfold Header.firstOctet
    cases h.priority <;> cases h.followOn <;> cases h.seid <;> simp
  have hprio_dec :
      (if (h.firstOctet / 2 % 2 == 1) then some ((h.priority.getD 0 * 16 + spare) / 16) else none) =
      h.priority := by
    rw [hflags_mp]
    cases hpr : h.priority with
    | none => simp
    | some p =>
      simp only [hpr, Option.isSome_some, ↓reduceIte, beq_self_eq_true, Option.getD_some,
        Option.some.injEq] at hsp ⊢
      omega
  have hfo_dec : (h.firstOctet / 4 % 2 == 1) = h.followOn := by
    rw [hflags_fo]
    cases h.followOn <;> decide
  unfold decodeHeaderWithLength
  cases hs : h.seid with
  | none =>
    have hs_flag : (h.firstOctet % 2 == 1) = false := by simp [hflags_s, hs]
    have hnot_lt : ¬(len < 4) := by simp [Header.length, hs] at hl; omega
    simp only [prefixBytes, hs, List.cons_append, List.nil_append, List.append_assoc]
    rw [readNat_one_cons _ hfirst_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readNat_one_cons _ hmt]
    simp only [Option.bind_some]
    rw [readNat_beEncode_append _ hlen_lt]
    simp only [Option.bind_some, hs_flag, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    rw [readNat_beEncode_append _ hseq_lt]
    simp only [Option.bind_some]
    rw [readNat_one_cons _ hp_lt]
    simp only [Option.bind_some, hnot_lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    cases h
    simp only [Header.mk.injEq]
    exact ⟨trivial, by simpa using hs.symm, trivial, hprio_dec, hfo_dec⟩
  | some s =>
    have hs_lt : s < 256 ^ 8 := by simp [hs] at hseid; simpa using hseid
    have hs_flag : (h.firstOctet % 2 == 1) = true := by simp [hflags_s, hs]
    have hnot_lt : ¬(len < 12) := by simp [Header.length, hs] at hl; omega
    simp only [prefixBytes, hs, List.cons_append, List.nil_append, List.append_assoc]
    rw [readNat_one_cons _ hfirst_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readNat_one_cons _ hmt]
    simp only [Option.bind_some]
    rw [readNat_beEncode_append _ hlen_lt]
    simp only [Option.bind_some, hs_flag, ↓reduceIte]
    rw [readNat_beEncode_append _ hs_lt]
    simp only [Option.bind_some, Option.pure_def]
    rw [readNat_beEncode_append _ hseq_lt]
    simp only [Option.bind_some]
    rw [readNat_one_cons _ hp_lt]
    simp only [Option.bind_some, hnot_lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    cases h
    simp only [Header.mk.injEq]
    exact ⟨trivial, by simpa using hs.symm, trivial, hprio_dec, hfo_dec⟩

/-! ## Header usage rules (clauses 7.2.2.2 and 7.2.2.4) -/

/-- Check header SEID usage for session-related and node-related messages.
Node-related messages carry no SEID (S = 0); session-related messages always
carry a SEID (S = 1), set to 0 when the peer's SEID is not available. -/
@[req "REQ-29244-7.2.2.4.1-006" "REQ-29244-7.2.2.4.1-021"
  "REQ-29244-7.2.2.4.2-001" "REQ-29244-7.2.2.4.2-002"]
def Header.validUsage (sessionRelated : Bool) (peerSeidAvailable : Bool) (h : Header) : Bool :=
  if sessionRelated then
    if peerSeidAvailable then h.seid.isSome else h.seid == some 0
  else
    h.seid.isNone

theorem Header.validUsage_node_iff (avail : Bool) (h : Header) :
    h.validUsage false avail = true ↔ h.seid = none := by
  simp [Header.validUsage]

@[req "REQ-29244-7.2.2.4.1-006"]
theorem Header.validUsage_session_has_seid (avail : Bool) (h : Header)
    (hv : h.validUsage true avail = true) : h.seid.isSome = true := by
  unfold Header.validUsage at hv
  cases avail <;> cases hs : h.seid <;> simp [hs] at hv ⊢

@[req "REQ-29244-7.2.2.4.1-021" "REQ-29244-7.2.2.4.2-001" "REQ-29244-7.2.2.4.2-002"]
theorem Header.validUsage_session_unavailable_iff (h : Header) :
    h.validUsage true false = true ↔ h.seid = some 0 := by
  simp [Header.validUsage]

/-- Compare two headers for receipt, ignoring the sequence number on Version
Not Supported Response messages (clause 7.2.2.2). -/
@[req "REQ-29244-7.2.2.2-003"]
def Header.matchesIgnoringSeqForVns (isVersionNotSupported : Bool) (expected actual : Header) : Bool :=
  expected.messageType == actual.messageType &&
  expected.seid == actual.seid &&
  expected.priority == actual.priority &&
  expected.followOn == actual.followOn &&
  (isVersionNotSupported || expected.sequence == actual.sequence)

theorem Header.matchesIgnoringSeqForVns_any_seq (h : Header) (seq' : Nat) :
    Header.matchesIgnoringSeqForVns true h { h with sequence := seq' } = true := by
  simp [Header.matchesIgnoringSeqForVns]

/-- Kind of error response governed by clause 7.2.2.4.2. -/
inductive ErrorResponseKind where
  /-- Received SEID is unknown: no session context exists. -/
  | unknownSession
  /-- Request contained a protocol error; flag records whether the peer's SEID
  was looked up. -/
  | protocolError (lookedUpPeerSeid : Bool)
  deriving DecidableEq, Repr

/-- Cause classification relevant to clause 7.2.2.4.2 SEID=0 rules. -/
inductive ResponseCause where
  | sessionContextNotFound
  | mandatoryIeMissing
  | conditionalIeMissing
  | otherError
  deriving DecidableEq, Repr

/-- Check the SEID and cause constraints for error responses (clause 7.2.2.4.2). -/
def validErrorResponse (kind : ErrorResponseKind) (respSeid : Nat) (cause : ResponseCause) : Bool :=
  match kind with
  | .unknownSession => respSeid == 0 && cause == .sessionContextNotFound
  | .protocolError true => true
  | .protocolError false => respSeid == 0 && cause != .sessionContextNotFound

@[req "REQ-29244-7.2.2.4.2-003"]
theorem validErrorResponse_unknownSession_seid_zero {seid : Nat} {c : ResponseCause}
    (h : validErrorResponse .unknownSession seid c = true) :
    seid = 0 ∧ c = .sessionContextNotFound := by
  simp [validErrorResponse] at h
  exact h

/-- When rejecting a protocol-error request after looking up the peer's SEID,
any response SEID and error cause are permitted. -/
@[req "REQ-29244-7.2.2.4.2-004" "REQ-29244-7.2.2.4.2-005"]
theorem validErrorResponse_protocolError_lookup (seid : Nat) (c : ResponseCause) :
    validErrorResponse (.protocolError true) seid c = true := rfl

/-- When rejecting a protocol-error request without looking up the peer's SEID,
SEID = 0 is allowed provided the cause is not "Session context not found". -/
@[req "REQ-29244-7.2.2.4.2-006" "REQ-29244-7.2.2.4.2-007"]
theorem validErrorResponse_no_lookup_forbids_sessionNotFound {seid : Nat} {c : ResponseCause}
    (h : validErrorResponse (.protocolError false) seid c = true) :
    seid = 0 ∧ c ≠ .sessionContextNotFound := by
  simp [validErrorResponse] at h
  exact h

/-! ## Complete PFCP messages and UDP bundling (clauses 7.2.1 and 7.2.1A) -/

/-- A complete PFCP message: a header followed by zero or more IE octets. -/
@[req "REQ-29244-7.2.1-001"]
structure RawMessage where
  /-- PFCP message header. -/
  header : Header
  /-- Encoded information elements following the header. -/
  body : List UInt8 := []
  deriving DecidableEq, Repr

/-- Wire length indicator of a PFCP message (all octets after the first 4). -/
def RawMessage.lengthField (m : RawMessage) : Nat := m.header.length + m.body.length

/-- Well-formedness of a PFCP message for encoding. -/
def RawMessage.wf (m : RawMessage) : Prop :=
  m.header.wf ∧ m.lengthField < 2 ^ 16

/-- Encode a PFCP message (header with total message length plus body octets). -/
@[req "REQ-29244-7.2.1-001" "REQ-29244-7.2.2.4.1-018" "REQ-29244-7.2.2.4.1-019"]
def RawMessage.encode (m : RawMessage) : List UInt8 :=
  m.header.encodeWithLength m.lengthField ++ m.body

theorem RawMessage.encode_length (m : RawMessage) :
    m.encode.length = 4 + m.lengthField := by
  unfold RawMessage.encode RawMessage.lengthField
  rw [List.length_append, m.header.encodeWithLength_length]
  omega

theorem RawMessage.lengthField_eq_drop_four (m : RawMessage) :
    (m.encode.drop 4).length = m.lengthField := by
  rw [List.length_drop, m.encode_length]
  omega

/-- Decode one PFCP message from a prefix of a byte string. -/
@[req "REQ-29244-7.2.1-001"]
def decodeRawMessage (bs : List UInt8) : Option (RawMessage × List UInt8) := do
  let (h, wireLen, afterHdr) ← decodeHeaderWithLength bs
  let bodyLen := wireLen - h.length
  if afterHdr.length < bodyLen then none
  else pure ({ header := h, body := afterHdr.take bodyLen }, afterHdr.drop bodyLen)

/-- Round trip for `decodeRawMessage` on well-formed PFCP messages. -/
@[req "REQ-29244-7.2.1-001"]
theorem decodeRawMessage_encode (m : RawMessage) (rest : List UInt8) (hw : m.wf) :
    decodeRawMessage (m.encode ++ rest) = some (m, rest) := by
  obtain ⟨hh, hlen_lt⟩ := hw
  unfold decodeRawMessage RawMessage.encode
  rw [List.append_assoc]
  rw [decodeHeaderWithLength_encode m.header m.lengthField (m.body ++ rest) hh
    (Nat.le_add_right _ _) hlen_lt]
  have hsub : m.lengthField - m.header.length = m.body.length := by
    unfold RawMessage.lengthField; omega
  simp [hsub]

/-- A bundled payload represented as successive header-sized messages. -/
abbrev Bundle := List Header

/-- The follow-on flag is true exactly on nonfinal elements of a nonempty bundle. -/
@[req "REQ-29244-7.2.1A-001" "REQ-29244-7.2.1A-002" "REQ-29244-7.2.1A-003"]
def Bundle.followOnValid : Bundle → Bool
  | [] => true
  | [h] => !h.followOn
  | h :: t => h.followOn && Bundle.followOnValid t

/-- Split a bundled UDP payload using each message's wire length field; FO must
be set iff another message follows. -/
@[req "REQ-29244-7.2.1A-001" "REQ-29244-7.2.1A-002" "REQ-29244-7.2.1A-003"]
def splitBundle : List UInt8 → Option (List (List UInt8))
  | [] => some []
  | bs =>
    match hdec : decodeHeaderWithLength bs with
    | none => none
    | some (h, wireLen, _) =>
      let size := 4 + wireLen
      if bs.length < size then none else
        let msg := bs.take size
        let rest := bs.drop size
        if rest.isEmpty then
          if h.followOn then none else some [msg]
        else if h.followOn then
          (splitBundle rest).map (msg :: ·)
        else none
termination_by bs => bs.length
decreasing_by
  have ⟨hmin, _, _⟩ := decodeHeaderWithLength_min_length hdec
  simp_wf
  omega

/-- Bundling encoder concatenating already-encoded PFCP messages. -/
def encodeBundle (msgs : List (List UInt8)) : List UInt8 := msgs.flatten

private theorem splitBundle_eq_step {bs : List UInt8} (hne : bs ≠ []) :
    splitBundle bs =
      match decodeHeaderWithLength bs with
      | none => none
      | some (h, wireLen, _) =>
        let size := 4 + wireLen
        if bs.length < size then none else
          let msg := bs.take size
          let rest := bs.drop size
          if rest.isEmpty then
            if h.followOn then none else some [msg]
          else if h.followOn then
            (splitBundle rest).map (msg :: ·)
          else none := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tl =>
    rw [splitBundle]
    · cases decodeHeaderWithLength (b :: tl) <;> simp
    · exact hne

/-- Round trip: splitting a bundle of well-formed PFCP messages with valid FO
flags recovers every encoded message verbatim. -/
@[req "REQ-29244-7.2.1A-001" "REQ-29244-7.2.1A-002" "REQ-29244-7.2.1A-003"]
theorem splitBundle_encodeBundle (msgs : List RawMessage)
    (hw : ∀ m ∈ msgs, m.wf)
    (hfo : Bundle.followOnValid (msgs.map (·.header)) = true) :
    splitBundle (encodeBundle (msgs.map RawMessage.encode)) =
      some (msgs.map RawMessage.encode) := by
  induction msgs with
  | nil => simp [encodeBundle, splitBundle]
  | cons m ms ih =>
    have hm : m.wf := hw m (List.mem_cons_self ..)
    have hms : ∀ x ∈ ms, x.wf := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hlen_pos : 0 < m.encode.length := by rw [m.encode_length]; omega
    have hne : m.encode ++ encodeBundle (ms.map RawMessage.encode) ≠ [] := by
      intro heq
      have hlen0 : (m.encode ++ encodeBundle (ms.map RawMessage.encode)).length = 0 := by
        rw [heq]; rfl
      rw [List.length_append] at hlen0
      omega
    have hdec : decodeHeaderWithLength (m.encode ++ encodeBundle (ms.map RawMessage.encode)) =
        some (m.header, m.lengthField, m.body ++ encodeBundle (ms.map RawMessage.encode)) := by
      unfold RawMessage.encode
      rw [List.append_assoc]
      exact decodeHeaderWithLength_encode m.header m.lengthField _ hm.1 (Nat.le_add_right _ _) hm.2
    have hsize : 4 + m.lengthField = m.encode.length := m.encode_length.symm
    cases ms with
    | nil =>
      have hfo_m : m.header.followOn = false := by
        simp [Bundle.followOnValid] at hfo; exact hfo
      have hne1 : m.encode ≠ [] := by intro h; rw [h] at hlen_pos; simp at hlen_pos
      have hdec1 : decodeHeaderWithLength m.encode =
          some (m.header, m.lengthField, m.body) := by
        simpa [encodeBundle] using hdec
      unfold encodeBundle
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [splitBundle_eq_step hne1, hdec1]
      simp [hsize, hfo_m]
    | cons m2 ms2 =>
      have hfo_cons : m.header.followOn = true ∧
          Bundle.followOnValid ((m2 :: ms2).map (·.header)) = true := by
        simp [Bundle.followOnValid] at hfo; exact hfo
      have hrest_pos : 0 < (encodeBundle ((m2 :: ms2).map RawMessage.encode)).length := by
        simp [encodeBundle, m2.encode_length]; omega
      have hrest_ne : (encodeBundle ((m2 :: ms2).map RawMessage.encode)).isEmpty = false := by
        cases hr : encodeBundle ((m2 :: ms2).map RawMessage.encode) with
        | nil => rw [hr] at hrest_pos; simp at hrest_pos
        | cons _ _ => rfl
      have hih := ih hms hfo_cons.2
      simp only [List.map_cons, encodeBundle, List.flatten_cons] at hdec hne hrest_ne hih ⊢
      rw [splitBundle_eq_step hne, hdec]
      simp only [hsize, List.length_append, Nat.not_lt_of_ge (Nat.le_add_right _ _),
        ↓reduceIte, List.take_left, List.drop_left, hrest_ne, Bool.false_eq_true,
        hfo_cons.1, hih, Option.map_some]

/-- Corollary: splitting a bundle of header-only messages recovers every header. -/
theorem splitBundle_encodeHeaders (hs : List Header)
    (hw : ∀ h ∈ hs, h.wf)
    (hfo : Bundle.followOnValid hs = true) :
    splitBundle (encodeBundle (hs.map Header.encode)) =
      some (hs.map Header.encode) := by
  let msgs := hs.map fun h => ({ header := h, body := [] } : RawMessage)
  have hwf : ∀ m ∈ msgs, m.wf := by
    intro m hm
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm
    refine ⟨hw h hh, ?_⟩
    simp [RawMessage.lengthField, Header.length]
    cases h.seid <;> simp
  have hmap_hdr : msgs.map (·.header) = hs := by
    simp [msgs, List.map_map, Function.comp_def]
  have hmap_enc : msgs.map RawMessage.encode = hs.map Header.encode := by
    simp [msgs, List.map_map, Function.comp_def, RawMessage.encode, RawMessage.lengthField,
      Header.encode]
  have := splitBundle_encodeBundle msgs hwf (by rw [hmap_hdr]; exact hfo)
  rwa [hmap_enc] at this

/-- Inverse property: concatenating the messages produced by `splitBundle`
reconstructs the original UDP payload byte for byte. -/
theorem encodeBundle_splitBundle (bs : List UInt8) (chunks : List (List UInt8))
    (h : splitBundle bs = some chunks) : encodeBundle chunks = bs := by
  induction hn : bs.length using Nat.strongRecOn generalizing bs chunks with
  | ind n ih =>
    cases bs with
    | nil =>
      simp [splitBundle] at h
      subst h
      rfl
    | cons b tl =>
      rw [splitBundle_eq_step (List.cons_ne_nil b tl)] at h
      cases hdec : decodeHeaderWithLength (b :: tl) with
      | none => simp [hdec] at h
      | some p =>
        obtain ⟨hdr, wireLen, after⟩ := p
        have ⟨hmin, _, _⟩ := decodeHeaderWithLength_min_length hdec
        simp only [hdec] at h
        by_cases hlt : (b :: tl).length < 4 + wireLen
        · simp only [hlt, ↓reduceIte] at h
          cases h
        · simp only [hlt, ↓reduceIte] at h
          by_cases hempty : ((b :: tl).drop (4 + wireLen)).isEmpty = true
          · simp only [hempty, ↓reduceIte] at h
            cases hfo : hdr.followOn with
            | true => simp [hfo] at h
            | false =>
              simp only [hfo, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hdrop_nil : (b :: tl).drop (4 + wireLen) = [] :=
                List.isEmpty_iff.mp hempty
              simp only [encodeBundle, List.flatten_cons, List.flatten_nil, List.append_nil]
              have := List.take_append_drop (4 + wireLen) (b :: tl)
              simpa [hdrop_nil] using this
          · simp only [hempty] at h
            cases hfo : hdr.followOn with
            | false => simp [hfo] at h
            | true =>
              simp only [hfo, ↓reduceIte] at h
              cases hrec_eq : splitBundle ((b :: tl).drop (4 + wireLen)) with
              | none => simp [hrec_eq] at h
              | some tail =>
                simp only [Bool.false_eq_true, ↓reduceIte, hrec_eq, Option.map_some,
                  Option.some.injEq] at h
                subst h
                have hlen_drop : ((b :: tl).drop (4 + wireLen)).length < n := by
                  rw [List.length_drop, ← hn]; omega
                have hrec := ih _ hlen_drop _ tail hrec_eq rfl
                simp only [encodeBundle, List.flatten_cons] at hrec ⊢
                rw [hrec]
                exact List.take_append_drop (4 + wireLen) (b :: tl)

/-! ## Information element presence requirements (clause 7.2.3.2) -/

/-- Presence classes for information elements. -/
@[req "REQ-29244-7.2.3.2-001"]
inductive Presence where
  | mandatory | conditional | conditionalOptional | optional
  deriving DecidableEq, Repr

/-- Sender-side presence check for an information element. -/
def presenceIncluded (p : Presence) (conditionMet included : Bool) : Bool :=
  match p with
  | .mandatory => included
  | .conditional => !conditionMet || included
  | .conditionalOptional => true
  | .optional => true

@[req "REQ-29244-7.2.3.2-002"]
theorem presenceIncluded_mandatory (cond inc : Bool) :
    presenceIncluded .mandatory cond inc = inc := rfl

@[req "REQ-29244-7.2.3.2-005"]
theorem presenceIncluded_conditional (cond inc : Bool) :
    presenceIncluded .conditional cond inc = (!cond || inc) := rfl

@[req "REQ-29244-7.2.3.2-009"]
theorem presenceIncluded_conditionalOptional (cond inc : Bool) :
    presenceIncluded .conditionalOptional cond inc = true := rfl

@[req "REQ-29244-7.2.3.2-014" "REQ-29244-7.2.3.2-015"]
theorem presenceIncluded_optional (cond inc : Bool) :
    presenceIncluded .optional cond inc = true := rfl

/-- Receiver-side outcome when checking the presence of an IE. -/
inductive PresenceOutcome where
  | ok
  | abortMissingMandatory (ieType : Nat)
  | abortMissingConditional (ieType : Nat)
  deriving DecidableEq, Repr

/-- Receiver-side presence check (clause 7.2.3.2). Missing mandatory IEs abort;
missing conditional IEs abort only when the receiver has sufficient information
to evaluate the condition; conditional-optional and optional IEs never abort. -/
def checkPresence (ieType : Nat) (p : Presence) (hasSufficientInfo conditionMet included : Bool) :
    PresenceOutcome :=
  if included then .ok
  else
    match p with
    | .mandatory => .abortMissingMandatory ieType
    | .conditional =>
      if hasSufficientInfo && conditionMet then .abortMissingConditional ieType
      else .ok
    | .conditionalOptional => .ok
    | .optional => .ok

@[req "REQ-29244-7.2.3.2-003" "REQ-29244-7.2.3.2-004"]
theorem checkPresence_mandatory_missing (t : Nat) (s c : Bool) :
    checkPresence t .mandatory s c false = .abortMissingMandatory t := rfl

@[req "REQ-29244-7.2.3.2-006" "REQ-29244-7.2.3.2-007" "REQ-29244-7.2.3.2-008"]
theorem checkPresence_conditional_missing (t : Nat) (s c : Bool) :
    checkPresence t .conditional s c false =
      if s && c then .abortMissingConditional t else .ok := rfl

/-- Effective presence requirement of an embedded IE inside a grouped IE
(clause 7.2.3.2). -/
@[req "REQ-29244-7.2.3.2-018"]
def embeddedPresence (outer inner : Presence) : Presence :=
  match outer, inner with
  | .mandatory, p => p
  | .conditional, .mandatory => .conditional
  | .conditional, .conditional => .conditional
  | .conditional, .conditionalOptional => .optional
  | .conditional, .optional => .optional
  | .conditionalOptional, .mandatory => .conditionalOptional
  | .conditionalOptional, .conditional => .conditionalOptional
  | .conditionalOptional, .conditionalOptional => .optional
  | .conditionalOptional, .optional => .optional
  | .optional, _ => .optional

@[req "REQ-29244-7.2.3.2-011" "REQ-29244-7.2.3.2-012"]
theorem checkPresence_conditionalOptional_never_aborts (t : Nat) (s c i : Bool) :
    checkPresence t .conditionalOptional s c i = .ok := by
  cases i <;> rfl

theorem checkPresence_optional_never_aborts (t : Nat) (s c i : Bool) :
    checkPresence t .optional s c i = .ok := by
  cases i <;> rfl

theorem embeddedPresence_optional_outer (inner : Presence) :
    embeddedPresence .optional inner = .optional := rfl

/-! ## TLV information element framing (clause 7.2.3.3 & 8.2) -/

/-- A PFCP information element with opaque contents. -/
structure IE where
  /-- IE type (2 octets; vendor-specific when ≥ 32768). -/
  kind : Nat
  /-- Value bytes excluding the optional 2-octet enterprise ID. -/
  content : List UInt8
  /-- Enterprise identifier, present iff `kind ≥ 32768`. -/
  enterprise : Option Nat := none
  deriving DecidableEq, Repr

/-- Well-formed IE type, value length and vendor enterprise identifier. -/
def IE.wf (ie : IE) : Prop :=
  ie.kind < 2 ^ 16 ∧
    (match ie.enterprise with
     | none => ie.kind < 32768 ∧ ie.content.length < 2 ^ 16
     | some e => 32768 ≤ ie.kind ∧ e < 2 ^ 16 ∧ 2 + ie.content.length < 2 ^ 16)

/-- Encoded body bytes (optional 2-octet enterprise ID followed by content). -/
def IE.bodyBytes (ie : IE) : List UInt8 :=
  (match ie.enterprise with | none => [] | some e => Bytes.beEncode 2 e) ++ ie.content

/-- TLV encoding with 2-octet type, 2-octet length and optional enterprise ID. -/
@[req "REQ-29244-7.2.3.3-001" "REQ-29244-7.2.3.3-002"]
def IE.encode (ie : IE) : List UInt8 :=
  let body := ie.bodyBytes
  Bytes.beEncode 2 ie.kind ++ Bytes.beEncode 2 body.length ++ body

theorem IE.encode_length (ie : IE) :
    ie.encode.length = 4 + ie.bodyBytes.length := by
  unfold IE.encode
  simp; omega

/-- Collect all IEs with a given type (representing a list, clause 7.2.3.3). -/
@[req "REQ-29244-7.2.3.3-005"]
def collectByType (ies : List IE) (t : Nat) : List IE :=
  ies.filter (·.kind == t)

/-- Decode one opaque-content IE, including the 2-octet enterprise ID when
`kind ≥ 32768`. -/
@[req "REQ-29244-7.2.3.3-001" "REQ-29244-7.2.3.3-002"]
def decodeIE (bs : List UInt8) : Option (IE × List UInt8) := do
  let (kind, r1) ← readNat 2 bs
  let (len, r2) ← readNat 2 r1
  if r2.length < len then none
  else
    let body := r2.take len
    let rest := r2.drop len
    if kind < 32768 then
      pure ({ kind := kind, content := body, enterprise := none }, rest)
    else do
      let (enterprise, content) ← readNat 2 body
      pure ({ kind := kind, content := content, enterprise := some enterprise }, rest)

theorem decodeIE_min_length {bs rest : List UInt8} {ie : IE}
    (h : decodeIE bs = some (ie, rest)) : 4 ≤ bs.length ∧ rest.length < bs.length := by
  unfold decodeIE at h
  cases h1 : readNat 2 bs with
  | none => simp [h1] at h
  | some p1 =>
    obtain ⟨kind, r1⟩ := p1
    have ⟨hl1, hr1⟩ := readNat_length_drop h1
    cases h2 : readNat 2 r1 with
    | none => simp [h1, h2] at h
    | some p2 =>
      obtain ⟨len, r2⟩ := p2
      have ⟨hl2, hr2⟩ := readNat_length_drop h2
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at h
      by_cases hlt : r2.length < len
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte] at h
        by_cases hk : kind < 32768
        · simp only [hk, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ⟨by omega, by rw [List.length_drop]; omega⟩
        · simp only [hk, ↓reduceIte] at h
          cases h3 : readNat 2 (r2.take len) with
          | none => simp [h3] at h
          | some p3 =>
            simp only [h3, Option.bind_some, Option.pure_def, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨by omega, by rw [List.length_drop]; omega⟩

/-- Round trip for `decodeIE` on every well-formed opaque IE. -/
@[req "REQ-29244-7.2.3.3-001" "REQ-29244-7.2.3.3-002"]
theorem decodeIE_encode (ie : IE) (rest : List UInt8) (hw : ie.wf) :
    decodeIE (ie.encode ++ rest) = some (ie, rest) := by
  obtain ⟨hkind, hent⟩ := hw
  have hkind_lt : ie.kind < 256 ^ 2 := by simpa using hkind
  unfold IE.encode IE.bodyBytes decodeIE
  cases he : ie.enterprise with
  | none =>
    simp only [he] at hent
    obtain ⟨hstd, hlen⟩ := hent
    have hlen_lt : ie.content.length < 256 ^ 2 := by simpa using hlen
    simp only [List.nil_append, List.append_assoc]
    rw [readNat_beEncode_append _ hkind_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readNat_beEncode_append _ hlen_lt]
    simp only [Option.bind_some, List.length_append, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      ↓reduceIte, List.take_left, List.drop_left, hstd, Option.pure_def]
    cases ie; simp_all
  | some e =>
    simp only [he] at hent
    obtain ⟨hvend, he_lt, hlen⟩ := hent
    have he_lt' : e < 256 ^ 2 := by simpa using he_lt
    have hlen_eq : (Bytes.beEncode 2 e ++ ie.content).length = 2 + ie.content.length := by
      simp
    have hlen_lt : (Bytes.beEncode 2 e ++ ie.content).length < 256 ^ 2 := by
      rw [hlen_eq]; simpa using hlen
    have hnot_std : ¬(ie.kind < 32768) := by omega
    simp only [List.append_assoc]
    rw [readNat_beEncode_append _ hkind_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readNat_beEncode_append _ hlen_lt]
    have hnot_lt_body : ¬((Bytes.beEncode 2 e ++ ie.content ++ rest).length <
        (Bytes.beEncode 2 e ++ ie.content).length) := by
      rw [List.length_append]; omega
    simp only [Option.bind_some, ← List.append_assoc, hnot_lt_body, ↓reduceIte,
      List.take_left, List.drop_left, hnot_std]
    rw [readNat_beEncode_append _ he_lt']
    simp only [Option.bind_some, Option.pure_def]
    cases ie; simp_all

/-- Encode a sequence of opaque IEs back to back. -/
def encodeIEs (ies : List IE) : List UInt8 := ies.flatMap IE.encode

/-- Decode a sequence of opaque IEs until the end of the byte string. -/
def decodeIEs : List UInt8 → Option (List IE)
  | [] => some []
  | b :: bs =>
    match _hdec : decodeIE (b :: bs) with
    | none => none
    | some (ie, rest) => (decodeIEs rest).map (ie :: ·)
termination_by bs => bs.length
decreasing_by
  exact (decodeIE_min_length _hdec).2

private theorem decodeIEs_eq_step {bs : List UInt8} (hne : bs ≠ []) :
    decodeIEs bs =
      match decodeIE bs with
      | none => none
      | some (ie, rest) => (decodeIEs rest).map (ie :: ·) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tl =>
    rw [decodeIEs]
    cases decodeIE (b :: tl) <;> simp

/-- Round trip for decoding a sequence of well-formed opaque IEs. -/
theorem decodeIEs_encodeIEs (ies : List IE) (hw : ∀ ie ∈ ies, ie.wf) :
    decodeIEs (encodeIEs ies) = some ies := by
  induction ies with
  | nil => simp [encodeIEs, decodeIEs]
  | cons ie rest ih =>
    have hie : ie.wf := hw ie (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.wf := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hlen_pos : 0 < ie.encode.length := by rw [ie.encode_length]; omega
    have hdec : decodeIE (ie.encode ++ encodeIEs rest) = some (ie, encodeIEs rest) :=
      decodeIE_encode ie (encodeIEs rest) hie
    have hih := ih hrest
    simp only [encodeIEs, List.flatMap_cons] at hdec hih ⊢
    have hne : ie.encode ++ rest.flatMap IE.encode ≠ [] := by
      intro heq
      have hlen0 : (ie.encode ++ rest.flatMap IE.encode).length = 0 := by rw [heq]; rfl
      rw [List.length_append] at hlen0; omega
    rw [decodeIEs_eq_step hne, hdec]
    simp [hih]

/-- Encode the nested children of a grouped IE as concatenated TLV IEs. -/
@[req "REQ-29244-7.2.3.3-001" "REQ-29244-7.2.3.3-002"]
def groupedContent (children : List IE) : List UInt8 := encodeIEs children

/-! ## Nested grouped information elements (clause 7.2.3.3) -/

/-- A PFCP information element with either opaque content or recursively nested
grouped IEs. Groupedness is determined by an external `isGrouped : Nat → Bool`
table, matching clause 7.2.3.3 (no wire flag marks a grouped IE). -/
inductive NestedIE where
  | leaf (kind : Nat) (enterprise : Option Nat) (content : List UInt8)
  | group (kind : Nat) (enterprise : Option Nat) (children : List NestedIE)
  deriving Repr

/-- Structural boolean equality for `NestedIE`. -/
def NestedIE.beq : NestedIE → NestedIE → Bool
  | .leaf k₁ e₁ c₁, .leaf k₂ e₂ c₂ => k₁ == k₂ && e₁ == e₂ && c₁ == c₂
  | .group k₁ e₁ cs₁, .group k₂ e₂ cs₂ => k₁ == k₂ && e₁ == e₂ && listBeq cs₁ cs₂
  | _, _ => false
where
  listBeq : List NestedIE → List NestedIE → Bool
    | [], [] => true
    | a :: as, b :: bs => NestedIE.beq a b && listBeq as bs
    | _, _ => false

instance : BEq NestedIE := ⟨NestedIE.beq⟩

/-- The IE type of a `NestedIE`. -/
def NestedIE.kind : NestedIE → Nat
  | .leaf k _ _ => k
  | .group k _ _ => k

/-- The optional enterprise identifier of a `NestedIE`. -/
def NestedIE.enterprise : NestedIE → Option Nat
  | .leaf _ e _ => e
  | .group _ e _ => e

mutual
  /-- Encode a single `NestedIE` (recursively encoding grouped children). -/
  @[req "REQ-29244-7.2.3.3-001" "REQ-29244-7.2.3.3-002"]
  def NestedIE.encode : NestedIE → List UInt8
    | .leaf k e content => IE.encode { kind := k, content := content, enterprise := e }
    | .group k e children =>
      IE.encode { kind := k, content := NestedIE.encodeList children, enterprise := e }

  /-- Encode a list of nested IEs back to back. -/
  def NestedIE.encodeList : List NestedIE → List UInt8
    | [] => []
    | ie :: rest => ie.encode ++ NestedIE.encodeList rest
end

/-- Well-formedness of a `NestedIE` relative to a `isGrouped` predicate. -/
def NestedIE.wf (isGrouped : Nat → Bool) : NestedIE → Prop
  | .leaf k e content =>
    isGrouped k = false ∧ IE.wf { kind := k, content := content, enterprise := e }
  | .group k e children =>
    isGrouped k = true ∧
    IE.wf { kind := k, content := NestedIE.encodeList children, enterprise := e } ∧
    (∀ c ∈ children, c.wf isGrouped)

theorem decodeIE_content_length {bs rest : List UInt8} {ie : IE}
    (hdec : decodeIE bs = some (ie, rest)) : ie.content.length < bs.length := by
  unfold decodeIE at hdec
  cases h1 : readNat 2 bs with
  | none => simp [h1] at hdec
  | some p1 =>
    obtain ⟨k, r1⟩ := p1
    have ⟨hl1, hr1⟩ := readNat_length_drop h1
    cases h2 : readNat 2 r1 with
    | none => simp [h1, h2] at hdec
    | some p2 =>
      obtain ⟨len, r2⟩ := p2
      have ⟨hl2, hr2⟩ := readNat_length_drop h2
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at hdec
      by_cases hlt : r2.length < len
      · simp [hlt] at hdec
      · simp only [hlt, ↓reduceIte] at hdec
        by_cases hk : k < 32768
        · simp only [hk, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hdec
          obtain ⟨rfl, _⟩ := hdec
          simp [List.length_take]; omega
        · simp only [hk, ↓reduceIte] at hdec
          cases h3 : readNat 2 (r2.take len) with
          | none => simp [h3] at hdec
          | some p3 =>
            obtain ⟨ent, cont⟩ := p3
            have ⟨hl3, hr3⟩ := readNat_length_drop h3
            simp only [h3, Option.bind_some, Option.pure_def, Option.some.injEq,
              Prod.mk.injEq] at hdec
            obtain ⟨rfl, _⟩ := hdec
            simp only [List.length_take] at hr3
            have hmin_len := Nat.min_le_right len r2.length
            dsimp only
            omega

/-- Decode a sequence of nested PFCP IEs until the end of the byte string. -/
def decodeNestedIEs (isGrouped : Nat → Bool) : List UInt8 → Option (List NestedIE)
  | [] => some []
  | b :: bs =>
    match _hdec : decodeIE (b :: bs) with
    | none => none
    | some (ie, rest) =>
      if isGrouped ie.kind then
        match decodeNestedIEs isGrouped ie.content, decodeNestedIEs isGrouped rest with
        | some children, some tail => some (.group ie.kind ie.enterprise children :: tail)
        | _, _ => none
      else
        (decodeNestedIEs isGrouped rest).map (.leaf ie.kind ie.enterprise ie.content :: ·)
termination_by bs => bs.length
decreasing_by
  · exact decodeIE_content_length _hdec
  · exact (decodeIE_min_length _hdec).2
  · exact (decodeIE_min_length _hdec).2

/-- Decode one nested PFCP IE using `isGrouped` to decide when to recurse into
an IE's value field. -/
@[req "REQ-29244-7.2.3.3-001" "REQ-29244-7.2.3.3-002"]
def decodeNestedIE (isGrouped : Nat → Bool) (bs : List UInt8) :
    Option (NestedIE × List UInt8) :=
  match decodeIE bs with
  | none => none
  | some (ie, rest) =>
    if isGrouped ie.kind then
      (decodeNestedIEs isGrouped ie.content).map fun children =>
        (.group ie.kind ie.enterprise children, rest)
    else
      some (.leaf ie.kind ie.enterprise ie.content, rest)

private theorem NestedIE.encode_pos (ie : NestedIE) : 0 < ie.encode.length := by
  cases ie with
  | leaf k e content =>
    rw [NestedIE.encode, IE.encode_length]; omega
  | group k e children =>
    rw [NestedIE.encode, IE.encode_length]; omega

private theorem decodeNestedIEs_eq_step (isGrouped : Nat → Bool) {bs : List UInt8} (hne : bs ≠ []) :
    decodeNestedIEs isGrouped bs =
      match decodeIE bs with
      | none => none
      | some (ie, rest) =>
        if isGrouped ie.kind then
          match decodeNestedIEs isGrouped ie.content, decodeNestedIEs isGrouped rest with
          | some children, some tail => some (.group ie.kind ie.enterprise children :: tail)
          | _, _ => none
        else
          (decodeNestedIEs isGrouped rest).map (.leaf ie.kind ie.enterprise ie.content :: ·) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tl =>
    rw [decodeNestedIEs]
    cases decodeIE (b :: tl) <;> simp

private theorem decodeNestedIEs_encode_aux (isGrouped : Nat → Bool) :
    ∀ (n : Nat) (ies : List NestedIE), (NestedIE.encodeList ies).length ≤ n →
      (∀ c ∈ ies, c.wf isGrouped) →
      decodeNestedIEs isGrouped (NestedIE.encodeList ies) = some ies := by
  intro n
  induction n with
  | zero =>
    intro ies hle _
    cases ies with
    | nil => simp [NestedIE.encodeList, decodeNestedIEs]
    | cons ie tail =>
      have := ie.encode_pos
      have hlen_cons : (NestedIE.encodeList (ie :: tail)).length =
          ie.encode.length + (NestedIE.encodeList tail).length := by
        rw [NestedIE.encodeList, List.length_append]
      omega
  | succ n ih =>
    intro ies hle hw
    cases ies with
    | nil => simp [NestedIE.encodeList, decodeNestedIEs]
    | cons ie rest =>
      have hie := hw ie (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, c.wf isGrouped :=
        fun c hc => hw c (List.mem_cons_of_mem _ hc)
      have hlen_cons : (NestedIE.encodeList (ie :: rest)).length =
          ie.encode.length + (NestedIE.encodeList rest).length := by
        rw [NestedIE.encodeList, List.length_append]
      have hie_pos := ie.encode_pos
      have hrest_len : (NestedIE.encodeList rest).length ≤ n := by omega
      have htail := ih rest hrest_len hrest
      have hne : ie.encode ++ NestedIE.encodeList rest ≠ [] := by
        intro heq
        have hlen0 : (ie.encode ++ NestedIE.encodeList rest).length = 0 := by rw [heq]; rfl
        rw [List.length_append] at hlen0; omega
      rw [NestedIE.encodeList, decodeNestedIEs_eq_step isGrouped hne]
      cases ie with
      | leaf k e content =>
        simp only [NestedIE.wf] at hie
        obtain ⟨hng, hiewf⟩ := hie
        let raw : IE := { kind := k, content := content, enterprise := e }
        have hdec : decodeIE (raw.encode ++ NestedIE.encodeList rest) =
            some (raw, NestedIE.encodeList rest) :=
          decodeIE_encode raw (NestedIE.encodeList rest) hiewf
        simp only [NestedIE.encode]
        rw [show IE.encode { kind := k, content := content, enterprise := e } = raw.encode from rfl]
        rw [hdec]
        simp [raw, hng, htail]
      | group k e children =>
        simp only [NestedIE.wf] at hie
        obtain ⟨hg, hiewf, hch⟩ := hie
        let raw : IE := { kind := k, content := NestedIE.encodeList children, enterprise := e }
        have hch_len : (NestedIE.encodeList children).length ≤ n := by
          have hraw_len : (NestedIE.group k e children).encode.length = 4 + raw.bodyBytes.length :=
            raw.encode_length
          have hbody_len : (NestedIE.encodeList children).length ≤ raw.bodyBytes.length := by
            simp only [raw, IE.bodyBytes, List.length_append]; omega
          omega
        have hsub := ih children hch_len hch
        have hdec : decodeIE (raw.encode ++ NestedIE.encodeList rest) =
            some (raw, NestedIE.encodeList rest) :=
          decodeIE_encode raw (NestedIE.encodeList rest) hiewf
        simp only [NestedIE.encode]
        rw [show IE.encode { kind := k, content := NestedIE.encodeList children, enterprise := e } =
            raw.encode from rfl]
        rw [hdec]
        simp [raw, hg, hsub, htail]

/-- Round trip for decoding a list of well-formed nested IEs. -/
theorem decodeNestedIEs_encode (isGrouped : Nat → Bool) (ies : List NestedIE)
    (hw : ∀ c ∈ ies, c.wf isGrouped) :
    decodeNestedIEs isGrouped (NestedIE.encodeList ies) = some ies :=
  decodeNestedIEs_encode_aux isGrouped (NestedIE.encodeList ies).length ies (Nat.le_refl _) hw

/-- `collectByType` keeps exactly the IEs matching the requested type `t`. -/
@[req "REQ-29244-7.2.3.3-005"]
theorem collectByType_mem_iff (ies : List IE) (t : Nat) (ie : IE) :
    ie ∈ collectByType ies t ↔ ie ∈ ies ∧ ie.kind = t := by
  simp [collectByType]

/-- Round trip for decoding a single well-formed `NestedIE` (with arbitrarily
deep grouped IE nesting). -/
@[req "REQ-29244-7.2.3.3-001" "REQ-29244-7.2.3.3-002"]
theorem decodeNestedIE_encode (isGrouped : Nat → Bool) (ie : NestedIE) (rest : List UInt8)
    (hw : ie.wf isGrouped) :
    decodeNestedIE isGrouped (ie.encode ++ rest) = some (ie, rest) := by
  cases ie with
  | leaf k e content =>
    simp only [NestedIE.wf] at hw
    obtain ⟨hng, hiewf⟩ := hw
    rw [NestedIE.encode, decodeNestedIE, decodeIE_encode _ rest hiewf]
    simp [hng]
  | group k e children =>
    simp only [NestedIE.wf] at hw
    obtain ⟨hg, hiewf, hch⟩ := hw
    have hsub := decodeNestedIEs_encode isGrouped children hch
    rw [NestedIE.encode, decodeNestedIE, decodeIE_encode _ rest hiewf]
    simp [hg, hsub]

end FiveGLean.TS29244
