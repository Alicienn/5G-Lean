/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes
import FiveGLean.TS24501.IE.Common2A

/-!
# TS 24.501 clause 9.11.2: typed information elements (part B)

* 9.11.2.10 Service-level-AA container: a sequence of service-level-AA parameters,
  each a type-tagged value part of another IE of this clause.

Parameter formats (table 9.11.2.10.1 and figures 9.11.2.10.3 to 9.11.2.10.6): IEI 10
device ID, 20 server address, 30 response, 40 payload type (always followed by 70
payload) and 50 service status are type 4 (IEI, one length octet, value); 70 payload is
type 6 (IEI, two length octets, value); `A-` pending indication is type 1 (IEI in the
high nibble, value in the low nibble).
-/

namespace FiveGLean.TS24501.IE.Common2

open FiveGLean.Core FiveGLean.Core.Bytes

/-- A service-level-AA parameter of the container contents. The payload type and its
payload form one parameter group (note of table 9.11.2.10.1, figure 9.11.2.10.5). -/
inductive AAParam where
  | deviceId (d : ServiceLevelDeviceId)
  | serverAddress (a : ServerAddress)
  | response (r : ServiceLevelAAResponse)
  | payload (t : PayloadType) (p : ServiceLevelAAPayload)
  | pending (p : ServiceLevelAAPendingIndication)
  | status (s : ServiceLevelAAServiceStatus)
  deriving Repr, DecidableEq

namespace AAParam

def WellFormed : AAParam → Prop
  | deviceId d => d.WellFormed
  | serverAddress a => a.WellFormed ∧ a.ignoreSpare = some a
  | response _ => True
  | payload t p => t.WellFormed ∧ t.ignoreSpare = some t ∧ p.WellFormed
  | pending _ => True
  | status _ => True

/-- One-octet length indicator followed by the value. -/
def lv1 (v : Bytes) : Bytes := octet v.length :: v

/-- Two-octet length indicator followed by the value. -/
def lv2 (v : Bytes) : Bytes := octet (v.length / 256) :: octet (v.length % 256) :: v

def encode : AAParam → Bytes
  | deviceId d => 0x10 :: lv1 d.encode
  | serverAddress a => 0x20 :: lv1 a.encode
  | response r => 0x30 :: lv1 r.encode
  | payload t p => (0x40 :: lv1 t.encode) ++ (0x70 :: lv2 p.encode)
  | pending p => [octet (0xA0 + p.toNibble.val)]
  | status s => 0x50 :: lv1 s.encode

/-- Splits a one-octet length indicator and the value it covers from the rest. -/
def splitLv1 : Bytes → Option (Bytes × Bytes)
  | l :: r => if l.toNat ≤ r.length then some (r.take l.toNat, r.drop l.toNat) else none
  | [] => none

/-- Splits a two-octet length indicator and the value it covers from the rest. -/
def splitLv2 : Bytes → Option (Bytes × Bytes)
  | h :: l :: r =>
    let n := h.toNat * 256 + l.toNat
    if n ≤ r.length then some (r.take n, r.drop n) else none
  | _ => none

theorem splitLv1_lv1 (v rest : Bytes) (h : v.length < 256) :
    splitLv1 (lv1 v ++ rest) = some (v, rest) := by
  simp [lv1, splitLv1, toNat_octet h]

theorem splitLv2_lv2 (v rest : Bytes) (h : v.length < 65536) :
    splitLv2 (lv2 v ++ rest) = some (v, rest) := by
  have h1 : v.length / 256 < 256 := by omega
  have h2 : v.length % 256 < 256 := by omega
  have e : v.length / 256 * 256 + v.length % 256 = v.length := by omega
  simp [lv2, splitLv2, toNat_octet h1, toNat_octet h2, e]

/-- Parses one parameter. `some (none, rest)`: a parameter with an unknown IEI, a server
address with a spare type or a payload type with a spare value (with its payload), to be
ignored (REQ-24501-9.11.2.10-002, 9.11.2.12-001, 9.11.2.15-001). The format of an unknown IEI is not known: an IEI
with bit 8 set is skipped as a one-octet type 1 or 2 element, any other as a type 4
element (see the ambiguity notes). `none`: malformed. -/
@[req "REQ-24501-9.11.2.10-002"]
def parse : Bytes → Option (Option AAParam × Bytes)
  | [] => none
  | i :: r =>
    if i = 0x10 then
      (splitLv1 r).bind fun (v, rest) =>
        (ServiceLevelDeviceId.decode v).map fun d => (some (deviceId d), rest)
    else if i = 0x20 then
      (splitLv1 r).bind fun (v, rest) =>
        (ServerAddress.decodeIgnoring v).map fun a => ((a.map serverAddress), rest)
    else if i = 0x30 then
      (splitLv1 r).bind fun (v, rest) =>
        (ServiceLevelAAResponse.decode v).map fun x => (some (response x), rest)
    else if i = 0x50 then
      (splitLv1 r).bind fun (v, rest) =>
        (ServiceLevelAAServiceStatus.decode v).map fun x => (some (status x), rest)
    else if i = 0x40 then
      (splitLv1 r).bind fun (v, rest) =>
        (PayloadType.decodeIgnoring v).bind fun t =>
          match t, rest with
          | some t, 0x70 :: rest' =>
            (splitLv2 rest').bind fun (pv, rest'') =>
              (ServiceLevelAAPayload.decode pv).map fun p => (some (payload t p), rest'')
          | some _, _ => none
          -- a spare payload type is ignored together with the payload that follows it
          | none, 0x70 :: rest' => (splitLv2 rest').map fun (_, rest'') => (none, rest'')
          | none, _ => some (none, rest)
    else if i = 0x70 then none
    else if i.toNat / 16 = 0xA then
      some (some (pending (ServiceLevelAAPendingIndication.ofNibble (lo i))), r)
    else if 0x80 ≤ i.toNat then some (none, r)
    else (splitLv1 r).map fun (_, rest) => (none, rest)

theorem parse_pending (i : UInt8) (rest : Bytes) (hi : i.toNat / 16 = 0xA) :
    parse (i :: rest) =
      some (some (pending (ServiceLevelAAPendingIndication.ofNibble (lo i))), rest) := by
  have hne : ∀ c : UInt8, c.toNat < 160 → i ≠ c := by
    intro c hc h; subst h; omega
  simp [parse, hne 0x10 (by decide), hne 0x20 (by decide), hne 0x30 (by decide),
    hne 0x50 (by decide), hne 0x40 (by decide), hne 0x70 (by decide), hi]

theorem parse_encode (p : AAParam) (rest : Bytes) (h : p.WellFormed) :
    parse (p.encode ++ rest) = some (some p, rest) := by
  cases p with
  | deviceId d =>
    obtain ⟨h1, h2⟩ := h
    have : d.encode.length < 256 := by simp [ServiceLevelDeviceId.encode]; omega
    simp [encode, parse, splitLv1_lv1 _ _ this, ServiceLevelDeviceId.decode_encode d ⟨h1, h2⟩]
  | serverAddress a =>
    have h1 : a.WellFormed ∧ a.ignoreSpare = some a := h
    have h2 : a.encode.length < 256 := by
      have h' := h1.1
      clear h h1
      cases a <;> simp_all [ServerAddress.WellFormed, ServerAddress.encode] <;> omega
    simp [encode, parse, splitLv1_lv1 _ _ h2, ServerAddress.decodeIgnoring_encode a h1.1, h1.2]
  | response r =>
    simp [encode, parse, splitLv1_lv1 _ _ (show r.encode.length < 256 by simp [ServiceLevelAAResponse.encode]),
      ServiceLevelAAResponse.decode_encode]
  | status s =>
    simp [encode, parse, splitLv1_lv1 _ _ (show s.encode.length < 256 by simp [ServiceLevelAAServiceStatus.encode]),
      ServiceLevelAAServiceStatus.decode_encode]
  | payload t p =>
    obtain ⟨ht, hs, hp1, hp2⟩ := h
    have h1 : t.encode.length < 256 := by cases t <;> simp [PayloadType.encode]
    have h2 : p.encode.length < 65536 := by simp [ServiceLevelAAPayload.encode]; omega
    simp [encode, parse, List.append_assoc, splitLv1_lv1 _ _ h1, splitLv2_lv2 _ _ h2,
      PayloadType.decodeIgnoring_encode t ht, hs, ServiceLevelAAPayload.decode_encode p ⟨hp1, hp2⟩]
  | pending p =>
    obtain ⟨b⟩ := p
    cases b
    · have := parse_pending (octet 160) rest (by decide)
      rw [show encode (pending ⟨false⟩) = [octet 160] from rfl,
        show ServiceLevelAAPendingIndication.ofNibble (lo (octet 160)) = ⟨false⟩ by decide] at *
      simpa using this
    · have := parse_pending (octet 161) rest (by decide)
      rw [show encode (pending ⟨true⟩) = [octet 161] from rfl,
        show ServiceLevelAAPendingIndication.ofNibble (lo (octet 161)) = ⟨true⟩ by decide] at *
      simpa using this

end AAParam

/-! ## Service-level-AA container (9.11.2.10) -/

/-- Value part of the Service-level-AA container: the container contents, octets 4 to n,
as a list of parameters. -/
structure ServiceLevelAAContainer where
  params : List AAParam
  deriving Repr, DecidableEq

namespace ServiceLevelAAContainer

def encodeParams : List AAParam → Bytes
  | [] => []
  | p :: ps => p.encode ++ encodeParams ps

/-- The contents have 1 to 65535 octets ("minimum length of 4 octets and a maximum length
of 65538 octets" of the whole IE, "max value of 65535 octets" of the contents), and every
parameter is well formed. -/
def WellFormed (c : ServiceLevelAAContainer) : Prop :=
  (∀ p ∈ c.params, p.WellFormed) ∧
    1 ≤ (encodeParams c.params).length ∧ (encodeParams c.params).length ≤ 65535

/-- Every parameter consumes at least one octet, so the number of octets is enough fuel. -/
def decodeAux : Nat → Bytes → Option (List AAParam)
  | _, [] => some []
  | 0, _ => none
  | n + 1, b => do
    let (o, rest) ← AAParam.parse b
    let l ← decodeAux n rest
    pure (o.toList ++ l)

/-- Parameters with an unknown IEI are dropped, see `AAParam.parse`. -/
def decode (b : Bytes) : Option ServiceLevelAAContainer :=
  (decodeBounded 1 65535 b).bind fun b => (decodeAux b.length b).map (⟨·⟩)

def encode (c : ServiceLevelAAContainer) : Bytes := encodeParams c.params

theorem length_encode_pos (p : AAParam) : 1 ≤ p.encode.length := by
  cases p <;> simp [AAParam.encode, AAParam.lv1, AAParam.lv2]

theorem length_le_encodeParams (ps : List AAParam) : ps.length ≤ (encodeParams ps).length := by
  induction ps with
  | nil => simp [encodeParams]
  | cons p ps ih =>
    have := length_encode_pos p
    simp [encodeParams]; omega

theorem decodeAux_encodeParams (ps : List AAParam) (hw : ∀ p ∈ ps, p.WellFormed) :
    ∀ n, ps.length ≤ n → decodeAux n (encodeParams ps) = some ps := by
  induction ps with
  | nil => intro n _; cases n <;> rfl
  | cons p ps ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hp := hw p (by simp)
    have hne : p.encode ++ encodeParams ps ≠ [] := by
      intro h; have := length_encode_pos p; simp_all
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    have key := AAParam.parse_encode p (encodeParams ps) hp
    have ih' := ih (fun q hq => hw q (by simp [hq])) m (by simp at hn; omega)
    simp only [encodeParams]
    rw [hx] at key ⊢
    simp only [decodeAux, key]
    simp [ih']

theorem decode_encode (c : ServiceLevelAAContainer) (h : c.WellFormed) :
    decode c.encode = some c := by
  obtain ⟨ps⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  have hb : decodeBounded 1 65535 (encodeParams ps) = some (encodeParams ps) :=
    decodeBounded_of ⟨h2, h3⟩
  simp only [encode, decode]
  rw [hb]
  simp only [Option.bind_some]
  rw [decodeAux_encodeParams ps h1 _ ?_]
  · rfl
  · exact length_le_encodeParams ps

/-- Response "successful" (octet 0x01) followed by a pending indication (IEI `A1`). -/
example : encode ⟨[.response ⟨.successful, .noInformation⟩, .pending ⟨true⟩]⟩ =
    [0x30, 0x01, 0x01, 0xA1] := by decide

example : decode [0x30, 0x01, 0x01, 0xA1] =
    some ⟨[.response ⟨.successful, .noInformation⟩, .pending ⟨true⟩]⟩ := by decide

/-- A parameter with an unknown IEI (here `60`, type 4 format assumed) is ignored. -/
example : decode [0x60, 0x02, 0xAA, 0xBB, 0x50, 0x01, 0x01] =
    some ⟨[.status ⟨true⟩]⟩ := by decide

/-- A server address with a spare type, and a spare payload type with its payload, are
ignored. -/
example : decode [0x20, 0x01, 0x09, 0x50, 0x01, 0x01] = some ⟨[.status ⟨true⟩]⟩ := by decide
example : decode [0x40, 0x01, 0x7F, 0x70, 0x00, 0x01, 0xAB, 0x50, 0x01, 0x01] =
    some ⟨[.status ⟨true⟩]⟩ := by decide

/-- A payload type is always followed by its payload. -/
example : decode [0x40, 0x01, 0x01] = none := by decide
example : encode ⟨[.payload .uuaa ⟨[0xAB]⟩]⟩ = [0x40, 0x01, 0x01, 0x70, 0x00, 0x01, 0xAB] := by
  decide

end ServiceLevelAAContainer

end FiveGLean.TS24501.IE.Common2

-- waived: REQ-24501-9.11.2.10-001 the error handling of clauses 7.6.1, 7.6.3 and 7.7.1
-- applies to the parameters; it is a procedure of the receiving entity, not a coding rule.
-- Ambiguities: the bit order of the SLAR and C2AR value pairs of 9.11.2.14 (the table
-- heads the columns "1 2" and "3 4"; rows read as binary values, see `ServiceLevelAAResponse`); the format (type 1, 4 or 6) of an unknown IEI cannot be known, so the
-- decoder assumes type 1/2 (one octet) when bit 8 is set and type 4 otherwise; the IEI
-- of the service-level-AA payload (70) is assumed to be a type 6 element (two-octet
-- length) although the table does not state it; the IEI of the pending indication is
-- written "A-" and is read as `A` in bits 8 to 5.

