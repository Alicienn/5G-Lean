/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Coding

/-!
# TS 23.040: time stamps and validity period (clauses 9.2.3.11 to 9.2.3.13)

TP-SCTS and TP-DT are seven octets of swapped BCD digits: year, month, day, hour,
minute, second and time zone (in quarters of an hour, sign in bit 3 of the first
digit). TP-VP is relative (one octet), absolute (as a time stamp) or enhanced (seven
octets with a functionality indicator).
-/

namespace FiveGLean.TS23040

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Two-digit semi-octets -/

/-- A two-digit number in one octet: tens in bits 0 to 3, units in bits 4 to 7. -/
def bcd2 (n : Fin 100) : UInt8 := UInt8.ofNat (n.val / 10 + 16 * (n.val % 10))

/-- Reads a digit nibble; a non-integer value is taken as `0` (the octet itself is kept
as received by the caller). -/
@[req "REQ-23040-9.2.3.11-003"]
def lenientDigit (n : Fin 16) : Nat := if n.val < 10 then n.val else 0

/-- The number in a swapped BCD octet. -/
def bcd2Value (b : UInt8) : Fin 100 :=
  ⟨10 * lenientDigit (lo b) + lenientDigit (hi b), by
    have h : ∀ n : Fin 16, lenientDigit n < 10 := by decide
    have := h (lo b)
    have := h (hi b)
    omega⟩

theorem bcd2Value_bcd2 : ∀ n : Fin 100, bcd2Value (bcd2 n) = n := by decide

/-! ## Time stamp -/

/-- Offset between the local time and GMT, in quarters of an hour, `neg` for west. -/
structure TimeZone where
  neg : Bool
  quarters : Fin 80
  deriving DecidableEq, Repr

/-- The time zone octet: tens of quarters in bits 0 to 2, sign in bit 3, units in bits
4 to 7. -/
def tzOctet (z : TimeZone) : UInt8 :=
  UInt8.ofNat (z.quarters.val / 10 + (if z.neg then 8 else 0) + 16 * (z.quarters.val % 10))

/-- The time zone of an octet; non-integer digits are taken as `0`. -/
def tzValue (b : UInt8) : TimeZone :=
  ⟨8 ≤ (lo b).val, ⟨10 * ((lo b).val % 8) + lenientDigit (hi b), by
    have h : ∀ n : Fin 16, lenientDigit n < 10 := by decide
    have := h (hi b)
    omega⟩⟩

theorem tzValue_tzOctet (z : TimeZone) : tzValue (tzOctet z) = z := by
  obtain ⟨n, q⟩ := z
  revert n q
  decide

/-- A time stamp: time local to the sending entity and its offset to GMT. -/
structure Timestamp where
  year : Fin 100
  month : Fin 100
  day : Fin 100
  hour : Fin 100
  minute : Fin 100
  second : Fin 100
  zone : TimeZone
  deriving DecidableEq, Repr

namespace Timestamp

/-- The seven octets of a time stamp. -/
def encode (t : Timestamp) : Bytes :=
  [bcd2 t.year, bcd2 t.month, bcd2 t.day, bcd2 t.hour, bcd2 t.minute, bcd2 t.second,
    tzOctet t.zone]

/-- Reads a time stamp from its seven octets. -/
def decode : Decoder Timestamp := do
  let a ← Decoder.byte
  let b ← Decoder.byte
  let c ← Decoder.byte
  let d ← Decoder.byte
  let e ← Decoder.byte
  let f ← Decoder.byte
  let g ← Decoder.byte
  return ⟨bcd2Value a, bcd2Value b, bcd2Value c, bcd2Value d, bcd2Value e, bcd2Value f,
    tzValue g⟩

@[simp] theorem length_encode (t : Timestamp) : t.encode.length = 7 := rfl

theorem decode_encode (t : Timestamp) (rest : Bytes) :
    decode (t.encode ++ rest) = .ok (t, rest) := by
  unfold encode decode
  simp only [List.cons_append, List.nil_append]
  iterate 7 rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [bcd2Value_bcd2, tzValue_tzOctet, Decoder.pure_apply]

/-- Days since the start of year 0 of a calendar of 31-day months, used only to order
time stamps of one century. -/
def ordinal (t : Timestamp) : Int :=
  let days : Int := 372 * t.year.val + 31 * t.month.val + t.day.val
  let secs : Int := 3600 * t.hour.val + 60 * t.minute.val + t.second.val
  let zone : Int := (if t.zone.neg then -1 else 1) * 900 * t.zone.quarters.val
  86400 * days + secs - zone

/-- The local time of the sending entity may be shown in the local time of the mobile:
the instant is unchanged, only the offset and the hour shown move. -/
@[req "REQ-23040-9.2.3.11-001"]
def shownInstant (t : Timestamp) (mobileZone : Option TimeZone) : Int × TimeZone :=
  (t.ordinal, mobileZone.getD t.zone)

/-- A message is stored with the times it was received with. -/
@[req "REQ-23040-9.2.3.11-002"]
def storedTime (received : Bytes) : Bytes := received

end Timestamp

/-- The instant TP-DT refers to (clause 9.2.3.13): completion of the transaction, the
last attempt while the service centre still tries, and the last attempt or the disposal
when it gave up. -/
inductive Outcome where
  | completed (at_ : Nat)
  | stillTrying (lastAttempt : Nat)
  | givenUp (lastAttempt disposed : Nat) (chooseDisposal : Bool)
  deriving Repr, DecidableEq

/-- The discharge time of an outcome. -/
@[req "REQ-23040-9.2.3.13-001" "REQ-23040-9.2.3.13-002" "REQ-23040-9.2.3.13-003"]
def dischargeTime : Outcome → Nat
  | .completed t => t
  | .stillTrying t => t
  | .givenUp l d c => if c then d else l

theorem dischargeTime_givenUp (l d : Nat) (c : Bool) :
    dischargeTime (.givenUp l d c) = l ∨ dischargeTime (.givenUp l d c) = d := by
  cases c <;> simp [dischargeTime]

/-! ## Validity period -/

/-- Duration in minutes of a relative TP-VP (table of clause 9.2.3.12.1). -/
def relativeMinutes (v : UInt8) : Nat :=
  let n := v.toNat
  if n ≤ 143 then (n + 1) * 5
  else if n ≤ 167 then 720 + (n - 143) * 30
  else if n ≤ 196 then (n - 166) * 1440
  else (n - 192) * 10080

/-- The relative validity period grows strictly with TP-VP, from 5 minutes to 63
weeks. -/
theorem relativeMinutes_strictMono :
    ∀ a b : Fin 256, a < b → relativeMinutes (UInt8.ofNat a.val) < relativeMinutes (UInt8.ofNat b.val) := by
  decide +kernel

theorem relativeMinutes_bounds :
    relativeMinutes 0 = 5 ∧ relativeMinutes 143 = 720 ∧ relativeMinutes 167 = 1440 ∧
      relativeMinutes 196 = 43200 ∧ relativeMinutes 255 = 635040 := by decide

/-- The value of an enhanced validity period (functionality indicator bits 2 to 0). -/
inductive EnhValue where
  | none
  | relative (vp : UInt8)
  | seconds (s : UInt8)
  | clock (hours minutes seconds : Fin 100)
  deriving DecidableEq, Repr

namespace EnhValue

/-- Format number of the value. -/
def format : EnhValue → Nat
  | .none => 0
  | .relative _ => 1
  | .seconds _ => 2
  | .clock .. => 3

/-- The octets that follow the functionality indicator. -/
def octets : EnhValue → Bytes
  | .none => []
  | .relative v => [v]
  | .seconds s => [s]
  | .clock h m s => [bcd2 h, bcd2 m, bcd2 s]

theorem length_octets_le (v : EnhValue) : v.octets.length ≤ 3 := by
  cases v <;> simp [octets]

/-- A relative validity period of zero seconds is undefined and reserved. -/
def wf : EnhValue → Prop
  | .seconds s => s ≠ 0
  | _ => True

instance (v : EnhValue) : Decidable v.wf := by
  cases v <;> simp only [wf] <;> infer_instance

end EnhValue

/-- An enhanced validity period: single-shot flag, the extension octets of the
functionality indicator and the value. -/
structure Enhanced where
  singleShot : Bool
  extensions : List UInt8
  value : EnhValue
  deriving DecidableEq, Repr

namespace Enhanced

/-- Extension octets carry the extension bit on all but the last one. -/
def extensionsWf (l : List UInt8) : Prop :=
  match l.reverse with
  | [] => True
  | last :: before => last.toNat < 128 ∧ ∀ b ∈ before, 128 ≤ b.toNat

/-- The functionality indicator octet. -/
def indicator (e : Enhanced) : UInt8 :=
  UInt8.ofNat ((if e.extensions = [] then 0 else 128) + (if e.singleShot then 64 else 0)
    + e.value.format)

/-- Octets before the padding. -/
def body (e : Enhanced) : Bytes := e.indicator :: (e.extensions ++ e.value.octets)

/-- A well-formed enhanced period fits in seven octets. -/
def wf (e : Enhanced) : Prop := e.value.wf ∧ extensionsWf e.extensions ∧ e.body.length ≤ 7

/-- The seven octets: all present although they may not all be used, the unused ones
zero, and each extension octet right after the octet it extends. -/
@[req "REQ-23040-9.2.3.12.3-001" "REQ-23040-9.2.3.12.3-002"]
def encode (e : Enhanced) : Bytes := e.body ++ List.replicate (7 - e.body.length) 0

theorem length_encode {e : Enhanced} (h : e.wf) : e.encode.length = 7 := by
  have h7 := h.2.2
  simp only [encode, List.length_append, List.length_replicate]
  omega

/-- Splits the leading extension octets off. -/
def splitExtensions : Bytes → List UInt8 × Bytes
  | [] => ([], [])
  | b :: bs =>
    if 128 ≤ b.toNat then
      let r := splitExtensions bs
      (b :: r.1, r.2)
    else ([b], bs)

/-- Reads the value of a format, `none` when the format is reserved. -/
def valueOf (format : Nat) (bs : Bytes) : Option EnhValue :=
  match format, bs with
  | 0, _ => some .none
  | 1, v :: _ => some (.relative v)
  | 2, s :: _ => if s = 0 then Option.none else some (.seconds s)
  | 3, h :: m :: s :: _ => some (.clock (bcd2Value h) (bcd2Value m) (bcd2Value s))
  | _, _ => Option.none

/-- Decodes the seven octets; a reserved or unsupported value is an error, which the
service centre answers with `TP-VP not supported`. -/
@[req "REQ-23040-9.2.3.12.3-004"]
def decode7 (bs : Bytes) : Option Enhanced :=
  match bs with
  | [] => Option.none
  | fi :: rest =>
    if fi.toNat / 8 % 8 ≠ 0 then Option.none
    else
      let single := fi.toNat / 64 % 2 == 1
      let ext := if 128 ≤ fi.toNat then splitExtensions rest else ([], rest)
      (valueOf (fi.toNat % 8) ext.2).map fun v => ⟨single, ext.1, v⟩

theorem splitExtensions_append {l tail : Bytes} (h : extensionsWf l) (hl : l ≠ []) :
    splitExtensions (l ++ tail) = (l, tail) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b bs ih =>
    unfold extensionsWf at h
    cases hb : bs with
    | nil =>
      subst hb
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at h
      have : ¬ 128 ≤ b.toNat := by omega
      simp [splitExtensions, this]
    | cons c cs =>
      subst hb
      cases hr : (c :: cs).reverse with
      | nil => simp at hr
      | cons last before =>
        rw [List.reverse_cons, hr, List.cons_append] at h
        obtain ⟨h1, h2⟩ := h
        have hb : 128 ≤ b.toNat := h2 b (by simp)
        have hw : extensionsWf (c :: cs) := by
          unfold extensionsWf
          rw [hr]
          exact ⟨h1, fun x hx => h2 x (by simp [hx])⟩
        have := ih hw (by simp)
        rw [List.cons_append, splitExtensions]
        simp only [ite_eq_left hb, this]

theorem valueOf_octets {v : EnhValue} (h : v.wf) (pad : Bytes) :
    valueOf v.format (v.octets ++ pad) = some v := by
  cases v with
  | none => rfl
  | relative v => rfl
  | seconds s =>
    have : s ≠ 0 := h
    simp [EnhValue.format, EnhValue.octets, valueOf, this]
  | clock a b c => simp [EnhValue.format, EnhValue.octets, valueOf, bcd2Value_bcd2]

/-- Round trip of the enhanced validity period. -/
theorem decode7_encode {e : Enhanced} (h : e.wf) : decode7 e.encode = some e := by
  obtain ⟨hv, hx, h7⟩ := h
  have hf : e.value.format < 4 := by cases e.value <;> simp [EnhValue.format]
  have htn : e.indicator.toNat =
      (if e.extensions = [] then 0 else 128) + (if e.singleShot then 64 else 0)
        + e.value.format := by
    simp only [indicator, UInt8.toNat_ofNat']
    split <;> split <;> omega
  have h38 : e.indicator.toNat / 8 % 8 = 0 := by
    rw [htn]; split <;> split <;> omega
  have hs : (e.indicator.toNat / 64 % 2 == 1) = e.singleShot := by
    rw [htn]
    cases e.singleShot <;> simp <;> split <;> omega
  have hfm : e.indicator.toNat % 8 = e.value.format := by
    rw [htn]; split <;> split <;> omega
  have h128 : (128 ≤ e.indicator.toNat) ↔ e.extensions ≠ [] := by
    rw [htn]
    by_cases he : e.extensions = []
    · simp only [he, ite_true, ne_eq, not_true, iff_false]
      split <;> omega
    · simp only [he, ite_false, ne_eq, not_false_eq_true, iff_true]
      split <;> omega
  unfold encode body
  simp only [List.cons_append, List.append_assoc, decode7, h38, ne_eq, not_true,
    ite_false, hs, hfm]
  by_cases he : e.extensions = []
  · have : ¬ 128 ≤ e.indicator.toNat := fun h => h128.1 h he
    simp only [ite_eq_right this, he, List.nil_append, valueOf_octets hv, Option.map_some]
    rw [← he]
  · have := h128.2 he
    simp only [ite_eq_left this, splitExtensions_append hx he, valueOf_octets hv,
      Option.map_some]

/-- The single-shot flag keeps the validity period applicable to the single shot
message. -/
@[req "REQ-23040-9.2.3.12.3-003"]
def lifetimeSeconds (e : Enhanced) : Option Nat :=
  match e.value with
  | .none => Option.none
  | .relative v => some (60 * relativeMinutes v)
  | .seconds s => some s.toNat
  | .clock h m s => some (3600 * h.val + 60 * m.val + s.val)

end Enhanced

/-- TP-VP together with the format announced by TP-VPF. -/
inductive ValidityPeriod where
  | absent
  | relative (vp : UInt8)
  | enhanced (e : Enhanced)
  | absolute (t : Timestamp)
  deriving DecidableEq, Repr

namespace ValidityPeriod

/-- The TP-VPF value, bits 4 and 3 of the first octet. -/
def vpf : ValidityPeriod → Nat
  | .absent => 0
  | .enhanced _ => 1
  | .relative _ => 2
  | .absolute _ => 3

def octets : ValidityPeriod → Bytes
  | .absent => []
  | .relative v => [v]
  | .enhanced e => e.encode
  | .absolute t => t.encode

def wf : ValidityPeriod → Prop
  | .enhanced e => e.wf
  | _ => True

/-- Reads TP-VP in the format given by TP-VPF. -/
def decode (vpf : Nat) : Decoder ValidityPeriod :=
  match vpf with
  | 0 => pure .absent
  | 2 => do
    let v ← Decoder.byte
    return .relative v
  | 1 => do
    let bs ← Decoder.take 7
    match Enhanced.decode7 bs with
    | some e => return .enhanced e
    | Option.none => Decoder.fail (.invalid "TP-VP not supported")
  | _ => do
    let t ← Timestamp.decode
    return .absolute t

theorem vpf_lt (v : ValidityPeriod) : v.vpf < 4 := by cases v <;> simp [vpf]

theorem decode_octets {v : ValidityPeriod} (h : v.wf) (rest : Bytes) :
    decode v.vpf (v.octets ++ rest) = .ok (v, rest) := by
  cases v with
  | absent => rfl
  | relative v => rfl
  | enhanced e =>
    have he : e.wf := h
    simp only [vpf, octets, decode]
    rw [Decoder.bind_ok (Decoder.take_append_of_length (Enhanced.length_encode he) rest),
      Enhanced.decode7_encode he]
    rfl
  | absolute t =>
    simp only [vpf, octets, decode]
    rw [Decoder.bind_ok (Timestamp.decode_encode t rest)]
    rfl

end ValidityPeriod

end FiveGLean.TS23040
