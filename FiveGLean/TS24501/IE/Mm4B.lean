/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm4A

/-!
# TS 24.501 clauses 9.11.3.100 to 9.11.3.112: typed information elements

Value parts (no IEI, no length indicator; half octet for type 1 IEs) of

* 9.11.3.100 S-NSSAI location validity information
* 9.11.3.101 S-NSSAI time validity information
* 9.11.3.102 Non-3GPP path switching information
* 9.11.3.103 Partial NSSAI
* 9.11.3.104 AUN3 indication
* 9.11.3.105 Feature authorization indication
* 9.11.3.106 Payload container information (half octet)
* 9.11.3.107 AUN3 device security key
* 9.11.3.108 On-demand NSSAI
* 9.11.3.109 Extended 5GMM cause
* 9.11.3.110 Extended EMM cause (defined in TS 24.301 only)
* 9.11.3.111 LP-WUSPS assistance information
* 9.11.3.112 LP-WUS status (half octet)

The framing helpers (`encLV`, `parseAll`, ...) come from `Mm4A`.
-/

namespace FiveGLean.TS24501.IE.Mm4

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE

/-! ## Helpers -/

theorem toNat_octet_mod (n : Nat) : (octet n).toNat = n % 256 := by
  simp [octet]

theorem pow2_36 : (2 : Nat) ^ 36 * 16 = 256 ^ 5 := by decide

theorem pow2_64 : (2 : Nat) ^ 64 = 256 ^ 8 := by decide

/-- A big-endian integer of `k` octets (`beEncode`/`beDecode` of `Core.Bytes`). -/
theorem beDecode_beEncode_of_lt (k n : Nat) (h : n < 256 ^ k) :
    beDecode (beEncode k n) = n := by
  rw [beDecode_beEncode, Nat.mod_eq_of_lt h]

theorem flatMap_length_const {α : Type} (f : α → Bytes) (k : Nat) (xs : List α)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rw [Nat.mul_add, Nat.mul_one]; omega

/-! ## S-NSSAI location validity information (9.11.3.100), type 6, 17 to 38611 octets -/

/-- NR CGI (figure 9.11.3.100.4): 36-bit NR Cell ID in bits 8 to 5 of octet e+7 and
the octets before, then the PLMN identity in the coding of 24.008 figure 10.5.154. -/
structure NrCgi where
  cellId : Nat
  plmn : Plmn
  deriving Repr, DecidableEq

namespace NrCgi

/-- The NR Cell ID has 36 bits. -/
def WF (c : NrCgi) : Prop := c.cellId < 2 ^ 36

/-- Bits 1 to 4 of the last octet of the NR Cell ID are spare and coded as zero;
MCC/MNC use the coding of `Plmn` (BCD, `1111` for an absent third MNC digit). -/
@[req "REQ-24501-9.11.3.100-001"]
def encode (c : NrCgi) : Bytes := beEncode 5 (c.cellId * 16) ++ c.plmn.encode

/-- The spare bits are ignored. -/
def decode (bs : Bytes) : Option NrCgi :=
  if bs.length = 8 then
    (Plmn.decode (bs.drop 5)).map fun p => ⟨beDecode (bs.take 5) / 16, p⟩
  else none

theorem length_encode (c : NrCgi) : c.encode.length = 8 := by
  simp [encode, Plmn.encode]

/-- PLMN of an NR CGI: "BCD coding shall be used. The MNC shall consist of 2 or 3 digits"; a
two-digit MNC leaves "1111" in bits 5 to 8 of the second PLMN octet. -/
@[req "REQ-24501-9.11.3.100-002" "REQ-24501-9.11.3.100-003" "REQ-24501-9.11.3.100-004"]
theorem encode_two_digit_mnc (c : NrCgi) (h : c.plmn.mnc3 = none) :
    c.encode.drop 5 =
      [ofNibbles (digitNibble c.plmn.mcc2) (digitNibble c.plmn.mcc1),
       ofNibbles filler (digitNibble c.plmn.mcc3),
       ofNibbles (digitNibble c.plmn.mnc2) (digitNibble c.plmn.mnc1)] := by
  rw [encode, List.drop_left' (length_beEncode _ _)]
  simp [Plmn.encode, h]

theorem decode_encode (c : NrCgi) (h : c.WF) : decode c.encode = some c := by
  obtain ⟨n, p⟩ := c
  have hn : n < 2 ^ 36 := h
  have hlt : n * 16 < 256 ^ 5 := by have := pow2_36; omega
  have hl : (beEncode 5 (n * 16)).length = 5 := length_beEncode _ _
  have e1 : (beEncode 5 (n * 16) ++ p.encode).take 5 = beEncode 5 (n * 16) :=
    List.take_left' hl
  have e2 : (beEncode 5 (n * 16) ++ p.encode).drop 5 = p.encode := List.drop_left' hl
  have e3 : (beEncode 5 (n * 16) ++ p.encode).length = 8 := by simp [Plmn.encode]
  simp only [decode, encode, e1, e2, e3, ite_true, Plmn.decode_encode,
    beDecode_beEncode_of_lt _ _ hlt]
  simp

end NrCgi

/-- Per-S-NSSAI location validity information (figure 9.11.3.100.2): the S-NSSAI
(length and value of 9.11.2.8) and the NS-AoS, a two-octet number of NR CGIs and
that many NR CGIs. -/
structure LocationEntry where
  snssai : SNssai
  cgis : List NrCgi
  deriving Repr, DecidableEq

namespace LocationEntry

/-- At least one NR CGI; at most 300 in this version of the specification (NOTE). -/
def WF (e : LocationEntry) : Prop :=
  1 ≤ e.cgis.length ∧ e.cgis.length ≤ 300 ∧ ∀ c ∈ e.cgis, c.WF

def body (e : LocationEntry) : Bytes :=
  encLV e.snssai.encode ++ [octet (e.cgis.length / 256), octet e.cgis.length] ++
    e.cgis.flatMap NrCgi.encode

/-- Two-octet length, then the body. -/
def ser (e : LocationEntry) : Bytes := encLVE e.body

def parseBody (bs : Bytes) : Option LocationEntry := do
  let (s, r1) ← parseLV SNssai.decode bs
  match r1 with
  | a :: b :: r2 =>
    let n := a.toNat * 256 + b.toNat
    if 1 ≤ n ∧ n ≤ 300 then do
      let cs ← parseAll (parseFixed 8 NrCgi.decode) r2
      if cs.length = n then some ⟨s, cs⟩ else none
    else none
  | _ => none

def parse : Parser LocationEntry := parseLVE parseBody

theorem length_body_lt (e : LocationEntry) (h : e.WF) : e.body.length < 65536 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs := length_snssai_encode_lt e.snssai
  have hc := flatMap_length_const NrCgi.encode 8 e.cgis (fun c _ => NrCgi.length_encode c)
  simp only [body, List.length_append, encLV, List.length_cons, List.length_nil, hc]
  omega

theorem parseBody_body (e : LocationEntry) (h : e.WF) : parseBody e.body = some e := by
  obtain ⟨s, cs⟩ := e
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hne : ∀ c : NrCgi, c.WF → NrCgi.encode c ≠ [] := by
    intro c _ hc; have := NrCgi.length_encode c; rw [hc] at this; simp at this
  have hp : ∀ c : NrCgi, c.WF → ∀ r, parseFixed 8 NrCgi.decode (NrCgi.encode c ++ r) =
      some (c, r) := fun c hc r =>
    parseFixed_enc 8 _ c _ (NrCgi.length_encode c) (NrCgi.decode_encode c hc) r
  have hall := parseAll_flatMap (parseFixed 8 NrCgi.decode) NrCgi.encode NrCgi.WF hne hp cs h3
  have e1 : (octet (cs.length / 256)).toNat = cs.length / 256 := toNat_octet (by omega)
  have e2 : (octet cs.length).toNat = cs.length % 256 := toNat_octet_mod _
  have e3 : cs.length / 256 * 256 + cs.length % 256 = cs.length := by omega
  simp only [body, List.append_assoc, List.cons_append, List.nil_append]
  simp [parseBody, parseLV_enc SNssai.decode s _ (length_snssai_encode_lt s)
    (SNssai.decode_encode s), e1, e2, e3, h1, h2, hall]

theorem parse_ser (e : LocationEntry) (h : e.WF) (r : Bytes) :
    parse (e.ser ++ r) = some (e, r) :=
  parseLVE_enc parseBody e e.body (length_body_lt e h) (parseBody_body e h) r

end LocationEntry

/-- S-NSSAI location validity information: per-S-NSSAI information for at most 16
S-NSSAIs (at least one: minimum length 17). -/
structure SnssaiLocationValidity where
  entries : List LocationEntry
  deriving Repr, DecidableEq

namespace SnssaiLocationValidity

/-- 1 to 16 entries; the contents fit in 38611 - 3 = 38608 octets. -/
def WF (v : SnssaiLocationValidity) : Prop :=
  1 ≤ v.entries.length ∧ v.entries.length ≤ 16 ∧ (∀ e ∈ v.entries, e.WF) ∧
    (v.entries.flatMap LocationEntry.ser).length ≤ 38608

def encode (v : SnssaiLocationValidity) : Bytes := v.entries.flatMap LocationEntry.ser

def decode (bs : Bytes) : Option SnssaiLocationValidity :=
  (parseAll LocationEntry.parse bs).bind fun l =>
    (bounded 1 16 l).map SnssaiLocationValidity.mk

theorem decode_encode (v : SnssaiLocationValidity) (h : v.WF) : decode v.encode = some v := by
  obtain ⟨es⟩ := v
  obtain ⟨h1, h2, h3, -⟩ := h
  have hne : ∀ e : LocationEntry, e.WF → LocationEntry.ser e ≠ [] := by
    intro e _; simp [LocationEntry.ser, encLVE]
  simp only [decode, encode]
  rw [parseAll_flatMap _ _ _ hne LocationEntry.parse_ser es h3, Option.bind_some,
    bounded_of _ _ _ ⟨h1, h2⟩]
  rfl

end SnssaiLocationValidity

/-- One entry: S-NSSAI SST 1, one NR CGI with NR Cell ID 1 and PLMN 001/01. -/
example :
    (SnssaiLocationValidity.encode ⟨[⟨SNssai.sst 1, [⟨1, ⟨0, 0, 1, 0, 1, none⟩⟩]⟩]⟩) =
      [0, 12, 1, 1, 0, 1, 0, 0, 0, 0, 0x10, 0x00, 0xF1, 0x10] := by decide

example : (SnssaiLocationValidity.decode
    [0, 12, 1, 1, 0, 1, 0, 0, 0, 0, 0x10, 0x00, 0xF1, 0x10]) =
    some ⟨[⟨SNssai.sst 1, [⟨1, ⟨0, 0, 1, 0, 1, none⟩⟩]⟩]⟩ := by decide

/-! ## S-NSSAI time validity information (9.11.3.101), type 4, 23 to 257 octets -/

/-- Recurrence pattern, bits 4 to 1 of octet e+19; the other values are reserved. -/
inductive RecurrencePattern where
  | everyday | everyWeekday | everyWeek | every2Weeks | everyMonthAbsolute
  | everyMonthRelative | everyQuarterAbsolute | everyQuarterRelative
  | every6MonthsAbsolute | every6MonthsRelative
  deriving Repr, DecidableEq

namespace RecurrencePattern

def code : RecurrencePattern → Nat
  | everyday => 0 | everyWeekday => 1 | everyWeek => 2 | every2Weeks => 3
  | everyMonthAbsolute => 4 | everyMonthRelative => 5 | everyQuarterAbsolute => 6
  | everyQuarterRelative => 7 | every6MonthsAbsolute => 8 | every6MonthsRelative => 9

/-- Reserved values (10 to 15) are rejected. -/
def ofCode? : Nat → Option RecurrencePattern
  | 0 => some everyday | 1 => some everyWeekday | 2 => some everyWeek
  | 3 => some every2Weeks | 4 => some everyMonthAbsolute | 5 => some everyMonthRelative
  | 6 => some everyQuarterAbsolute | 7 => some everyQuarterRelative
  | 8 => some every6MonthsAbsolute | 9 => some every6MonthsRelative
  | _ => none

theorem ofCode?_code (p : RecurrencePattern) : ofCode? p.code = some p := by
  cases p <;> rfl

theorem code_lt (p : RecurrencePattern) : p.code < 16 := by cases p <;> decide

end RecurrencePattern

/-- One time window (figure 9.11.3.101.4). Times are 64-bit NTP timestamps (integer
part in the first 32 bits, fraction in the last 32 bits), kept as one natural
number below 2^64. `recurrence` holds the optional octet e+19 and, only with it,
the optional recurrence end time (octets e+20 to e+27). -/
structure TimeWindow where
  start : Nat
  stop : Nat
  recurrence : Option (RecurrencePattern × Option Nat)
  deriving Repr, DecidableEq

namespace TimeWindow

def WF (w : TimeWindow) : Prop :=
  w.start < 2 ^ 64 ∧ w.stop < 2 ^ 64 ∧ ∀ p t, w.recurrence = some (p, some t) → t < 2 ^ 64

/-- Bits 8 to 5 of the recurrence octet are spare and coded as zero. -/
def content (w : TimeWindow) : Bytes :=
  beEncode 8 w.start ++ beEncode 8 w.stop ++
    (match w.recurrence with
     | none => []
     | some (p, none) => [octet p.code]
     | some (p, some t) => octet p.code :: beEncode 8 t)

def decode (bs : Bytes) : Option TimeWindow :=
  if bs.length < 16 then none else
  let rest := bs.drop 16
  let st := beDecode (bs.take 8)
  let sp := beDecode ((bs.drop 8).take 8)
  if rest.length = 0 then some ⟨st, sp, none⟩
  else match RecurrencePattern.ofCode? (lo (rest.headD 0)).val with
    | none => none
    | some r =>
      if rest.length = 1 then some ⟨st, sp, some (r, none)⟩
      else if rest.length = 9 then some ⟨st, sp, some (r, some (beDecode (bs.drop 17)))⟩
      else none

theorem length_content_lt (w : TimeWindow) : w.content.length < 256 := by
  obtain ⟨a, b, r⟩ := w
  rcases r with _ | ⟨p, _ | t⟩ <;> simp [content]

theorem decode_content (w : TimeWindow) (h : w.WF) : decode w.content = some w := by
  obtain ⟨a, b, r⟩ := w
  obtain ⟨ha, hb, hr⟩ := h
  have la : (beEncode 8 a).length = 8 := length_beEncode _ _
  have lb : (beEncode 8 b).length = 8 := length_beEncode _ _
  have ha' : a < 256 ^ 8 := by rw [← pow2_64]; exact ha
  have hb' : b < 256 ^ 8 := by rw [← pow2_64]; exact hb
  have hp : ∀ p : RecurrencePattern, lo (octet p.code) = ⟨p.code, p.code_lt⟩ := by
    intro p; apply Fin.ext; simp [lo, toNat_octet_mod]; have := p.code_lt; omega
  have hAB : (beEncode 8 a ++ beEncode 8 b).length = 16 := by simp
  have key : ∀ X : Bytes, (beEncode 8 a ++ beEncode 8 b ++ X).length ≥ 16 ∧
      (beEncode 8 a ++ beEncode 8 b ++ X).take 8 = beEncode 8 a ∧
      ((beEncode 8 a ++ beEncode 8 b ++ X).drop 8).take 8 = beEncode 8 b ∧
      (beEncode 8 a ++ beEncode 8 b ++ X).drop 16 = X := by
    intro X
    refine ⟨by simp; omega, ?_, ?_, List.drop_left' hAB⟩
    · rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      exact List.take_left' la
    · rw [List.append_assoc, List.drop_left' la, List.take_left' lb]
  obtain ⟨k0, k1, k2, k3⟩ := key []
  have kp := fun p => key [octet (RecurrencePattern.code p)]
  have kt := fun p t => key (octet (RecurrencePattern.code p) :: beEncode 8 t)
  have lt16 : ∀ X : Bytes, ¬ (beEncode 8 a ++ beEncode 8 b ++ X).length < 16 := fun X =>
    Nat.not_lt.mpr (key X).1
  rcases r with _ | ⟨p, _ | t⟩
  · simp only [content]
    simp only [decode, lt16, ite_false, k1, k2, k3, beDecode_beEncode_of_lt _ _ ha',
      beDecode_beEncode_of_lt _ _ hb', List.length_nil, ite_true]
  · obtain ⟨-, q1, q2, q3⟩ := kp p
    simp only [content]
    simp only [List.append_assoc] at q1 q2 q3
    simp [decode, q1, q3, beDecode_beEncode_of_lt _ _ ha', beDecode_beEncode_of_lt _ _ hb', hp, RecurrencePattern.ofCode?_code]
  · have ht : t < 256 ^ 8 := by rw [← pow2_64]; exact hr p t rfl
    obtain ⟨-, q1, q2, q3⟩ := kt p t
    have q4 : (beEncode 8 a ++ beEncode 8 b ++ octet p.code :: beEncode 8 t).drop 17 =
        beEncode 8 t := by
      have := List.drop_drop (i := 1) (j := 16) (l := beEncode 8 a ++ beEncode 8 b ++ octet p.code :: beEncode 8 t)
      rw [q3] at this
      simpa using this.symm
    simp only [content]
    simp only [List.append_assoc] at q1 q2 q3 q4
    simp [decode, q1, q3, q4, beDecode_beEncode_of_lt _ _ ha', beDecode_beEncode_of_lt _ _ hb', beDecode_beEncode_of_lt _ _ ht, hp, RecurrencePattern.ofCode?_code, length_beEncode]

/-- Length octet and content. -/
def ser (w : TimeWindow) : Bytes := encLV w.content

def parse : Parser TimeWindow := parseLV decode

theorem parse_ser (w : TimeWindow) (h : w.WF) (r : Bytes) : parse (w.ser ++ r) = some (w, r) :=
  parseLV_enc decode w w.content (length_content_lt w) (decode_content w h) r

end TimeWindow

/-- Per-S-NSSAI time validity information (figures 9.11.3.101.2 and 9.11.3.101.3):
S-NSSAI (length and value), then the length of, and the list of, time windows
(at least one, "Time window 1" has no asterisk). -/
structure TimeEntry where
  snssai : SNssai
  windows : List TimeWindow
  deriving Repr, DecidableEq

namespace TimeEntry

def body (e : TimeEntry) : Bytes :=
  encLV e.snssai.encode ++ encLV (e.windows.flatMap TimeWindow.ser)

def ser (e : TimeEntry) : Bytes := encLV e.body

def WF (e : TimeEntry) : Prop :=
  1 ≤ e.windows.length ∧ (∀ w ∈ e.windows, w.WF) ∧
    (e.windows.flatMap TimeWindow.ser).length < 256 ∧ e.body.length < 256

def parseBody (bs : Bytes) : Option TimeEntry := do
  let (s, r1) ← parseLV SNssai.decode bs
  let (wb, r2) ← takeLV r1
  if r2 = [] then do
    let ws ← parseAll TimeWindow.parse wb
    (bounded 1 wb.length ws).map (TimeEntry.mk s)
  else none

def parse : Parser TimeEntry := parseLV parseBody

theorem parseBody_body (e : TimeEntry) (h : e.WF) : parseBody e.body = some e := by
  obtain ⟨s, ws⟩ := e
  obtain ⟨h1, h2, h3, -⟩ := h
  simp only at h1 h2 h3
  have hne : ∀ w : TimeWindow, w.WF → TimeWindow.ser w ≠ [] := by
    intro w _; simp [TimeWindow.ser, encLV]
  have hall := parseAll_flatMap _ _ _ hne TimeWindow.parse_ser ws h2
  have hb := bounded_of 1 (ws.flatMap TimeWindow.ser).length ws
    ⟨h1, length_le_flatMap _ ws (fun w hw => hne w (h2 w hw))⟩
  have ht := takeLV_encLV (ws.flatMap TimeWindow.ser) [] h3
  rw [List.append_nil] at ht
  simp only [body]
  simp [parseBody, parseLV_enc SNssai.decode s _ (length_snssai_encode_lt s)
    (SNssai.decode_encode s), ht, hall]
  simp only [bounded]
  rw [ite_eq_left ⟨h1, by simpa using length_le_flatMap _ ws (fun w hw => hne w (h2 w hw))⟩]

theorem parse_ser (e : TimeEntry) (h : e.WF) (r : Bytes) : parse (e.ser ++ r) = some (e, r) :=
  parseLV_enc parseBody e e.body h.2.2.2 (parseBody_body e h) r

end TimeEntry

/-- S-NSSAI time validity information for at most 16 S-NSSAIs (at least one:
minimum length 23); the contents fit in 257 - 2 = 255 octets. -/
structure SnssaiTimeValidity where
  entries : List TimeEntry
  deriving Repr, DecidableEq

namespace SnssaiTimeValidity

def WF (v : SnssaiTimeValidity) : Prop :=
  1 ≤ v.entries.length ∧ v.entries.length ≤ 16 ∧ (∀ e ∈ v.entries, e.WF) ∧
    (v.entries.flatMap TimeEntry.ser).length ≤ 255

def encode (v : SnssaiTimeValidity) : Bytes := v.entries.flatMap TimeEntry.ser

def decode (bs : Bytes) : Option SnssaiTimeValidity :=
  (parseAll TimeEntry.parse bs).bind fun l => (bounded 1 16 l).map SnssaiTimeValidity.mk

theorem decode_encode (v : SnssaiTimeValidity) (h : v.WF) : decode v.encode = some v := by
  obtain ⟨es⟩ := v
  obtain ⟨h1, h2, h3, -⟩ := h
  have hne : ∀ e : TimeEntry, e.WF → TimeEntry.ser e ≠ [] := by
    intro e _; simp [TimeEntry.ser, encLV]
  simp only [decode, encode]
  rw [parseAll_flatMap _ _ _ hne TimeEntry.parse_ser es h3, Option.bind_some,
    bounded_of _ _ _ ⟨h1, h2⟩]
  rfl

end SnssaiTimeValidity

/-- S-NSSAI SST 1, one time window of 16 octets: start 1, stop 2, no recurrence.
Entry length 21, S-NSSAI [1, 1], window list length 17. -/
example :
    SnssaiTimeValidity.encode ⟨[⟨SNssai.sst 1, [⟨1, 2, none⟩]⟩]⟩ =
      [20, 1, 1, 17, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2] := by decide

/-- With a weekly recurrence (pattern 0010) and an end time. -/
example :
    (SnssaiTimeValidity.decode
      [29, 1, 1, 26, 25, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 2,
       0, 0, 0, 0, 0, 0, 0, 3]) =
      some ⟨[⟨SNssai.sst 1, [⟨1, 2, some (.everyWeek, some 3)⟩]⟩]⟩ := by decide

/-! ## Non-3GPP path switching information (9.11.3.102), type 4, length 3 -/

/-- NSONR, bit 1 of octet 3: path switching while using the old non-3GPP resources
requested. -/
structure Non3gppPathSwitchingInformation where
  nsonr : Bool
  deriving Repr, DecidableEq

namespace Non3gppPathSwitchingInformation

/-- Bits 8 to 2 are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.102-001"]
def encode (x : Non3gppPathSwitchingInformation) : Bytes := [octet x.nsonr.toNat]

def decode : Bytes → Option Non3gppPathSwitchingInformation
  | [b] => some ⟨bit b 1⟩
  | _ => none

theorem decode_encode (x : Non3gppPathSwitchingInformation) : decode x.encode = some x := by
  obtain ⟨b⟩ := x; cases b <;> decide

end Non3gppPathSwitchingInformation

example : Non3gppPathSwitchingInformation.encode ⟨true⟩ = [1] := by decide

/-! ## Partial NSSAI (9.11.3.103), type 6, 3 to 808 octets -/

/-- One S-NSSAI value (length and value) and its partial tracking area identity list
(length and value part of the 5GS tracking area identity list IE of 9.11.3.9, kept
opaque). -/
structure PartialEntry where
  snssai : SNssai
  taiList : Bytes
  deriving Repr, DecidableEq

namespace PartialEntry

def WF (e : PartialEntry) : Prop := e.taiList.length < 256

def ser (e : PartialEntry) : Bytes := encLV e.snssai.encode ++ encLV e.taiList

def parse : Parser PartialEntry := fun bs => do
  let (s, r1) ← parseLV SNssai.decode bs
  let (t, r2) ← takeLV r1
  pure (⟨s, t⟩, r2)

theorem parse_ser (e : PartialEntry) (h : e.WF) (r : Bytes) : parse (e.ser ++ r) = some (e, r) := by
  obtain ⟨s, t⟩ := e
  simp only [ser, List.append_assoc]
  simp [parse, parseLV_enc SNssai.decode s _ (length_snssai_encode_lt s)
    (SNssai.decode_encode s), takeLV_encLV t r h]

end PartialEntry

/-- Zero to 7 pairs (NOTE 1); an empty list is the "no S-NSSAIs to deliver" case of
NOTE 3 (length of contents 0). The contents fit in 808 - 3 = 805 octets. -/
structure PartialNssai where
  entries : List PartialEntry
  deriving Repr, DecidableEq

namespace PartialNssai

def WF (p : PartialNssai) : Prop :=
  p.entries.length ≤ 7 ∧ (∀ e ∈ p.entries, e.WF) ∧
    (p.entries.flatMap PartialEntry.ser).length ≤ 805

def encode (p : PartialNssai) : Bytes := p.entries.flatMap PartialEntry.ser

def decode (bs : Bytes) : Option PartialNssai :=
  (parseAll PartialEntry.parse bs).bind fun l => (bounded 0 7 l).map PartialNssai.mk

theorem decode_encode (p : PartialNssai) (h : p.WF) : decode p.encode = some p := by
  obtain ⟨es⟩ := p
  obtain ⟨h1, h2, -⟩ := h
  have hne : ∀ e : PartialEntry, e.WF → PartialEntry.ser e ≠ [] := by
    intro e _; simp [PartialEntry.ser, encLV]
  simp only [decode, encode]
  rw [parseAll_flatMap _ _ _ hne PartialEntry.parse_ser es h2, Option.bind_some,
    bounded_of _ _ _ ⟨Nat.zero_le _, h1⟩]
  rfl

end PartialNssai

/-- Empty contents (NOTE 3). -/
example : PartialNssai.decode [] = some ⟨[]⟩ := by decide

/-- S-NSSAI SST 1 with an (opaque) tracking area list of one octet 0x00. -/
example : PartialNssai.encode ⟨[⟨SNssai.sst 1, [0]⟩]⟩ = [1, 1, 1, 0] := by decide

/-! ## AUN3 indication (9.11.3.104), type 4, length 3 -/

/-- AUN3REG, bit 1 of octet 3: AUN3 device registration is requested. -/
structure Aun3Indication where
  aun3reg : Bool
  deriving Repr, DecidableEq

namespace Aun3Indication

/-- Bits 8 to 2 are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.104-001"]
def encode (x : Aun3Indication) : Bytes := [octet x.aun3reg.toNat]

def decode : Bytes → Option Aun3Indication
  | [b] => some ⟨bit b 1⟩
  | _ => none

theorem decode_encode (x : Aun3Indication) : decode x.encode = some x := by
  obtain ⟨b⟩ := x; cases b <;> decide

end Aun3Indication

example : Aun3Indication.decode [1] = some ⟨true⟩ := by decide

/-! ## Feature authorization indication (9.11.3.105), type 4, 3 to 257 octets -/

/-- MBSR authorization indication, bits 2 and 1 of octet 3. -/
inductive Mbsrai where
  | noInformation | notAuthorized | authorized | spare
  deriving Repr, DecidableEq

namespace Mbsrai

def code : Mbsrai → Nat
  | noInformation => 0 | notAuthorized => 1 | authorized => 2 | spare => 3

def ofCode : Nat → Mbsrai
  | 0 => noInformation | 1 => notAuthorized | 2 => authorized | _ => spare

theorem ofCode_code (m : Mbsrai) : ofCode m.code = m := by cases m <;> rfl

theorem code_lt (m : Mbsrai) : m.code < 4 := by cases m <;> decide

end Mbsrai

/-- MBSRAI (bits 1 and 2) and HPASE (bit 3: high priority access UEs are not exempt
from service area restrictions) of octet 3. The optional octets 4 to n are spare. -/
structure FeatureAuthorizationIndication where
  mbsrai : Mbsrai
  hpase : Bool
  deriving Repr, DecidableEq

namespace FeatureAuthorizationIndication

/-- Bits 4 to 8 of octet 3 are spare and coded as zero; no octets 4 to n are sent. -/
@[req "REQ-24501-9.11.3.105-001"]
def encode (x : FeatureAuthorizationIndication) : Bytes :=
  [octet (x.mbsrai.code + 4 * x.hpase.toNat)]

/-- Spare bits and spare octets 4 to n are ignored. -/
def decode : Bytes → Option FeatureAuthorizationIndication
  | b :: _ => some ⟨Mbsrai.ofCode (field b 1 2), bit b 3⟩
  | [] => none

theorem decode_encode (x : FeatureAuthorizationIndication) : decode x.encode = some x := by
  obtain ⟨m, h⟩ := x
  cases m <;> cases h <;> decide

end FeatureAuthorizationIndication

/-- MBSR authorized and HPASE set: 0b101. -/
example : FeatureAuthorizationIndication.encode ⟨.authorized, true⟩ = [6] := by decide

/-! ## Payload container information (9.11.3.106), type 1 -/

/-- PRU, bit 1: the payload container is related to PRU. -/
structure PayloadContainerInformation where
  pru : Bool
  deriving Repr, DecidableEq

namespace PayloadContainerInformation

/-- Bits 2 to 4 are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.106-001"]
def toNibble (x : PayloadContainerInformation) : Fin 16 :=
  ⟨x.pru.toNat, by cases x.pru <;> decide⟩

/-- The spare bits are ignored. -/
def ofNibble (n : Fin 16) : PayloadContainerInformation := ⟨n.val % 2 == 1⟩

theorem ofNibble_toNibble (x : PayloadContainerInformation) : ofNibble x.toNibble = x := by
  obtain ⟨b⟩ := x; cases b <;> decide

end PayloadContainerInformation

example : (PayloadContainerInformation.toNibble ⟨true⟩).val = 1 := by decide

/-! ## AUN3 device security key (9.11.3.107), type 4, at least 36 octets -/

/-- ASKT, bits 2 and 1 of octet 3. -/
inductive Aun3KeyType where
  | masterSessionKey | kWagf
  deriving Repr, DecidableEq

/-- Key type and key content (octets 5 to n, length in octet 4). -/
structure Aun3DeviceSecurityKey where
  keyType : Aun3KeyType
  key : Bytes
  deriving Repr, DecidableEq

namespace Aun3DeviceSecurityKey

/-- At least 32 octets of key (minimum IE length 36); the value part fits the
one-octet length indicator of the IE (2 + key at most 255). -/
def WF (x : Aun3DeviceSecurityKey) : Prop := 32 ≤ x.key.length ∧ x.key.length ≤ 253

/-- Bits 8 to 3 of octet 3 are spare and coded as zero. -/
def encode (x : Aun3DeviceSecurityKey) : Bytes :=
  octet (match x.keyType with | .masterSessionKey => 0 | .kWagf => 1) :: encLV x.key

/-- "All other values are unused and shall be interpreted as `Master session key is
included`, if received by the UE." -/
@[req "REQ-24501-9.11.3.107-001"]
def decodeKeyType (b : UInt8) : Aun3KeyType :=
  if field b 1 2 = 1 then .kWagf else .masterSessionKey

def decode : Bytes → Option Aun3DeviceSecurityKey
  | t :: l :: key =>
    if l.toNat = key.length ∧ 32 ≤ key.length then some ⟨decodeKeyType t, key⟩ else none
  | _ => none

theorem decode_encode (x : Aun3DeviceSecurityKey) (h : x.WF) : decode x.encode = some x := by
  obtain ⟨t, k⟩ := x
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  have e : (octet k.length).toNat = k.length := toNat_octet (by omega)
  cases t <;> simp [encode, encLV, decode, decodeKeyType, field, e, toNat_octet, h1]

end Aun3DeviceSecurityKey

/-- 32-octet K_WAGF. -/
example : (Aun3DeviceSecurityKey.decode ([1, 32] ++ List.replicate 32 7)).map (·.keyType) =
    some .kWagf := by decide

/-- Unused key type value 3 is taken as master session key. -/
example : (Aun3DeviceSecurityKey.decode ([3, 32] ++ List.replicate 32 7)).map (·.keyType) =
    some .masterSessionKey := by decide

/-! ## On-demand NSSAI (9.11.3.108), type 4, 5 to 210 octets -/

/-- Information of on-demand S-NSSAI (figure 9.11.3.108.2): one octet of length, the
S-NSSAI (length and value) and the optional slice deregistration inactivity timer,
the value part of the Time duration IE of TS 24.301 (not available here, kept as an
opaque octet string; empty when the timer is absent). -/
structure OnDemandEntry where
  snssai : SNssai
  timer : Bytes
  deriving Repr, DecidableEq

namespace OnDemandEntry

def WF (e : OnDemandEntry) : Prop := e.snssai.encode.length + 1 + e.timer.length < 256

def ser (e : OnDemandEntry) : Bytes := encLV (encLV e.snssai.encode ++ e.timer)

def parse : Parser OnDemandEntry := parseLV fun bs => do
  let (s, r) ← parseLV SNssai.decode bs
  pure ⟨s, r⟩

theorem parse_ser (e : OnDemandEntry) (h : e.WF) (r : Bytes) : parse (e.ser ++ r) = some (e, r) := by
  obtain ⟨s, t⟩ := e
  have hl : (encLV s.encode ++ t).length < 256 := by
    simp only [WF] at h; simp only [encLV, List.length_append, List.length_cons]; omega
  refine parseLV_enc _ _ _ hl ?_ r
  simp [parseLV_enc SNssai.decode s _ (length_snssai_encode_lt s) (SNssai.decode_encode s)]

end OnDemandEntry

/-- One to 16 information elements of on-demand S-NSSAI. The contents fit in
210 - 2 = 208 octets. -/
structure OnDemandNssai where
  entries : List OnDemandEntry
  deriving Repr, DecidableEq

namespace OnDemandNssai

def WF (o : OnDemandNssai) : Prop :=
  1 ≤ o.entries.length ∧ o.entries.length ≤ 16 ∧ (∀ e ∈ o.entries, e.WF) ∧
    (o.entries.flatMap OnDemandEntry.ser).length ≤ 208

def encode (o : OnDemandNssai) : Bytes := o.entries.flatMap OnDemandEntry.ser

/-- More than 16 entries are rejected ("shall not exceed 16"). -/
@[req "REQ-24501-9.11.3.108-001"]
def decode (bs : Bytes) : Option OnDemandNssai :=
  (parseAll OnDemandEntry.parse bs).bind fun l => (bounded 1 16 l).map OnDemandNssai.mk

theorem decode_encode (o : OnDemandNssai) (h : o.WF) : decode o.encode = some o := by
  obtain ⟨es⟩ := o
  obtain ⟨h1, h2, h3, -⟩ := h
  have hne : ∀ e : OnDemandEntry, e.WF → OnDemandEntry.ser e ≠ [] := by
    intro e _; simp [OnDemandEntry.ser, encLV]
  simp only [decode, encode]
  rw [parseAll_flatMap _ _ _ hne OnDemandEntry.parse_ser es h3, Option.bind_some,
    bounded_of _ _ _ ⟨h1, h2⟩]
  rfl

end OnDemandNssai

/-- S-NSSAI SST 1 without timer, then SST 2 with a one-octet timer 0x21. -/
example : OnDemandNssai.encode ⟨[⟨.sst 1, []⟩, ⟨.sst 2, [0x21]⟩]⟩ =
    [2, 1, 1, 3, 1, 2, 0x21] := by decide

example : OnDemandNssai.decode [2, 1, 1, 3, 1, 2, 0x21] =
    some ⟨[⟨.sst 1, []⟩, ⟨.sst 2, [0x21]⟩]⟩ := by decide

/-! ## Extended 5GMM cause (9.11.3.109), type 4, length 3 -/

/-- Sat-NR, bit 1 of octet 3: `true` is "satellite NG-RAN not allowed in PLMN". -/
structure Extended5gmmCause where
  satNrNotAllowed : Bool
  deriving Repr, DecidableEq

namespace Extended5gmmCause

/-- Bits 8 to 2 are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.109-001"]
def encode (x : Extended5gmmCause) : Bytes := [octet x.satNrNotAllowed.toNat]

def decode : Bytes → Option Extended5gmmCause
  | [b] => some ⟨bit b 1⟩
  | _ => none

theorem decode_encode (x : Extended5gmmCause) : decode x.encode = some x := by
  obtain ⟨b⟩ := x; cases b <;> decide

end Extended5gmmCause

example : Extended5gmmCause.encode ⟨true⟩ = [1] := by decide

/-! ## Extended EMM cause (9.11.3.110) -/

/-- Clause 9.11.3.110 only refers to clause 9.9.3.3A of TS 24.301, which is not part
of the specification set available here: the value part is kept as octets. -/
structure ExtendedEmmCause where
  octets : Bytes
  deriving Repr, DecidableEq

namespace ExtendedEmmCause

def encode (x : ExtendedEmmCause) : Bytes := x.octets

def decode (bs : Bytes) : Option ExtendedEmmCause := some ⟨bs⟩

theorem decode_encode (x : ExtendedEmmCause) : decode x.encode = some x := rfl

end ExtendedEmmCause

/-! ## LP-WUSPS assistance information (9.11.3.111), type 4, at least 2 octets -/

/-- The optional octet 3: either an LP-WUSPS paging subgroup ID (0 to 30) or a UE
paging probability information value (p00 to p100 in steps of 5, coded 0 to 20). -/
inductive LpWuspsAssistance where
  | absent
  | pagingSubgroupId (id : Fin 31)
  | pagingProbability (value : Fin 21)
  deriving Repr, DecidableEq

namespace LpWuspsAssistance

/-- Type of information in bits 8 to 6 (`000` and `001`), value in bits 5 to 1. -/
def encode : LpWuspsAssistance → Bytes
  | absent => []
  | pagingSubgroupId i => [octet i.val]
  | pagingProbability v => [octet (32 + v.val)]

/-- Reserved types and the reserved subgroup ID 11111 are rejected. Reserved
probability values "shall be interpreted as 10100". -/
@[req "REQ-24501-9.11.3.111-001"]
def decode : Bytes → Option LpWuspsAssistance
  | [] => some absent
  | [b] =>
    if field b 6 3 = 0 then
      if h : field b 1 5 < 31 then some (pagingSubgroupId ⟨field b 1 5, h⟩) else none
    else if field b 6 3 = 1 then
      some (pagingProbability ⟨min (field b 1 5) 20, by omega⟩)
    else none
  | _ => none

theorem decode_encode (x : LpWuspsAssistance) : decode x.encode = some x := by
  cases x with
  | absent => rfl
  | pagingSubgroupId i =>
    obtain ⟨i, hi⟩ := i
    have e : (octet i).toNat = i := toNat_octet (by omega)
    have h1 : field (octet i) 6 3 = 0 := by simp only [field, e]; show i / 32 % 8 = 0; omega
    have h2 : field (octet i) 1 5 = i := by simp only [field, e]; show i / 1 % 32 = i; omega
    simp [encode, decode, h1, h2, hi]
  | pagingProbability v =>
    obtain ⟨v, hv⟩ := v
    have e : (octet (32 + v)).toNat = 32 + v := toNat_octet (by omega)
    have h1 : field (octet (32 + v)) 6 3 = 1 := by
      simp only [field, e]; show (32 + v) / 32 % 8 = 1; omega
    have h2 : field (octet (32 + v)) 1 5 = v := by
      simp only [field, e]; show (32 + v) / 1 % 32 = v; omega
    simp [encode, decode, h1, h2]
    omega

end LpWuspsAssistance

/-- Paging subgroup ID 5: octet 0b00000101. -/
example : LpWuspsAssistance.encode (.pagingSubgroupId 5) = [5] := by decide

/-- Probability p50 (01010) with type 001. -/
example : LpWuspsAssistance.decode [0x2A] = some (.pagingProbability 10) := by decide

/-- Reserved probability value 11111 is read as 10100. -/
example : LpWuspsAssistance.decode [0x3F] = some (.pagingProbability 20) := by decide

/-! ## LP-WUS status (9.11.3.112), type 1 -/

/-- LWS, bit 1: `true` is "LP-WUS disabled". -/
structure LpWusStatus where
  disabled : Bool
  deriving Repr, DecidableEq

namespace LpWusStatus

/-- Bits 2 to 4 are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.112-001"]
def toNibble (x : LpWusStatus) : Fin 16 := ⟨x.disabled.toNat, by cases x.disabled <;> decide⟩

/-- The spare bits are ignored. -/
def ofNibble (n : Fin 16) : LpWusStatus := ⟨n.val % 2 == 1⟩

theorem ofNibble_toNibble (x : LpWusStatus) : ofNibble x.toNibble = x := by
  obtain ⟨b⟩ := x; cases b <;> decide

end LpWusStatus

example : (LpWusStatus.toNibble ⟨true⟩).val = 1 := by decide

end FiveGLean.TS24501.IE.Mm4

-- waived: none. Every requirement ID of clauses 9.11.3.90 to 9.11.3.112 is linked
-- with `@[req]` in `Mm4A` or `Mm4B`; clauses 9.11.3.101, 9.11.3.103 and 9.11.3.110
-- have no requirement ID.
