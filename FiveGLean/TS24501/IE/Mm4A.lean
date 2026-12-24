/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes
import FiveGLean.TS24501.IE.Basic

/-!
# TS 24.501 clauses 9.11.3.90 to 9.11.3.99: typed information elements

Framing helpers shared by the modules `Mm4A` and `Mm4B` (the latter covers 9.11.3.100 to 9.11.3.112), then the
value parts of

* 9.11.3.90 Relay key response parameters
* 9.11.3.91 Priority indicator (half octet)
* 9.11.3.92 SNPN list
* 9.11.3.93 N3IWF identifier
* 9.11.3.94 TNAN information
* 9.11.3.95 RAN timing synchronization
* 9.11.3.96 Extended LADN information
* 9.11.3.97 Alternative NSSAI
* 9.11.3.98 Type 6 IE container
* 9.11.3.99 Non-3GPP access path switching indication

Conventions: spare bits are encoded as zero and ignored when decoding. Nested
IEs defined in other clauses (DNN, 5GS tracking area identity list, Time duration)
are carried as opaque octet strings; the S-NSSAI of 9.11.2.8 is the typed
`SNssai` of `IE.Basic`.
-/

namespace FiveGLean.TS24501.IE.Mm4

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE

/-! ## Framing helpers -/

variable {α : Type}

/-- A one-octet length indicator followed by the value. -/
def encLV (b : Bytes) : Bytes := octet b.length :: b

/-- Takes a one-octet length indicator and the value it covers. -/
def takeLV : Bytes → Option (Bytes × Bytes)
  | [] => none
  | l :: rest =>
    if l.toNat ≤ rest.length then some (rest.take l.toNat, rest.drop l.toNat) else none

theorem takeLV_encLV (b r : Bytes) (h : b.length < 256) :
    takeLV (encLV b ++ r) = some (b, r) := by
  simp [encLV, takeLV, toNat_octet h]

/-- A two-octet length indicator (big-endian) followed by the value (LV-E format). -/
def encLVE (b : Bytes) : Bytes := octet (b.length / 256) :: octet b.length :: b

/-- Takes a two-octet length indicator and the value it covers. -/
def takeLVE : Bytes → Option (Bytes × Bytes)
  | a :: b :: rest =>
    if a.toNat * 256 + b.toNat ≤ rest.length then
      some (rest.take (a.toNat * 256 + b.toNat), rest.drop (a.toNat * 256 + b.toNat))
    else none
  | _ => none

theorem takeLVE_encLVE (b r : Bytes) (h : b.length < 65536) :
    takeLVE (encLVE b ++ r) = some (b, r) := by
  have h1 : (octet (b.length / 256)).toNat = b.length / 256 := toNat_octet (by omega)
  have h2 : (octet b.length).toNat = b.length % 256 := by
    simp [octet]
  have h3 : b.length / 256 * 256 + b.length % 256 = b.length := by omega
  simp [encLVE, takeLVE, h1, h2, h3]

/-- Parses one item and returns it with the remaining octets. -/
abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

/-- Parses at most `n` items in sequence. After `n` items the remaining octets are
ignored; an empty input ends the list. -/
def parseMany (parse : Parser α) : Nat → Bytes → Option (List α)
  | 0, _ => some []
  | _ + 1, [] => some []
  | n + 1, b :: bs => do
    let (a, r) ← parse (b :: bs)
    let l ← parseMany parse n r
    pure (a :: l)

/-- Parses a whole octet string as a sequence of items (every item takes at least
one octet, so `bs.length` items suffice). -/
def parseAll (parse : Parser α) (bs : Bytes) : Option (List α) :=
  parseMany parse bs.length bs

theorem length_le_flatMap (ser : α → Bytes) (xs : List α) (h : ∀ x ∈ xs, ser x ≠ []) :
    xs.length ≤ (xs.flatMap ser).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    have : 0 < (ser x).length := List.length_pos_iff.mpr hx
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem parseMany_flatMap (parse : Parser α) (ser : α → Bytes) (P : α → Prop)
    (hne : ∀ a, P a → ser a ≠ [])
    (hp : ∀ a, P a → ∀ r, parse (ser a ++ r) = some (a, r)) :
    ∀ (xs : List α) (n : Nat), (∀ x ∈ xs, P x) → xs.length ≤ n →
      parseMany parse n (xs.flatMap ser) = some xs := by
  intro xs
  induction xs with
  | nil =>
    intro n _ _
    cases n <;> simp [parseMany]
  | cons x xs ih =>
    intro n hP hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hx := hP x (by simp)
    obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil (hne x hx)
    have h1 := hp x hx (xs.flatMap ser)
    rw [hb] at h1
    simp only [List.flatMap_cons, hb, List.cons_append, parseMany] at h1 ⊢
    rw [h1]
    have := ih m (fun y hy => hP y (by simp [hy])) (by simp at hn; omega)
    simp [this]

theorem parseAll_flatMap (parse : Parser α) (ser : α → Bytes) (P : α → Prop)
    (hne : ∀ a, P a → ser a ≠ [])
    (hp : ∀ a, P a → ∀ r, parse (ser a ++ r) = some (a, r)) (xs : List α)
    (hP : ∀ x ∈ xs, P x) : parseAll parse (xs.flatMap ser) = some xs :=
  parseMany_flatMap parse ser P hne hp xs _ hP
    (length_le_flatMap ser xs (fun x hx => hne x (hP x hx)))

/-- Parses an item made of exactly `k` octets. -/
def parseFixed (k : Nat) (dec : Bytes → Option α) : Parser α := fun bs =>
  if k ≤ bs.length then (dec (bs.take k)).map fun a => (a, bs.drop k) else none

theorem parseFixed_enc (k : Nat) (dec : Bytes → Option α) (a : α) (b : Bytes)
    (hl : b.length = k) (hd : dec b = some a) (r : Bytes) :
    parseFixed k dec (b ++ r) = some (a, r) := by
  subst hl
  simp [parseFixed, hd]

/-- Parses an item preceded by a one-octet length indicator. -/
def parseLV (dec : Bytes → Option α) : Parser α := fun bs => do
  let (v, r) ← takeLV bs
  let a ← dec v
  pure (a, r)

theorem parseLV_enc (dec : Bytes → Option α) (a : α) (b : Bytes) (hl : b.length < 256)
    (hd : dec b = some a) (r : Bytes) : parseLV dec (encLV b ++ r) = some (a, r) := by
  simp [parseLV, takeLV_encLV b r hl, hd]

/-- Parses an item preceded by a two-octet length indicator. -/
def parseLVE (dec : Bytes → Option α) : Parser α := fun bs => do
  let (v, r) ← takeLVE bs
  let a ← dec v
  pure (a, r)

theorem parseLVE_enc (dec : Bytes → Option α) (a : α) (b : Bytes) (hl : b.length < 65536)
    (hd : dec b = some a) (r : Bytes) : parseLVE dec (encLVE b ++ r) = some (a, r) := by
  simp [parseLVE, takeLVE_encLVE b r hl, hd]

theorem encLV_ne_nil (b : Bytes) : encLV b ≠ [] := by simp [encLV]
theorem encLVE_ne_nil (b : Bytes) : encLVE b ≠ [] := by simp [encLVE]

/-- `some l` when `lo ≤ l.length ≤ hi`. -/
def bounded (lo hi : Nat) (l : List α) : Option (List α) :=
  if lo ≤ l.length ∧ l.length ≤ hi then some l else none

theorem bounded_of (lo hi : Nat) (l : List α) (h : lo ≤ l.length ∧ l.length ≤ hi) :
    bounded lo hi l = some l := by simp [bounded, h]

theorem length_snssai_encode_lt (s : SNssai) : s.encode.length < 256 := by
  cases s <;> simp [SNssai.encode]

/-- The S-NSSAI value part as a typed item between a length indicator and the rest. -/
theorem snssai_decode_encode (s : SNssai) : SNssai.decode s.encode = some s :=
  SNssai.decode_encode s

/-! ## Relay key response parameters (9.11.3.90), type 6 -/

/-- Octets 4 to m of the value part: the 256-bit key K_NR_ProSe (32 octets), the
128-bit Nonce_2 (16 octets) and the CP-PRUK ID (the remaining octets). -/
structure RelayKeyResponse where
  knrProSe : Bytes
  nonce2 : Bytes
  cpPrukId : Bytes
  deriving Repr, DecidableEq

namespace RelayKeyResponse

/-- Lengths fixed by the figure; the CP-PRUK ID is mandatory (octet 52 carries no
asterisk) and the whole value part fits the two-octet length indicator. -/
def WF (r : RelayKeyResponse) : Prop :=
  r.knrProSe.length = 32 ∧ r.nonce2.length = 16 ∧ 1 ≤ r.cpPrukId.length ∧
    r.cpPrukId.length + 48 < 65536

def encode (r : RelayKeyResponse) : Bytes := r.knrProSe ++ r.nonce2 ++ r.cpPrukId

def decode (bs : Bytes) : Option RelayKeyResponse :=
  if 49 ≤ bs.length then
    some ⟨bs.take 32, (bs.drop 32).take 16, bs.drop 48⟩
  else none

theorem decode_encode (r : RelayKeyResponse) (h : r.WF) : decode r.encode = some r := by
  obtain ⟨k, n, c⟩ := r
  obtain ⟨hk, hn, hc, -⟩ := h
  simp only at hk hn hc
  have e1 : (k ++ n ++ c).take 32 = k := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : ((k ++ n ++ c).drop 32).take 16 = n := by
    rw [List.append_assoc, List.drop_left' hk, List.take_left' hn]
  have e3 : (k ++ n ++ c).drop 48 = c := by
    rw [List.append_assoc, List.drop_append]
    simp [hk, hn]
  have e4 : 49 ≤ (k ++ n ++ c).length := by simp; omega
  simp only [encode, decode, e4, e1, e2, e3, ite_true]

end RelayKeyResponse

/-- 32 + 16 octets of zero and a one-octet CP-PRUK ID 0xAB. -/
example : (RelayKeyResponse.decode
    (List.replicate 32 0 ++ List.replicate 16 1 ++ [0xAB])).map (·.cpPrukId) = some [0xAB] := by
  decide

/-! ## Priority indicator (9.11.3.91), half octet -/

/-- Bit 1 MPSI (access identity 1 valid), bit 2 MCSI (access identity 2 valid). -/
structure PriorityIndicator where
  mpsi : Bool
  mcsi : Bool
  deriving Repr, DecidableEq

namespace PriorityIndicator

/-- Bits 3 and 4 are spare and shall be coded as zero. -/
@[req "REQ-24501-9.11.3.91-001"]
def toNibble (p : PriorityIndicator) : Fin 16 :=
  ⟨p.mpsi.toNat + 2 * p.mcsi.toNat, by cases p.mpsi <;> cases p.mcsi <;> decide⟩

/-- The spare bits 3 and 4 are ignored. -/
def ofNibble (n : Fin 16) : PriorityIndicator :=
  ⟨n.val % 2 == 1, n.val / 2 % 2 == 1⟩

theorem ofNibble_toNibble (p : PriorityIndicator) : ofNibble p.toNibble = p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> decide

/-- The spare bits of the encoding are zero. -/
theorem toNibble_spare (p : PriorityIndicator) : p.toNibble.val < 4 := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> decide

end PriorityIndicator

/-- MPSI only: half octet 0001. -/
example : (PriorityIndicator.toNibble ⟨true, false⟩).val = 1 := by decide
/-- Both access identities valid: half octet 0011. -/
example : PriorityIndicator.ofNibble 3 = ⟨true, true⟩ := by decide

/-! ## SNPN list (9.11.3.92), type 4, 11 to 137 octets in total -/

/-- A PLMN identity as the three octets of figure 9.11.3.92.2 (and of 24.008 figure
10.5.154): MCC digits 1 to 3, MNC digits 1 and 2 and an optional third MNC digit
(absent: bits 8 to 5 of the second octet are `1111`). -/
structure Plmn where
  mcc1 : Fin 10
  mcc2 : Fin 10
  mcc3 : Fin 10
  mnc1 : Fin 10
  mnc2 : Fin 10
  mnc3 : Option (Fin 10)
  deriving Repr, DecidableEq

namespace Plmn

/-- MCC and MNC are BCD coded; the MNC consists of 2 or 3 digits and for 2 digits
bits 5 to 8 of the second octet are coded as `1111`. -/
@[req "REQ-24501-9.11.3.92-001" "REQ-24501-9.11.3.92-002" "REQ-24501-9.11.3.92-003"]
def encode (p : Plmn) : Bytes :=
  [ofNibbles (digitNibble p.mcc2) (digitNibble p.mcc1),
   ofNibbles (match p.mnc3 with | none => filler | some d => digitNibble d) (digitNibble p.mcc3),
   ofNibbles (digitNibble p.mnc2) (digitNibble p.mnc1)]

/-- Non-BCD digits are rejected; the filler is accepted only as third MNC digit. -/
def decode : Bytes → Option Plmn
  | [a, b, c] => do
    let m1 ← nibbleDigit? (lo a)
    let m2 ← nibbleDigit? (hi a)
    let m3 ← nibbleDigit? (lo b)
    let n1 ← nibbleDigit? (lo c)
    let n2 ← nibbleDigit? (hi c)
    let n3 ← if hi b = filler then some none else (nibbleDigit? (hi b)).map some
    pure ⟨m1, m2, m3, n1, n2, n3⟩
  | _ => none

theorem decode_encode (p : Plmn) : decode p.encode = some p := by
  obtain ⟨m1, m2, m3, n1, n2, n3⟩ := p
  cases n3 with
  | none => simp [encode, decode]
  | some d => simp [encode, decode, Ne.symm (filler_ne_digitNibble d)]

/-- A two-digit MNC leaves `1111` in bits 8 to 5 of the second octet. -/
@[req "REQ-24501-9.11.3.92-003"]
theorem encode_two_digit_mnc (p : Plmn) (h : p.mnc3 = none) :
    ∃ b, p.encode[1]? = some b ∧ hi b = filler := by
  obtain ⟨m1, m2, m3, n1, n2, n3⟩ := p
  simp only at h; subst h
  exact ⟨_, rfl, by simp [filler]⟩

end Plmn

/-- One SNPN identity: PLMN (3 octets) and the 6-octet NID. -/
structure SnpnIdentity where
  plmn : Plmn
  nid : Bytes
  deriving Repr, DecidableEq

namespace SnpnIdentity

def WF (s : SnpnIdentity) : Prop := s.nid.length = 6

def encode (s : SnpnIdentity) : Bytes := s.plmn.encode ++ s.nid

def decode (bs : Bytes) : Option SnpnIdentity :=
  if bs.length = 9 then (Plmn.decode (bs.take 3)).map fun p => ⟨p, bs.drop 3⟩ else none

theorem length_encode (s : SnpnIdentity) (h : s.WF) : s.encode.length = 9 := by
  have h' : s.nid.length = 6 := h
  simp [encode, Plmn.encode, h']

theorem decode_encode (s : SnpnIdentity) (h : s.WF) : decode s.encode = some s := by
  obtain ⟨p, n⟩ := s
  have h' : n.length = 6 := h
  have e : (p.encode ++ n).length = 9 := by simp [Plmn.encode, h']
  have e1 : (p.encode ++ n).take 3 = p.encode := by
    rw [List.take_left' (by simp [Plmn.encode])]
  have e2 : (p.encode ++ n).drop 3 = n := by
    rw [List.drop_left' (by simp [Plmn.encode])]
  simp [encode, decode, e, e1, e2, Plmn.decode_encode]

end SnpnIdentity

/-- SNPN list: one to fifteen SNPN identities (11 to 137 octets in total). -/
structure SnpnList where
  ids : List SnpnIdentity
  deriving Repr, DecidableEq

namespace SnpnList

def WF (l : SnpnList) : Prop :=
  1 ≤ l.ids.length ∧ l.ids.length ≤ 15 ∧ ∀ i ∈ l.ids, i.WF

def encode (l : SnpnList) : Bytes := l.ids.flatMap SnpnIdentity.encode

def decode (bs : Bytes) : Option SnpnList :=
  (parseAll (parseFixed 9 SnpnIdentity.decode) bs).bind fun ids =>
    (bounded 1 15 ids).map SnpnList.mk

theorem decode_encode (l : SnpnList) (h : l.WF) : decode l.encode = some l := by
  obtain ⟨ids⟩ := l
  obtain ⟨h1, h2, h3⟩ := h
  have hne : ∀ a, a.WF → SnpnIdentity.encode a ≠ [] := by
    intro a ha hc
    have := SnpnIdentity.length_encode a ha
    rw [hc] at this; simp at this
  have hp : ∀ a, a.WF → ∀ r, parseFixed 9 SnpnIdentity.decode (SnpnIdentity.encode a ++ r) =
      some (a, r) := fun a ha r =>
    parseFixed_enc 9 _ a _ (SnpnIdentity.length_encode a ha) (SnpnIdentity.decode_encode a ha) r
  simp only at h1 h2
  simp only [decode, encode]
  rw [parseAll_flatMap _ _ _ hne hp ids h3, Option.bind_some, bounded_of _ _ _ ⟨h1, h2⟩]
  rfl

end SnpnList

/-- MCC 001, MNC 01, NID 0x000000000001 (octets 3 to 11 of the IE). -/
example : (SnpnList.decode [0x00, 0xF1, 0x10, 0, 0, 0, 0, 0, 1]).map
    (fun l => l.ids.map (·.plmn.mnc3)) = some [none] := by decide

/-! ## N3IWF identifier (9.11.3.93), type 4, at least 7 octets -/

/-- Octet 3 (identifier type) and the entry of octets 4 to k. Type 1 IPv4 (4
octets), 2 IPv6 (16), 3 IPv4v6 (4 then 16), 4 FQDN; all other types are reserved
and rejected. -/
inductive N3iwfIdentifier where
  | ipv4 (addr : Bytes)
  | ipv6 (addr : Bytes)
  | ipv4v6 (addr4 addr6 : Bytes)
  | fqdn (name : Bytes)
  deriving Repr, DecidableEq

namespace N3iwfIdentifier

/-- Address lengths from table 9.11.3.93.1. The minimum IE length of 7 octets
means at least 5 octets of contents, hence an FQDN of at least 2 octets; the
contents fit the one-octet length indicator. -/
def WF : N3iwfIdentifier → Prop
  | ipv4 a => a.length = 4
  | ipv6 a => a.length = 16
  | ipv4v6 a b => a.length = 4 ∧ b.length = 16
  | fqdn n => 2 ≤ n.length ∧ n.length ≤ 254

def encode : N3iwfIdentifier → Bytes
  | ipv4 a => 1 :: a
  | ipv6 a => 2 :: a
  | ipv4v6 a b => 3 :: (a ++ b)
  | fqdn n => 4 :: n

def decode : Bytes → Option N3iwfIdentifier
  | 1 :: r => if r.length = 4 then some (ipv4 r) else none
  | 2 :: r => if r.length = 16 then some (ipv6 r) else none
  | 3 :: r => if r.length = 20 then some (ipv4v6 (r.take 4) (r.drop 4)) else none
  | 4 :: r => if 2 ≤ r.length ∧ r.length ≤ 254 then some (fqdn r) else none
  | _ => none

theorem decode_encode (x : N3iwfIdentifier) (h : x.WF) : decode x.encode = some x := by
  cases x with
  | ipv4 a => simp only [WF] at h; simp [encode, decode, h]
  | ipv6 a => simp only [WF] at h; simp [encode, decode, h]
  | ipv4v6 a b =>
    obtain ⟨ha, hb⟩ := h
    simp [encode, decode, ha, hb, List.take_left' ha, List.drop_left' ha]
  | fqdn n => simp only [WF] at h; simp [encode, decode, h.1, h.2]

end N3iwfIdentifier

example : N3iwfIdentifier.decode [1, 192, 0, 2, 1] = some (.ipv4 [192, 0, 2, 1]) := by decide

/-! ## TNAN information (9.11.3.94), type 4, at least 3 octets -/

/-- Octet 3 flags (bit 1 TNGF ID ind, bit 2 SSID ind), then the optional TNGF ID
and SSID, each with a one-octet length. -/
structure TnanInformation where
  tngfId : Option Bytes
  ssid : Option Bytes
  deriving Repr, DecidableEq

namespace TnanInformation

/-- The SSID has at most 32 octets, each field fits its length octet and the
contents fit the length indicator of the IE. -/
@[req "REQ-24501-9.11.3.94-002"]
def WF (t : TnanInformation) : Prop :=
  (∀ b, t.tngfId = some b → b.length < 256) ∧ (∀ b, t.ssid = some b → b.length ≤ 32) ∧
    (t.tngfId.elim 0 (·.length + 1) + t.ssid.elim 0 (·.length + 1) + 1 ≤ 255)

/-- Bits 3 to 8 of octet 3 are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.94-001"]
def encode (t : TnanInformation) : Bytes :=
  octet (t.tngfId.isSome.toNat + 2 * t.ssid.isSome.toNat) ::
    (t.tngfId.elim [] encLV ++ t.ssid.elim [] encLV)

/-- An optional length-prefixed field. -/
def takeOpt (present : Bool) (bs : Bytes) : Option (Option Bytes × Bytes) :=
  if present then (takeLV bs).map fun (v, r) => (some v, r) else some (none, bs)

def decode : Bytes → Option TnanInformation
  | [] => none
  | f :: rest => do
    let (tngf, r1) ← takeOpt (bit f 1) rest
    let (ssid, r2) ← takeOpt (bit f 2) r1
    if r2 = [] ∧ ∀ s, ssid = some s → s.length ≤ 32 then pure ⟨tngf, ssid⟩ else none

theorem takeOpt_enc (o : Option Bytes) (r : Bytes) (h : ∀ b, o = some b → b.length < 256) :
    takeOpt o.isSome (o.elim [] encLV ++ r) = some (o, r) := by
  cases o with
  | none => simp [takeOpt]
  | some b => simp [takeOpt, takeLV_encLV b r (h b rfl)]

theorem decode_encode (t : TnanInformation) (h : t.WF) : decode t.encode = some t := by
  obtain ⟨a, s⟩ := t
  obtain ⟨h1, h2, -⟩ := h
  simp only at h1 h2
  have hf : ∀ (x y : Bool), bit (octet (x.toNat + 2 * y.toNat)) 1 = x ∧
      bit (octet (x.toNat + 2 * y.toNat)) 2 = y := by
    intro x y; cases x <;> cases y <;> decide
  have hs : ∀ b, s = some b → b.length < 256 := fun b hb => by
    have := h2 b hb; omega
  rw [encode]
  simp only [decode, (hf a.isSome s.isSome).1, (hf a.isSome s.isSome).2]
  rw [← List.append_nil (s.elim [] encLV), takeOpt_enc a _ h1]
  simp only [Option.bind_eq_bind]
  dsimp only [Option.bind]
  rw [takeOpt_enc s [] hs]
  simp only [true_and]
  cases s with
  | none => simp
  | some b => simp [h2 b rfl]

end TnanInformation

/-- TNGF ID "ab" and SSID "x": flags 0x03. -/
example : TnanInformation.decode [3, 2, 0x61, 0x62, 1, 0x78] =
    some ⟨some [0x61, 0x62], some [0x78]⟩ := by decide

/-! ## RAN timing synchronization (9.11.3.95), type 4, length 3 -/

/-- Bit 1 of octet 3: reconnection requested. -/
structure RanTimingSynchronization where
  recReq : Bool
  deriving Repr, DecidableEq

namespace RanTimingSynchronization

/-- Bits 2 to 8 of octet 3 are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.95-001"]
def encode (r : RanTimingSynchronization) : Bytes := [octet r.recReq.toNat]

def decode : Bytes → Option RanTimingSynchronization
  | [b] => some ⟨bit b 1⟩
  | _ => none

theorem decode_encode (r : RanTimingSynchronization) : decode r.encode = some r := by
  obtain ⟨b⟩ := r
  cases b <;> decide

end RanTimingSynchronization

example : RanTimingSynchronization.encode ⟨true⟩ = [1] := by decide

/-! ## Extended LADN information (9.11.3.96), type 6, 3 to 1787 octets -/

/-- One LADN: DNN value (value part of the DNN IE, opaque), S-NSSAI, and the 5GS
tracking area identity list (value part of 9.11.3.9, opaque). Each is preceded by
a one-octet length. -/
structure Ladn where
  dnn : Bytes
  snssai : SNssai
  taiList : Bytes
  deriving Repr, DecidableEq

namespace Ladn

def WF (l : Ladn) : Prop := l.dnn.length < 256 ∧ l.taiList.length < 256

def ser (l : Ladn) : Bytes := encLV l.dnn ++ encLV l.snssai.encode ++ encLV l.taiList

def parse : Parser Ladn := fun bs => do
  let (dnn, r1) ← takeLV bs
  let (s, r2) ← parseLV SNssai.decode r1
  let (tai, r3) ← takeLV r2
  pure (⟨dnn, s, tai⟩, r3)

theorem parse_ser (l : Ladn) (h : l.WF) (r : Bytes) : parse (l.ser ++ r) = some (l, r) := by
  obtain ⟨d, s, t⟩ := l
  obtain ⟨hd, ht⟩ := h
  simp only [ser, List.append_assoc]
  simp [parse, takeLV_encLV d _ hd, parseLV_enc SNssai.decode s _ (length_snssai_encode_lt s)
    (SNssai.decode_encode s), takeLV_encLV t r ht]

end Ladn

structure ExtendedLadnInformation where
  ladns : List Ladn
  deriving Repr, DecidableEq

namespace ExtendedLadnInformation

/-- At most 8 LADNs; the contents fit 1784 octets (1787 minus IEI and length). -/
def WF (e : ExtendedLadnInformation) : Prop :=
  e.ladns.length ≤ 8 ∧ (∀ l ∈ e.ladns, l.WF) ∧ (e.ladns.flatMap Ladn.ser).length ≤ 1784

def encode (e : ExtendedLadnInformation) : Bytes := e.ladns.flatMap Ladn.ser

/-- "The UE shall store the complete list as received. If more than 8 LADNs are
included, the UE shall store the first 8 LADNs and ignore the remaining octets." -/
@[req "REQ-24501-9.11.3.96-001" "REQ-24501-9.11.3.96-002"]
def decode (bs : Bytes) : Option ExtendedLadnInformation :=
  (parseMany Ladn.parse 8 bs).map ExtendedLadnInformation.mk

theorem decode_encode (e : ExtendedLadnInformation) (h : e.WF) : decode e.encode = some e := by
  obtain ⟨ls⟩ := e
  obtain ⟨h1, h2, -⟩ := h
  have hne : ∀ a, a.WF → Ladn.ser a ≠ [] := by intro a _; simp [Ladn.ser, encLV]
  simp only [decode, encode]
  rw [parseMany_flatMap Ladn.parse Ladn.ser Ladn.WF hne Ladn.parse_ser ls 8 h2 h1]
  rfl

/-- Only the first eight LADNs are kept when more are received. -/
theorem decode_truncates (ls : List Ladn) (h : ∀ l ∈ ls, l.WF) (h9 : 8 < ls.length) :
    (decode (ls.flatMap Ladn.ser)).map (·.ladns.length) = some 8 := by
  have key : ∀ (n : Nat) (xs : List Ladn), (∀ l ∈ xs, l.WF) → n ≤ xs.length →
      (parseMany Ladn.parse n (xs.flatMap Ladn.ser)).map List.length = some n := by
    intro n
    induction n with
    | zero => intro xs _ _; simp [parseMany]
    | succ n ih =>
      intro xs hx hn
      cases xs with
      | nil => simp at hn
      | cons x xs =>
        have hxw := hx x (by simp)
        obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil
          (show Ladn.ser x ≠ [] by simp [Ladn.ser, encLV])
        have h1 := Ladn.parse_ser x hxw (xs.flatMap Ladn.ser)
        rw [hb] at h1
        simp only [List.flatMap_cons, hb, List.cons_append, parseMany] at h1 ⊢
        rw [h1]
        have := ih xs (fun y hy => hx y (by simp [hy])) (by simp at hn; omega)
        cases hp : parseMany Ladn.parse n (xs.flatMap Ladn.ser) with
        | none => simp [hp] at this
        | some l => simp [hp] at this ⊢; exact this
  have := key 8 ls h (by omega)
  simp only [decode, Option.map_map] at this ⊢
  cases hp : parseMany Ladn.parse 8 (ls.flatMap Ladn.ser) with
  | none => simp [hp] at this
  | some l => simpa [hp, Function.comp_def] using this

end ExtendedLadnInformation

/-- One LADN with DNN "a", S-NSSAI SST 1 and an (opaque) empty-list value 0x00. -/
example : (ExtendedLadnInformation.decode [1, 0x61, 1, 1, 1, 0x00]).map (·.ladns.length) =
    some 1 := by decide

/-! ## Alternative NSSAI (9.11.3.97), type 4, 2 to 146 octets -/

/-- One entry: S-NSSAI to be replaced and the alternative S-NSSAI, each with a
one-octet length. -/
structure AlternativeEntry where
  replaced : SNssai
  alternative : SNssai
  deriving Repr, DecidableEq

namespace AlternativeEntry

def ser (e : AlternativeEntry) : Bytes := encLV e.replaced.encode ++ encLV e.alternative.encode

def parse : Parser AlternativeEntry := fun bs => do
  let (a, r1) ← parseLV SNssai.decode bs
  let (b, r2) ← parseLV SNssai.decode r1
  pure (⟨a, b⟩, r2)

theorem parse_ser (e : AlternativeEntry) (r : Bytes) : parse (e.ser ++ r) = some (e, r) := by
  obtain ⟨a, b⟩ := e
  simp only [ser, List.append_assoc]
  simp [parse, parseLV_enc SNssai.decode a _ (length_snssai_encode_lt a) (SNssai.decode_encode a),
    parseLV_enc SNssai.decode b _ (length_snssai_encode_lt b) (SNssai.decode_encode b)]

end AlternativeEntry

structure AlternativeNssai where
  entries : List AlternativeEntry
  deriving Repr, DecidableEq

namespace AlternativeNssai

/-- "The number of entries shall not exceed eight." -/
@[req "REQ-24501-9.11.3.97-001"]
def WF (a : AlternativeNssai) : Prop := a.entries.length ≤ 8

def encode (a : AlternativeNssai) : Bytes := a.entries.flatMap AlternativeEntry.ser

/-- More than eight entries are rejected. -/
def decode (bs : Bytes) : Option AlternativeNssai :=
  (parseAll AlternativeEntry.parse bs).bind fun es => (bounded 0 8 es).map AlternativeNssai.mk

theorem decode_encode (a : AlternativeNssai) (h : a.WF) : decode a.encode = some a := by
  obtain ⟨es⟩ := a
  have hne : ∀ a : AlternativeEntry, True → AlternativeEntry.ser a ≠ [] := by
    intro a _; simp [AlternativeEntry.ser, encLV]
  simp only [decode, encode]
  rw [parseAll_flatMap _ _ (fun _ => True) hne (fun a _ r => AlternativeEntry.parse_ser a r) es
    (by simp), Option.bind_some, bounded_of _ _ _ ⟨Nat.zero_le _, h⟩]
  rfl

end AlternativeNssai

/-- Replace SST 1 by SST 2: octets 03 01 01 03 01 02 ... in the IE; value part below. -/
example : (AlternativeNssai.decode [1, 1, 1, 2]).map (·.entries.length) = some 1 := by decide

/-! ## Type 6 IE container (9.11.3.98), type 6, at least 6 octets -/

/-- A type 6 IE in TLV-E format: IEI (any value 00 to FF), two-octet length, value. -/
structure Type6Ie where
  iei : UInt8
  value : Bytes
  deriving Repr, DecidableEq

namespace Type6Ie

/-- "The sender of this information element shall encode each type 6 IE included
in the contents in format TLV-E." -/
@[req "REQ-24501-9.11.3.98-001"]
def ser (t : Type6Ie) : Bytes := t.iei :: encLVE t.value

def parse : Parser Type6Ie
  | [] => none
  | i :: r => (takeLVE r).map fun (v, r') => (⟨i, v⟩, r')

theorem parse_ser (t : Type6Ie) (h : t.value.length < 65536) (r : Bytes) :
    parse (t.ser ++ r) = some (t, r) := by
  obtain ⟨i, v⟩ := t
  simp only [ser] at *
  simp [parse, takeLVE_encLVE v r h]

end Type6Ie

structure Type6IeContainer where
  ies : List Type6Ie
  deriving Repr, DecidableEq

namespace Type6IeContainer

/-- At least one IE (minimum length 6 octets) and the contents fit the two-octet
length indicator. -/
def WF (c : Type6IeContainer) : Prop :=
  1 ≤ c.ies.length ∧ (∀ t ∈ c.ies, t.value.length < 65536) ∧
    (c.ies.flatMap Type6Ie.ser).length < 65536

/-- Every included type 6 IE is encoded by `Type6Ie.ser`. -/
def encode (c : Type6IeContainer) : Bytes := c.ies.flatMap Type6Ie.ser

def decode (bs : Bytes) : Option Type6IeContainer :=
  (parseAll Type6Ie.parse bs).bind fun l => (bounded 1 bs.length l).map Type6IeContainer.mk

theorem decode_encode (c : Type6IeContainer) (h : c.WF) : decode c.encode = some c := by
  obtain ⟨ies⟩ := c
  obtain ⟨h1, h2, -⟩ := h
  have hne : ∀ t : Type6Ie, t.value.length < 65536 → Type6Ie.ser t ≠ [] := by
    intro t _; simp [Type6Ie.ser]
  simp only [decode, encode]
  rw [parseAll_flatMap _ _ _ hne Type6Ie.parse_ser ies h2, Option.bind_some,
    bounded_of _ _ _ ⟨h1, length_le_flatMap _ ies (fun t ht => hne t (h2 t ht))⟩]
  rfl

end Type6IeContainer

/-- One IE with IEI 0x7F, length 1 and value 0x05: contents of 4 octets. -/
example : (Type6IeContainer.decode [0x7F, 0, 1, 5]).map (·.ies) = some [⟨0x7F, [5]⟩] := by
  decide

/-! ## Non-3GPP access path switching indication (9.11.3.99), type 4, length 3 -/

/-- Bit 1 of octet 3 (NAPS): non-3GPP access path switching supported. -/
structure Non3gppAccessPathSwitching where
  naps : Bool
  deriving Repr, DecidableEq

namespace Non3gppAccessPathSwitching

/-- Bits 2 to 8 of octet 3 are spare and coded as zero. -/
@[req "REQ-24501-9.11.3.99-001"]
def encode (x : Non3gppAccessPathSwitching) : Bytes := [octet x.naps.toNat]

def decode : Bytes → Option Non3gppAccessPathSwitching
  | [b] => some ⟨bit b 1⟩
  | _ => none

theorem decode_encode (x : Non3gppAccessPathSwitching) : decode x.encode = some x := by
  obtain ⟨b⟩ := x
  cases b <;> decide

end Non3gppAccessPathSwitching

example : Non3gppAccessPathSwitching.decode [1] = some ⟨true⟩ := by decide

end FiveGLean.TS24501.IE.Mm4
