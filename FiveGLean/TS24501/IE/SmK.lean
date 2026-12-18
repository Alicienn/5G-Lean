/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmBase

/-!
# TS 24.501 clause 9.11.4.41: Non-3GPP device information

The IE starts with the PDU session type value (octet 4) followed by one or more non-3GPP device
information entries (figures 9.11.4.41.1 and 9.11.4.41.2). The connection information of an entry
(figures 9.11.4.41.3 to 9.11.4.41.6) depends on the PDU session type of the IE.
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Port range lists -/

/-- Whether port ranges are present (the I4PRPI or I6PRPI indicator). -/
def hasR (rs : List (Nat × Nat)) : Bool := !rs.isEmpty

/-- The number of port ranges followed by the port ranges, absent for an empty list. -/
def rangesEnc (rs : List (Nat × Nat)) : Bytes :=
  match rs with
  | [] => []
  | _ => octet rs.length :: encodeItems portRangeBytes rs

def decRanges (present : Bool) (bs : Bytes) : Option (List (Nat × Nat) × Bytes) :=
  if present then
    match bs with
    | [] => Option.none
    | n :: r => decodeN decPortRange n.toNat r
  else some ([], bs)

def rangesWf (rs : List (Nat × Nat)) : Prop :=
  rs.length < 256 ∧ ∀ r ∈ rs, r.1 < 65536 ∧ r.2 < 65536

theorem decRanges_enc (rs : List (Nat × Nat)) (rest : Bytes) (h : rangesWf rs) :
    decRanges (hasR rs) (rangesEnc rs ++ rest) = some (rs, rest) := by
  obtain ⟨h1, h2⟩ := h
  cases rs with
  | nil => simp [decRanges, hasR, rangesEnc]
  | cons r rs' =>
    have hm : (r :: rs').length % 256 = (r :: rs').length := Nat.mod_eq_of_lt h1
    have := decodeN_encodeItems portRangeBytes decPortRange (fun r => r.1 < 65536 ∧ r.2 < 65536)
      (fun x rest hx => decPortRange_enc x rest hx) (r :: rs') rest h2
    simp only [decRanges, hasR, rangesEnc, List.isEmpty_cons, Bool.not_false, ite_true,
      List.cons_append, toNat_octet_mod, hm]
    exact this

/-! ## IPv6 address or prefix, IPv4 address indicator -/

/-- An IPv6 address (16 octets) or an IPv6 address with a prefix length (17 octets), or none. -/
inductive V6 where
  | absent
  | addr (a : Bytes)
  | withPrefix (a : Bytes) (len : UInt8)
  deriving Repr, DecidableEq

namespace V6

/-- The value of the I6APPI field. -/
def val : V6 → Nat
  | absent => 0
  | addr _ => 1
  | withPrefix _ _ => 2

def bytes : V6 → Bytes
  | absent => []
  | addr a => a
  | withPrefix a l => a ++ [l]

def dec (v : Nat) (bs : Bytes) : Option (V6 × Bytes) :=
  match v with
  | 0 => some (absent, bs)
  | 1 =>
    match split? 16 bs with
    | Option.none => Option.none
    | some (a, r) => some (addr a, r)
  | 2 =>
    match split? 16 bs with
    | some (a, l :: r) => some (withPrefix a l, r)
    | _ => Option.none
  | _ => Option.none

def wf : V6 → Prop
  | absent => True
  | addr a => a.length = 16
  | withPrefix a _ => a.length = 16

theorem val_le (v : V6) : v.val ≤ 2 := by cases v <;> simp [val]

theorem dec_bytes (v : V6) (rest : Bytes) (h : v.wf) :
    dec v.val (v.bytes ++ rest) = some (v, rest) := by
  cases v with
  | absent => simp [dec, val, bytes]
  | addr a => simp [dec, val, bytes, split?_append' _ _ _ h]
  | withPrefix a l =>
    simp only [wf] at h
    simp [dec, val, bytes, split?_append' _ _ _ h]

end V6

/-- The IPv4 address indicator of the IPv4v6 connection information (I4API, two bits): no
applicable address, an address included, or the PDU session IPv4 address applies. -/
inductive Api where
  | absent
  | included (a : Bytes)
  | pduSession
  deriving Repr, DecidableEq

namespace Api

def val : Api → Nat
  | absent => 0
  | included _ => 1
  | pduSession => 2

def bytes : Api → Bytes
  | included a => a
  | _ => []

def dec (v : Nat) (bs : Bytes) : Option (Api × Bytes) :=
  match v with
  | 0 => some (absent, bs)
  | 1 =>
    match split? 4 bs with
    | Option.none => Option.none
    | some (a, r) => some (included a, r)
  | 2 => some (pduSession, bs)
  | _ => Option.none

def wf : Api → Prop
  | included a => a.length = 4
  | _ => True

theorem val_le (v : Api) : v.val ≤ 2 := by cases v <;> simp [val]

theorem dec_bytes (v : Api) (rest : Bytes) (h : v.wf) :
    dec v.val (v.bytes ++ rest) = some (v, rest) := by
  cases v with
  | absent => simp [dec, val, bytes]
  | included a => simp [dec, val, bytes, split?_append' _ _ _ h]
  | pduSession => simp [dec, val, bytes]

end Api

/-! ## Connection information -/

/-- The connection information of one non-3GPP device, by PDU session type. -/
inductive ConnInfo where
  /-- Figure 9.11.4.41.3: optional IPv4 address (I4API) and port ranges (I4PRPI). -/
  | ipv4 (addr : Option Bytes) (ranges : List (Nat × Nat))
  /-- Figure 9.11.4.41.4: an IPv6 address or prefix (I6ATI) and port ranges (I6PRPI). -/
  | ipv6 (addr : V6) (ranges : List (Nat × Nat))
  /-- Figure 9.11.4.41.5. -/
  | ipv4v6 (v4 : Api) (r4 : List (Nat × Nat)) (v6 : V6) (r6 : List (Nat × Nat))
  /-- Figure 9.11.4.41.6: MAC address and optional VLAN tag ID (VTPI). -/
  | ethernet (mac : Bytes) (vlan : Option Nat)
  deriving Repr, DecidableEq

namespace ConnInfo

/-- The PDU session type value this connection information belongs to. -/
def kind : ConnInfo → Nat
  | ipv4 _ _ => 1
  | ipv6 _ _ => 2
  | ipv4v6 _ _ _ _ => 3
  | ethernet _ _ => 5

/-- "The number of port ranges for IPv4 field [...] shall be included if the I4PRPI field
indicates `One or more IPv4 port ranges included`", and likewise for IPv6: the presence
indicators are derived from the non-emptiness of the port range lists, and the count is emitted
exactly then. Spare bits are zero. -/
@[req "REQ-24501-9.11.4.41-001" "REQ-24501-9.11.4.41-002" "REQ-24501-9.11.4.41-003"
  "REQ-24501-9.11.4.41-004"]
def enc : ConnInfo → Bytes
  | ipv4 a rs => octet (bn a.isSome + 2 * bn (hasR rs)) :: (a.getD [] ++ rangesEnc rs)
  | ipv6 v rs =>
    octet (bn (decide (v.val = 2)) + 2 * bn (hasR rs)) :: (v.bytes ++ rangesEnc rs)
  | ipv4v6 v4 r4 v6 r6 =>
    octet (v4.val + 4 * bn (hasR r4) + 8 * v6.val + 32 * bn (hasR r6)) ::
      (v4.bytes ++ rangesEnc r4 ++ v6.bytes ++ rangesEnc r6)
  | ethernet mac vlan =>
    octet (bn vlan.isSome) :: (mac ++ ((vlan.map (beEncode 2)).getD []))

def dec4 (fl : UInt8) (r : Bytes) : Option ConnInfo :=
  if fld fl 2 6 ≠ 0 then Option.none else
  match optTake (flag fl 0) 4 r with
  | Option.none => Option.none
  | some (a, r1) =>
    match decRanges (flag fl 1) r1 with
    | some (rs, []) => some (ipv4 a rs)
    | _ => Option.none

def dec6 (fl : UInt8) (r : Bytes) : Option ConnInfo :=
  if fld fl 2 6 ≠ 0 then Option.none else
  match V6.dec (if flag fl 0 then 2 else 1) r with
  | Option.none => Option.none
  | some (v, r1) =>
    match decRanges (flag fl 1) r1 with
    | some (rs, []) => some (ipv6 v rs)
    | _ => Option.none

def dec46 (fl : UInt8) (r : Bytes) : Option ConnInfo :=
  if fld fl 6 2 ≠ 0 then Option.none else
  match Api.dec (fld fl 0 2) r with
  | Option.none => Option.none
  | some (a, r1) =>
    match decRanges (flag fl 2) r1 with
    | Option.none => Option.none
    | some (r4, r2) =>
      match V6.dec (fld fl 3 2) r2 with
      | Option.none => Option.none
      | some (v, r3) =>
        match decRanges (flag fl 5) r3 with
        | some (r6, []) => some (ipv4v6 a r4 v r6)
        | _ => Option.none

def decEth (fl : UInt8) (r : Bytes) : Option ConnInfo :=
  if fld fl 1 7 ≠ 0 then Option.none else
  match split? 6 r with
  | Option.none => Option.none
  | some (mac, r1) =>
    match optTake (flag fl 0) 2 r1 with
    | some (v, []) => some (ethernet mac (v.map beDecode))
    | _ => Option.none

/-- Decodes the connection information for the PDU session type value `k`. -/
def dec (k : Nat) (bs : Bytes) : Option ConnInfo :=
  match bs with
  | [] => Option.none
  | fl :: r =>
    match k with
    | 1 => dec4 fl r
    | 2 => dec6 fl r
    | 3 => dec46 fl r
    | 5 => decEth fl r
    | _ => Option.none

def wf : ConnInfo → Prop
  | ipv4 a rs => (∀ x, a = some x → x.length = 4) ∧ rangesWf rs
  | ipv6 v rs => v ≠ V6.absent ∧ v.wf ∧ rangesWf rs
  | ipv4v6 v4 r4 v6 r6 => v4.wf ∧ rangesWf r4 ∧ v6.wf ∧ rangesWf r6
  | ethernet mac vlan => mac.length = 6 ∧ ∀ v, vlan = some v → v < 65536

theorem dec_enc (c : ConnInfo) (h : c.wf) : dec c.kind c.enc = some c := by
  cases c with
  | ipv4 a rs =>
    obtain ⟨h1, h2⟩ := h
    have hb1 := bn_le a.isSome
    have hb2 := bn_le (hasR rs)
    have f0 : flag (octet (bn a.isSome + 2 * bn (hasR rs))) 0 = a.isSome := by
      rw [flag_octet_iff]; omega
    have f1 : flag (octet (bn a.isSome + 2 * bn (hasR rs))) 1 = hasR rs := by
      rw [flag_octet_iff]; omega
    have fs : fld (octet (bn a.isSome + 2 * bn (hasR rs))) 2 6 = 0 := by
      rw [fld_octet]; omega
    have ho := optTake_enc a 4 (rangesEnc rs) h1
    have hr := decRanges_enc rs [] h2
    simp only [List.append_nil] at hr
    simp only [kind, enc, dec, dec4, f0, f1, fs, ho, hr]
    simp
  | ipv6 v rs =>
    obtain ⟨h0, h1, h2⟩ := h
    have hb2 := bn_le (hasR rs)
    have hb1 := bn_le (decide (v.val = 2))
    have f0 : flag (octet (bn (decide (v.val = 2)) + 2 * bn (hasR rs))) 0 = decide (v.val = 2) := by
      rw [flag_octet_iff]; omega
    have f1 : flag (octet (bn (decide (v.val = 2)) + 2 * bn (hasR rs))) 1 = hasR rs := by
      rw [flag_octet_iff]; omega
    have fs : fld (octet (bn (decide (v.val = 2)) + 2 * bn (hasR rs))) 2 6 = 0 := by
      rw [fld_octet]; omega
    have hv : V6.dec (if decide (v.val = 2) = true then 2 else 1) (v.bytes ++ rangesEnc rs) =
        some (v, rangesEnc rs) := by
      cases v with
      | absent => exact absurd rfl h0
      | addr a => simpa [V6.val] using V6.dec_bytes (V6.addr a) (rangesEnc rs) h1
      | withPrefix a l => simpa [V6.val] using V6.dec_bytes (V6.withPrefix a l) (rangesEnc rs) h1
    have hr := decRanges_enc rs [] h2
    simp only [List.append_nil] at hr
    simp only [kind, enc, dec, dec6, f0, f1, fs, hv, hr]
    simp
  | ipv4v6 v4 r4 v6 r6 =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hb1 := bn_le (hasR r4)
    have hb2 := bn_le (hasR r6)
    have hv4 := Api.val_le v4
    have hv6 := V6.val_le v6
    have f2 : flag (octet (v4.val + 4 * bn (hasR r4) + 8 * v6.val + 32 * bn (hasR r6))) 2 =
        hasR r4 := by rw [flag_octet_iff]; omega
    have f5 : flag (octet (v4.val + 4 * bn (hasR r4) + 8 * v6.val + 32 * bn (hasR r6))) 5 =
        hasR r6 := by rw [flag_octet_iff]; omega
    have fs : fld (octet (v4.val + 4 * bn (hasR r4) + 8 * v6.val + 32 * bn (hasR r6))) 6 2 = 0 := by
      rw [fld_octet]; omega
    have fa : fld (octet (v4.val + 4 * bn (hasR r4) + 8 * v6.val + 32 * bn (hasR r6))) 0 2 =
        v4.val := by rw [fld_octet]; omega
    have fv : fld (octet (v4.val + 4 * bn (hasR r4) + 8 * v6.val + 32 * bn (hasR r6))) 3 2 =
        v6.val := by rw [fld_octet]; omega
    have hr6 := decRanges_enc r6 [] h4
    simp only [List.append_nil] at hr6
    have hr4 := decRanges_enc r4 (v6.bytes ++ rangesEnc r6) h2
    have ha := Api.dec_bytes v4 (rangesEnc r4 ++ (v6.bytes ++ rangesEnc r6)) h1
    have hv := V6.dec_bytes v6 (rangesEnc r6) h3
    simp only [kind, enc, dec, dec46, f2, f5, fs, fa, fv, ha, hr4, hv, hr6, List.append_assoc]
    simp
  | ethernet mac vlan =>
    obtain ⟨h1, h2⟩ := h
    have hb := bn_le vlan.isSome
    have f0 : flag (octet (bn vlan.isSome)) 0 = vlan.isSome := by
      rw [flag_octet_iff]; omega
    have fs : fld (octet (bn vlan.isSome)) 1 7 = 0 := by
      rw [fld_octet]; omega
    cases vlan with
    | none =>
      simp only [Option.isSome_none] at f0 fs
      simp only [kind, enc, dec, decEth, Option.isSome_none, Option.map_none, Option.getD_none,
        List.append_nil, f0, fs]
      simp [split?_self _ _ h1, optTake]
    | some v =>
      have hv : v < 256 ^ 2 := by simpa using h2 v rfl
      simp only [Option.isSome_some] at f0 fs
      simp only [kind, enc, dec, decEth, Option.isSome_some, Option.map_some, Option.getD_some,
        f0, fs]
      have e : mac ++ beEncode 2 v = mac ++ beEncode 2 v ++ [] := by simp
      simp [split?_append' _ _ _ h1, optTake, split?_self _ _ (length_beEncode 2 v),
        beDecode_beEncode, Nat.mod_eq_of_lt hv]

end ConnInfo

/-! ## The information element -/

/-- A non-3GPP device information entry: the device identifier (TS 23.003) and the optional
connection information. Without connection information the entry requests the suspension of QoS
differentiation for the identifier. -/
structure Device where
  id : Bytes
  conn : Option ConnInfo
  deriving Repr, DecidableEq

namespace Device

/-- Octet 5 is the length of the entry; octet 6 has bit 8 spare (coded as zero) and the length of
the identifier in bits 7 to 1 (figure 9.11.4.41.2). -/
def enc (d : Device) : Bytes :=
  lp8 (octet d.id.length :: (d.id ++ (d.conn.map ConnInfo.enc).getD []))

def dec (k : Nat) (bs : Bytes) : Option (Device × Bytes) :=
  match unlp8 bs with
  | some (n :: r, rest) =>
    -- the spare bit 8 of octet 6 is ignored
    match split? (fld n 0 7) r with
    | some (id, []) => some (⟨id, Option.none⟩, rest)
    | some (id, c :: cs) => (ConnInfo.dec k (c :: cs)).map (fun ci => (⟨id, some ci⟩, rest))
    | Option.none => Option.none
  | _ => Option.none

def wf (k : Nat) (d : Device) : Prop :=
  d.id.length < 128 ∧ (d.id.length + 1 + ((d.conn.map ConnInfo.enc).getD []).length) < 256 ∧
    ∀ c, d.conn = some c → c.wf ∧ c.kind = k

theorem dec_enc (k : Nat) (d : Device) (rest : Bytes) (h : d.wf k) :
    dec k (enc d ++ rest) = some (d, rest) := by
  obtain ⟨id, cn⟩ := d
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  have hm : fld (octet id.length) 0 7 = id.length := by
    rw [fld_octet]; omega
  have hl : (octet id.length :: (id ++ (cn.map ConnInfo.enc).getD [])).length < 256 := by
    simp only [List.length_cons, List.length_append]; omega
  cases cn with
  | none =>
    simp only [Option.map_none, Option.getD_none, List.append_nil] at hl
    simp [enc, dec, unlp8_lp8 _ _ hl, hm, split?_self _ _ rfl,
      split?_append' _ _ _ rfl]
  | some c =>
    obtain ⟨hw, hk⟩ := h3 c rfl
    have hd := ConnInfo.dec_enc c hw
    rw [hk] at hd
    have hne : ConnInfo.enc c ≠ [] := by cases c <;> simp [ConnInfo.enc]
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    simp only [Option.map_some, Option.getD_some] at hl ⊢
    simp only [enc, dec, Option.map_some, Option.getD_some]
    rw [unlp8_lp8 _ _ hl]
    simp only [hm]
    rw [split?_append' _ _ _ rfl, hx]
    rw [hx] at hd
    simp [hd]

end Device

/-- The Non-3GPP device information IE (value part): the PDU session type value (octet 4) and
the device entries. -/
structure NonThreeGppDeviceInfo where
  sessionType : Nat
  devices : List Device
  deriving Repr, DecidableEq

namespace NonThreeGppDeviceInfo

/-- PDU session type value: IPv4 (1), IPv6 (2), IPv4v6 (3), Ethernet (5); other values are
reserved. -/
def validType (k : Nat) : Bool := k == 1 || k == 2 || k == 3 || k == 5

def encode (n : NonThreeGppDeviceInfo) : Bytes :=
  octet n.sessionType :: encodeItems Device.enc n.devices

def decode : Bytes → Option NonThreeGppDeviceInfo
  | t :: r =>
    if fld t 3 5 ≠ 0 ∨ validType (fld t 0 3) = false then Option.none
    else
      match decodeAll (Device.dec (fld t 0 3)) r with
      | Option.none => Option.none
      | some [] => Option.none
      | some ds => some ⟨fld t 0 3, ds⟩
  | [] => Option.none

def wf (n : NonThreeGppDeviceInfo) : Prop :=
  validType n.sessionType = true ∧ n.devices ≠ [] ∧ ∀ d ∈ n.devices, d.wf n.sessionType

theorem decode_encode (n : NonThreeGppDeviceInfo) (h : n.wf) : decode n.encode = some n := by
  obtain ⟨k, ds⟩ := n
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  have hk : k < 6 := by
    simp only [validType, Bool.or_eq_true, beq_iff_eq] at h1; omega
  have fs : fld (octet k) 3 5 = 0 := by rw [fld_octet]; omega
  have ft : fld (octet k) 0 3 = k := by rw [fld_octet]; omega
  have := decodeAll_encodeItems Device.enc (Device.dec k) (Device.wf k)
    (fun d _ => by simp [Device.enc, lp8]) (Device.dec_enc k) ds h3
  simp only [encode, decode, fs, ft, h1, this]
  cases ds with
  | nil => exact absurd rfl h2
  | cons d ds' => simp [h1]

end NonThreeGppDeviceInfo

-- IPv4 session, device identifier "ab" (61 62) with IPv4 address 10.0.0.1 and port range
-- 1000 to 2000: entry length 0F, id length 02, id, flags 03, address, count 01, range.
#guard NonThreeGppDeviceInfo.encode
    ⟨1, [⟨[0x61, 0x62], some (.ipv4 (some [10, 0, 0, 1]) [(1000, 2000)])⟩]⟩ =
  [1, 0x0D, 2, 0x61, 0x62, 0x03, 10, 0, 0, 1, 1, 0x03, 0xE8, 0x07, 0xD0]
#guard NonThreeGppDeviceInfo.decode
    [1, 0x0D, 2, 0x61, 0x62, 0x03, 10, 0, 0, 1, 1, 0x03, 0xE8, 0x07, 0xD0] =
  some ⟨1, [⟨[0x61, 0x62], some (.ipv4 (some [10, 0, 0, 1]) [(1000, 2000)])⟩]⟩
-- Suspension of QoS differentiation: no connection information.
#guard NonThreeGppDeviceInfo.decode [1, 3, 2, 0x61, 0x62] =
  some ⟨1, [⟨[0x61, 0x62], Option.none⟩]⟩
-- Ethernet with MAC address and VLAN tag 5.
#guard NonThreeGppDeviceInfo.encode
    ⟨5, [⟨[0x61], some (.ethernet [1, 2, 3, 4, 5, 6] (some 5))⟩]⟩ =
  [5, 11, 1, 0x61, 0x01, 1, 2, 3, 4, 5, 6, 0, 5]
-- Reserved PDU session type value.
#guard NonThreeGppDeviceInfo.decode [4, 3, 2, 0x61, 0x62] = Option.none
-- IPv4v6: PDU session IPv4 address applies, IPv6 prefix, no port ranges.
#guard (ConnInfo.ipv4v6 .pduSession [] (.withPrefix (List.replicate 16 0x20) 64) []).enc =
  0x12 :: (List.replicate 16 0x20 ++ [64])
#guard ConnInfo.dec 2 (ConnInfo.ipv6 (.addr (List.replicate 16 1)) []).enc =
  some (.ipv6 (.addr (List.replicate 16 1)) [])

end FiveGLean.TS24501.IE.Sm
