/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# TS 24.501 clause 9.11.3 (part A): shared helpers, 5GMM capability, 5GS DRX parameters,
# 5GS identity type

Value parts only (no IEI, no length indicator). Every IE of this file has an
`encode`, a `decode` and a round-trip theorem `decode (encode x) = some x`
(or `decode (encode x) = x` when the decoder is total) for well-formed `x`.

* 9.11.3.1 5GMM capability
* 9.11.3.2A 5GS DRX parameters
* 9.11.3.3 5GS identity type
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Helpers -/

/-- A flag as a number. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]

theorem bit_of_field {o : UInt8} {i : Nat} {a : Bool} (h : field o i 1 = b2n a) : bit o i = a := by
  cases a <;> simp_all [bit, b2n]

/-- Field extraction from an octet built by `octet`. -/
theorem field_octet {v : Nat} (h : v < 256) (lo len : Nat) :
    field (octet v) lo len = v / 2 ^ (lo - 1) % 2 ^ len := by
  simp [field, toNat_octet h]

/-- `takeN n bs` splits the first `n` octets off. -/
def takeN (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

theorem takeN_append {n : Nat} {l : Bytes} (h : l.length = n) (r : Bytes) :
    takeN n (l ++ r) = some (l, r) := by
  subst h; simp [takeN]

/-- The "length and value" coding: one length octet and the value (at most 255 octets). -/
def lv (b : Bytes) : Bytes := octet b.length :: b

/-- Reads a length and value field off the front. -/
def takeLv : Bytes → Option (Bytes × Bytes)
  | [] => none
  | l :: r => takeN l.toNat r

theorem takeLv_lv {b : Bytes} (h : b.length < 256) (r : Bytes) :
    takeLv (lv b ++ r) = some (b, r) := by
  simp [lv, takeLv, toNat_octet h, takeN_append]

/-! ## PLMN identity (MCC and MNC digits, three octets) -/

/-- MCC and MNC digits as half octets (octets "MCC digit 2, MCC digit 1", "MNC digit 3,
MCC digit 3", "MNC digit 2, MNC digit 1"). The wire carries any half octet; the
well-formed values are the decimal digits (and `1111` for MNC digit 3 when the MNC
has two digits). -/
structure Plmn where
  mcc1 : Fin 16
  mcc2 : Fin 16
  mcc3 : Fin 16
  mnc1 : Fin 16
  mnc2 : Fin 16
  mnc3 : Fin 16
  deriving Repr, DecidableEq

namespace Plmn

/-- "BCD coding shall be used. The MNC shall consist of 2 or 3 digits." MNC digit 3 is
a digit or the filler `1111` (two-digit MNC). -/
@[req "REQ-24501-9.11.3.4-001" "REQ-24501-9.11.3.4-002" "REQ-24501-9.11.3.4-007"
  "REQ-24501-9.11.3.8-007"
  "REQ-24501-9.11.3.4-008" "REQ-24501-9.11.3.8-004" "REQ-24501-9.11.3.8-005"
  "REQ-24501-9.11.3.9-005" "REQ-24501-9.11.3.9-006" "REQ-24501-9.11.3.18A-001"
  "REQ-24501-9.11.3.18A-002"]
def wf (p : Plmn) : Prop :=
  p.mcc1.val < 10 ∧ p.mcc2.val < 10 ∧ p.mcc3.val < 10 ∧ p.mnc1.val < 10 ∧ p.mnc2.val < 10 ∧
  (p.mnc3.val < 10 ∨ p.mnc3.val = 15)

/-- The three octets: MCC digit 2/1, MNC digit 3 / MCC digit 3, MNC digit 2/1.
A two-digit MNC is coded with MNC digit 3 = `1111` (bits 5 to 8 of the second octet). -/
@[req "REQ-24501-9.11.3.4-003" "REQ-24501-9.11.3.4-009" "REQ-24501-9.11.3.9-007"
  "REQ-24501-9.11.3.9-008" "REQ-24501-9.11.3.8-008" "REQ-24501-9.11.3.18A-003"]
def encode (p : Plmn) : Bytes :=
  [ofNibbles p.mcc2 p.mcc1, ofNibbles p.mnc3 p.mcc3, ofNibbles p.mnc2 p.mnc1]

def ofOctets (a b c : UInt8) : Plmn := ⟨lo a, hi a, lo b, lo c, hi c, hi b⟩

def decode : Bytes → Option (Plmn × Bytes)
  | a :: b :: c :: r => some (ofOctets a b c, r)
  | _ => none

@[simp] theorem length_encode (p : Plmn) : p.encode.length = 3 := rfl

theorem decode_encode (p : Plmn) (r : Bytes) : decode (p.encode ++ r) = some (p, r) := by
  obtain ⟨a, b, c, d, e, f⟩ := p
  simp [encode, decode, ofOctets]

/-- The PLMN of two decimal digit strings; a two-digit MNC gets the filler. -/
def ofDigits (mcc : Fin 10 × Fin 10 × Fin 10) (mnc : List (Fin 10)) : Option Plmn :=
  match mnc with
  | [a, b] => some ⟨digitNibble mcc.1, digitNibble mcc.2.1, digitNibble mcc.2.2,
      digitNibble a, digitNibble b, filler⟩
  | [a, b, c] => some ⟨digitNibble mcc.1, digitNibble mcc.2.1, digitNibble mcc.2.2,
      digitNibble a, digitNibble b, digitNibble c⟩
  | _ => none

end Plmn

/-! ## Tracking area code (three octets, big endian) -/

/-- A tracking area code: 24 bits, bit 8 of the first octet is the most significant. -/
abbrev Tac := Fin (2 ^ 24)

namespace Tac

def encode (t : Tac) : Bytes := beEncode 3 t.val

def ofBytes (bs : Bytes) : Tac := ⟨beDecode bs % 2 ^ 24, Nat.mod_lt _ (by decide)⟩

@[simp] theorem length_encode (t : Tac) : t.encode.length = 3 := by simp [encode]

theorem ofBytes_encode (t : Tac) : ofBytes t.encode = t := by
  apply Fin.ext
  have h : t.val < 256 ^ 3 := by have := t.isLt; omega
  simp [ofBytes, encode, beDecode_beEncode_of_lt h, Nat.mod_eq_of_lt t.isLt]

end Tac

/-! ## 5GMM capability (9.11.3.1) -/

/-- The bits of the 5GMM capability IE (figure 9.11.3.1.1), named after the figure. Note:
N3 data has inverted polarity (0: supported). -/
inductive Cap where
  | sgc
  | iphcCpCiot
  | n3Data
  | cpCiot
  | restrictEc
  | lpp
  | hoAttach
  | s1Mode
  | racs
  | nssaa
  | lcs5g
  | v2xcnpc5
  | v2xcepc5
  | v2xUu
  | upCiot
  | srvcc5g
  | proseL2Relay
  | proseDc
  | proseDd
  | erNssai
  | ehcCpCiot
  | multipleUp
  | wusa
  | cag
  | pr
  | rpr
  | piv
  | ncr
  | nrPssi
  | proseL3Rmt
  | proseL2Rmt
  | proseL3Relay
  | mpsiu
  | uas
  | nsag
  | exCag
  | ssnpnsi
  | eventNotification
  | mint
  | nssrg
  | sbts
  | nsr
  | ladnDs
  | ranTiming
  | eci
  | esi
  | rcman
  | rcmap
  | proseL2End
  | proseL3U2URelay
  | proseL2U2URelay
  | rslps
  | sbns
  | unPer
  | a2xnpc5
  | a2xepc5
  | a2xUu
  | slvi
  | tempNs
  | supl
  | lcsUpp
  | pns
  | rslp
  | proseL3End
  | lpWuspsaiSi
  | atuc
  | rslppu
  | rslpvu
  | nsuc
  | rslpl
  | nvlSatnr
  | mcsiu
  | lwd
  | ef5l
  | mintEps
  | proseL2ImRelay
  | proseL3ImRelay
  | mlcsup
  | proseMci
  | ophpae
  | lcscdl
  | nonSatlsp
  deriving Repr, DecidableEq

/-- (octet, bit) of a capability bit in the figure of the clause. -/
def Cap.pos : Cap → Nat × Nat
  | .sgc => (3, 8)
  | .iphcCpCiot => (3, 7)
  | .n3Data => (3, 6)
  | .cpCiot => (3, 5)
  | .restrictEc => (3, 4)
  | .lpp => (3, 3)
  | .hoAttach => (3, 2)
  | .s1Mode => (3, 1)
  | .racs => (4, 8)
  | .nssaa => (4, 7)
  | .lcs5g => (4, 6)
  | .v2xcnpc5 => (4, 5)
  | .v2xcepc5 => (4, 4)
  | .v2xUu => (4, 3)
  | .upCiot => (4, 2)
  | .srvcc5g => (4, 1)
  | .proseL2Relay => (5, 8)
  | .proseDc => (5, 7)
  | .proseDd => (5, 6)
  | .erNssai => (5, 5)
  | .ehcCpCiot => (5, 4)
  | .multipleUp => (5, 3)
  | .wusa => (5, 2)
  | .cag => (5, 1)
  | .pr => (6, 8)
  | .rpr => (6, 7)
  | .piv => (6, 6)
  | .ncr => (6, 5)
  | .nrPssi => (6, 4)
  | .proseL3Rmt => (6, 3)
  | .proseL2Rmt => (6, 2)
  | .proseL3Relay => (6, 1)
  | .mpsiu => (7, 8)
  | .uas => (7, 7)
  | .nsag => (7, 6)
  | .exCag => (7, 5)
  | .ssnpnsi => (7, 4)
  | .eventNotification => (7, 3)
  | .mint => (7, 2)
  | .nssrg => (7, 1)
  | .sbts => (8, 8)
  | .nsr => (8, 7)
  | .ladnDs => (8, 6)
  | .ranTiming => (8, 5)
  | .eci => (8, 4)
  | .esi => (8, 3)
  | .rcman => (8, 2)
  | .rcmap => (8, 1)
  | .proseL2End => (9, 8)
  | .proseL3U2URelay => (9, 7)
  | .proseL2U2URelay => (9, 6)
  | .rslps => (9, 5)
  | .sbns => (9, 4)
  | .unPer => (9, 3)
  | .a2xnpc5 => (9, 2)
  | .a2xepc5 => (9, 1)
  | .a2xUu => (10, 8)
  | .slvi => (10, 7)
  | .tempNs => (10, 6)
  | .supl => (10, 5)
  | .lcsUpp => (10, 4)
  | .pns => (10, 3)
  | .rslp => (10, 2)
  | .proseL3End => (10, 1)
  | .lpWuspsaiSi => (11, 8)
  | .atuc => (11, 7)
  | .rslppu => (11, 6)
  | .rslpvu => (11, 5)
  | .nsuc => (11, 4)
  | .rslpl => (11, 3)
  | .nvlSatnr => (11, 2)
  | .mcsiu => (11, 1)
  | .lwd => (12, 8)
  | .ef5l => (12, 7)
  | .mintEps => (12, 6)
  | .proseL2ImRelay => (12, 5)
  | .proseL3ImRelay => (12, 4)
  | .mlcsup => (12, 3)
  | .proseMci => (12, 2)
  | .ophpae => (12, 1)
  | .lcscdl => (13, 4)
  | .nonSatlsp => (13, 1)

def Cap.all : List Cap :=
  [.sgc, .iphcCpCiot, .n3Data, .cpCiot, .restrictEc, .lpp, .hoAttach, .s1Mode, .racs, .nssaa, .lcs5g, .v2xcnpc5, .v2xcepc5, .v2xUu, .upCiot, .srvcc5g, .proseL2Relay, .proseDc, .proseDd, .erNssai, .ehcCpCiot, .multipleUp, .wusa, .cag, .pr, .rpr, .piv, .ncr, .nrPssi, .proseL3Rmt, .proseL2Rmt, .proseL3Relay, .mpsiu, .uas, .nsag, .exCag, .ssnpnsi, .eventNotification, .mint, .nssrg, .sbts, .nsr, .ladnDs, .ranTiming, .eci, .esi, .rcman, .rcmap, .proseL2End, .proseL3U2URelay, .proseL2U2URelay, .rslps, .sbns, .unPer, .a2xnpc5, .a2xepc5, .a2xUu, .slvi, .tempNs, .supl, .lcsUpp, .pns, .rslp, .proseL3End, .lpWuspsaiSi, .atuc, .rslppu, .rslpvu, .nsuc, .rslpl, .nvlSatnr, .mcsiu, .lwd, .ef5l, .mintEps, .proseL2ImRelay, .proseL3ImRelay, .mlcsup, .proseMci, .ophpae, .lcscdl, .nonSatlsp]

/-- Position of the capability in the value part: octet 3 is index 0. -/
def Cap.index (c : Cap) : Nat := c.pos.1 - 3

/-- Spare bits of octet `i` (index counted from octet 3): octet 13 has only bits 1 and 4
assigned, octets 14 and 15 are spare. -/
def spareMask (i : Nat) : UInt8 :=
  if i < 10 then 0 else if i = 10 then 0xF6 else 0xFF

def spareOk : Nat → Bytes → Bool
  | _, [] => true
  | i, o :: os => (o &&& spareMask i == 0) && spareOk (i + 1) os

/-- Value part of the 5GMM capability IE: octets 3 to 15 (at least octet 3, at most
13 octets, the maximum IE length being 15 octets). Octets that are not included are
read as zero. -/
structure Capability where
  octets : Bytes
  deriving Repr, DecidableEq

namespace Capability

/-- "Other bits in octet 13 and bits in octets 14 to 15 are spare and shall be coded as zero,
if the respective octet is included in the information element." Length 1 to 13 octets. -/
@[req "REQ-24501-9.11.3.1-001"]
def wf (c : Capability) : Prop :=
  1 ≤ c.octets.length ∧ c.octets.length ≤ 13 ∧ spareOk 0 c.octets = true

def encode (c : Capability) : Bytes := c.octets

def decode (bs : Bytes) : Option Capability :=
  if 1 ≤ bs.length ∧ bs.length ≤ 13 then some ⟨bs⟩ else none

theorem decode_encode (c : Capability) (h : c.wf) : decode c.encode = some c := by
  obtain ⟨hl, hu, -⟩ := h
  simp [decode, encode, hl, hu]

/-- Whether a capability bit is set (an octet that is not included counts as zero). -/
def isSet (c : Capability) (f : Cap) : Bool :=
  match c.octets[f.index]? with
  | some o => bit o f.pos.2
  | none => false

/-- The capability with exactly the given bits set, with the shortest length. -/
def ofFlags (fs : List Cap) : Capability :=
  let oct (i : Nat) : UInt8 :=
    fs.foldl (fun acc f => if f.index = i then acc ||| UInt8.ofNat (2 ^ (f.pos.2 - 1)) else acc) 0
  let all := (List.range 11).map oct
  let trimmed := (all.reverse.dropWhile (· == 0)).reverse
  ⟨if trimmed = [] then [0] else trimmed⟩

end Capability

-- S1 mode and 5GSRVCC supported; octet 3 = 0000 0001, octet 4 = 0000 0001.
#guard (Capability.ofFlags [.s1Mode, .srvcc5g]).octets = [1, 1]
#guard (Capability.ofFlags [.s1Mode, .srvcc5g]).isSet .srvcc5g
#guard !(Capability.ofFlags [.s1Mode]).isSet .srvcc5g
-- SGC (bit 8 of octet 3) and LCSCDL (bit 4 of octet 13).
#guard (Capability.ofFlags [.sgc, .lcscdl]).octets = [0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]
#guard (Capability.decode [0x81, 0x01]) = some ⟨[0x81, 0x01]⟩
#guard (Capability.decode []) = none
#guard (Capability.decode (List.replicate 14 0)) = none
example : (Capability.ofFlags [.sgc, .lcscdl]).wf := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## 5GS DRX parameters (9.11.3.2A) -/

/-- The DRX cycle parameter T. -/
inductive DrxValue where
  | notSpecified | t32 | t64 | t128 | t256
  deriving Repr, DecidableEq

namespace DrxValue

def toBits : DrxValue → Nat
  | notSpecified => 0 | t32 => 1 | t64 => 2 | t128 => 3 | t256 => 4

/-- "All other values shall be interpreted as "DRX value not specified" by this version of
the protocol." -/
@[req "REQ-24501-9.11.3.2A-001"]
def ofBits : Nat → DrxValue
  | 1 => t32 | 2 => t64 | 3 => t128 | 4 => t256 | _ => notSpecified

theorem ofBits_toBits (v : DrxValue) : ofBits v.toBits = v := by cases v <;> rfl

end DrxValue

/-- Value part of the 5GS DRX parameters IE: one octet, bits 8 to 5 spare. -/
structure DrxParameters where
  value : DrxValue
  deriving Repr, DecidableEq

namespace DrxParameters

/-- "Bits 5 to 8 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.2A-002"]
def encode (d : DrxParameters) : Bytes := [octet d.value.toBits]

/-- The receiver ignores the spare bits. -/
def decode : Bytes → Option DrxParameters
  | [o] => some ⟨DrxValue.ofBits (field o 1 4)⟩
  | _ => none

theorem decode_encode (d : DrxParameters) : decode d.encode = some d := by
  obtain ⟨v⟩ := d
  cases v <;> simp [encode, decode, DrxValue.toBits, field_octet, DrxValue.ofBits]

end DrxParameters

-- DRX cycle parameter T = 128: value part 0000 0011.
#guard (DrxParameters.encode ⟨.t128⟩) = [3]
#guard DrxParameters.decode [0xF9] = some ⟨.notSpecified⟩

/-! ## 5GS identity type (9.11.3.3), half octet -/

inductive IdentityType where
  | suci | guti5g | imei | stmsi5g | imeisv | macAddress | eui64
  deriving Repr, DecidableEq

namespace IdentityType

def toBits : IdentityType → Fin 8
  | suci => 1 | guti5g => 2 | imei => 3 | stmsi5g => 4 | imeisv => 5
  | macAddress => 6 | eui64 => 7

/-- "All other values are unused and shall be interpreted as "SUCI", if received by the UE." -/
@[req "REQ-24501-9.11.3.3-001"]
def ofBits : Fin 8 → IdentityType
  | 2 => guti5g | 3 => imei | 4 => stmsi5g | 5 => imeisv | 6 => macAddress | 7 => eui64
  | _ => suci

/-- The half octet: bit 4 spare (zero), type of identity in bits 3 to 1. -/
def encode (t : IdentityType) : Fin 16 := ⟨t.toBits.val, by have := t.toBits.isLt; omega⟩

def decode (n : Fin 16) : IdentityType := ofBits ⟨n.val % 8, by omega⟩

theorem decode_encode (t : IdentityType) : decode t.encode = t := by cases t <;> rfl

end IdentityType

example : IdentityType.encode .stmsi5g = 4 := rfl
example : IdentityType.decode 0 = .suci := rfl
example : IdentityType.decode 8 = .suci := rfl


end FiveGLean.TS24501.IE.Mm1
