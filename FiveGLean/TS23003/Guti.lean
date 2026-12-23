/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Basic
import FiveGLean.TS23003.Plmn
import FiveGLean.TS23003.Location

/-!
# TS 23.003 clauses 2.4 to 2.12: temporary identities

* 2.4 TMSI (32 bits, VLR/SGSN discrimination, NRI in bits 23 to 14, the
  forbidden all-ones value), 2.5 LMSI, 2.6 TLLI (table 1), 2.7 P-TMSI Signature.
* 2.8 GUTI = GUMMEI || M-TMSI, GUMMEI = MCC || MNC || MMEI, MMEI = MME Group ID
  || MME Code, S-TMSI = MMEC || M-TMSI, and the mappings between the GUTI and
  the RAI, P-TMSI and P-TMSI Signature of GERAN/UTRAN (2.8.2), in both
  directions, in the UE and in the network.
* 2.9 S-TMSI.
* 2.10 5G-GUTI = GUAMI || 5G-TMSI, GUAMI = MCC || MNC || AMF Region ID (8 bits)
  || AMF Set ID (10 bits) || AMF Pointer (6 bits), and the mappings between
  the 5G-GUTI and the GUTI (2.10.2), in the UE and in the AMF.
* 2.11 5G-S-TMSI = AMF Set ID || AMF Pointer || 5G-TMSI (48 bits).
* 2.12 Truncated 5G-S-TMSI (40 bits, configurable n and m).

Bit fields are natural numbers bounded by a power of two. Packing a structure
into a number (`toNat`) and unpacking (`ofNat`) are mutually inverse; the
mappings of the spec are functions between structures with the exact bit
positions of the text, proved invertible where the text makes them so.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003.Guti

open FiveGLean.Spec
open FiveGLean.TS23003.Location (Lai Rai Lac Rac)

/-! ## Bit-field helpers -/

/-- `a || b` where `b` has `w` bits. -/
def cat (a b w : Nat) : Nat := a * 2 ^ w + b

theorem cat_div (a b w : Nat) (hb : b < 2 ^ w) : cat a b w / 2 ^ w = a := by
  unfold cat
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hb,
    Nat.zero_add]

theorem cat_mod (a b w : Nat) (hb : b < 2 ^ w) : cat a b w % 2 ^ w = b := by
  unfold cat
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem cat_lt (a b k w : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ w) : cat a b w < 2 ^ (k + w) := by
  unfold cat
  rw [Nat.pow_add]
  have h1 : (a + 1) * 2 ^ w ≤ 2 ^ k * 2 ^ w := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1
  omega

/-! ## Clause 2.4: TMSI -/

/-- A TMSI consists of 4 octets. -/
abbrev Tmsi := Fin (2 ^ 32)

/-- The CN domain that allocated a TMSI. -/
inductive TmsiDomain where
  | vlr
  | sgsn
  deriving DecidableEq, Repr

/-- The two most significant bits of a 32 bit value. -/
def top2 (x : Nat) : Nat := x / 2 ^ 30

namespace Tmsi

/-- Discrimination between MSC-based and SGSN-based allocation: the two most
significant bits are `00`, `01` or `10` for the VLR and `11` for the SGSN. -/
@[req "REQ-23003-2.4-002"]
def domain (t : Tmsi) : TmsiDomain := if top2 t.val = 3 then .sgsn else .vlr

/-- The TMSI is in the code space of its domain. -/
def DomainOk (d : TmsiDomain) (t : Tmsi) : Prop := t.domain = d

/-- The network shall not allocate a TMSI with all 32 bits equal to 1. -/
@[req "REQ-23003-2.4-007"]
def NotAllOnes (t : Tmsi) : Prop := t.val ≠ 2 ^ 32 - 1

/-- A TMSI with all bits equal to 1 belongs to the SGSN code space, so every
TMSI of the VLR space is allocatable. -/
theorem notAllOnes_of_vlr (t : Tmsi) (h : t.domain = .vlr) : t.NotAllOnes := by
  unfold domain top2 at h
  unfold NotAllOnes
  split at h
  · cases h
  · omega

/-- The 10-bit NRI field (bits 23 to 14), read with a configured NRI length
`len` (0 to 10 bits): the most significant bit of the NRI is at bit 23 whatever
its length. -/
@[req "REQ-23003-2.4-004" "REQ-23003-2.4-005"]
def nriOf (len x : Nat) : Nat := x / 2 ^ (24 - len) % 2 ^ len

/-- The NRI of a TMSI of length `len`. -/
def nri (len : Nat) (t : Tmsi) : Nat := nriOf len t.val

/-- The NRI is part of the TMSI with the configured length and value. A length
of 0 bits means that the NRI is not used. -/
@[req "REQ-23003-2.4-003"]
def NriOk (len value : Nat) (t : Tmsi) : Prop :=
  len ≤ 10 ∧ (len = 0 ∨ t.nri len = value)

end Tmsi

/-- An NRI shorter than 10 bits is the top part of the 10-bit field (bits 23
down to 14): its most significant bit is in bit 23. -/
@[req "REQ-23003-2.4-005"]
theorem nriOf_left_aligned (len x : Nat) (hl : len ≤ 10) :
    Tmsi.nriOf len x = Tmsi.nriOf 10 x / 2 ^ (10 - len) := by
  unfold Tmsi.nriOf
  have h1 : x / 2 ^ (24 - len) = x / 2 ^ 14 / 2 ^ (10 - len) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have h2 : (2 : Nat) ^ 10 = 2 ^ (10 - len) * 2 ^ len := by rw [← Nat.pow_add]; congr 1; omega
  rw [h1]
  show _ = x / 2 ^ (24 - 10) % 2 ^ 10 / 2 ^ (10 - len)
  rw [h2, Nat.mod_mul_right_div_self]

/-- Writing an NRI of length `len` at bit 23 and reading it back. `hi` are the
bits 31 to 24 and `r` the bits below the NRI. -/
theorem nriOf_encode (len n hi r : Nat) (hl : len ≤ 24) (hn : n < 2 ^ len)
    (hr : r < 2 ^ (24 - len)) :
    Tmsi.nriOf len (hi * 2 ^ 24 + n * 2 ^ (24 - len) + r) = n := by
  unfold Tmsi.nriOf
  have h24 : (2 : Nat) ^ 24 = 2 ^ len * 2 ^ (24 - len) := by rw [← Nat.pow_add]; congr 1; omega
  have hk := Nat.two_pow_pos (24 - len)
  have : hi * 2 ^ 24 + n * 2 ^ (24 - len) + r = (hi * 2 ^ len + n) * 2 ^ (24 - len) + r := by
    rw [h24, Nat.add_mul, Nat.mul_assoc]
  rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hn

namespace Tmsi

/-- Clause 2.4: the TMSI shall be allocated only in ciphered form. -/
def CipheredOnly (ciphered : Bool) : Prop := ciphered = true

/-- All the conditions the network puts on a TMSI it allocates: code space of
its domain, NRI, all-ones excluded, ciphered transfer. -/
def Allocatable (d : TmsiDomain) (nriLen nriValue : Nat) (ciphered : Bool) (t : Tmsi) : Prop :=
  t.DomainOk d ∧ NriOk nriLen nriValue t ∧ t.NotAllOnes ∧ CipheredOnly ciphered

/-- Clause 2.4, restart: to avoid double allocation of TMSIs after a restart,
a bit field `[lo, lo + w)` of the TMSI is changed by the recovered node. If the
fields of the TMSIs allocated before and after the restart differ, no TMSI is
allocated twice. -/
def epochField (lo w : Nat) (t : Tmsi) : Nat := t.val / 2 ^ lo % 2 ^ w

theorem no_double_allocation_after_restart (lo w : Nat) (before after : List Tmsi)
    (eb ea : Nat) (hne : eb ≠ ea) (hb : ∀ t ∈ before, epochField lo w t = eb)
    (ha : ∀ t ∈ after, epochField lo w t = ea) : ∀ t ∈ before, t ∉ after := by
  intro t h1 h2
  exact hne ((hb t h1).symm.trans (ha t h2))

/-- Clause 2.4: an MS does not check whether an allocated TMSI belongs to the
range of the allocating node and uses it according to the specifications
whatever its value. -/
def msAccepts (_allocatingRange : Tmsi → Prop) (_t : Tmsi) : Prop := True

theorem msAccepts_independent_of_range (r r' : Tmsi → Prop) (t : Tmsi) :
    msAccepts r t ↔ msAccepts r' t := Iff.rfl

end Tmsi

/-! ## Clause 2.5: LMSI -/

/-- The LMSI consists of 4 octets. -/
abbrev Lmsi := Fin (2 ^ 32)

/-- The four octets of an LMSI, most significant first. -/
def Lmsi.octets (l : Lmsi) : List (Fin 256) :=
  [⟨l.val / 2 ^ 24, by have := l.isLt; omega⟩, ⟨l.val / 2 ^ 16 % 256, by omega⟩,
    ⟨l.val / 2 ^ 8 % 256, by omega⟩, ⟨l.val % 256, by omega⟩]

/-- The LMSI consists of 4 octets and may be allocated by the VLR: the octets sent for
the allocation the VLR made, if it made one. -/
@[req "REQ-23003-2.5-001"]
def vlrLmsiOctets (allocated : Option Lmsi) : Option (List (Fin 256)) :=
  allocated.map Lmsi.octets

/-- The VLR shall not allocate the value zero. -/
@[req "REQ-23003-2.5-002"]
def Lmsi.Allocatable (l : Lmsi) : Prop := l.val ≠ 0

/-- The value zero indicates that an LMSI parameter sent from the HLR to the VLR
shall not be interpreted. -/
@[req "REQ-23003-2.5-003"]
def Lmsi.interpret? (l : Lmsi) : Option Lmsi := if l.val = 0 then none else some l

theorem Lmsi.interpret?_allocatable (l : Lmsi) (h : l.Allocatable) : l.interpret? = some l := by
  have : l.val ≠ 0 := h
  simp [interpret?, this]

/-! ## Clause 2.7: P-TMSI Signature -/

/-- The P-TMSI Signature consists of 3 octets. -/
abbrev PtmsiSignature := Fin (2 ^ 24)

/-- The three octets of a P-TMSI Signature, most significant first. -/
def PtmsiSignature.octets (s : PtmsiSignature) : List (Fin 256) :=
  [⟨s.val / 2 ^ 16, by have := s.isLt; omega⟩, ⟨s.val / 2 ^ 8 % 256, by omega⟩,
    ⟨s.val % 256, by omega⟩]

/-- The P-TMSI Signature consists of 3 octets and may be allocated by the SGSN: the
octets sent for the allocation the SGSN made, if it made one. -/
@[req "REQ-23003-2.7-001"]
def sgsnSignatureOctets (allocated : Option PtmsiSignature) : Option (List (Fin 256)) :=
  allocated.map PtmsiSignature.octets

/-- The network shall not allocate a P-TMSI Signature with all 24 bits equal
to 1. -/
@[req "REQ-23003-2.7-002"]
def PtmsiSignature.Allocatable (s : PtmsiSignature) : Prop := s.val ≠ 2 ^ 24 - 1

/-! ## Clause 2.6 and 2.8.2.0: P-TMSI and TLLI -/

/-- A P-TMSI is 32 bits long. -/
abbrev Ptmsi := Fin (2 ^ 32)

/-- The two topmost bits of the P-TMSI are reserved and always `11`. -/
@[req "REQ-23003-2.8.2.0-001"]
def Ptmsi.Valid (p : Ptmsi) : Prop := top2 p.val = 3

instance (p : Ptmsi) : Decidable p.Valid := by unfold Ptmsi.Valid; infer_instance

/-- The 8 most significant bits of the NRI field of a P-TMSI (bits 23 to 16). -/
def Ptmsi.nri8 (p : Ptmsi) : Nat := p.val / 2 ^ 16 % 2 ^ 8

/-- The NRI of configured length `len` in a P-TMSI, bits 23 down to 14. -/
@[req "REQ-23003-2.8.2.0-003"]
def Ptmsi.nri (len : Nat) (p : Ptmsi) : Nat := Tmsi.nriOf len p.val

/-- The NRI length is limited to 8 bits for the mapping to the MME Code. -/
@[req "REQ-23003-2.8.2.1.2-003"]
def NriLengthMappable (len : Nat) : Prop := len ≤ 8

/-- With an NRI of at most 8 bits, the NRI is the top part of the 8-bit field
that is mapped to the MME Code. -/
theorem Ptmsi.nri_eq_nri8_shift (len : Nat) (p : Ptmsi) (h : NriLengthMappable len) :
    p.nri len = p.nri8 / 2 ^ (8 - len) := by
  unfold nri nri8 NriLengthMappable at *
  unfold Tmsi.nriOf
  have h1 : p.val / 2 ^ (24 - len) = p.val / 2 ^ 16 / 2 ^ (8 - len) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have h2 : (2 : Nat) ^ 8 = 2 ^ (8 - len) * 2 ^ len := by rw [← Nat.pow_add]; congr 1; omega
  rw [h1, h2, Nat.mod_mul_right_div_self]

/-- The TLLI is 32 bits long. -/
abbrev Tlli := Fin (2 ^ 32)

/-- The types of TLLI of table 1. `reserved` covers the reserved ranges and
the codespace left for other types of TLLI that may be introduced in the
future. -/
inductive TlliType where
  | localTlli
  | foreignTlli
  | randomTlli
  | auxiliaryTlli
  | reserved
  | partOfGRnti
  | randomGRnti
  /-- A range that table 1 does not list (`001x...`). -/
  | unlisted
  deriving DecidableEq, Repr

/-- The type of a TLLI according to table 1 (bits 31 to 27). -/
@[req "REQ-23003-2.6-001"]
def Tlli.type (t : Tlli) : TlliType :=
  if 3 * 2 ^ 30 ≤ t.val then .localTlli
  else if 2 ^ 31 ≤ t.val then .foreignTlli
  else if 15 * 2 ^ 27 ≤ t.val then .randomTlli
  else if 14 * 2 ^ 27 ≤ t.val then .auxiliaryTlli
  else if 8 * 2 ^ 27 ≤ t.val then .reserved
  else if 2 ^ 30 ≤ t.val then .unlisted
  else if 2 ^ 29 ≤ t.val then .unlisted
  else if 2 ^ 28 ≤ t.val then .randomGRnti
  else .partOfGRnti

/-- Local TLLI: bits 31 and 30 set to 1, bits 29 to 0 copied from the P-TMSI. -/
def Tlli.local (p : Ptmsi) : Tlli := ⟨3 * 2 ^ 30 + p.val % 2 ^ 30, by omega⟩

/-- Foreign TLLI: bit 31 set to 1, bit 30 set to 0, bits 29 to 0 copied from
the P-TMSI. -/
def Tlli.foreign (p : Ptmsi) : Tlli := ⟨2 * 2 ^ 30 + p.val % 2 ^ 30, by omega⟩

/-- Random TLLI: bit 31 is 0, bits 30 to 27 are 1, bits 26 to 0 random. -/
def Tlli.random (r : Fin (2 ^ 27)) : Tlli := ⟨15 * 2 ^ 27 + r.val, by omega⟩

/-- Auxiliary TLLI: bit 31 is 0, bits 30 to 28 are 1, bit 27 is 0, bits 26 to 0
assigned by the SGSN. -/
def Tlli.auxiliary (a : Fin (2 ^ 27)) : Tlli := ⟨14 * 2 ^ 27 + a.val, by omega⟩

theorem Tlli.type_local (p : Ptmsi) : (Tlli.local p).type = .localTlli := by
  have := p.isLt
  unfold type Tlli.local
  dsimp only
  repeat' split
  all_goals first | rfl | omega

theorem Tlli.type_foreign (p : Ptmsi) : (Tlli.foreign p).type = .foreignTlli := by
  have := p.isLt
  unfold type Tlli.foreign
  dsimp only
  repeat' split
  all_goals first | rfl | omega

theorem Tlli.type_random (r : Fin (2 ^ 27)) : (Tlli.random r).type = .randomTlli := by
  have := r.isLt
  unfold type Tlli.random
  dsimp only
  repeat' split
  all_goals first | rfl | omega

theorem Tlli.type_auxiliary (a : Fin (2 ^ 27)) : (Tlli.auxiliary a).type = .auxiliaryTlli := by
  have := a.isLt
  unfold type Tlli.auxiliary
  dsimp only
  repeat' split
  all_goals first | rfl | omega

/-- Local and foreign TLLIs carry bits 29 to 0 of the P-TMSI. -/
theorem Tlli.local_low (p : Ptmsi) : (Tlli.local p).val % 2 ^ 30 = p.val % 2 ^ 30 := by
  simp only [Tlli.local]; omega

theorem Tlli.foreign_low (p : Ptmsi) : (Tlli.foreign p).val % 2 ^ 30 = p.val % 2 ^ 30 := by
  simp only [Tlli.foreign]; omega

/-- The old MME replaces the two topmost bits of a TLLI by `11` before mapping
it to a GUTI (clause 2.8.2.1.3). -/
def Tlli.withTopBits11 (t : Tlli) : Ptmsi := ⟨3 * 2 ^ 30 + t.val % 2 ^ 30, by omega⟩

theorem Tlli.withTopBits11_foreign (p : Ptmsi) :
    (Tlli.foreign p).withTopBits11 = ⟨3 * 2 ^ 30 + p.val % 2 ^ 30, by omega⟩ := by
  apply Fin.ext; simp only [withTopBits11, Tlli.foreign]; omega

theorem Tlli.withTopBits11_valid (t : Tlli) : t.withTopBits11.Valid := by
  simp only [Ptmsi.Valid, top2, withTopBits11]; omega

/-! ## Clause 2.8.1: GUTI, GUMMEI, MMEI, S-TMSI -/

/-- The M-TMSI identifies the mobile within the MME; it is 32 bits long. -/
@[req "REQ-23003-2.8.1-009"]
abbrev Mtmsi := Fin (2 ^ 32)

/-- The MME Group ID is 16 bits long. -/
@[req "REQ-23003-2.8.1-010"]
abbrev Mmegi := Fin (2 ^ 16)

/-- The MME Code is 8 bits long. -/
@[req "REQ-23003-2.8.1-011"]
abbrev Mmec := Fin (2 ^ 8)

/-- MMEI = MME Group ID || MME Code. -/
@[req "REQ-23003-2.8.1-003"]
structure Mmei where
  groupId : Mmegi
  code : Mmec
  deriving DecidableEq, Repr

/-- GUMMEI = MCC || MNC || MMEI. The MCC and MNC have the same field size as
in earlier 3GPP systems. -/
@[req "REQ-23003-2.8.1-002" "REQ-23003-2.8.1-008"]
structure Gummei where
  plmn : PlmnId
  mmei : Mmei
  deriving DecidableEq, Repr

/-- GUTI = GUMMEI || M-TMSI. -/
@[req "REQ-23003-2.8.1-004"]
structure Guti where
  gummei : Gummei
  mtmsi : Mtmsi
  deriving DecidableEq, Repr

/-- S-TMSI = MMEC || M-TMSI (40 bits), used for paging. -/
@[req "REQ-23003-2.8.1-005" "REQ-23003-2.9-001"]
structure STmsi where
  mmec : Mmec
  mtmsi : Mtmsi
  deriving DecidableEq, Repr

namespace Mmei

/-- MMEI as a 24-bit number. -/
def toNat (m : Mmei) : Nat := cat m.groupId.val m.code.val 8

def ofNat (n : Fin (2 ^ 24)) : Mmei :=
  ⟨⟨n.val / 2 ^ 8, by omega⟩, ⟨n.val % 2 ^ 8, by omega⟩⟩

theorem toNat_lt (m : Mmei) : m.toNat < 2 ^ 24 := by
  have := m.groupId.isLt; have := m.code.isLt; unfold toNat cat; omega

theorem ofNat_toNat (m : Mmei) : ofNat ⟨m.toNat, m.toNat_lt⟩ = m := by
  have := m.groupId.isLt; have := m.code.isLt
  obtain ⟨⟨g, hg⟩, ⟨c, hc⟩⟩ := m
  simp only [ofNat, toNat, cat] at *
  congr 2 <;> omega

theorem toNat_ofNat (n : Fin (2 ^ 24)) : (ofNat n).toNat = n.val := by
  simp only [ofNat, toNat, cat]; omega

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  have ha := ofNat_toNat a
  have hb := ofNat_toNat b
  have : (⟨a.toNat, a.toNat_lt⟩ : Fin (2 ^ 24)) = ⟨b.toNat, b.toNat_lt⟩ := Fin.ext h
  rw [← ha, ← hb, this]

end Mmei

theorem Guti.ext_vals {g h : Guti} (hp : g.gummei.plmn = h.gummei.plmn)
    (hg : g.gummei.mmei.groupId.val = h.gummei.mmei.groupId.val)
    (hc : g.gummei.mmei.code.val = h.gummei.mmei.code.val) (hm : g.mtmsi.val = h.mtmsi.val) :
    g = h := by
  obtain ⟨⟨p, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩, ⟨m, hm'⟩⟩ := g
  obtain ⟨⟨p', ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩⟩, ⟨m', hm''⟩⟩ := h
  simp only at hp hg hc hm
  subst hp hg hc hm
  rfl

theorem Rai.ext_vals {r s : Rai} (hp : r.lai.plmn = s.lai.plmn)
    (hl : r.lai.lac.val = s.lai.lac.val) (hc : r.rac.val = s.rac.val) : r = s := by
  obtain ⟨⟨p, ⟨a, ha⟩⟩, ⟨b, hb⟩⟩ := r
  obtain ⟨⟨p', ⟨a', ha'⟩⟩, ⟨b', hb'⟩⟩ := s
  simp only at hp hl hc
  subst hp hl hc
  rfl

namespace Guti

/-- The S-TMSI of a GUTI: MMEC and M-TMSI. -/
@[req "REQ-23003-2.8.1-005"]
def sTmsi (g : Guti) : STmsi := ⟨g.gummei.mmei.code, g.mtmsi⟩

/-- The PLMN-independent part of the GUTI, MMEI || M-TMSI, as a 56-bit
number. -/
def payload (g : Guti) : Nat := cat g.gummei.mmei.toNat g.mtmsi.val 32

theorem payload_lt (g : Guti) : g.payload < 2 ^ 56 := by
  have := g.gummei.mmei.toNat_lt; have := g.mtmsi.isLt; unfold payload cat; omega

def ofPayload (p : PlmnId) (n : Fin (2 ^ 56)) : Guti :=
  ⟨⟨p, Mmei.ofNat ⟨n.val / 2 ^ 32, by omega⟩⟩, ⟨n.val % 2 ^ 32, by omega⟩⟩

theorem ofPayload_payload (g : Guti) : ofPayload g.gummei.plmn ⟨g.payload, g.payload_lt⟩ = g := by
  obtain ⟨⟨p, m⟩, ⟨t, ht⟩⟩ := g
  have hm := m.toNat_lt
  have h1 : (m.toNat * 2 ^ 32 + t) / 2 ^ 32 = m.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht]; omega
  have h2 : (m.toNat * 2 ^ 32 + t) % 2 ^ 32 = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  simp only [ofPayload, payload, cat, h1, h2]
  have := Mmei.ofNat_toNat m
  simp only [this]

theorem payload_ofPayload (p : PlmnId) (n : Fin (2 ^ 56)) : (ofPayload p n).payload = n.val := by
  simp only [ofPayload, payload, cat, Mmei.toNat_ofNat]; omega

/-- The GUTI is determined by its PLMN and its payload. -/
theorem ext_payload {g h : Guti} (hp : g.gummei.plmn = h.gummei.plmn)
    (h2 : g.payload = h.payload) : g = h := by
  have a := ofPayload_payload g
  have b := ofPayload_payload h
  have e : (⟨g.payload, g.payload_lt⟩ : Fin (2 ^ 56)) = ⟨h.payload, h.payload_lt⟩ := Fin.ext h2
  calc g = ofPayload g.gummei.plmn ⟨g.payload, g.payload_lt⟩ := a.symm
    _ = ofPayload h.gummei.plmn ⟨h.payload, h.payload_lt⟩ := by rw [hp, e]
    _ = h := b

end Guti

namespace STmsi

def toNat (s : STmsi) : Nat := cat s.mmec.val s.mtmsi.val 32

theorem toNat_lt (s : STmsi) : s.toNat < 2 ^ 40 := by
  have := s.mmec.isLt; have := s.mtmsi.isLt; unfold toNat cat; omega

def ofNat (n : Fin (2 ^ 40)) : STmsi :=
  ⟨⟨n.val / 2 ^ 32, by omega⟩, ⟨n.val % 2 ^ 32, by omega⟩⟩

theorem ofNat_toNat (s : STmsi) : ofNat ⟨s.toNat, s.toNat_lt⟩ = s := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := s
  simp only [ofNat, toNat, cat]
  congr 2 <;> omega

theorem toNat_ofNat (n : Fin (2 ^ 40)) : (ofNat n).toNat = n.val := by
  simp only [ofNat, toNat, cat]; omega

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  have ha := ofNat_toNat a
  have hb := ofNat_toNat b
  have : (⟨a.toNat, a.toNat_lt⟩ : Fin (2 ^ 40)) = ⟨b.toNat, b.toNat_lt⟩ := Fin.ext h
  rw [← ha, ← hb, this]

end STmsi

/-- The S-TMSI is the low 40 bits of the GUTI payload (MMEC || M-TMSI). -/
theorem Guti.sTmsi_toNat (g : Guti) : g.sTmsi.toNat = g.payload % 2 ^ 40 := by
  have := g.gummei.mmei.code.isLt; have := g.gummei.mmei.groupId.isLt
  have := g.mtmsi.isLt
  simp only [sTmsi, STmsi.toNat, payload, Mmei.toNat, cat]
  omega

/-- Clause 2.8.1: within an MME pool area the MMEC is unique, also within the
area of overlapping pool areas. An entry gives the pool area, the MMEC, the
MME that owns it, and the areas (atoms of type `τ`) the pool covers. -/
structure MmeEntry (τ ι : Type) where
  pool : Nat
  mmec : Mmec
  owner : ι

/-- The operator shall ensure that the MMEC is unique within the MME pool
area and, if overlapping pool areas are in use, unique within the area of
overlapping MME pools. `poolArea` gives the atoms (e.g. tracking areas) of a
pool. -/
@[req "REQ-23003-2.8.1-006"]
def MmecUnique {τ ι : Type} (poolArea : Nat → List τ) (es : List (MmeEntry τ ι)) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es, e.mmec = f.mmec →
    (e.pool = f.pool ∨ ∃ a, a ∈ poolArea e.pool ∧ a ∈ poolArea f.pool) → e.owner = f.owner

/-- Clauses 2.8.1 and 2.10.1: the GUTI supports subscriber identity
confidentiality. Modelled as: the identities successively allocated to the
same subscriber (indexed by `ι`, with reallocation counter) differ, so that
the temporary identity cannot serve as a permanent one. -/
def GutiReallocated {ι : Type} (alloc : ι → Nat → Guti) : Prop :=
  ∀ i n, alloc i n ≠ alloc i (n + 1)

/-- Paging uses the shortened form: the S-TMSI is a function of the GUTI. -/
def pagingIdentity (g : Guti) : STmsi := g.sTmsi

/-! ## Clause 2.8.2: mapping between GUTI and RAI, P-TMSI, P-TMSI Signature -/

/-- The SGSN may be an S4 SGSN or a Gn/Gp SGSN. -/
inductive SgsnKind where
  | s4
  | gnGp
  deriving DecidableEq, Repr

/-- In the case of a combined MME-SGSN node the same or different values of
NRI and MME Code may be used: no relation is imposed. -/
def CombinedNodeIdentities (_nri : Nat) (_mmec : Mmec) : Prop := True

/-- The M-TMSI bits used for handover to GERAN/UTRAN are `11`. -/
def Mtmsi.HandoverCapable (m : Mtmsi) : Prop := top2 m.val = 3

/-- For a UE that may hand over to GERAN/UTRAN (`mayHandover`, from the
subscription and the UE capabilities), the two topmost bits of the M-TMSI are
set to `11`. -/
@[req "REQ-23003-2.8.2.0-002"]
def Mtmsi.SetForHandover (mayHandover : Bool) (m : Mtmsi) : Prop :=
  mayHandover = true → m.HandoverCapable

/-- Result of the mapping of a GUTI in the UE (clause 2.8.2.1.2): the RAI, the
P-TMSI and the 8 most significant bits of the P-TMSI Signature. The
remaining two octets of the signature are filled by the UE. -/
structure UtranIdentity where
  rai : Rai
  ptmsi : Ptmsi
  sigTop : Fin (2 ^ 8)
  deriving DecidableEq, Repr

theorem UtranIdentity.ext_vals {u v : UtranIdentity} (hr : u.rai = v.rai)
    (hp : u.ptmsi.val = v.ptmsi.val) (hs : u.sigTop.val = v.sigTop.val) : u = v := by
  obtain ⟨r, ⟨p, hp'⟩, ⟨s, hs'⟩⟩ := u
  obtain ⟨r', ⟨p', hp''⟩, ⟨s', hs''⟩⟩ := v
  simp only at hr hp hs
  subst hr hp hs
  rfl

/-- Clause 2.8.2.1.2, mapping of the GUTI in the UE to GERAN/UTRAN:

* MCC, MNC map to MCC, MNC; MME Group ID maps to LAC; MME Code maps to RAC and
  is copied into the 8 most significant bits of the NRI field (bits 23 to 16)
  of the P-TMSI;
* M-TMSI bits 29..24 map to P-TMSI bits 29..24 and M-TMSI bits 15..0 to P-TMSI
  bits 15..0; the remaining 8 bits (23..16) map to the 8 most significant bits
  of the P-TMSI Signature;
* the two topmost bits of the P-TMSI are the reserved `11`. -/
@[req "REQ-23003-2.8.2.1.2-001"]
def mapGutiToUtran (g : Guti) : UtranIdentity :=
  { rai := ⟨⟨g.gummei.plmn, g.gummei.mmei.groupId⟩, g.gummei.mmei.code⟩
    ptmsi := ⟨3 * 2 ^ 30 + g.mtmsi.val / 2 ^ 24 % 2 ^ 6 * 2 ^ 24
        + g.gummei.mmei.code.val * 2 ^ 16 + g.mtmsi.val % 2 ^ 16, by
      have := g.gummei.mmei.code.isLt; omega⟩
    sigTop := ⟨g.mtmsi.val / 2 ^ 16 % 2 ^ 8, by omega⟩ }

/-- The full P-TMSI Signature sent by the UE: the mapped 8 most significant
bits followed by the two remaining octets filled by the UE according to
TS 33.401 (a parameter of the mapping). -/
@[req "REQ-23003-2.8.2.1.2-002"]
def utranSignature (u : UtranIdentity) (fill : Fin (2 ^ 16)) : PtmsiSignature :=
  ⟨u.sigTop.val * 2 ^ 16 + fill.val, by have := u.sigTop.isLt; omega⟩

theorem utranSignature_top (u : UtranIdentity) (fill : Fin (2 ^ 16)) :
    (utranSignature u fill).val / 2 ^ 16 = u.sigTop.val := by
  have := fill.isLt; simp only [utranSignature]; omega

/-- Clause 2.8.2.1.3, reverse mapping in the MME of a RAI, a P-TMSI and a
P-TMSI Signature into a GUTI. The MME Code is set either to the NRI field
(bits 23 to 16 of the P-TMSI) or to the RAC, as `codeFromNri` selects; the two
topmost bits of the M-TMSI are those of the P-TMSI. -/
@[req "REQ-23003-2.8.2.1.3-001" "REQ-23003-2.8.2.1.3-002"]
def reverseMapUtranToGuti (codeFromNri : Bool) (rai : Rai) (p : Ptmsi)
    (sig : PtmsiSignature) : Guti :=
  { gummei := ⟨rai.lai.plmn, ⟨rai.lai.lac,
      match codeFromNri with
      | true => ⟨p.val / 2 ^ 16 % 2 ^ 8, by omega⟩
      | false => rai.rac⟩⟩
    mtmsi := ⟨p.val / 2 ^ 30 * 2 ^ 30 + p.val / 2 ^ 24 % 2 ^ 6 * 2 ^ 24
        + sig.val / 2 ^ 16 * 2 ^ 16 + p.val % 2 ^ 16, by
      have := p.isLt; have := sig.isLt; omega⟩ }

/-- For a GERAN TLLI, the old MME first replaces its two topmost bits by `11`
(clause 2.8.2.1.3) and then maps it like a P-TMSI. -/
def reverseMapTlliToGuti (codeFromNri : Bool) (rai : Rai) (t : Tlli)
    (sig : PtmsiSignature) : Guti :=
  reverseMapUtranToGuti codeFromNri rai t.withTopBits11 sig

/-- The reverse mapping undoes the mapping of the UE, provided the M-TMSI is
one of a UE that may hand over to GERAN/UTRAN (its two topmost bits are `11`),
for both ways of choosing the MME Code. -/
theorem reverse_map_gutiToUtran (g : Guti) (hg : g.mtmsi.HandoverCapable) (b : Bool)
    (fill : Fin (2 ^ 16)) :
    reverseMapUtranToGuti b (mapGutiToUtran g).rai (mapGutiToUtran g).ptmsi
      (utranSignature (mapGutiToUtran g) fill) = g := by
  obtain ⟨⟨p, ⟨⟨gid, hgid⟩, ⟨c, hc⟩⟩⟩, ⟨m, hm⟩⟩ := g
  simp only [Mtmsi.HandoverCapable, top2] at hg
  have := fill.isLt
  cases b <;>
  · simp only [reverseMapUtranToGuti, mapGutiToUtran, utranSignature]
    apply Guti.ext_vals <;> dsimp only <;> first | rfl | omega

/-- The mapping loses nothing when the reserved bits are `11`: two GUTIs with
the same PLMN, MMEI and bits 29..0 of the M-TMSI and `11` on top map to the
same identity; conversely the mapping is injective on handover-capable GUTIs. -/
theorem mapGutiToUtran_injective_on_capable {g h : Guti} (hg : g.mtmsi.HandoverCapable)
    (hh : h.mtmsi.HandoverCapable) (e : mapGutiToUtran g = mapGutiToUtran h) : g = h := by
  have a := reverse_map_gutiToUtran g hg true 0
  have b := reverse_map_gutiToUtran h hh true 0
  rw [e] at a
  exact a.symm.trans b

/-- The reverse mapping is also a right inverse: mapping the GUTI obtained from
a RAI, a P-TMSI (valid: `11` on top) and a signature, with RAC equal to the
NRI byte, gives back the RAI, the P-TMSI and the top of the signature. -/
theorem map_reverse_utranToGuti (rai : Rai) (p : Ptmsi) (hp : p.Valid) (sig : PtmsiSignature)
    (hrac : rai.rac.val = p.val / 2 ^ 16 % 2 ^ 8) (b : Bool) :
    mapGutiToUtran (reverseMapUtranToGuti b rai p sig) =
      ⟨rai, p, ⟨sig.val / 2 ^ 16, by have := sig.isLt; omega⟩⟩ := by
  obtain ⟨⟨pl, ⟨l, hl⟩⟩, ⟨r, hr⟩⟩ := rai
  obtain ⟨pv, hpv⟩ := p
  simp only [Ptmsi.Valid, top2] at hp
  simp only at hrac
  have := sig.isLt
  cases b <;>
  · simp only [reverseMapUtranToGuti, mapGutiToUtran]
    apply UtranIdentity.ext_vals
    · apply Rai.ext_vals <;> dsimp only <;> first | rfl | omega
    · dsimp only; omega
    · dsimp only; omega

/-! ### Mapping from GERAN/UTRAN to E-UTRAN (clause 2.8.2.2) -/

/-- The LAC and the MME Group ID shall be disjoint: the most significant bit of
the LAC is 0 and that of the MME Group ID is 1. -/
@[req "REQ-23003-2.8.2.2.2-003"]
def LacGroupIdMsbRule (lacs : List Lac) (groupIds : List Mmegi) : Prop :=
  (∀ l ∈ lacs, l.val < 2 ^ 15) ∧ (∀ g ∈ groupIds, 2 ^ 15 ≤ g.val)

/-- The values of LAC and MME Group ID are disjoint, so that they can be
differentiated. -/
@[req "REQ-23003-2.8.2.2.2-002"]
def LacGroupIdDisjoint (lacs : List Lac) (groupIds : List Mmegi) : Prop :=
  ∀ l ∈ lacs, ∀ g ∈ groupIds, l.val ≠ g.val

theorem LacGroupIdMsbRule.disjoint {lacs : List Lac} {groupIds : List Mmegi}
    (h : LacGroupIdMsbRule lacs groupIds) : LacGroupIdDisjoint lacs groupIds := by
  intro l hl g hg
  have := h.1 l hl; have := h.2 g hg; omega

/-- The node type is read from the most significant bit of the identifier:
an MME Group ID has it set, an LAC does not. -/
def isMmeGroupId (x : Fin (2 ^ 16)) : Bool := decide (2 ^ 15 ≤ x.val)

/-- Clause 2.8.2.2.2, mapping in the UE from GERAN/UTRAN RAI and P-TMSI to a
GUTI: LAC maps to MME Group ID (copied regardless of its most significant
bit), RAC maps to bits 23..16 of the M-TMSI, the 8 most significant bits of
the NRI map to the MME Code, bits 29..24 and 15..0 of the P-TMSI to the same
bits of the M-TMSI. The two topmost bits of the M-TMSI are not specified by
the clause; they are copied from the P-TMSI (see the ambiguity notes). -/
@[req "REQ-23003-2.8.2.2.2-001"]
def mapUtranToGuti (rai : Rai) (p : Ptmsi) : Guti :=
  { gummei := ⟨rai.lai.plmn, ⟨rai.lai.lac, ⟨p.val / 2 ^ 16 % 2 ^ 8, by omega⟩⟩⟩
    mtmsi := ⟨p.val / 2 ^ 30 * 2 ^ 30 + p.val / 2 ^ 24 % 2 ^ 6 * 2 ^ 24
        + rai.rac.val * 2 ^ 16 + p.val % 2 ^ 16, by
      have := p.isLt; have := rai.rac.isLt; omega⟩ }

/-- Clause 2.8.2.2.3, reverse mapping in the MME: only the RAI and the P-TMSI
are extracted from the GUTI (the P-TMSI Signature is sent intact by the UE). -/
def reverseMapGutiToUtran (g : Guti) (mmeTop : Fin 4) : Rai × Ptmsi :=
  (⟨⟨g.gummei.plmn, g.gummei.mmei.groupId⟩, ⟨g.mtmsi.val / 2 ^ 16 % 2 ^ 8, by omega⟩⟩,
   ⟨mmeTop.val * 2 ^ 30 + g.mtmsi.val / 2 ^ 24 % 2 ^ 6 * 2 ^ 24
      + g.gummei.mmei.code.val * 2 ^ 16 + g.mtmsi.val % 2 ^ 16, by
    have := g.gummei.mmei.code.isLt; have := mmeTop.isLt; omega⟩)

theorem reverseMap_mapUtranToGuti (rai : Rai) (p : Ptmsi) (hp : p.Valid) :
    reverseMapGutiToUtran (mapUtranToGuti rai p) 3 = (rai, p) := by
  obtain ⟨⟨pl, ⟨l, hl⟩⟩, ⟨r, hr⟩⟩ := rai
  obtain ⟨pv, hpv⟩ := p
  simp only [Ptmsi.Valid, top2] at hp
  simp only [reverseMapGutiToUtran, mapUtranToGuti]
  refine Prod.ext ?_ ?_
  · apply Rai.ext_vals <;> dsimp only <;> first | rfl | omega
  · apply Fin.ext; dsimp only; omega

theorem mapUtranToGuti_reverse (g : Guti) (hg : g.mtmsi.HandoverCapable) :
    mapUtranToGuti (reverseMapGutiToUtran g 3).1 (reverseMapGutiToUtran g 3).2 = g := by
  obtain ⟨⟨p, ⟨⟨gid, hgid⟩, ⟨c, hc⟩⟩⟩, ⟨m, hm⟩⟩ := g
  simp only [Mtmsi.HandoverCapable, top2] at hg
  simp only [reverseMapGutiToUtran, mapUtranToGuti]
  apply Guti.ext_vals <;> dsimp only <;> first | rfl | omega

/-! ## Clause 2.10: 5G-GUTI, GUAMI, AMF Identifier -/

/-- The 5G-TMSI identifies the mobile within the AMF(s); it is 32 bits long. -/
@[req "REQ-23003-2.10.1-009"]
abbrev FiveGTmsi := Fin (2 ^ 32)

/-- The AMF Region ID is 8 bits long. -/
@[req "REQ-23003-2.10.1-010"]
abbrev AmfRegionId := Fin (2 ^ 8)

/-- The AMF Set ID is 10 bits long. -/
@[req "REQ-23003-2.10.1-011"]
abbrev AmfSetId := Fin (2 ^ 10)

/-- The AMF Pointer is 6 bits long. -/
@[req "REQ-23003-2.10.1-012"]
abbrev AmfPointer := Fin (2 ^ 6)

/-- AMF Identifier = AMF Region ID || AMF Set ID || AMF Pointer (24 bits). -/
@[req "REQ-23003-2.10.1-003"]
structure Amfi where
  region : AmfRegionId
  setId : AmfSetId
  pointer : AmfPointer
  deriving DecidableEq, Repr

/-- GUAMI = MCC || MNC || AMF Identifier. -/
@[req "REQ-23003-2.10.1-002" "REQ-23003-2.10.1-008"]
structure Guami where
  plmn : PlmnId
  amfi : Amfi
  deriving DecidableEq, Repr

/-- 5G-GUTI = GUAMI || 5G-TMSI. -/
@[req "REQ-23003-2.10.1-004"]
structure FiveGGuti where
  guami : Guami
  tmsi : FiveGTmsi
  deriving DecidableEq, Repr

/-- 5G-S-TMSI = AMF Set ID || AMF Pointer || 5G-TMSI (10 + 6 + 32 = 48 bits). -/
@[req "REQ-23003-2.10.1-005" "REQ-23003-2.11-001"]
structure FiveGSTmsi where
  setId : AmfSetId
  pointer : AmfPointer
  tmsi : FiveGTmsi
  deriving DecidableEq, Repr

namespace Amfi

/-- The AMF Identifier as a 24-bit number. -/
def toNat (a : Amfi) : Nat := cat (cat a.region.val a.setId.val 10) a.pointer.val 6

theorem toNat_eq (a : Amfi) : a.toNat = (a.region.val * 2 ^ 10 + a.setId.val) * 2 ^ 6 + a.pointer.val :=
  rfl

theorem toNat_lt (a : Amfi) : a.toNat < 2 ^ 24 := by
  have := a.region.isLt; have := a.setId.isLt; have := a.pointer.isLt
  rw [toNat_eq]; omega

def ofNat (n : Fin (2 ^ 24)) : Amfi :=
  ⟨⟨n.val / 2 ^ 16, by omega⟩, ⟨n.val / 2 ^ 6 % 2 ^ 10, by omega⟩, ⟨n.val % 2 ^ 6, by omega⟩⟩

theorem ofNat_toNat (a : Amfi) : ofNat ⟨a.toNat, a.toNat_lt⟩ = a := by
  have := a.region.isLt; have := a.setId.isLt; have := a.pointer.isLt
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨p, hp⟩⟩ := a
  simp only [ofNat, toNat_eq] at *
  congr 2 <;> omega

theorem toNat_ofNat (n : Fin (2 ^ 24)) : (ofNat n).toNat = n.val := by
  rw [toNat_eq]; simp only [ofNat]; omega

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  have ha := ofNat_toNat a
  have hb := ofNat_toNat b
  have : (⟨a.toNat, a.toNat_lt⟩ : Fin (2 ^ 24)) = ⟨b.toNat, b.toNat_lt⟩ := Fin.ext h
  rw [← ha, ← hb, this]

end Amfi

namespace FiveGGuti

/-- The 5G-GUTI without its PLMN: AMF Identifier || 5G-TMSI, 56 bits. -/
def payload (g : FiveGGuti) : Nat := cat g.guami.amfi.toNat g.tmsi.val 32

theorem payload_lt (g : FiveGGuti) : g.payload < 2 ^ 56 := by
  have := g.guami.amfi.toNat_lt; have := g.tmsi.isLt; unfold payload cat; omega

def ofPayload (p : PlmnId) (n : Fin (2 ^ 56)) : FiveGGuti :=
  ⟨⟨p, Amfi.ofNat ⟨n.val / 2 ^ 32, by omega⟩⟩, ⟨n.val % 2 ^ 32, by omega⟩⟩

theorem ofPayload_payload (g : FiveGGuti) :
    ofPayload g.guami.plmn ⟨g.payload, g.payload_lt⟩ = g := by
  obtain ⟨⟨p, m⟩, ⟨t, ht⟩⟩ := g
  have hm := m.toNat_lt
  have h1 : (m.toNat * 2 ^ 32 + t) / 2 ^ 32 = m.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht]; omega
  have h2 : (m.toNat * 2 ^ 32 + t) % 2 ^ 32 = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  simp only [ofPayload, payload, cat, h1, h2]
  have := Amfi.ofNat_toNat m
  simp only [this]

theorem payload_ofPayload (p : PlmnId) (n : Fin (2 ^ 56)) : (ofPayload p n).payload = n.val := by
  simp only [ofPayload, payload, cat, Amfi.toNat_ofNat]; omega

/-- The 5G-GUTI is determined by its PLMN and payload. -/
theorem ext_payload {g h : FiveGGuti} (hp : g.guami.plmn = h.guami.plmn)
    (h2 : g.payload = h.payload) : g = h := by
  have a := ofPayload_payload g
  have b := ofPayload_payload h
  have e : (⟨g.payload, g.payload_lt⟩ : Fin (2 ^ 56)) = ⟨h.payload, h.payload_lt⟩ := Fin.ext h2
  calc g = ofPayload g.guami.plmn ⟨g.payload, g.payload_lt⟩ := a.symm
    _ = ofPayload h.guami.plmn ⟨h.payload, h.payload_lt⟩ := by rw [hp, e]
    _ = h := b

/-- The 5G-S-TMSI is derived from the 5G-GUTI: AMF Set ID, AMF Pointer and
5G-TMSI. -/
@[req "REQ-23003-2.10.1-005" "REQ-23003-2.11-001"]
def sTmsi (g : FiveGGuti) : FiveGSTmsi := ⟨g.guami.amfi.setId, g.guami.amfi.pointer, g.tmsi⟩

end FiveGGuti

namespace FiveGSTmsi

/-- The 5G-S-TMSI as a 48-bit number: `<AMF Set ID><AMF Pointer><5G-TMSI>`. -/
def toNat (s : FiveGSTmsi) : Nat := cat (cat s.setId.val s.pointer.val 6) s.tmsi.val 32

theorem toNat_eq (s : FiveGSTmsi) :
    s.toNat = (s.setId.val * 2 ^ 6 + s.pointer.val) * 2 ^ 32 + s.tmsi.val := rfl

theorem toNat_lt (s : FiveGSTmsi) : s.toNat < 2 ^ 48 := by
  have := s.setId.isLt; have := s.pointer.isLt; have := s.tmsi.isLt
  rw [toNat_eq]; omega

def ofNat (n : Fin (2 ^ 48)) : FiveGSTmsi :=
  ⟨⟨n.val / 2 ^ 38, by omega⟩, ⟨n.val / 2 ^ 32 % 2 ^ 6, by omega⟩, ⟨n.val % 2 ^ 32, by omega⟩⟩

theorem ofNat_toNat (s : FiveGSTmsi) : ofNat ⟨s.toNat, s.toNat_lt⟩ = s := by
  have := s.setId.isLt; have := s.pointer.isLt; have := s.tmsi.isLt
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := s
  simp only [ofNat, toNat_eq] at *
  congr 2 <;> omega

theorem toNat_ofNat (n : Fin (2 ^ 48)) : (ofNat n).toNat = n.val := by
  rw [toNat_eq]; simp only [ofNat]; omega

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  have ha := ofNat_toNat a
  have hb := ofNat_toNat b
  have : (⟨a.toNat, a.toNat_lt⟩ : Fin (2 ^ 48)) = ⟨b.toNat, b.toNat_lt⟩ := Fin.ext h
  rw [← ha, ← hb, this]

end FiveGSTmsi

/-- The 5G-S-TMSI is the low 48 bits of the 5G-GUTI payload (the AMF Identifier
without the AMF Region ID, followed by the 5G-TMSI). -/
theorem FiveGGuti.sTmsi_toNat (g : FiveGGuti) : g.sTmsi.toNat = g.payload % 2 ^ 48 := by
  have := g.guami.amfi.region.isLt; have := g.guami.amfi.setId.isLt
  have := g.guami.amfi.pointer.isLt; have := g.tmsi.isLt
  simp only [sTmsi, FiveGSTmsi.toNat_eq, payload, Amfi.toNat_eq, cat]
  omega

/-- The 5G-GUTI is the 5G-S-TMSI extended by the AMF Region ID and the PLMN:
two 5G-GUTIs with the same PLMN, region and 5G-S-TMSI are equal. -/
theorem FiveGGuti.ext_sTmsi {g h : FiveGGuti} (hp : g.guami.plmn = h.guami.plmn)
    (hr : g.guami.amfi.region = h.guami.amfi.region) (hs : g.sTmsi = h.sTmsi) : g = h := by
  obtain ⟨⟨p, ⟨r, s, q⟩⟩, t⟩ := g
  obtain ⟨⟨p', ⟨r', s', q'⟩⟩, t'⟩ := h
  simp only [FiveGGuti.sTmsi, FiveGSTmsi.mk.injEq] at hs hp hr
  obtain ⟨rfl, rfl, rfl⟩ := hs
  subst hp hr
  rfl

/-- Clause 2.10.1: the combination of AMF Set ID and AMF Pointer is unique
within the AMF Region and, with overlapping AMF Regions, within the area of
overlapping regions. An entry gives the region, the set, the pointer and the
AMF (or group of AMFs sharing the pointer) that owns it; `regionArea` gives
the atoms (e.g. tracking areas) of a region. -/
structure AmfEntry (ι : Type) where
  region : AmfRegionId
  setId : AmfSetId
  pointer : AmfPointer
  owner : ι

@[req "REQ-23003-2.10.1-006"]
def SetPointerUnique {τ ι : Type} (regionArea : AmfRegionId → List τ) (es : List (AmfEntry ι)) :
    Prop :=
  ∀ e ∈ es, ∀ f ∈ es, e.setId = f.setId → e.pointer = f.pointer →
    (e.region = f.region ∨ ∃ a, a ∈ regionArea e.region ∧ a ∈ regionArea f.region) →
    e.owner = f.owner

/-- Under `SetPointerUnique`, the AMF Set ID and AMF Pointer of a 5G-S-TMSI
identify the AMF (group) that owns them, whatever the region. -/
theorem SetPointerUnique.owner_eq {τ ι : Type} {regionArea : AmfRegionId → List τ}
    {es : List (AmfEntry ι)} (h : SetPointerUnique regionArea es) {e f : AmfEntry ι}
    (he : e ∈ es) (hf : f ∈ es) (hs : e.setId = f.setId) (hp : e.pointer = f.pointer)
    (hr : e.region = f.region) : e.owner = f.owner :=
  h e he f hf hs hp (Or.inl hr)

/-- Note of clause 2.10.1: when a 5G-GUTI is assigned with an AMF Pointer value
used by more than one AMF, the 5G-TMSI must not already be in use within the
AMFs sharing that pointer value. -/
def FiveGTmsiFreshInPointer (inUse : List FiveGGuti) (new : FiveGGuti) : Prop :=
  ∀ g ∈ inUse, g.guami.amfi.setId = new.guami.amfi.setId →
    g.guami.amfi.pointer = new.guami.amfi.pointer → g.tmsi ≠ new.tmsi

/-- The 5G-GUTI supports subscriber identity confidentiality (reallocation
changes the identity) and is paged in its shortened 5G-S-TMSI form. -/
def FiveGGutiReallocated {ι : Type} (alloc : ι → Nat → FiveGGuti) : Prop :=
  ∀ i n, alloc i n ≠ alloc i (n + 1)

/-- The identity used for paging. -/
def pagingIdentity5g (g : FiveGGuti) : FiveGSTmsi := g.sTmsi

/-! ## Clause 2.10.2: mapping between 5G-GUTI and GUTI -/

/-- Clause 2.10.2.1.2, mapping in the UE from a 5G-GUTI to a GUTI:

* MCC, MNC are copied;
* AMF Region ID (bits 7..0) goes to MME Group ID bits 15..8;
* AMF Set ID bits 9..2 go to MME Group ID bits 7..0;
* AMF Set ID bits 1..0 go to MME Code bits 7..6;
* AMF Pointer bits 5..0 go to MME Code bits 5..0;
* the 5G-TMSI is the M-TMSI. -/
@[req "REQ-23003-2.10.2.1.2-001"]
def mapFiveGGutiToGuti (g : FiveGGuti) : Guti :=
  { gummei := ⟨g.guami.plmn,
      ⟨⟨g.guami.amfi.region.val * 2 ^ 8 + g.guami.amfi.setId.val / 2 ^ 2, by
          have := g.guami.amfi.region.isLt; have := g.guami.amfi.setId.isLt; omega⟩,
       ⟨g.guami.amfi.setId.val % 2 ^ 2 * 2 ^ 6 + g.guami.amfi.pointer.val, by
          have := g.guami.amfi.pointer.isLt; omega⟩⟩⟩
    mtmsi := g.tmsi }

/-- Clause 2.10.2.2.2, mapping in the UE from a GUTI to a 5G-GUTI:

* MCC, MNC are copied;
* MME Group ID bits 15..8 go to AMF Region ID bits 7..0;
* MME Group ID bits 7..0 go to AMF Set ID bits 9..2;
* MME Code bits 7..6 go to AMF Set ID bits 1..0;
* MME Code bits 5..0 go to AMF Pointer bits 5..0;
* the M-TMSI is the 5G-TMSI. -/
@[req "REQ-23003-2.10.2.2.2-001"]
def mapGutiToFiveGGuti (g : Guti) : FiveGGuti :=
  { guami := ⟨g.gummei.plmn,
      ⟨⟨g.gummei.mmei.groupId.val / 2 ^ 8, by have := g.gummei.mmei.groupId.isLt; omega⟩,
       ⟨g.gummei.mmei.groupId.val % 2 ^ 8 * 2 ^ 2 + g.gummei.mmei.code.val / 2 ^ 6, by
          have := g.gummei.mmei.code.isLt; omega⟩,
       ⟨g.gummei.mmei.code.val % 2 ^ 6, by omega⟩⟩⟩
    tmsi := g.mtmsi }

/-- Clause 2.10.2.1.3: the AMF performs the reverse of the mapping of the UE
(2.10.2.1.2) to turn the GUTI sent by the MME into a 5G-GUTI. -/
@[req "REQ-23003-2.10.2.1.3-001"]
def amfReverseMapGuti (g : Guti) : FiveGGuti := mapGutiToFiveGGuti g

/-- Clause 2.10.2.2.3: the new AMF performs the reverse of the mapping of the
UE (2.10.2.2.2) to turn a 5G-GUTI into the GUTI to send to the old MME. -/
@[req "REQ-23003-2.10.2.2.3-001"]
def amfReverseMapFiveGGuti (g : FiveGGuti) : Guti := mapFiveGGutiToGuti g

/-- The 5G-GUTI to GUTI to 5G-GUTI mapping is the identity. -/
theorem mapGutiToFiveGGuti_mapFiveGGutiToGuti (g : FiveGGuti) :
    mapGutiToFiveGGuti (mapFiveGGutiToGuti g) = g := by
  obtain ⟨⟨p, ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨q, hq⟩⟩⟩, ⟨t, ht⟩⟩ := g
  simp only [mapGutiToFiveGGuti, mapFiveGGutiToGuti]
  congr 2
  · congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

/-- The GUTI to 5G-GUTI to GUTI mapping is the identity: the mapping is a
bijection between 56-bit payloads (24 bits of AMFI against 24 bits of MMEI). -/
theorem mapFiveGGutiToGuti_mapGutiToFiveGGuti (g : Guti) :
    mapFiveGGutiToGuti (mapGutiToFiveGGuti g) = g := by
  apply Guti.ext_vals <;> dsimp only [mapFiveGGutiToGuti, mapGutiToFiveGGuti] <;>
    first | rfl | omega

theorem amfReverseMapGuti_amfReverseMapFiveGGuti (g : FiveGGuti) :
    amfReverseMapGuti (amfReverseMapFiveGGuti g) = g :=
  mapGutiToFiveGGuti_mapFiveGGutiToGuti g

theorem mapFiveGGutiToGuti_injective : Function.Injective mapFiveGGutiToGuti := by
  intro a b h
  have := congrArg mapGutiToFiveGGuti h
  rwa [mapGutiToFiveGGuti_mapFiveGGutiToGuti, mapGutiToFiveGGuti_mapFiveGGutiToGuti] at this

theorem mapGutiToFiveGGuti_injective : Function.Injective mapGutiToFiveGGuti := by
  intro a b h
  have := congrArg mapFiveGGutiToGuti h
  rwa [mapFiveGGutiToGuti_mapGutiToFiveGGuti, mapFiveGGutiToGuti_mapGutiToFiveGGuti] at this

/-- The mapping preserves the 32-bit temporary identity and the PLMN. -/
theorem mapFiveGGutiToGuti_tmsi (g : FiveGGuti) :
    (mapFiveGGutiToGuti g).mtmsi = g.tmsi ∧
    (mapFiveGGutiToGuti g).gummei.plmn = g.guami.plmn := ⟨rfl, rfl⟩

/-- The MME Group ID of the mapped GUTI is the AMF Region ID followed by the 8
most significant bits of the AMF Set ID (clause 2.10.2.1.2). -/
theorem mapFiveGGutiToGuti_groupId (g : FiveGGuti) :
    (mapFiveGGutiToGuti g).gummei.mmei.groupId.val / 2 ^ 8 = g.guami.amfi.region.val ∧
    (mapFiveGGutiToGuti g).gummei.mmei.groupId.val % 2 ^ 8 = g.guami.amfi.setId.val / 2 ^ 2 := by
  have := g.guami.amfi.region.isLt; have := g.guami.amfi.setId.isLt
  simp only [mapFiveGGutiToGuti]; omega

/-- The MME Code of the mapped GUTI is the 2 least significant bits of the AMF
Set ID followed by the AMF Pointer. -/
theorem mapFiveGGutiToGuti_code (g : FiveGGuti) :
    (mapFiveGGutiToGuti g).gummei.mmei.code.val / 2 ^ 6 = g.guami.amfi.setId.val % 2 ^ 2 ∧
    (mapFiveGGutiToGuti g).gummei.mmei.code.val % 2 ^ 6 = g.guami.amfi.pointer.val := by
  have := g.guami.amfi.pointer.isLt
  simp only [mapFiveGGutiToGuti]; omega

/-- Mapping commutes with the shortened identities: the S-TMSI of the mapped
GUTI has the MME Code that the 5G-S-TMSI determines, and the same 32-bit
temporary identity. -/
theorem mapFiveGGutiToGuti_sTmsi (g : FiveGGuti) :
    (mapFiveGGutiToGuti g).sTmsi.mtmsi = g.sTmsi.tmsi ∧
    (mapFiveGGutiToGuti g).sTmsi.mmec.val =
      g.sTmsi.setId.val % 2 ^ 2 * 2 ^ 6 + g.sTmsi.pointer.val := ⟨rfl, rfl⟩

/-! ## Clause 2.12: Truncated 5G-S-TMSI -/

/-- The configuration `n`, `m` of the Truncated 5G-S-TMSI: `n` least
significant bits of the AMF Set ID (at most 10), `m` least significant bits of
the AMF Pointer (at most 6), with `n + m` at least 8 bits. The truncated 5G-TMSI
has `40 - n - m` bits. -/
@[req "REQ-23003-2.12-002"]
structure TruncConfig where
  n : Nat
  m : Nat
  hn : n ≤ 10
  hm : m ≤ 6
  hnm : 8 ≤ n + m

namespace TruncConfig

/-- Number of bits of the truncated 5G-TMSI. -/
def k (c : TruncConfig) : Nat := 40 - c.n - c.m

theorem k_le (c : TruncConfig) : c.k ≤ 32 := by have := c.hnm; unfold k; omega

theorem total (c : TruncConfig) : c.n + c.m + c.k = 40 := by
  have := c.hn; have := c.hm; unfold k; omega

/-- The Truncated 5G-S-TMSI (40 bits):
`<Truncated AMF Set ID><Truncated AMF Pointer><Truncated 5G-TMSI>`. -/
@[req "REQ-23003-2.12-001"]
def truncate (c : TruncConfig) (s : FiveGSTmsi) : Nat :=
  cat (cat (s.setId.val % 2 ^ c.n) (s.pointer.val % 2 ^ c.m) c.m) (s.tmsi.val % 2 ^ c.k) c.k

theorem truncate_lt (c : TruncConfig) (s : FiveGSTmsi) : c.truncate s < 2 ^ 40 := by
  have h := c.total
  have a := Nat.mod_lt s.setId.val (Nat.two_pow_pos c.n)
  have b := Nat.mod_lt s.pointer.val (Nat.two_pow_pos c.m)
  have d := Nat.mod_lt s.tmsi.val (Nat.two_pow_pos c.k)
  have := cat_lt _ _ _ _ (cat_lt _ _ _ _ a b) d
  unfold truncate
  rw [← h]; exact this

/-- Splits a Truncated 5G-S-TMSI into the truncated set, pointer and 5G-TMSI. -/
def untruncate (c : TruncConfig) (x : Nat) : Nat × Nat × Nat :=
  (x / 2 ^ (c.m + c.k), x / 2 ^ c.k % 2 ^ c.m, x % 2 ^ c.k)

theorem untruncate_truncate (c : TruncConfig) (s : FiveGSTmsi) :
    c.untruncate (c.truncate s) =
      (s.setId.val % 2 ^ c.n, s.pointer.val % 2 ^ c.m, s.tmsi.val % 2 ^ c.k) := by
  have a := Nat.mod_lt s.setId.val (Nat.two_pow_pos c.n)
  have b := Nat.mod_lt s.pointer.val (Nat.two_pow_pos c.m)
  have d := Nat.mod_lt s.tmsi.val (Nat.two_pow_pos c.k)
  have h1 : c.truncate s / 2 ^ c.k = cat (s.setId.val % 2 ^ c.n) (s.pointer.val % 2 ^ c.m) c.m :=
    cat_div _ _ _ d
  have h2 : cat (s.setId.val % 2 ^ c.n) (s.pointer.val % 2 ^ c.m) c.m / 2 ^ c.m =
      s.setId.val % 2 ^ c.n := cat_div _ _ _ b
  have h3 : cat (s.setId.val % 2 ^ c.n) (s.pointer.val % 2 ^ c.m) c.m % 2 ^ c.m =
      s.pointer.val % 2 ^ c.m := cat_mod _ _ _ b
  unfold untruncate
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show c.truncate s / 2 ^ (c.m + c.k) = _
    rw [Nat.pow_add, Nat.mul_comm, ← Nat.div_div_eq_div_mul, h1, h2]
  · show c.truncate s / 2 ^ c.k % 2 ^ c.m = _
    rw [h1, h3]
  · exact cat_mod _ _ _ d

/-- Two 5G-S-TMSIs have the same truncation iff their truncated parts agree. -/
theorem truncate_eq_iff (c : TruncConfig) (s t : FiveGSTmsi) :
    c.truncate s = c.truncate t ↔
      s.setId.val % 2 ^ c.n = t.setId.val % 2 ^ c.n ∧
      s.pointer.val % 2 ^ c.m = t.pointer.val % 2 ^ c.m ∧
      s.tmsi.val % 2 ^ c.k = t.tmsi.val % 2 ^ c.k := by
  constructor
  · intro h
    have := congrArg c.untruncate h
    rw [untruncate_truncate, untruncate_truncate] at this
    simp only [Prod.mk.injEq] at this
    exact this
  · rintro ⟨h1, h2, h3⟩
    simp only [truncate, h1, h2, h3]

/-- With the full widths (`n = 10`, `m = 6`) the Truncated 5G-S-TMSI keeps the
set and the pointer, and the lower 24 bits of the 5G-TMSI. -/
def full : TruncConfig := ⟨10, 6, by decide, by decide, by decide⟩

theorem full_k : full.k = 24 := rfl

/-- NOTE of clause 2.12: the Truncated 5G-TMSI identifies the UE uniquely
within the serving AMF (operator configuration). -/
def TruncatedTmsiUnique (c : TruncConfig) (population : List FiveGSTmsi) : Prop :=
  ∀ s ∈ population, ∀ t ∈ population, c.truncate s = c.truncate t → s = t

end TruncConfig

/-- Network sharing: the NG-RAN and the AMF are configured with the same `n`
and `m` per PLMN. -/
def SharingConfigAgree (ran amf : PlmnId → TruncConfig) (plmns : List PlmnId) : Prop :=
  ∀ p ∈ plmns, ran p = amf p

/-! ## Examples and tests (N4) -/

/-- A 5G-GUTI of PLMN 001/01, region 0x12, set 0x2AB, pointer 0x15, 5G-TMSI
0xDEADBEEF. -/
def exampleGuti5g : FiveGGuti :=
  ⟨⟨⟨⟨0, 0, 1⟩, .two 0 1⟩, ⟨⟨0x12, by decide⟩, ⟨0x2AB, by decide⟩, ⟨0x15, by decide⟩⟩⟩,
   ⟨0xDEADBEEF, by decide⟩⟩

example : exampleGuti5g.sTmsi.toNat = (0x2AB * 64 + 0x15) * 2 ^ 32 + 0xDEADBEEF := by decide

example : (mapFiveGGutiToGuti exampleGuti5g).gummei.mmei.groupId.val = 0x12AA := by decide

example : (mapFiveGGutiToGuti exampleGuti5g).gummei.mmei.code.val = 0xD5 := by decide

example : (mapFiveGGutiToGuti exampleGuti5g).mtmsi.val = 0xDEADBEEF := by decide

example : mapGutiToFiveGGuti (mapFiveGGutiToGuti exampleGuti5g) = exampleGuti5g := by decide

example : exampleGuti5g.payload = ((0x12 * 2 ^ 10 + 0x2AB) * 2 ^ 6 + 0x15) * 2 ^ 32 + 0xDEADBEEF := by
  decide

#guard (Tlli.type ⟨0xC0000000 + 123, by decide⟩) == TlliType.localTlli
#guard (Tlli.type ⟨0x80000000 + 123, by decide⟩) == TlliType.foreignTlli
#guard (Tlli.type ⟨0x78000000, by decide⟩) == TlliType.randomTlli
#guard (Tlli.type ⟨0x70000000, by decide⟩) == TlliType.auxiliaryTlli
#guard (Tlli.type ⟨0x00000001, by decide⟩) == TlliType.partOfGRnti
#guard (Tlli.type ⟨0x10000001, by decide⟩) == TlliType.randomGRnti

end FiveGLean.TS23003.Guti
