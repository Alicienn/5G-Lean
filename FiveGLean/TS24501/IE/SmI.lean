/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmD
import FiveGLean.TS24501.IE.SmB

/-!
# TS 24.501 clauses 9.11.4.36 to 9.11.4.38

* 9.11.4.36 N3QAI
* 9.11.4.37 Non-3GPP delay budget
* 9.11.4.38 URSP rule enforcement reports
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## N3QAI (9.11.4.36), type 6 -/

/-- A parameter of the N3QAI parameters list. The identifiers 01H to 06H (5QI, GFBR, MFBR,
averaging window) follow table 9.11.4.12.1, 0EH (ARP) is one octet, the identifiers 07H to 0DH
and 0FH (resource type, priority level, packet delay budget, packet error rate, maximum data
burst volume, maximum packet loss rates, periodicity) have contents defined in TS 24.502
table 9.3.1.1-2 or as a periodicity in microseconds and are carried as octets. -/
inductive N3qaiParam where
  | fiveQi (v : UInt8)
  | gfbrUl (r : BitRate)
  | gfbrDl (r : BitRate)
  | mfbrUl (r : BitRate)
  | mfbrDl (r : BitRate)
  | avgWindow (ms : Nat)
  | arp (v : UInt8)
  | external (id : UInt8) (val : Bytes)
  | unknown (id : UInt8) (val : Bytes)
  deriving Repr, DecidableEq

namespace N3qaiParam

def toTlv : N3qaiParam → Tlv
  | fiveQi v => ⟨1, [v]⟩
  | gfbrUl r => ⟨2, r.bytes⟩
  | gfbrDl r => ⟨3, r.bytes⟩
  | mfbrUl r => ⟨4, r.bytes⟩
  | mfbrDl r => ⟨5, r.bytes⟩
  | avgWindow ms => ⟨6, [octet (ms / 256), octet ms]⟩
  | arp v => ⟨14, [v]⟩
  | external i v => ⟨i, v⟩
  | unknown i v => ⟨i, v⟩

def isOpaqueId (n : Nat) : Bool := (7 ≤ n && n ≤ 13) || n == 15

def ofTlv (t : Tlv) : Option N3qaiParam :=
  match t.id.toNat, t.val with
  | 1, [v] => some (fiveQi v)
  | 1, _ => none
  | 2, [u, a, b] => some (gfbrUl ⟨u, a.toNat * 256 + b.toNat⟩)
  | 2, _ => none
  | 3, [u, a, b] => some (gfbrDl ⟨u, a.toNat * 256 + b.toNat⟩)
  | 3, _ => none
  | 4, [u, a, b] => some (mfbrUl ⟨u, a.toNat * 256 + b.toNat⟩)
  | 4, _ => none
  | 5, [u, a, b] => some (mfbrDl ⟨u, a.toNat * 256 + b.toNat⟩)
  | 5, _ => none
  | 6, [a, b] => some (avgWindow (a.toNat * 256 + b.toNat))
  | 6, _ => none
  | 14, [v] => some (arp v)
  | 14, _ => none
  | n, v => if isOpaqueId n then some (external t.id v) else some (unknown t.id v)

def wf : N3qaiParam → Prop
  | fiveQi _ | arp _ => True
  | gfbrUl r | gfbrDl r | mfbrUl r | mfbrDl r => r.wf
  | avgWindow ms => ms < 65536
  | external i v => isOpaqueId i.toNat = true ∧ v.length < 256
  | unknown i v => (¬ (1 ≤ i.toNat ∧ i.toNat ≤ 15)) ∧ v.length < 256

theorem ofTlv_toTlv (p : N3qaiParam) (h : p.wf) : ofTlv p.toTlv = some p := by
  cases p with
  | fiveQi v => rfl
  | arp v => rfl
  | gfbrUl r =>
    obtain ⟨u, v⟩ := r
    simp only [wf, BitRate.wf] at h
    simp [toTlv, BitRate.bytes, ofTlv, toNat_octet_mod]
    omega
  | gfbrDl r =>
    obtain ⟨u, v⟩ := r
    simp only [wf, BitRate.wf] at h
    simp [toTlv, BitRate.bytes, ofTlv, toNat_octet_mod]
    omega
  | mfbrUl r =>
    obtain ⟨u, v⟩ := r
    simp only [wf, BitRate.wf] at h
    simp [toTlv, BitRate.bytes, ofTlv, toNat_octet_mod]
    omega
  | mfbrDl r =>
    obtain ⟨u, v⟩ := r
    simp only [wf, BitRate.wf] at h
    simp [toTlv, BitRate.bytes, ofTlv, toNat_octet_mod]
    omega
  | avgWindow ms =>
    simp only [wf] at h
    simp [toTlv, ofTlv, toNat_octet_mod]
    omega
  | external i v =>
    obtain ⟨h1, _⟩ := h
    simp only [toTlv, ofTlv]
    have : 7 ≤ i.toNat ∧ i.toNat ≤ 15 := by
      simp only [isOpaqueId, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h1
      omega
    split <;> simp_all [isOpaqueId] <;> omega
  | unknown i v =>
    obtain ⟨h1, _⟩ := h
    simp only [toTlv, ofTlv]
    have : ¬ (isOpaqueId i.toNat = true) := by
      simp only [isOpaqueId, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega
    split <;> simp_all <;> omega

def enc (p : N3qaiParam) : Bytes := p.toTlv.enc

def dec (bs : Bytes) : Option (N3qaiParam × Bytes) :=
  match Tlv.dec bs with
  | none => none
  | some (t, r) => (ofTlv t).map (fun p => (p, r))

theorem dec_enc (p : N3qaiParam) (rest : Bytes) (h : p.wf) : dec (enc p ++ rest) = some (p, rest) := by
  have hw : p.toTlv.wf := by
    cases p <;> simp_all [toTlv, Tlv.wf, wf, BitRate.bytes]
  simp only [dec, enc, Tlv.dec_enc _ _ hw, ofTlv_toTlv p h]
  rfl

theorem enc_ne (p : N3qaiParam) : enc p ≠ [] := by simp [enc, Tlv.enc]

/-- "If the N3QAI parameters list contains a N3QAI parameter identifier that is not supported by
the receiving entity, the corresponding parameter shall be discarded." The supported identifiers
are a parameter of the receiving entity. -/
@[req "REQ-24501-9.11.4.36-002"]
def discardUnsupported (supported : UInt8 → Bool) (ps : List N3qaiParam) : List N3qaiParam :=
  ps.filter (fun p => supported p.toTlv.id)

end N3qaiParam

/-- One N3QAI: the QFIs associated with the same parameters (each QFI one octet) and the
parameters list. -/
structure N3qai where
  qfis : List UInt8
  params : List N3qaiParam
  deriving Repr, DecidableEq

namespace N3qai

def wf (n : N3qai) : Prop := n.qfis.length < 256 ∧ n.params.length < 256 ∧ ∀ p ∈ n.params, p.wf

def enc (n : N3qai) : Bytes :=
  octet n.qfis.length :: (n.qfis ++ (octet n.params.length :: encodeItems N3qaiParam.enc n.params))

def dec : Bytes → Option (N3qai × Bytes)
  | [] => none
  | k :: rest =>
    match split? k.toNat rest with
    | none => none
    | some (qs, r1) =>
      match r1 with
      | [] => none
      | m :: r2 =>
        match decodeN N3qaiParam.dec m.toNat r2 with
        | none => none
        | some (ps, r3) => some (⟨qs, ps⟩, r3)

theorem dec_enc (n : N3qai) (rest : Bytes) (h : n.wf) : dec (enc n ++ rest) = some (n, rest) := by
  obtain ⟨qs, ps⟩ := n
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  simp only [enc, dec, List.cons_append, List.append_assoc, toNat_octet_mod, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2]
  rw [split?_append' _ _ _ rfl]
  simp only [toNat_octet_mod, Nat.mod_eq_of_lt h2]
  rw [decodeN_encodeItems N3qaiParam.enc N3qaiParam.dec N3qaiParam.wf N3qaiParam.dec_enc ps rest h3]

/-- "If spare value is used, the UE shall ignore the value": QFI values are 1 to 63 (0 is
reserved, the others are spare). -/
@[req "REQ-24501-9.11.4.36-001"]
def validQfis (qs : List UInt8) : List UInt8 := qs.filter (fun q => 1 ≤ q.toNat && q.toNat ≤ 63)

end N3qai

/-- The N3QAI IE: one or more N3QAIs. -/
structure N3qaiIe where
  items : List N3qai
  deriving Repr, DecidableEq

namespace N3qaiIe

def encode (n : N3qaiIe) : Bytes := encodeItems N3qai.enc n.items

def decode (b : Bytes) : Option N3qaiIe :=
  if b.length < 6 then none else (decodeAll N3qai.dec b).map (⟨·⟩)

/-- "The N3QAI information element is a type 6 information element with a minimum length of 9
octets": IEI and the two length octets leave at least 6 octets of contents (one QFI, one parameter
of at least 3 octets, and the two counts). -/
def wf (n : N3qaiIe) : Prop :=
  n.items ≠ [] ∧ (∀ i ∈ n.items, i.wf) ∧ 6 ≤ n.encode.length ∧ n.encode.length < 65536

theorem decode_encode (n : N3qaiIe) (h : n.wf) : decode (encode n) = some n := by
  obtain ⟨is⟩ := n
  obtain ⟨_, h2, h3, _⟩ := h
  have := decodeAll_encodeItems N3qai.enc N3qai.dec N3qai.wf
    (fun i _ => by simp [N3qai.enc]) N3qai.dec_enc is h2
  have h3' : ¬ (encodeItems N3qai.enc is).length < 6 := by
    have : 6 ≤ (encode ⟨is⟩).length := h3
    simp only [encode] at this; omega
  simp [decode, encode, this, h3']

end N3qaiIe

-- One N3QAI for QFI 1 with 5QI 9 and ARP 3: 01 01 | 02 | 01 01 09 | 0E 01 03.
#guard N3qai.enc ⟨[1], [.fiveQi 9, .arp 3]⟩ = [1, 1, 2, 0x01, 0x01, 0x09, 0x0E, 0x01, 0x03]
#guard N3qaiIe.decode [1, 1, 2, 0x01, 0x01, 0x09, 0x0E, 0x01, 0x03] =
  some ⟨[⟨[1], [.fiveQi 9, .arp 3]⟩]⟩
#guard N3qai.validQfis [0, 1, 63, 64, 200] = [1, 63]
-- Below the minimum length of 9 octets (6 octets of contents) the IE is rejected.
#guard N3qaiIe.decode [1, 1, 0, 0] = Option.none


/-! ## Non-3GPP delay budget (9.11.4.37), type 6 -/

/-- A non-3GPP delay budget without packet filter list: the delay budget value (two octets, in
units of 0.5 ms) and the QFIs (present iff QFIPI, with their number). -/
structure DelayBudgetItem where
  value : Nat
  qfis : Option (List UInt8)
  deriving Repr, DecidableEq

namespace DelayBudgetItem

def wf (d : DelayBudgetItem) : Prop :=
  d.value < 65536 ∧ ∀ l, d.qfis = some l → l.length < 256

/-- Octets 4 to 6 and the QFI fields: PFPI is bit 1 and QFIPI bit 2 of octet 6 (bits 8 to 3 are
spare, zero). "If QFIPI is not set to 1, this field [number of QFIs, list of QFIs] shall not be
included in the non-3GPP delay budget." -/
@[req "REQ-24501-9.11.4.37-001" "REQ-24501-9.11.4.37-002"]
def encBase (pf : Bool) (d : DelayBudgetItem) : Bytes :=
  be16 d.value ++ octet (bn pf + 2 * bn d.qfis.isSome) ::
    ((d.qfis.map (fun l => octet l.length :: l)).getD [])

def decBase : Bytes → Option (DelayBudgetItem × Bool × Bytes)
  | v1 :: v2 :: fl :: r =>
    if flag fl 1 then
      match r with
      | [] => none
      | n :: r' =>
        match split? n.toNat r' with
        | none => none
        | some (l, r'') => some (⟨v1.toNat * 256 + v2.toNat, some l⟩, flag fl 0, r'')
    else some (⟨v1.toNat * 256 + v2.toNat, none⟩, flag fl 0, r)
  | _ => none

theorem encBase_length (pf : Bool) (d : DelayBudgetItem) : 3 ≤ (encBase pf d).length := by
  simp [encBase, be16_eq]

theorem flag_fl (pf : Bool) (q : Bool) :
    flag (octet (bn pf + 2 * bn q)) 0 = pf ∧ flag (octet (bn pf + 2 * bn q)) 1 = q := by
  have := bn_le pf; have := bn_le q
  constructor <;> rw [flag_octet_iff] <;> omega

set_option maxRecDepth 20000 in
theorem decBase_enc (pf : Bool) (d : DelayBudgetItem) (rest : Bytes) (h : d.wf) :
    decBase (encBase pf d ++ rest) = some (d, pf, rest) := by
  obtain ⟨v, q⟩ := d
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have hv : v / 256 % 256 % 256 * 256 + v % 256 % 256 = v := by omega
  have hv' : v / 256 % 256 * 256 + v % 256 = v := by omega
  rcases q with _ | l
  · obtain ⟨f0, f1⟩ := flag_fl pf false
    simp [encBase, decBase, be16_eq, toNat_octet_mod, f0, f1, hv, hv']
  · obtain ⟨f0, f1⟩ := flag_fl pf true
    have hl := h2 l rfl
    simp [encBase, decBase, be16_eq, toNat_octet_mod, f0, f1, hv, hv', Nat.mod_eq_of_lt hl,
      split?_append' _ _ _ rfl]

/-- "The other values are spare. If spare value is used, the UE shall ignore the value": only the
QFI values 1 to 63 of the list are kept. -/
@[req "REQ-24501-9.11.4.37-003"]
def ignoreSpareQfis (d : DelayBudgetItem) : DelayBudgetItem :=
  { d with qfis := d.qfis.map (fun l => l.filter (fun q => 1 ≤ q.toNat && q.toNat ≤ 63)) }

end DelayBudgetItem

/-- The Non-3GPP delay budget IE: items without packet filter list, optionally followed by one
item with a packet filter list (PFPI = 1). The clause gives no length for the packet filter list
of an item, so the list extends to the end of the IE and only the last item can have one. -/
structure DelayBudgets where
  plain : List DelayBudgetItem
  final : Option (DelayBudgetItem × List PacketFilter)
  deriving Repr, DecidableEq

namespace DelayBudgets

/-- "The packet filter list is present if PFPI is set to 1. If not present, this field shall not
be included in the non-3GPP delay budget." -/
@[req "REQ-24501-9.11.4.37-004"]
def encode (b : DelayBudgets) : Bytes :=
  (b.plain.flatMap (DelayBudgetItem.encBase false)) ++
    (b.final.map (fun (d, fs) => DelayBudgetItem.encBase true d ++ encodeItems PacketFilter.enc fs)).getD []

def decLoop : Nat → Bytes → Option (List DelayBudgetItem × Option (DelayBudgetItem × List PacketFilter))
  | _, [] => some ([], Option.none)
  | 0, _ :: _ => Option.none
  | n + 1, bs@(_ :: _) =>
    match DelayBudgetItem.decBase bs with
    | Option.none => Option.none
    | some (d, true, r) =>
      (decodeAll PacketFilter.dec r).map (fun fs => ([], some (d, fs)))
    | some (d, false, r) => (decLoop n r).map (fun (ps, fin) => (d :: ps, fin))

def decode (bs : Bytes) : Option DelayBudgets :=
  if bs.length < 5 then Option.none else (decLoop (bs.length + 1) bs).map (fun (p, f) => ⟨p, f⟩)

/-- Field ranges of the items. -/
def wf0 (b : DelayBudgets) : Prop :=
  (∀ d ∈ b.plain, d.wf) ∧ (∀ x, b.final = some x → x.1.wf ∧ ∀ f ∈ x.2, f.wf)

/-- Applies `ignoreSpareQfis` to every item of a received IE. -/
@[req "REQ-24501-9.11.4.37-003"]
def ignoreSpare (b : DelayBudgets) : DelayBudgets :=
  ⟨b.plain.map DelayBudgetItem.ignoreSpareQfis,
    b.final.map (fun (d, fs) => (d.ignoreSpareQfis, fs))⟩

/-- "[...] a type 6 information element with a minimum length of 8 octets. The maximum length for
the information element is 65538 octets": 5 to 65535 octets of contents. -/
def wf (b : DelayBudgets) : Prop :=
  b.wf0 ∧ 5 ≤ b.encode.length ∧ b.encode.length < 65536

theorem decLoop_enc (b : DelayBudgets) (h : b.wf0) :
    ∀ (n : Nat), b.plain.length + 1 ≤ n → decLoop n b.encode = some (b.plain, b.final) := by
  obtain ⟨plain, fin⟩ := b
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  induction plain generalizing fin with
  | nil =>
    intro n hn
    rcases fin with _ | ⟨d, fs⟩
    · simp [encode, decLoop]
    · obtain ⟨hd, hf⟩ := h2 (d, fs) rfl
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by dsimp only at hn; omega⟩
      have hne : DelayBudgetItem.encBase true d ++ encodeItems PacketFilter.enc fs ≠ [] := by
        intro h0
        have h3 := DelayBudgetItem.encBase_length true d
        have h4 := congrArg List.length h0
        rw [List.length_append, List.length_nil] at h4
        omega
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
      have hd' := DelayBudgetItem.decBase_enc true d (encodeItems PacketFilter.enc fs) hd
      have hfs := decodeAll_encodeItems PacketFilter.enc PacketFilter.dec PacketFilter.wf
        (fun f _ => by simp [PacketFilter.enc]) PacketFilter.dec_enc fs hf
      have he : encode ⟨[], some (d, fs)⟩ =
          DelayBudgetItem.encBase true d ++ encodeItems PacketFilter.enc fs := by
        simp [encode]
      rw [he, hx]
      rw [hx] at hd'
      simp only [decLoop, hd', hfs]
      rfl
  | cons d plain ih =>
    intro n hn
    have hd := h1 d (by simp)
    have h1' : ∀ e ∈ plain, e.wf := fun e he => h1 e (by simp [he])
    have he : encode ⟨d :: plain, fin⟩ =
        DelayBudgetItem.encBase false d ++ encode ⟨plain, fin⟩ := by
      simp [encode]
    have hne : DelayBudgetItem.encBase false d ++ encode ⟨plain, fin⟩ ≠ [] := by
      intro h0
      have h3 := DelayBudgetItem.encBase_length false d
      have h4 := congrArg List.length h0
      rw [List.length_append, List.length_nil] at h4
      omega
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by dsimp only at hn; simp at hn; omega⟩
    have hd' := DelayBudgetItem.decBase_enc false d (encode ⟨plain, fin⟩) hd
    have hrec := ih fin h1' h2 k (by dsimp only at hn ⊢; simp at hn; omega)
    rw [he, hx]
    rw [hx] at hd'
    simp only [decLoop, hd']
    rw [hrec]
    rfl

theorem length_le_encode (b : DelayBudgets) : b.plain.length ≤ b.encode.length := by
  obtain ⟨plain, fin⟩ := b
  induction plain with
  | nil => simp
  | cons d plain ih =>
    have he : encode ⟨d :: plain, fin⟩ =
        DelayBudgetItem.encBase false d ++ encode ⟨plain, fin⟩ := by
      simp [encode]
    have h3 := DelayBudgetItem.encBase_length false d
    rw [he, List.length_append]
    dsimp only at ih ⊢
    simp only [List.length_cons]
    omega

theorem decode_encode (b : DelayBudgets) (h : b.wf) : decode b.encode = some b := by
  have := decLoop_enc b h.1 (b.encode.length + 1) (by have := length_le_encode b; omega)
  have h5 : ¬ b.encode.length < 5 := by have := h.2.1; omega
  obtain ⟨p, f⟩ := b
  simp [decode, this, h5]

end DelayBudgets

#guard DelayBudgetItem.encBase false ⟨100, none⟩ = [0, 100, 0]
#guard DelayBudgetItem.encBase false ⟨300, some [5, 6]⟩ = [1, 44, 2, 2, 5, 6]
#guard DelayBudgets.decode [0, 100, 0, 1, 44, 2, 2, 5, 6] =
  some ⟨[⟨100, none⟩, ⟨300, some [5, 6]⟩], Option.none⟩
#guard DelayBudgets.decode [0, 100, 1, 0x31, 0x01, 0x01] =
  some ⟨[], some (⟨100, none⟩, [⟨.bidirectional, 1, [.matchAll]⟩])⟩
#guard DelayBudgets.decode [0, 100] = Option.none
#guard DelayBudgets.decode [0, 100, 0] = Option.none  -- below the minimum of 5 octets of contents
#guard (DelayBudgetItem.ignoreSpareQfis ⟨300, some [0, 5, 64, 63]⟩).qfis = some [5, 63]

/-! ## URSP rule enforcement reports (9.11.4.38), type 4 -/

/-- One URSP rule enforcement report: the connection capability identifiers (octets of
TS 24.526 table 5.2.1) of the traffic descriptor of one reported URSP rule, preceded by their
number. -/
structure UrspReport where
  caps : List UInt8
  deriving Repr, DecidableEq

namespace UrspReport

def enc (r : UrspReport) : Bytes := octet r.caps.length :: r.caps

/-- "The value of this field shall be set to at least one, and the receiving entity shall ignore
the URSP rule enforcement reports IE with `Number of connection capability identifiers` field set
to zero." The decoder rejects a count of zero, which makes the whole IE ignored. -/
@[req "REQ-24501-9.11.4.38-001"]
def dec : Bytes → Option (UrspReport × Bytes)
  | n :: r =>
    if n = 0 then Option.none
    else match split? n.toNat r with
      | Option.none => Option.none
      | some (l, r') => some (⟨l⟩, r')
  | [] => Option.none

/-- At least one and at most 255 identifiers. -/
@[req "REQ-24501-9.11.4.38-001"]
def wf (r : UrspReport) : Prop := 1 ≤ r.caps.length ∧ r.caps.length < 256

theorem dec_enc (r : UrspReport) (rest : Bytes) (h : r.wf) :
    dec (enc r ++ rest) = some (r, rest) := by
  obtain ⟨caps⟩ := r
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have hm : caps.length % 256 = caps.length := Nat.mod_eq_of_lt h2
  have hne : octet caps.length ≠ 0 := by
    intro h0
    have := congrArg UInt8.toNat h0
    rw [toNat_octet_mod] at this
    simp at this
    omega
  simp [enc, dec, hne, toNat_octet_mod, hm, split?_append' _ _ _ rfl]

end UrspReport

/-- The URSP rule enforcement reports IE: one or more reports. -/
structure UrspReports where
  items : List UrspReport
  deriving Repr, DecidableEq

namespace UrspReports

def encode (u : UrspReports) : Bytes := encodeItems UrspReport.enc u.items

def decode (b : Bytes) : Option UrspReports := (decodeAll UrspReport.dec b).map (⟨·⟩)

def wf (u : UrspReports) : Prop :=
  u.items ≠ [] ∧ (∀ r ∈ u.items, r.wf) ∧ u.encode.length < 65536

theorem decode_encode (u : UrspReports) (h : u.wf) : decode (encode u) = some u := by
  obtain ⟨is⟩ := u
  obtain ⟨_, h2, _⟩ := h
  have := decodeAll_encodeItems UrspReport.enc UrspReport.dec UrspReport.wf
    (fun i _ => by simp [UrspReport.enc]) UrspReport.dec_enc is h2
  simp [decode, encode, this]

end UrspReports

#guard UrspReports.decode [2, 0x01, 0x02, 1, 0x05] = some ⟨[⟨[1, 2]⟩, ⟨[5]⟩]⟩
#guard UrspReports.decode [0] = Option.none
#guard UrspReports.decode [3, 1] = Option.none

end FiveGLean.TS24501.IE.Sm
