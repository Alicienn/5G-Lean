/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmC

/-!
# TS 24.501 clause 9.11.4.13 (part 2): QoS rules

Packet filters (figure 9.11.4.13.4), QoS rules (figure 9.11.4.13.2) and the QoS rules IE
(figure 9.11.4.13.1).
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Packet filters -/

/-- Packet filter direction (bits 6 and 5); the value 0 is reserved. -/
inductive PfDir where
  | downlinkOnly | uplinkOnly | bidirectional
  deriving Repr, DecidableEq

namespace PfDir

def bits : PfDir → Nat
  | downlinkOnly => 1 | uplinkOnly => 2 | bidirectional => 3

def ofBits : Nat → Option PfDir
  | 1 => some downlinkOnly | 2 => some uplinkOnly | 3 => some bidirectional | _ => none

theorem ofBits_bits (d : PfDir) : ofBits d.bits = some d := by cases d <;> rfl

end PfDir

/-- A packet filter: direction, packet filter identifier (4 bits) and the components of the
packet filter contents. -/
structure PacketFilter where
  dir : PfDir
  id : Fin 16
  comps : List PfComponent
  deriving Repr, DecidableEq

namespace PacketFilter

/-- The first octet: bits 8 and 7 spare (zero), direction, identifier. -/
def head (f : PacketFilter) : UInt8 := octet (16 * f.dir.bits + f.id.val)

theorem fld_head_dir (f : PacketFilter) : fld f.head 4 2 = f.dir.bits := by
  have : f.dir.bits < 4 := by cases f.dir <;> decide
  have := f.id.isLt
  rw [head, fld_octet]; omega

theorem fld_head_id (f : PacketFilter) : fld f.head 0 4 = f.id.val := by
  have : f.dir.bits < 4 := by cases f.dir <;> decide
  have := f.id.isLt
  rw [head, fld_octet]; omega

def enc (f : PacketFilter) : Bytes := f.head :: lp8 (encodeItems PfComponent.enc f.comps)

def dec : Bytes → Option (PacketFilter × Bytes)
  | [] => none
  | b :: rest =>
    match PfDir.ofBits (fld b 4 2) with
    | none => none
    | some d =>
      match unlp8 rest with
      | none => none
      | some (content, r) =>
        match decodeAll PfComponent.dec content with
        | none => none
        | some cs => some (⟨d, fin' b 0 4, cs⟩, r)

/-- Encodable: at least one well-formed component and a contents field of at most 255 octets. -/
def wf (f : PacketFilter) : Prop :=
  f.comps ≠ [] ∧ (∀ c ∈ f.comps, c.wf) ∧ (encodeItems PfComponent.enc f.comps).length < 256

theorem dec_enc (f : PacketFilter) (rest : Bytes) (h : f.wf) : dec (enc f ++ rest) = some (f, rest) := by
  obtain ⟨d, i, cs⟩ := f
  obtain ⟨_, h2, h3⟩ := h
  dsimp only at h2 h3
  have hd := fld_head_dir ⟨d, i, cs⟩
  have hi := fld_head_id ⟨d, i, cs⟩
  simp only [enc, dec, List.cons_append]
  rw [hd, PfDir.ofBits_bits]
  simp only []
  rw [unlp8_lp8 _ _ h3]
  simp only []
  rw [decodeAll_encodeItems PfComponent.enc PfComponent.dec PfComponent.wf
    (fun c _ => by simp [PfComponent.enc]) PfComponent.dec_enc cs h2]
  simp only []
  congr 3
  apply Fin.ext
  simp only [fin'] at hi ⊢
  omega

/-! ### Normative constraints on the contents of a packet filter -/

/-- The type identifiers of the components of a filter. -/
def typeIds (f : PacketFilter) : List Nat := f.comps.map PfComponent.typeId

def has (f : PacketFilter) (t : Nat) : Bool := f.typeIds.contains t

/-- The type identifiers of the "IP packet filter components" of the clause. -/
def ipTypeIds : List Nat :=
  [0x10, 0x11, 0x21, 0x23, 0x30, 0x40, 0x41, 0x50, 0x51, 0x60, 0x70, 0x80]

def hasIp (f : PacketFilter) : Bool := ipTypeIds.any f.has

/-- The Ethertype value, if the component is present. -/
def ethertypeValue (f : PacketFilter) : Option Nat :=
  f.comps.findSome? (fun c => match c with | .ethertype v => some v | _ => none)

/-- At most one of two component types is present. -/
def exclusive (f : PacketFilter) (a b : Nat) : Bool := !(f.has a && f.has b)

/-- The constraints on the packet filter contents: no component type more than once; one of
each pair of IPv4/IPv6 remote address, IPv4/IPv6 local address, single local port/local port
range, single remote port/remote port range, destination MAC address/range, source MAC
address/range; match-all alone (contents length one); no IP component with an Ethertype other
than 0800H or 86DDH; the (S)RTP multiplexed media identification component needs an IP
component. Note 2 of the table: match-all is not used with the direction "downlink only". -/
@[req "REQ-24501-9.11.4.13-021" "REQ-24501-9.11.4.13-022" "REQ-24501-9.11.4.13-023"
  "REQ-24501-9.11.4.13-024" "REQ-24501-9.11.4.13-025" "REQ-24501-9.11.4.13-026"
  "REQ-24501-9.11.4.13-027" "REQ-24501-9.11.4.13-028" "REQ-24501-9.11.4.13-029"]
def contentOk (f : PacketFilter) : Bool :=
  f.typeIds.Nodup &&
  f.exclusive 0x21 0x10 && f.exclusive 0x23 0x11 && f.exclusive 0x40 0x41 &&
  f.exclusive 0x50 0x51 && f.exclusive 0x81 0x88 && f.exclusive 0x82 0x89 &&
  (!f.has 0x01 || f.comps.length == 1) &&
  (match f.ethertypeValue with
   | some v => v == 0x0800 || v == 0x86DD || !f.hasIp
   | none => true) &&
  (!f.has 0x91 || f.hasIp) &&
  (!f.has 0x01 || decide (f.dir ≠ .downlinkOnly))

end PacketFilter

-- A single-component filter: match-all type (0x01), bidirectional, identifier 1.
#guard PacketFilter.enc ⟨.bidirectional, 1, [.matchAll]⟩ = [0x31, 0x01, 0x01]
-- IPv4 remote address 10.0.0.0/8 (address and mask), uplink only, identifier 2.
#guard PacketFilter.enc ⟨.uplinkOnly, 2, [.ipv4Remote [10, 0, 0, 0] [255, 0, 0, 0]]⟩ =
  [0x22, 0x09, 0x10, 10, 0, 0, 0, 255, 0, 0, 0]
#guard PacketFilter.contentOk ⟨.bidirectional, 1, [.matchAll]⟩ = true
#guard PacketFilter.contentOk ⟨.downlinkOnly, 1, [.matchAll]⟩ = false
#guard PacketFilter.contentOk ⟨.bidirectional, 1, [.matchAll, .protocolId 17]⟩ = false
#guard PacketFilter.contentOk
  ⟨.uplinkOnly, 1, [.localPort 80, .localPortRange 1 2]⟩ = false

/-! ## QoS rules -/

/-- Rule operation code (bits 8 to 6 of octet 7); 0 and 7 are reserved. -/
inductive RuleOp where
  | create | delete | modifyAdd | modifyReplace | modifyDelete | modifyKeep
  deriving Repr, DecidableEq

namespace RuleOp

def bits : RuleOp → Nat
  | create => 1 | delete => 2 | modifyAdd => 3 | modifyReplace => 4 | modifyDelete => 5
  | modifyKeep => 6

def ofBits : Nat → Option RuleOp
  | 1 => some create | 2 => some delete | 3 => some modifyAdd | 4 => some modifyReplace
  | 5 => some modifyDelete | 6 => some modifyKeep | _ => none

theorem ofBits_bits (o : RuleOp) : ofBits o.bits = some o := by cases o <;> rfl

theorem bits_lt (o : RuleOp) : o.bits < 8 := by cases o <;> decide

end RuleOp

/-- The packet filter list of a QoS rule: packet filter identifiers for "modify existing QoS rule
and delete packet filters" (figure 9.11.4.13.3), packet filters otherwise (figure 9.11.4.13.4).
"The QoS rules may contain a set of packet filters consisting of zero or more packet filters for
UL direction, zero or more packet filters for DL direction, zero or more packet filters for both
UL and DL directions or any combinations of these." -/
inductive PfList where
  | ids (l : List (Fin 16))
  | filters (l : List PacketFilter)
  deriving Repr, DecidableEq

namespace PfList

def length : PfList → Nat
  | ids l => l.length
  | filters l => l.length

/-- "For the 'modify existing QoS rule and delete packet filters' operation, the packet filter
list shall contain a variable number of packet filter identifiers. This number shall be derived
from the coding of the number of packet filters field in octet 7." (The count is the length.) -/
def enc : PfList → Bytes
  | ids l => l.map (fun i => octet i.val)
  | filters l => encodeItems PacketFilter.enc l

theorem ids_roundtrip (l : List (Fin 16)) :
    (l.map (fun i => octet i.val)).map (fun b => fin' b 0 4) = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    apply Fin.ext
    simp only [fin', fld_octet]
    have := i.isLt
    omega

end PfList

/-- A QoS rule (figure 9.11.4.13.2). `tail` is the QoS rule precedence (octet m+1) followed,
only if the precedence is present (NOTE 1), by the segregation bit and the QFI (octet m+2). -/
structure QosRule where
  qri : UInt8
  op : RuleOp
  dqr : Bool
  pfs : PfList
  tail : Option (UInt8 × Option (Bool × Fin 64))
  deriving Repr, DecidableEq

namespace QosRule

/-- Octet 7: operation code, DQR bit (bit 5), number of packet filters (bits 4 to 1). -/
def oct7 (op : RuleOp) (dqr : Bool) (n : Nat) : UInt8 := octet (32 * op.bits + 16 * bn dqr + n)

theorem fld_oct7_op (op : RuleOp) (dqr : Bool) (n : Nat) (hn : n < 16) :
    fld (oct7 op dqr n) 5 3 = op.bits := by
  have := bn_le dqr; have := op.bits_lt
  rw [oct7, fld_octet]; omega

theorem flag_oct7 (op : RuleOp) (dqr : Bool) (n : Nat) (hn : n < 16) :
    flag (oct7 op dqr n) 4 = dqr := by
  have := bn_le dqr; have := op.bits_lt
  rw [oct7, flag_octet_iff]; omega

theorem fld_oct7_n (op : RuleOp) (dqr : Bool) (n : Nat) (hn : n < 16) :
    fld (oct7 op dqr n) 0 4 = n := by
  have := bn_le dqr; have := op.bits_lt
  rw [oct7, fld_octet]; omega

/-- Octet m+2: spare bit 8, segregation bit 7, QFI in bits 6 to 1. -/
def qfiOctet (seg : Bool) (q : Fin 64) : UInt8 := octet (64 * bn seg + q.val)

theorem flag_qfiOctet (seg : Bool) (q : Fin 64) : flag (qfiOctet seg q) 6 = seg := by
  have := bn_le seg; have := q.isLt
  rw [qfiOctet, flag_octet_iff]; omega

theorem fin'_qfiOctet (seg : Bool) (q : Fin 64) : fin' (qfiOctet seg q) 0 6 = q := by
  have := bn_le seg; have := q.isLt
  apply Fin.ext
  simp only [qfiOctet, fin', fld_octet]; omega

def tailBytes : Option (UInt8 × Option (Bool × Fin 64)) → Bytes
  | none => []
  | some (p, none) => [p]
  | some (p, some (seg, q)) => [p, qfiOctet seg q]

/-- The contents of the rule from octet 7 on. -/
def body (r : QosRule) : Bytes := oct7 r.op r.dqr r.pfs.length :: (r.pfs.enc ++ tailBytes r.tail)

/-- The rule: identifier, two-octet length, contents. -/
def enc (r : QosRule) : Bytes := r.qri :: lp16 r.body

def decTail : Bytes → Option (Option (UInt8 × Option (Bool × Fin 64)))
  | [] => some none
  | [p] => some (some (p, none))
  | [p, sq] => some (some (p, some (flag sq 6, fin' sq 0 6)))
  | _ => none

def decBody : Bytes → Option (RuleOp × Bool × PfList × Option (UInt8 × Option (Bool × Fin 64)))
  | [] => none
  | b7 :: rest =>
    match RuleOp.ofBits (fld b7 5 3) with
    | none => none
    | some op =>
      match op with
      | .modifyDelete =>
        match split? (fld b7 0 4) rest with
        | none => none
        | some (idb, r) =>
          match decTail r with
          | none => none
          | some t => some (op, flag b7 4, .ids (idb.map (fun b => fin' b 0 4)), t)
      | _ =>
        match decodeN PacketFilter.dec (fld b7 0 4) rest with
        | none => none
        | some (fs, r) =>
          match decTail r with
          | none => none
          | some t => some (op, flag b7 4, .filters fs, t)

def dec : Bytes → Option (QosRule × Bytes)
  | [] => none
  | q :: rest =>
    match unlp16 rest with
    | none => none
    | some (body, r) =>
      match decBody body with
      | none => none
      | some (op, dqr, pfs, t) => some (⟨q, op, dqr, pfs, t⟩, r)

/-- The packet filter list matches the operation and its number-of-filters rules: empty for
"delete" and "modify without modifying packet filters" (number coded as 0); 0 to 15 filters for
"create" and "replace all packet filters"; 1 to 15 for the other operations; identifiers for
"delete packet filters". The precedence and QFI are absent for "delete" and present for "create". -/
@[req "REQ-24501-9.11.4.13-003" "REQ-24501-9.11.4.13-004" "REQ-24501-9.11.4.13-006"
  "REQ-24501-9.11.4.13-007" "REQ-24501-9.11.4.13-008" "REQ-24501-9.11.4.13-009"
  "REQ-24501-9.11.4.13-010" "REQ-24501-9.11.4.13-011" "REQ-24501-9.11.4.13-012"
  "REQ-24501-9.11.4.13-014" "REQ-24501-9.11.4.13-016"]
def opConsistent (r : QosRule) : Prop :=
  (match r.op, r.pfs with
   | .delete, .filters l | .modifyKeep, .filters l => l = []
   | .create, .filters l | .modifyReplace, .filters l => l.length ≤ 15
   | .modifyAdd, .filters l => 1 ≤ l.length ∧ l.length ≤ 15
   | .modifyDelete, .ids l => 1 ≤ l.length ∧ l.length ≤ 15
   | _, _ => False) ∧
  (r.op = .delete → r.tail = none) ∧
  (r.op = .create → ∃ p s q, r.tail = some (p, some (s, q)))

/-- Encodable: consistent with the operation, well-formed filters, rule length fits two octets,
and not the precedence value 80, which is reserved (the derived QoS rules of clause 6.2.5.1.1.3
use it). -/
def wf (r : QosRule) : Prop :=
  r.opConsistent ∧
  (match r.pfs with | .ids _ => True | .filters l => ∀ f ∈ l, f.wf) ∧
  r.body.length < 65536 ∧
  (∀ x, r.tail = some (80, x) → False)

/-- "The network shall not set the QRI value to 0." -/
@[req "REQ-24501-9.11.4.13-002"]
def networkQriOk (r : QosRule) : Prop := r.qri ≠ 0

/-- "The network shall not set the QFI value to 0." -/
@[req "REQ-24501-9.11.4.13-005"]
def networkQfiOk (r : QosRule) : Prop :=
  ∀ p s q, r.tail = some (p, some (s, q)) → q.val ≠ 0

/-- "When the UE requests to 'create new QoS rule', 'modify existing QoS rule and replace all
packet filters' or 'modify existing QoS rule and add packet filters', the packet filter
identifier values shall be set to 0." -/
@[req "REQ-24501-9.11.4.13-018"]
def ueRequestOk (r : QosRule) : Prop :=
  (r.op = .create ∨ r.op = .modifyReplace ∨ r.op = .modifyAdd) →
    match r.pfs with
    | .filters l => ∀ f ∈ l, f.id = 0
    | .ids _ => True

theorem decTail_tailBytes (t : Option (UInt8 × Option (Bool × Fin 64))) :
    decTail (tailBytes t) = some t := by
  rcases t with _ | ⟨p, _ | ⟨s, q⟩⟩
  · rfl
  · rfl
  · simp [tailBytes, decTail, flag_qfiOctet, fin'_qfiOctet]


theorem decBody_ids (l : List (Fin 16)) (dqr : Bool) (t : Option (UInt8 × Option (Bool × Fin 64)))
    (hl : l.length < 16) :
    decBody (oct7 .modifyDelete dqr l.length :: ((l.map (fun i => octet i.val)) ++ tailBytes t)) =
      some (.modifyDelete, dqr, .ids l, t) := by
  simp only [decBody, fld_oct7_op _ _ _ hl, RuleOp.ofBits_bits, fld_oct7_n _ _ _ hl, flag_oct7 _ _ _ hl]
  rw [split?_append' _ _ _ (by simp)]
  simp only [decTail_tailBytes]
  have := PfList.ids_roundtrip l
  rw [this]

theorem decBody_filters (op : RuleOp) (hop : op ≠ .modifyDelete) (l : List PacketFilter)
    (dqr : Bool) (t : Option (UInt8 × Option (Bool × Fin 64))) (hl : l.length < 16)
    (hw : ∀ f ∈ l, f.wf) :
    decBody (oct7 op dqr l.length :: (encodeItems PacketFilter.enc l ++ tailBytes t)) =
      some (op, dqr, .filters l, t) := by
  simp only [decBody, fld_oct7_op _ _ _ hl, RuleOp.ofBits_bits, fld_oct7_n _ _ _ hl,
    flag_oct7 _ _ _ hl]
  cases op <;> first | exact absurd rfl hop | skip
  all_goals
    rw [decodeN_encodeItems PacketFilter.enc PacketFilter.dec PacketFilter.wf PacketFilter.dec_enc l
      _ hw]
    simp [decTail_tailBytes]

theorem dec_enc (r : QosRule) (rest : Bytes) (h : r.wf) : dec (enc r ++ rest) = some (r, rest) := by
  obtain ⟨q, op, dqr, pfs, t⟩ := r
  obtain ⟨hc, hf, hb, -⟩ := h
  simp only [enc, dec, List.cons_append]
  rw [unlp16_lp16 _ _ hb]
  simp only [body]
  rcases pfs with l | l
  · have hop : op = .modifyDelete := by
      cases op <;> simp_all [opConsistent]
    subst hop
    have hl : l.length < 16 := by simp [opConsistent] at hc; omega
    simp only [PfList.length, PfList.enc]
    rw [decBody_ids l dqr t hl]
  · have hop : op ≠ .modifyDelete := by
      intro hop; subst hop; simp [opConsistent] at hc
    have hl : l.length < 16 := by
      cases op <;> simp_all [opConsistent] <;> omega
    simp only [PfList.length, PfList.enc]
    rw [decBody_filters op hop l dqr t hl hf]

end QosRule

/-- The QoS rules IE: at least one rule, value part of 4 to 65535 octets. -/
structure QosRules where
  rules : List QosRule
  deriving Repr, DecidableEq

namespace QosRules

def encode (q : QosRules) : Bytes := encodeItems QosRule.enc q.rules

def decode (b : Bytes) : Option QosRules := (decodeAll QosRule.dec b).map (⟨·⟩)

def wf (q : QosRules) : Prop :=
  q.rules ≠ [] ∧ (∀ r ∈ q.rules, r.wf) ∧ q.encode.length < 65536

theorem decode_encode (q : QosRules) (h : q.wf) : decode (encode q) = some q := by
  obtain ⟨rs⟩ := q
  obtain ⟨_, h2, _⟩ := h
  have := decodeAll_encodeItems QosRule.enc QosRule.dec QosRule.wf
    (fun r _ => by simp [QosRule.enc]) QosRule.dec_enc rs h2
  simp [decode, encode, this]

end QosRules

-- The default QoS rule of a PDU session: QRI 1, create new QoS rule, DQR set, one packet filter
-- (bidirectional, identifier 1, match-all), precedence 255, QFI 1, no segregation.
-- Octet 7 = 001 1 0001, rule length 6.
#guard QosRule.enc
    ⟨1, .create, true, .filters [⟨.bidirectional, 1, [.matchAll]⟩], some (255, some (false, 1))⟩ =
  [0x01, 0x00, 0x06, 0x31, 0x31, 0x01, 0x01, 0xFF, 0x01]
#guard QosRules.decode [0x01, 0x00, 0x06, 0x31, 0x31, 0x01, 0x01, 0xFF, 0x01] =
  some ⟨[⟨1, .create, true, .filters [⟨.bidirectional, 1, [.matchAll]⟩],
    some (255, some (false, 1))⟩]⟩
-- Delete rule 2: octet 7 = 010 0 0000, length 1, nothing else.
#guard QosRule.enc ⟨2, .delete, false, .filters [], none⟩ = [0x02, 0x00, 0x01, 0x40]
-- Modify rule 3 and delete packet filters 1 and 2.
#guard QosRule.enc ⟨3, .modifyDelete, false, .ids [1, 2], none⟩ = [0x03, 0x00, 0x03, 0xA2, 0x01, 0x02]

end FiveGLean.TS24501.IE.Sm
