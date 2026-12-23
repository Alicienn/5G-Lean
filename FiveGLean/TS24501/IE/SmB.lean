/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmBase

/-!
# TS 24.501 clauses 9.11.4.8 and 9.11.4.12: parameter-list information elements

* 9.11.4.8 Mapped EPS bearer contexts
* 9.11.4.12 QoS flow descriptions
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Mapped EPS bearer contexts (9.11.4.8), type 6 -/

/-- Operation code (bits 8 and 7 of octet 7); the value 0 is reserved. -/
inductive EpsOp where
  | create | delete | modify
  deriving Repr, DecidableEq

namespace EpsOp

def bits : EpsOp → Nat
  | create => 1 | delete => 2 | modify => 3

/-- The reserved value 0 is not an operation. -/
def ofBits : Nat → Option EpsOp
  | 1 => some create | 2 => some delete | 3 => some modify | _ => none

theorem ofBits_bits (o : EpsOp) : ofBits o.bits = some o := by cases o <;> rfl

end EpsOp

/-- EPS parameter identifiers of the clause: 01H mapped EPS QoS parameters, 02H mapped extended
EPS QoS parameters, 03H traffic flow template, 04H APN-AMBR, 05H extended APN-AMBR. -/
def epsParamIds : List Nat := [1, 2, 3, 4, 5]

/-- One mapped EPS bearer context. `ebi` is bits 8 to 5 of octet 4 (bits 4 to 1 are spare),
`e` is the E bit and `params` the EPS parameters list (identifier, length, contents; the
contents are coded as in TS 24.301 and are opaque here). -/
structure MappedEpsBearerContext where
  ebi : Fin 16
  op : EpsOp
  e : Bool
  params : List Tlv
  deriving Repr, DecidableEq

namespace MappedEpsBearerContext

/-- Octet 7: operation code, spare bit 6, E bit, number of EPS parameters. -/
def oct7 (op : EpsOp) (e : Bool) (n : Nat) : UInt8 := octet (64 * op.bits + 16 * bn e + n)

theorem fld_oct7_op (op : EpsOp) (e : Bool) (n : Nat) (hn : n < 16) :
    fld (oct7 op e n) 6 2 = op.bits := by
  have := bn_le e; have : op.bits < 4 := by cases op <;> decide
  rw [oct7, fld_octet]; omega

theorem flag_oct7 (op : EpsOp) (e : Bool) (n : Nat) (hn : n < 16) : flag (oct7 op e n) 4 = e := by
  have := bn_le e; have : op.bits < 4 := by cases op <;> decide
  rw [oct7, flag_octet_iff]; omega

theorem fld_oct7_n (op : EpsOp) (e : Bool) (n : Nat) (hn : n < 16) : fld (oct7 op e n) 0 4 = n := by
  have := bn_le e; have : op.bits < 4 := by cases op <;> decide
  rw [oct7, fld_octet]; omega

/-- The contents of the context: octet 7 and the EPS parameters list. -/
def body (c : MappedEpsBearerContext) : Bytes :=
  oct7 c.op c.e c.params.length :: encodeItems Tlv.enc c.params

/-- At most 15 parameters (four-bit counter), each with a one-octet length, and a context length
that fits the two-octet length indicator. -/
def wf (c : MappedEpsBearerContext) : Prop :=
  c.params.length ≤ 15 ∧ (∀ p ∈ c.params, p.wf) ∧ c.body.length < 65536

/-- "Bits 1 to 4 are spare and shall be coded as zero" (octet 4) and "Bit 6 of octet 7 is spare
and shall be coded as zero". -/
@[req "REQ-24501-9.11.4.8-001" "REQ-24501-9.11.4.8-002"]
def enc (c : MappedEpsBearerContext) : Bytes := octet (c.ebi.val * 16) :: lp16 c.body

/-- Decoding of a context followed by other octets. Spare bits are ignored and the reserved
operation code 0 is rejected. -/
def dec : Bytes → Option (MappedEpsBearerContext × Bytes)
  | [] => none
  | b1 :: rest =>
    match unlp16 rest with
    | none => none
    | some ([], _) => none
    | some (b7 :: pl, r) =>
      match EpsOp.ofBits (fld b7 6 2) with
      | none => none
      | some op =>
        match decodeN Tlv.dec (fld b7 0 4) pl with
        | some (ps, []) => some (⟨fin' b1 4 4, op, flag b7 4, ps⟩, r)
        | _ => none

theorem dec_enc (c : MappedEpsBearerContext) (rest : Bytes) (h : c.wf) :
    dec (enc c ++ rest) = some (c, rest) := by
  obtain ⟨ebi, op, e, ps⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  simp only [body] at h3 h1 h2 ⊢
  have hlen := h1
  simp only [enc, body, List.cons_append, dec]
  rw [unlp16_lp16 _ _ h3]
  simp only []
  have hn : ps.length < 16 := by omega
  rw [fld_oct7_op op e _ hn, EpsOp.ofBits_bits]
  simp only [fld_oct7_n op e _ hn, flag_oct7 op e _ hn]
  have := decodeN_encodeItems Tlv.enc Tlv.dec Tlv.wf Tlv.dec_enc ps [] h2
  rw [List.append_nil] at this
  rw [this]
  simp only [fin', fld, toNat_octet_mod]
  congr 3
  apply Fin.ext
  simp only []
  omega

end MappedEpsBearerContext

/-- The mapped EPS bearer contexts IE: one or more contexts, value part of 4 to 65535 octets. -/
structure MappedEpsBearerContexts where
  contexts : List MappedEpsBearerContext
  deriving Repr, DecidableEq

namespace MappedEpsBearerContexts

def encode (m : MappedEpsBearerContexts) : Bytes := encodeItems MappedEpsBearerContext.enc m.contexts

def decode (b : Bytes) : Option MappedEpsBearerContexts :=
  (decodeAll MappedEpsBearerContext.dec b).map (⟨·⟩)

/-- Every context is well formed, there is at least one and the value part fits the length
indicator (minimum IE length 7, maximum 65538 octets). -/
def wf (m : MappedEpsBearerContexts) : Prop :=
  m.contexts ≠ [] ∧ (∀ c ∈ m.contexts, c.wf) ∧ m.encode.length < 65536

theorem decode_encode (m : MappedEpsBearerContexts) (h : m.wf) : decode (encode m) = some m := by
  obtain ⟨cs⟩ := m
  obtain ⟨_, h2, _⟩ := h
  have := decodeAll_encodeItems MappedEpsBearerContext.enc MappedEpsBearerContext.dec
    MappedEpsBearerContext.wf (fun c _ => by simp [MappedEpsBearerContext.enc]) 
    MappedEpsBearerContext.dec_enc cs h2
  simp [decode, encode, this]

end MappedEpsBearerContexts

namespace MappedEpsBearerContext

/-- Applies the parameters list of an operation to the previously provided one: for a context of
a "modify" operation the E bit selects "replacement of all previously provided parameters" (the
old parameters not provided again are deleted) or "extension" (a parameter that already exists is
set to the new value). -/
@[req "REQ-24501-9.11.4.8-003" "REQ-24501-9.11.4.8-004"]
def applyParams (replace : Bool) (old new : List Tlv) : List Tlv :=
  if replace then new else extendParams Tlv.id old new

/-- "If the EPS parameters list contains an EPS parameter identifier that is not supported by
the receiving entity the corresponding EPS parameter shall be discarded." The supported set is
a parameter of the receiving entity. -/
@[req "REQ-24501-9.11.4.8-005"]
def discardUnsupported (supported : UInt8 → Bool) (ps : List Tlv) : List Tlv :=
  ps.filter (fun p => supported p.id)

theorem applyParams_replace (old new : List Tlv) : applyParams true old new = new := rfl

end MappedEpsBearerContext

-- Create bearer 5 with one parameter 01H (mapped EPS QoS) of one octet content 0x09:
-- octet 4 = 0x50, length 0x0004, octet 7 = 01 0 1 0001, parameter 01 01 09.
#guard MappedEpsBearerContext.enc ⟨5, .create, true, [⟨1, [9]⟩]⟩ =
  [0x50, 0x00, 0x04, 0x51, 0x01, 0x01, 0x09]
#guard MappedEpsBearerContexts.decode [0x50, 0x00, 0x04, 0x51, 0x01, 0x01, 0x09] =
  some ⟨[⟨5, .create, true, [⟨1, [9]⟩]⟩]⟩
-- Delete bearer 6: no parameters, E bit ignored (0).
#guard MappedEpsBearerContext.enc ⟨6, .delete, false, []⟩ = [0x60, 0x00, 0x01, 0x80]

/-! ## QoS flow descriptions (9.11.4.12), type 6 -/

/-- A bit rate with its unit octet (table 9.11.4.12.1) and a two-octet value. -/
structure BitRate where
  unit : UInt8
  value : Nat
  deriving Repr, DecidableEq

namespace BitRate

/-- The value fits the two octets. -/
def wf (r : BitRate) : Prop := r.value < 65536

def bytes (r : BitRate) : Bytes := [r.unit, octet (r.value / 256), octet r.value]

/-- The multiple of 1 kbps denoted by a unit octet: 1, 4, 16, 64, 256 kbps, then the same
sequence in Mbps, Gbps, Tbps and Pbps (units 1 to 25). "Other values shall be interpreted as
multiples of 256 Pbps in this version of the protocol"; the value 0 ("not used") is interpreted as
multiples of 1 kbps (NOTE 2 of the clause). -/
@[req "REQ-24501-9.11.4.12-009" "REQ-24501-9.11.4.14-001"]
def unitKbps (u : UInt8) : Nat :=
  let k := if u.toNat = 0 then 0 else if u.toNat ≤ 25 then u.toNat - 1 else 24
  4 ^ (k % 5) * 1000 ^ (k / 5)

/-- The bit rate in kbps. -/
def kbps (r : BitRate) : Nat := r.value * unitKbps r.unit

end BitRate

#guard BitRate.unitKbps 1 = 1
#guard BitRate.unitKbps 6 = 1000          -- 1 Mbps
#guard BitRate.unitKbps 11 = 1000000      -- 1 Gbps
#guard BitRate.unitKbps 25 = 256 * 1000 ^ 4   -- 256 Pbps
#guard BitRate.unitKbps 200 = BitRate.unitKbps 25

/-- A parameter of the QoS flow description parameters list (identifiers 01H to 07H); a parameter
with another identifier is kept as `unknown` (the receiver discards it). -/
inductive FlowParam where
  | fiveQi (v : UInt8)
  | gfbrUl (r : BitRate)
  | gfbrDl (r : BitRate)
  | mfbrUl (r : BitRate)
  | mfbrDl (r : BitRate)
  | avgWindow (ms : Nat)
  | epsBearerId (id : Fin 16)
  | unknown (id : UInt8) (val : Bytes)
  deriving Repr, DecidableEq

namespace FlowParam

/-- "Bits 1 to 4 of the parameter contents are spare and shall be coded as zero." for the EPS
bearer identity (bits 5 to 8). -/
@[req "REQ-24501-9.11.4.12-012"]
def toTlv : FlowParam → Tlv
  | fiveQi v => ⟨1, [v]⟩
  | gfbrUl r => ⟨2, r.bytes⟩
  | gfbrDl r => ⟨3, r.bytes⟩
  | mfbrUl r => ⟨4, r.bytes⟩
  | mfbrDl r => ⟨5, r.bytes⟩
  | avgWindow ms => ⟨6, [octet (ms / 256), octet ms]⟩
  | epsBearerId i => ⟨7, [octet (i.val * 16)]⟩
  | unknown i v => ⟨i, v⟩

/-- A known identifier with contents of the wrong length is rejected. -/
def ofTlv (t : Tlv) : Option FlowParam :=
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
  | 7, [b] => some (epsBearerId (fin' b 4 4))
  | 7, _ => none
  | _, _ => some (unknown t.id t.val)

def wf : FlowParam → Prop
  | fiveQi _ => True
  | gfbrUl r | gfbrDl r | mfbrUl r | mfbrDl r => r.wf
  | avgWindow ms => ms < 65536
  | epsBearerId _ => True
  | unknown i v => ¬ (1 ≤ i.toNat ∧ i.toNat ≤ 7) ∧ v.length < 256

def enc (p : FlowParam) : Bytes := p.toTlv.enc

def dec (bs : Bytes) : Option (FlowParam × Bytes) :=
  match Tlv.dec bs with
  | none => none
  | some (t, r) => (ofTlv t).map (fun p => (p, r))

theorem ofTlv_toTlv (p : FlowParam) (h : p.wf) : ofTlv p.toTlv = some p := by
  cases p with
  | fiveQi v => rfl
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
  | epsBearerId i =>
    obtain ⟨i, hi⟩ := i
    simp [toTlv, ofTlv, fin', fld, toNat_octet_mod]
    omega
  | unknown i v =>
    simp only [wf] at h
    obtain ⟨h1, _⟩ := h
    simp only [toTlv, ofTlv]
    split <;> simp_all <;> omega

end FlowParam

namespace FlowParam

theorem dec_enc (p : FlowParam) (rest : Bytes) (h : p.wf) : dec (enc p ++ rest) = some (p, rest) := by
  have hw : p.toTlv.wf := by
    cases p <;> simp_all [toTlv, Tlv.wf, wf, BitRate.bytes]
  simp only [dec, enc, Tlv.dec_enc _ _ hw, ofTlv_toTlv p h]
  rfl

theorem enc_ne (p : FlowParam) : enc p ≠ [] := by simp [enc, Tlv.enc]

/-- A parameter is "unsupported" by the receiver when its identifier is not one of 01H to 07H;
such a parameter is discarded. -/
@[req "REQ-24501-9.11.4.12-004"]
def discardUnsupported (ps : List FlowParam) : List FlowParam :=
  ps.filter (fun p => match p with | unknown _ _ => false | _ => true)

/-- The parameter identifier used for the update of a parameters list. -/
def key (p : FlowParam) : UInt8 := p.toTlv.id

/-- Update of the previously provided parameters list: with E bit "replacement of all previously
provided parameters" the old parameters not provided again are deleted; with "extension" a
parameter that exists already is set to the new value. -/
@[req "REQ-24501-9.11.4.12-002" "REQ-24501-9.11.4.12-003"]
def applyParams (replace : Bool) (old new : List FlowParam) : List FlowParam :=
  if replace then new else extendParams key old new

/-- "The UE shall not include the EPS bearer identity parameter in any mobile originated 5GSM
messages." -/
@[req "REQ-24501-9.11.4.12-013"]
def moAllowed (ps : List FlowParam) : Prop :=
  ∀ p ∈ ps, ∀ i, p ≠ epsBearerId i

/-- A request of 0 kbps for MFBR uplink. -/
def zeroMfbrUl : FlowParam → Bool
  | mfbrUl r => r.value == 0
  | _ => false

/-- A request of 0 kbps for MFBR downlink. -/
def zeroMfbrDl : FlowParam → Bool
  | mfbrDl r => r.value == 0
  | _ => false

/-- 0 kbps requested for both the maximum flow bit rate for uplink and for downlink. -/
def bothMfbrZero (ps : List FlowParam) : Bool := ps.any zeroMfbrUl && ps.any zeroMfbrDl

/-- "The sending entity shall not request 0 kbps for both the maximum flow bit rate for downlink
and the maximum flow bit rate for uplink at the same time." -/
@[req "REQ-24501-9.11.4.12-010"]
def senderOk (ps : List FlowParam) : Prop := bothMfbrZero ps = false

/-- "Any entity receiving a request for 0 kbps in both the maximum flow bit rate for downlink and
the maximum flow bit rate for uplink shall consider that as a syntactical error." -/
@[req "REQ-24501-9.11.4.12-011"]
def isSyntacticalError (ps : List FlowParam) : Bool := bothMfbrZero ps

/-- 5QI values that table 9.11.4.12.1 defines explicitly: standardized values (1 to 10, 65 to 67,
69 to 76, 79, 80, 82 to 90) and the operator-specific range 128 to 254. -/
def fiveQiDefined (v : Nat) : Bool :=
  (1 ≤ v && v ≤ 10) || (65 ≤ v && v ≤ 67) || (69 ≤ v && v ≤ 76) || v == 79 || v == 80 ||
    (82 ≤ v && v ≤ 90) || (128 ≤ v && v ≤ 254)

/-- "The network shall consider all other values not explicitly defined in this version of the
protocol as unsupported." -/
@[req "REQ-24501-9.11.4.12-005"]
def networkUnsupported5Qi (v : Nat) : Bool := !fiveQiDefined v

/-- True iff the parameters list includes a GFBR uplink, a GFBR downlink, a MFBR uplink and a MFBR
downlink parameter (the QoS flow is then a GBR QoS flow; otherwise it is a non-GBR QoS flow). -/
def isGbrFlow (ps : List FlowParam) : Bool :=
  ps.any (fun | gfbrUl _ => true | _ => false) && ps.any (fun | gfbrDl _ => true | _ => false) &&
  ps.any (fun | mfbrUl _ => true | _ => false) && ps.any (fun | mfbrDl _ => true | _ => false)

/-- The 5QI of a QoS flow as used by the UE: the value for internal operations and the value kept
for NAS signalling. -/
structure FiveQiUse where
  internal : UInt8
  signalling : UInt8
  deriving Repr, DecidableEq

/-- "If the UE receives a 5QI value (excluding the reserved 5QI values) that it does not
understand, the UE shall choose a 5QI value from the set of 5QI values defined in this version of
the protocol and associated with GBR QoS flows, if the QoS flow includes a GFBR uplink parameter, a
GFBR downlink parameter, a MFBR uplink parameter and a MFBR downlink parameter; and non-GBR QoS
flows, if the QoS flow does not include any one of [them]." The sets of 5QI values defined in this
version (TS 23.501) and associated with GBR and with non-GBR QoS flows are parameters (`gbr`,
`nonGbr`); a value is understood iff it belongs to one of them. The choice among the candidates
(the first) is an implementation matter. Reserved values (0 and 255) are left as received.
"The UE shall use this chosen 5QI value for internal operations only. The UE shall use the
received 5QI value in subsequent NAS signalling procedures." Returns `none` if the applicable set
is empty. -/
@[req "REQ-24501-9.11.4.12-006" "REQ-24501-9.11.4.12-007" "REQ-24501-9.11.4.12-008"]
def resolve5Qi (gbr nonGbr : List UInt8) (ps : List FlowParam) (v : UInt8) : Option FiveQiUse :=
  if v = 0 ∨ v = 255 ∨ v ∈ gbr ∨ v ∈ nonGbr then some ⟨v, v⟩
  else ((if isGbrFlow ps then gbr else nonGbr).head?).map (fun c => ⟨c, v⟩)

theorem resolve5Qi_signalling (gbr nonGbr : List UInt8) (ps : List FlowParam) (v : UInt8)
    (u : FiveQiUse) (h : resolve5Qi gbr nonGbr ps v = some u) : u.signalling = v := by
  unfold resolve5Qi at h
  split at h
  · cases h; rfl
  · obtain ⟨c, _, hc⟩ := Option.map_eq_some_iff.mp h
    subst hc; rfl

theorem resolve5Qi_gbr (gbr nonGbr : List UInt8) (ps : List FlowParam) (v : UInt8)
    (u : FiveQiUse) (hv : ¬ (v = 0 ∨ v = 255 ∨ v ∈ gbr ∨ v ∈ nonGbr))
    (h : resolve5Qi gbr nonGbr ps v = some u) :
    u.internal ∈ (if isGbrFlow ps = true then gbr else nonGbr) := by
  unfold resolve5Qi at h
  rw [ite_eq_right hv] at h
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
  subst he
  exact List.mem_of_mem_head? hc

end FlowParam

/-- The operation code (bits 8 to 6 of octet 5); other values are reserved. -/
inductive FlowOp where
  | create | delete | modify
  deriving Repr, DecidableEq

namespace FlowOp

def bits : FlowOp → Nat
  | create => 1 | delete => 2 | modify => 3

def ofBits : Nat → Option FlowOp
  | 1 => some create | 2 => some delete | 3 => some modify | _ => none

theorem ofBits_bits (o : FlowOp) : ofBits o.bits = some o := by cases o <;> rfl

end FlowOp

/-- One QoS flow description. `qfi` are bits 6 to 1 of octet 4, `e` is the E bit (bit 7 of
octet 6); the number of parameters (bits 6 to 1 of octet 6) is the length of `params`. -/
structure QosFlowDescription where
  qfi : Fin 64
  op : FlowOp
  e : Bool
  params : List FlowParam
  deriving Repr, DecidableEq

namespace QosFlowDescription

def oct5 (op : FlowOp) : UInt8 := octet (32 * op.bits)
def oct6 (e : Bool) (n : Nat) : UInt8 := octet (64 * bn e + n)

theorem fld_oct5 (op : FlowOp) : fld (oct5 op) 5 3 = op.bits := by
  have : op.bits < 4 := by cases op <;> decide
  rw [oct5, fld_octet]; omega

theorem flag_oct6 (e : Bool) (n : Nat) (hn : n < 64) : flag (oct6 e n) 6 = e := by
  have := bn_le e
  rw [oct6, flag_octet_iff]; omega

theorem fld_oct6 (e : Bool) (n : Nat) (hn : n < 64) : fld (oct6 e n) 0 6 = n := by
  have := bn_le e
  rw [oct6, fld_octet]; omega

/-- At most 63 parameters, each well formed. -/
def wf (d : QosFlowDescription) : Prop := d.params.length ≤ 63 ∧ ∀ p ∈ d.params, p.wf

/-- "The network shall not set the QFI value to 0." -/
@[req "REQ-24501-9.11.4.12-001"]
def networkQfiOk (d : QosFlowDescription) : Prop := d.qfi.val ≠ 0

/-- Spare bits 8 and 7 of octet 4, bits 5 to 1 of octet 5 and bit 8 of octet 6 are zero. -/
def enc (d : QosFlowDescription) : Bytes :=
  octet d.qfi.val :: oct5 d.op :: oct6 d.e d.params.length :: encodeItems FlowParam.enc d.params

def dec : Bytes → Option (QosFlowDescription × Bytes)
  | b4 :: b5 :: b6 :: rest =>
    match FlowOp.ofBits (fld b5 5 3) with
    | none => none
    | some op =>
      match decodeN FlowParam.dec (fld b6 0 6) rest with
      | none => none
      | some (ps, r) => some (⟨fin' b4 0 6, op, flag b6 6, ps⟩, r)
  | _ => none

theorem dec_enc (d : QosFlowDescription) (rest : Bytes) (h : d.wf) :
    dec (enc d ++ rest) = some (d, rest) := by
  obtain ⟨qfi, op, e, ps⟩ := d
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have hn : ps.length < 64 := by omega
  simp only [enc, dec, List.cons_append, fld_oct5, FlowOp.ofBits_bits, fld_oct6 e _ hn,
    flag_oct6 e _ hn]
  rw [decodeN_encodeItems FlowParam.enc FlowParam.dec FlowParam.wf FlowParam.dec_enc ps rest h2]
  obtain ⟨q, hq⟩ := qfi
  simp only [fin', fld, toNat_octet_mod]
  congr 3
  apply Fin.ext
  simp only []
  omega

end QosFlowDescription

/-- The QoS flow descriptions IE: at least one description, value part of 3 to 65535 octets. -/
structure QosFlowDescriptions where
  descriptions : List QosFlowDescription
  deriving Repr, DecidableEq

namespace QosFlowDescriptions

def encode (q : QosFlowDescriptions) : Bytes := encodeItems QosFlowDescription.enc q.descriptions

def decode (b : Bytes) : Option QosFlowDescriptions :=
  (decodeAll QosFlowDescription.dec b).map (⟨·⟩)

def wf (q : QosFlowDescriptions) : Prop :=
  q.descriptions ≠ [] ∧ (∀ d ∈ q.descriptions, d.wf) ∧ q.encode.length < 65536

theorem decode_encode (q : QosFlowDescriptions) (h : q.wf) : decode (encode q) = some q := by
  obtain ⟨ds⟩ := q
  obtain ⟨_, h2, _⟩ := h
  have := decodeAll_encodeItems QosFlowDescription.enc QosFlowDescription.dec
    QosFlowDescription.wf (fun d _ => by simp [QosFlowDescription.enc])
    QosFlowDescription.dec_enc ds h2
  simp [decode, encode, this]

end QosFlowDescriptions

-- Create QoS flow 1 with 5QI 9 and GFBR uplink 1000 kbps (unit 1 kbps, value 0x03E8):
-- octet 4 = 0x01, octet 5 = 001 00000, octet 6 = E bit and two parameters,
-- 01 01 09, 02 03 01 03 E8.
#guard QosFlowDescription.enc
    ⟨1, .create, true, [.fiveQi 9, .gfbrUl ⟨1, 1000⟩]⟩ =
  [0x01, 0x20, 0x42, 0x01, 0x01, 0x09, 0x02, 0x03, 0x01, 0x03, 0xE8]
#guard QosFlowDescriptions.decode
    [0x01, 0x20, 0x42, 0x01, 0x01, 0x09, 0x02, 0x03, 0x01, 0x03, 0xE8] =
  some ⟨[⟨1, .create, true, [.fiveQi 9, .gfbrUl ⟨1, 1000⟩]⟩]⟩
-- Delete QoS flow 2: E bit 0, no parameters.
#guard QosFlowDescription.enc ⟨2, .delete, false, []⟩ = [0x02, 0x40, 0x00]
#guard FlowParam.isSyntacticalError [.mfbrUl ⟨1, 0⟩, .mfbrDl ⟨1, 0⟩] = true
#guard FlowParam.isSyntacticalError [.mfbrUl ⟨1, 0⟩, .mfbrDl ⟨1, 5⟩] = false
#guard FlowParam.networkUnsupported5Qi 11 = true
#guard FlowParam.networkUnsupported5Qi 9 = false
-- Unknown 5QI 11 on a GBR flow (all four bit rates) is replaced internally by the first known GBR
-- 5QI (1); the received value stays in signalling. A non-GBR flow uses the non-GBR set (9).
#guard FlowParam.resolve5Qi [1, 2] [9] [.gfbrUl ⟨1, 1⟩, .gfbrDl ⟨1, 1⟩, .mfbrUl ⟨1, 1⟩, .mfbrDl ⟨1, 1⟩] 11 =
  some ⟨1, 11⟩
#guard FlowParam.resolve5Qi [1, 2] [9] [.gfbrUl ⟨1, 1⟩] 11 = some ⟨9, 11⟩
#guard FlowParam.resolve5Qi [1, 2] [9] [] 2 = some ⟨2, 2⟩
#guard FlowParam.resolve5Qi [1, 2] [9] [] 0 = some ⟨0, 0⟩

end FiveGLean.TS24501.IE.Sm
