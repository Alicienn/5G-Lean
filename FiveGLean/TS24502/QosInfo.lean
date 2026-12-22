/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Codec

/-!
# TS 24.502 clause 9.3.1.1: the 5G_QOS_INFO Notify payload

The data of the payload starting at octet 5 (the Length field), with the Additional QoS
Information parameter list, the QoS characteristics and the bit rate units.
-/

namespace FiveGLean.TS24502

open FiveGLean.Spec FiveGLean.Core FiveGLean.Core.Bytes

/-- One parameter of the Additional QoS Information, kept as identifier and contents. -/
structure QosParam where
  id : UInt8
  contents : Bytes
  deriving DecidableEq, Repr

namespace QosParam

def Wf (p : QosParam) : Prop := p.contents.length < 256

def encode (p : QosParam) : Bytes := p.id :: octet p.contents.length :: p.contents

/-- The parameter identifiers specified by table 9.3.1.1-2 that a receiver acts on.
"Notification Control" (6) is ignored in this release. -/
@[req "REQ-24502-9.3.1.1-003"]
def supported (p : QosParam) : Bool :=
  decide (1 ≤ p.id.toNat ∧ p.id.toNat ≤ 8 ∧ p.id.toNat ≠ 6)

/-- Parameters with an unsupported identifier are discarded. -/
@[req "REQ-24502-9.3.1.1-001"]
def usable (ps : List QosParam) : List QosParam := ps.filter supported

theorem notification_control_ignored (c : Bytes) (ps : List QosParam) :
    usable (⟨6, c⟩ :: ps) = usable ps := by
  rfl

/-- Reads exactly `n` parameters. -/
def decodeList : Nat → Bytes → Option (List QosParam × Bytes)
  | 0, b => some ([], b)
  | n + 1, id :: len :: rest =>
    if len.toNat ≤ rest.length then
      (decodeList n (rest.drop len.toNat)).map fun (ps, r) =>
        (⟨id, rest.take len.toNat⟩ :: ps, r)
    else none
  | _ + 1, _ => none

theorem decodeList_encode (ps : List QosParam) (h : ∀ p ∈ ps, p.Wf) (rest : Bytes) :
    decodeList ps.length (ps.flatMap encode ++ rest) = some (ps, rest) := by
  induction ps with
  | nil => simp [decodeList]
  | cons p ps ih =>
    have hp : (octet p.contents.length).toNat = p.contents.length :=
      toNat_octet (h p (by simp))
    have := ih (fun q hq => h q (by simp [hq]))
    simp [encode, decodeList, hp, this]

end QosParam

/-- The 5G_QOS_INFO value. -/
structure QosInfo where
  pduSessionId : UInt8
  qfis : List (Fin 64)
  dscp : Option UInt8
  isDefault : Bool
  additional : Option (List QosParam)
  deriving DecidableEq, Repr

namespace QosInfo

/-- Octet x+1: DSCPI in bit 0, DCSI in bit 1, QoSI in bit 2 (numbering from 0). -/
def flags (dscp def_ add : Bool) : UInt8 :=
  octet (dscp.toNat + 2 * def_.toNat + 4 * add.toNat)

def additionalBytes : Option (List QosParam) → Bytes
  | none => []
  | some ps => octet ps.length :: ps.flatMap QosParam.encode

/-- Octets 6 onwards. -/
def body (q : QosInfo) : Bytes :=
  [q.pduSessionId, octet q.qfis.length] ++ q.qfis.map (fun f => octet f.val) ++
    flags q.dscp.isSome q.isDefault q.additional.isSome :: q.dscp.toList ++
    additionalBytes q.additional

def Wf (q : QosInfo) : Prop :=
  q.qfis.length < 64 ∧ (∀ ps ∈ q.additional, ps.length < 256 ∧ ∀ p ∈ ps, p.Wf) ∧
    q.body.length < 256

/-- Octet 5 (Length) followed by the body. -/
def encode (q : QosInfo) : Bytes := octet q.body.length :: q.body

def decodeAdditional (present : Bool) : Bytes → Option (Option (List QosParam))
  | [] => if present then none else some none
  | n :: rest =>
    if present then
      (QosParam.decodeList n.toNat rest).bind fun (ps, r) =>
        if r = [] then some (some ps) else none
    else none

def decodeTail (psi : UInt8) (qfis : List (Fin 64)) : Bytes → Option QosInfo
  | [] => none
  | f :: rest =>
    let hasDscp := bit f 1
    let dflt := bit f 2
    let add := bit f 3
    if hasDscp then
      match rest with
      | d :: rest' => (decodeAdditional add rest').map (⟨psi, qfis, some d, dflt, ·⟩)
      | [] => none
    else (decodeAdditional add rest).map (⟨psi, qfis, none, dflt, ·⟩)

def toQfi (b : UInt8) : Fin 64 := ⟨b.toNat % 64, Nat.mod_lt _ (by decide)⟩

def decodeBody : Bytes → Option QosInfo
  | psi :: n :: rest =>
    if n.toNat ≤ rest.length then
      decodeTail psi ((rest.take n.toNat).map toQfi) (rest.drop n.toNat)
    else none
  | _ => none

def decode : Bytes → Option QosInfo
  | len :: rest => if len.toNat = rest.length then decodeBody rest else none
  | [] => none

theorem map_toQfi (l : List (Fin 64)) : (l.map fun f => octet f.val).map toQfi = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : toQfi (octet a.val) = a := by
      apply Fin.ext
      simp only [toQfi, toNat_octet (show a.val < 256 by omega)]
      omega
    simp only [List.map_cons, this, ih]

theorem flags_bits (a b c : Bool) :
    bit (flags a b c) 1 = a ∧ bit (flags a b c) 2 = b ∧ bit (flags a b c) 3 = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem decodeAdditional_bytes (a : Option (List QosParam))
    (h : ∀ ps ∈ a, ps.length < 256 ∧ ∀ p ∈ ps, p.Wf) :
    decodeAdditional a.isSome (additionalBytes a) = some a := by
  cases a with
  | none => rfl
  | some ps =>
    obtain ⟨hl, hp⟩ := h ps rfl
    have h1 : (octet ps.length).toNat = ps.length := toNat_octet hl
    have h2 := QosParam.decodeList_encode ps hp []
    rw [List.append_nil] at h2
    simp [additionalBytes, decodeAdditional, h1, h2]

theorem decode_encode (q : QosInfo) (h : q.Wf) : decode q.encode = some q := by
  obtain ⟨hq, ha, hb⟩ := h
  have hlen : (octet q.body.length).toNat = q.body.length := toNat_octet hb
  have hn : (octet q.qfis.length).toNat = q.qfis.length := toNat_octet (by omega)
  obtain ⟨psi, qfis, dscp, d, add⟩ := q
  simp only [encode, decode, hlen, ite_true]
  have hf := flags_bits dscp.isSome d add.isSome
  have hA := decodeAdditional_bytes add ha
  simp only [body, List.append_assoc, List.cons_append, List.nil_append, decodeBody, hn]
  rw [ite_eq_left (by simp), List.take_left' (by simp), List.drop_left' (by simp), map_toQfi]
  cases dscp <;> simp only [Option.isSome_none, Option.isSome_some] at hf <;>
    simp [decodeTail, hf.1, hf.2.1, hf.2.2, hA]

/-- The payload as a Notify payload (status type 55501, SPI size 0). -/
def notify (q : QosInfo) : Notify := statusNotify .qosInfo q.encode

end QosInfo

/-! ## Bit rate units and QoS characteristics -/

/-- The bit rate, in bit/s, of one step of a unit code. Unit 0 means "value is not used";
codes above 25 are read as multiples of 256 Pbps. -/
@[req "REQ-24502-9.3.1.1-002"]
def bitRateUnit (u : UInt8) : Option Nat :=
  if u.toNat = 0 then none
  else
    let k := min u.toNat 25 - 1
    some (4 ^ (k % 5) * 1000 ^ (k / 5) * 1000)

theorem bitRateUnit_unknown (u : UInt8) (h : 25 ≤ u.toNat) :
    bitRateUnit u = some (256 * 1000 ^ 5) := by
  have h0 : u.toNat ≠ 0 := by omega
  have hm : min u.toNat 25 = 25 := by omega
  simp [bitRateUnit, h0, hm]

example : bitRateUnit 1 = some 1000 := by decide
example : bitRateUnit 6 = some 1000000 := by decide
example : bitRateUnit 0x11 = some 4000000000000 := by decide

/-- A guaranteed or maximum flow bit rate: unit octet and two value octets, in bit/s. -/
def bitRate : Bytes → Option Nat
  | [u, a, b] => (bitRateUnit u).map (· * beDecode [a, b])
  | _ => none

inductive ResourceType where
  | gbr | delayCriticalGbr | nonGbr
  deriving DecidableEq, Repr

/-- QoS characteristics contents. The averaging window is present for both GBR types and the
maximum data burst volume for delay critical GBR (AMB-2450201). -/
structure QosCharacteristics where
  resourceType : ResourceType
  priority : Fin 128
  packetDelayBudget : Fin 1024
  perScalar : Fin 10
  perExponent : Fin 10
  averagingWindow : Option (Fin 4096)
  maxDataBurstVolume : Option (Fin 4096)
  deriving DecidableEq, Repr

/-- Decode the QoS characteristics, rejecting spare values. -/
def decodeQosCharacteristics : Bytes → Option QosCharacteristics
  | rt :: pr :: d1 :: d2 :: s :: e :: rest =>
    let pdb := beDecode [d1, d2]
    if h : pr.toNat < 128 ∧ 0 < pr.toNat ∧ pdb < 1024 ∧ s.toNat < 10 ∧ e.toNat < 10 then
      let mk (t : ResourceType) (w v : Option (Fin 4096)) : QosCharacteristics :=
        ⟨t, ⟨pr.toNat, h.1⟩, ⟨pdb, h.2.2.1⟩, ⟨s.toNat, h.2.2.2.1⟩, ⟨e.toNat, h.2.2.2.2⟩, w, v⟩
      let num (a b : UInt8) : Option (Fin 4096) :=
        if h : beDecode [a, b] < 4096 then some ⟨_, h⟩ else none
      match rt.toNat, rest with
      | 0, [w1, w2] => (num w1 w2).map fun w => mk .gbr (some w) none
      | 1, [w1, w2, v1, v2] =>
        (num w1 w2).bind fun w => (num v1 v2).map fun v => mk .delayCriticalGbr (some w) (some v)
      | 2, [] => some (mk .nonGbr none none)
      | _, _ => none
    else none
  | _ => none

example : decodeQosCharacteristics [2, 9, 0, 200, 1, 6] =
    some ⟨.nonGbr, 9, 200, 1, 6, none, none⟩ := by decide

/-- The maximum packet loss rate, in tenths of percent (0 to 1000). -/
def lossRate : Bytes → Option Nat
  | [a, b] => if beDecode [a, b] ≤ 1000 then some (beDecode [a, b]) else none
  | _ => none

end FiveGLean.TS24502
