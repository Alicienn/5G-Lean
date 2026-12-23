/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Address
import FiveGLean.TS23040.Time

/-!
# TS 23.040: the six SM-TL PDUs (clause 9.2.2)

SMS-DELIVER, SMS-SUBMIT, SMS-DELIVER-REPORT, SMS-SUBMIT-REPORT, SMS-STATUS-REPORT and
SMS-COMMAND with their octet layouts, the parameter indicator of clause 9.2.3.27 and a
round-trip theorem for each. Each TPDU fits in the 164 octets of an RP-User-Data.

The TP-Message-Type-Indicator has the same value in both directions, and the reports
exist in an RP-ACK and an RP-ERROR form, so a receiver needs the direction and the
relay-layer carrier to parse a TPDU (`Tpdu.decode`).
-/

namespace FiveGLean.TS23040

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## First octet -/

/-- The first octet: message type (bits 0, 1), bit 2, bits 3 and 4, then bits 5, 6, 7. -/
def firstOctet (mti : Fin 4) (b2 : Bool) (b34 : Fin 4) (b5 b6 b7 : Bool) : UInt8 :=
  UInt8.ofNat (mti.val + 4 * b2.toNat + 8 * b34.val + 32 * b5.toNat + 64 * b6.toNat
    + 128 * b7.toNat)

def mtiOf (b : UInt8) : Fin 4 := ⟨b.toNat % 4, Nat.mod_lt _ (by decide)⟩
def bit2 (b : UInt8) : Bool := b.toNat / 4 % 2 == 1
def bits34 (b : UInt8) : Fin 4 := ⟨b.toNat / 8 % 4, Nat.mod_lt _ (by decide)⟩
def bit3 (b : UInt8) : Bool := b.toNat / 8 % 2 == 1
def bit5 (b : UInt8) : Bool := b.toNat / 32 % 2 == 1
def bit6 (b : UInt8) : Bool := b.toNat / 64 % 2 == 1
def bit7 (b : UInt8) : Bool := b.toNat / 128 % 2 == 1

theorem fields_firstOctet (mti : Fin 4) (b2 : Bool) (b34 : Fin 4) (b5 b6 b7 : Bool) :
    mtiOf (firstOctet mti b2 b34 b5 b6 b7) = mti ∧ bit2 (firstOctet mti b2 b34 b5 b6 b7) = b2 ∧
      bits34 (firstOctet mti b2 b34 b5 b6 b7) = b34 ∧
      bit5 (firstOctet mti b2 b34 b5 b6 b7) = b5 ∧ bit6 (firstOctet mti b2 b34 b5 b6 b7) = b6 ∧
      bit7 (firstOctet mti b2 b34 b5 b6 b7) = b7 := by
  revert mti b2 b34 b5 b6 b7
  decide +kernel

theorem bit3_firstOctet (mti : Fin 4) (b2 b3 b5 b6 b7 : Bool) :
    bit3 (firstOctet mti b2 (if b3 then 1 else 0) b5 b6 b7) = b3 := by
  revert mti b2 b3 b5 b6 b7
  decide +kernel

/-! ## TP-User-Data -/

/-- TP-UDL and the TP-User-Data octets. -/
structure Ud where
  udl : Nat
  data : Bytes
  deriving DecidableEq, Repr

namespace Ud

/-- The number of data octets agrees with TP-UDL and the data coding scheme. -/
def wf (dcs : UInt8) (u : Ud) : Prop := u.udl < 256 ∧ u.data.length = udOctets dcs u.udl

instance (dcs : UInt8) (u : Ud) : Decidable (u.wf dcs) := by unfold wf; infer_instance

/-- A TP-UDL of zero means there is no TP-User-Data field. -/
@[req "REQ-23040-9.2.3.16-002"]
def empty : Ud := ⟨0, []⟩

theorem empty_wf (dcs : UInt8) : empty.wf dcs := by
  simp [wf, empty, udOctets, septetOctets]

def encode (u : Ud) : Bytes := UInt8.ofNat u.udl :: u.data

def decode (dcs : UInt8) : Decoder Ud := do
  let n ← Decoder.byte
  let data ← Decoder.take (udOctets dcs n.toNat)
  return ⟨n.toNat, data⟩

theorem decode_encode {dcs : UInt8} {u : Ud} (h : u.wf dcs) (rest : Bytes) :
    decode dcs (u.encode ++ rest) = .ok (u, rest) := by
  have hn : (UInt8.ofNat u.udl).toNat = u.udl := by
    rw [UInt8.toNat_ofNat']; have := h.1; omega
  unfold encode decode
  rw [List.cons_append, Decoder.bind_ok (Decoder.byte_cons _ _), hn,
    Decoder.bind_ok (Decoder.take_append_of_length h.2 rest)]
  rfl

end Ud

/-! ## Optional parameters and TP-Parameter-Indicator (clause 9.2.3.27) -/

/-- The optional TP-PID, TP-DCS and TP-User-Data of the reports. -/
structure Params where
  pid : Option UInt8 := none
  dcs : Option UInt8 := none
  ud : Option Ud := none
  deriving DecidableEq, Repr

namespace Params

/-- When TP-UDL is present without TP-DCS, the receiver assumes `0x00`, the GSM 7 bit
default alphabet. -/
@[req "REQ-23040-9.2.3.27-002"]
def effectiveDcs (p : Params) : UInt8 := p.dcs.getD 0

def isEmpty (p : Params) : Bool := p.pid.isNone && p.dcs.isNone && p.ud.isNone

/-- TP-PI: bit 0 TP-PID, bit 1 TP-DCS, bit 2 TP-UDL, bit 7 extension. -/
def pi (p : Params) : UInt8 :=
  UInt8.ofNat (p.pid.isSome.toNat + 2 * p.dcs.isSome.toNat + 4 * p.ud.isSome.toNat)

/-- The optional fields, in order. -/
def fields (p : Params) : Bytes :=
  p.pid.toList ++ p.dcs.toList ++ ((p.ud.map Ud.encode).getD [])

/-- Well formed: the user data agrees with the effective coding scheme. -/
def wf (p : Params) : Prop := ∀ u, p.ud = some u → u.wf p.effectiveDcs

/-- Follows the extension bit of the parameter indicator octets; the flag says whether a
reserved bit was set in one of them. -/
@[req "REQ-23040-9.2.3.27-001" "REQ-23040-9.2.3.27-003"]
def parsePi (first : UInt8) (reserved : Bool) : Bytes → Option (Bool × Bytes)
  | [] => if first.toNat < 128 then some (reserved, []) else none
  | b :: bs =>
    if first.toNat < 128 then some (reserved, b :: bs)
    else parsePi b (reserved || b.toNat % 128 != 0) bs

/-- Reads the parameter indicator: the three presence bits and the reserved-bit flag. -/
def decodePi : Decoder (UInt8 × Bool) := fun bs =>
  match bs with
  | [] => .error (.truncated 1 0)
  | b :: r =>
    match parsePi b (b.toNat / 8 % 16 != 0) r with
    | some (reserved, rest) => .ok ((b, reserved), rest)
    | none => .error (.truncated 1 0)

/-- Skips whatever follows the TP-User-Data when a reserved bit was set. -/
@[req "REQ-23040-9.2.3.27-004"]
def discardIfReserved (reserved : Bool) : Decoder Unit := fun bs =>
  .ok ((), if reserved then [] else bs)

/-- Reads the fields announced by the parameter indicator. -/
def decodeFields (pi : UInt8) : Decoder Params := do
  let pid ← if pi.toNat % 2 = 1 then (do let b ← Decoder.byte; return some b) else pure none
  let dcs ← if pi.toNat / 2 % 2 = 1 then (do let b ← Decoder.byte; return some b)
    else pure none
  let ud ← if pi.toNat / 4 % 2 = 1 then
      (do let u ← Ud.decode (dcs.getD 0); return some u)
    else pure none
  return ⟨pid, dcs, ud⟩

theorem pi_toNat (p : Params) :
    p.pi.toNat = p.pid.isSome.toNat + 2 * p.dcs.isSome.toNat + 4 * p.ud.isSome.toNat := by
  have h : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have := h p.pid.isSome
  have := h p.dcs.isSome
  have := h p.ud.isSome
  simp only [pi, UInt8.toNat_ofNat']
  omega

theorem decodePi_pi (p : Params) (rest : Bytes) :
    decodePi (p.pi :: rest) = .ok ((p.pi, false), rest) := by
  have h : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have h1 := h p.pid.isSome
  have h2 := h p.dcs.isSome
  have h3 := h p.ud.isSome
  have hlt : p.pi.toNat < 128 := by rw [pi_toNat]; omega
  have hr : (p.pi.toNat / 8 % 16 != 0) = false := by
    rw [pi_toNat]; simp; omega
  have : parsePi p.pi false rest = some (false, rest) := by
    cases rest <;> simp [parsePi, hlt]
  simp only [decodePi, hr, this]

theorem decodeFields_fields {p : Params} (h : p.wf) (rest : Bytes) :
    decodeFields p.pi (p.fields ++ rest) = .ok (p, rest) := by
  obtain ⟨pid, dcs, ud⟩ := p
  have hpi := pi_toNat ⟨pid, dcs, ud⟩
  dsimp only at hpi
  have hb : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have h1 := hb pid.isSome
  have h2 := hb dcs.isSome
  have h3 := hb ud.isSome
  have e1 : (Params.pi ⟨pid, dcs, ud⟩).toNat % 2 = pid.isSome.toNat := by rw [hpi]; omega
  have e2 : (Params.pi ⟨pid, dcs, ud⟩).toNat / 2 % 2 = dcs.isSome.toNat := by rw [hpi]; omega
  have e3 : (Params.pi ⟨pid, dcs, ud⟩).toNat / 4 % 2 = ud.isSome.toNat := by rw [hpi]; omega
  have hu : ∀ u, ud = some u → u.wf (dcs.getD 0) := h
  unfold decodeFields
  rw [e1, e2, e3]
  cases pid <;> cases dcs <;> cases ud <;>
    simp only [fields, Option.toList, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, Option.isSome_none, Option.isSome_some, Bool.toNat_false,
      Bool.toNat_true, List.nil_append, List.cons_append, List.append_nil] <;>
    simp only [Nat.zero_ne_one, ite_true, ite_false, pure_bind, bind_assoc] <;>
    repeat rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  all_goals first
    | rfl
    | (rw [Decoder.bind_ok (Ud.decode_encode (hu _ rfl) rest)]; rfl)

end Params

/-- Reads the whole TPDU, nothing left over. -/
def runTpdu {α : Type} (d : Decoder α) (bs : Bytes) : Except DecodeError α := d.runAll bs

theorem runTpdu_of_ok {α : Type} {d : Decoder α} {bs : Bytes} {a : α} (h : d bs = .ok (a, [])) :
    runTpdu d bs = .ok a := by
  unfold runTpdu Decoder.runAll
  rw [h]

/-! ## SMS-DELIVER (clause 9.2.2.1) -/

/-- SMS-DELIVER, from the service centre to the mobile. -/
structure Deliver where
  /-- TP-MMS: more messages are waiting. -/
  moreMessages : Bool
  /-- TP-LP: forwarded or spawned message. -/
  loopPrevention : Bool
  /-- TP-SRI. -/
  statusReportIndication : Bool
  udhi : Bool
  replyPath : Bool
  originator : Address
  pid : UInt8
  dcs : UInt8
  scts : Timestamp
  ud : Ud
  deriving DecidableEq, Repr

namespace Deliver

def wf (d : Deliver) : Prop := d.originator.wf ∧ d.ud.wf d.dcs ∧ d.ud.data.length ≤ 140

instance (d : Deliver) : Decidable d.wf := by unfold wf; infer_instance

/-- TP-MMS is the bit value `0` when more messages wait. -/
def first (d : Deliver) : UInt8 :=
  firstOctet 0 (!d.moreMessages) (if d.loopPrevention then 1 else 0)
    d.statusReportIndication d.udhi d.replyPath

def encode (d : Deliver) : Bytes :=
  d.first :: (d.originator.encode ++ (d.pid :: d.dcs :: (d.scts.encode ++ d.ud.encode)))

def parser : Decoder Deliver := do
  let fo ← Decoder.byte
  let oa ← Address.decode
  let pid ← Decoder.byte
  let dcs ← Decoder.byte
  let scts ← Timestamp.decode
  let ud ← Ud.decode dcs
  return ⟨!bit2 fo, bit3 fo, bit5 fo, bit6 fo, bit7 fo, oa, pid, dcs, scts, ud⟩

def decode (bs : Bytes) : Except DecodeError Deliver := runTpdu parser bs

theorem decode_encode {d : Deliver} (h : d.wf) : decode d.encode = .ok d := by
  obtain ⟨ha, hu, _⟩ := h
  obtain ⟨_, h2, _, h5, h6, h7⟩ := fields_firstOctet 0 (!d.moreMessages)
    (if d.loopPrevention then 1 else 0) d.statusReportIndication d.udhi d.replyPath
  have h3 := bit3_firstOctet 0 (!d.moreMessages) d.loopPrevention
    d.statusReportIndication d.udhi d.replyPath
  apply runTpdu_of_ok
  unfold encode parser
  rw [Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Address.decode_encode ha _),
    Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Timestamp.decode_encode _ _)]
  have := Ud.decode_encode hu []
  rw [List.append_nil] at this
  rw [Decoder.bind_ok this]
  simp only [first, h2, h3, h5, h6, h7, Bool.not_not, Decoder.pure_apply]

theorem length_encode_le {d : Deliver} (h : d.wf) : d.encode.length ≤ 164 := by
  have := Address.length_encode_le h.1
  have := h.2.2
  simp only [encode, List.length_cons, List.length_append, Timestamp.length_encode, Ud.encode]
  omega

end Deliver

/-! ## SMS-SUBMIT (clause 9.2.2.2) -/

/-- SMS-SUBMIT, from the mobile to the service centre. -/
structure Submit where
  /-- TP-RD: the SC shall reject a duplicate still held. -/
  rejectDuplicates : Bool
  /-- TP-SRR. -/
  statusReportRequest : Bool
  udhi : Bool
  replyPath : Bool
  /-- TP-MR. -/
  mr : UInt8
  destination : Address
  pid : UInt8
  dcs : UInt8
  /-- TP-VPF and TP-VP. -/
  validity : ValidityPeriod
  ud : Ud
  deriving DecidableEq, Repr

namespace Submit

def wf (s : Submit) : Prop :=
  s.destination.wf ∧ s.validity.wf ∧ s.ud.wf s.dcs ∧ s.ud.data.length ≤ 140

def first (s : Submit) : UInt8 :=
  firstOctet 1 s.rejectDuplicates ⟨s.validity.vpf, s.validity.vpf_lt⟩
    s.statusReportRequest s.udhi s.replyPath

def encode (s : Submit) : Bytes :=
  s.first :: s.mr :: (s.destination.encode ++
    (s.pid :: s.dcs :: (s.validity.octets ++ s.ud.encode)))

def parser : Decoder Submit := do
  let fo ← Decoder.byte
  let mr ← Decoder.byte
  let da ← Address.decode
  let pid ← Decoder.byte
  let dcs ← Decoder.byte
  let vp ← ValidityPeriod.decode (bits34 fo).val
  let ud ← Ud.decode dcs
  return ⟨bit2 fo, bit5 fo, bit6 fo, bit7 fo, mr, da, pid, dcs, vp, ud⟩

def decode (bs : Bytes) : Except DecodeError Submit := runTpdu parser bs

theorem decode_encode {s : Submit} (h : s.wf) : decode s.encode = .ok s := by
  obtain ⟨ha, hv, hu, _⟩ := h
  obtain ⟨_, h2, h34, h5, h6, h7⟩ := fields_firstOctet 1 s.rejectDuplicates
    ⟨s.validity.vpf, s.validity.vpf_lt⟩ s.statusReportRequest s.udhi s.replyPath
  apply runTpdu_of_ok
  unfold encode parser
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Address.decode_encode ha _),
    Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _)]
  have hb : (bits34 s.first).val = s.validity.vpf := by rw [first, h34]
  rw [hb, Decoder.bind_ok (ValidityPeriod.decode_octets hv _)]
  have := Ud.decode_encode hu []
  rw [List.append_nil] at this
  rw [Decoder.bind_ok this]
  simp only [first, h2, h5, h6, h7, Decoder.pure_apply]

theorem length_encode_le {s : Submit} (h : s.wf) : s.encode.length ≤ 164 := by
  have := Address.length_encode_le h.1
  have := h.2.2.2
  have hv : s.validity.octets.length ≤ 7 := by
    cases hc : s.validity with
    | absent => simp [ValidityPeriod.octets]
    | relative v => simp [ValidityPeriod.octets]
    | enhanced e =>
      have he : e.wf := by have := h.2.1; rwa [hc] at this
      simp [ValidityPeriod.octets, Enhanced.length_encode he]
    | absolute t => simp [ValidityPeriod.octets]
  simp only [encode, List.length_cons, List.length_append, Ud.encode]
  omega

end Submit

/-! ## Report first octet -/

/-- The first octet of a report: message type and TP-UDHI, all other bits zero. -/
@[req "REQ-23040-9.2.2.1-002" "REQ-23040-9.2.2.1-004" "REQ-23040-9.2.2.2-004"
  "REQ-23040-9.2.2.2-008"]
def reportFirst (mti : Fin 4) (udhi : Bool) : UInt8 := firstOctet mti false 0 false udhi false

/-- Whether one of the unused bits (7 and 5 to 2) of a report is set. -/
def unusedSet (b : UInt8) : Bool := b.toNat / 4 % 16 != 0 || b.toNat / 128 % 2 != 0

theorem unusedSet_reportFirst (mti : Fin 4) (udhi : Bool) :
    unusedSet (reportFirst mti udhi) = false ∧ bit6 (reportFirst mti udhi) = udhi := by
  revert mti udhi
  decide

/-- The TP-Failure-Cause "Unspecified error cause". -/
def unspecifiedCause : UInt8 := 0xFF

/-! ## SMS-DELIVER-REPORT (clause 9.2.2.1a) -/

/-- SMS-DELIVER-REPORT. `failure` is present in the RP-ERROR form and absent in the
RP-ACK form. -/
structure DeliverReport where
  failure : Option UInt8
  udhi : Bool
  params : Params
  deriving DecidableEq, Repr

namespace DeliverReport

/-- Longest TP-User-Data: 158 octets with a failure cause, 159 without. -/
def udLimit (error : Bool) : Nat := if error then 158 else 159

def wf (r : DeliverReport) : Prop :=
  r.params.wf ∧ ∀ u, r.params.ud = some u → u.data.length ≤ udLimit r.failure.isSome

def encode (r : DeliverReport) : Bytes :=
  reportFirst 0 r.udhi :: (r.failure.toList ++ (r.params.pi :: r.params.fields))

def tail (failure : Option UInt8) (udhi : Bool) : Decoder DeliverReport := do
  let (pi, reserved) ← Params.decodePi
  let p ← Params.decodeFields pi
  Params.discardIfReserved reserved
  return ⟨failure, udhi, p⟩

/-- Parser of the RP-ERROR form. If an unused bit of the first octet is set, the other
fields are not examined and the cause is "Unspecified error cause". -/
@[req "REQ-23040-9.2.2.1-003"]
def parserError : Decoder DeliverReport := do
  let fo ← Decoder.byte
  if unusedSet fo then
    Params.discardIfReserved true
    return ⟨some unspecifiedCause, false, {}⟩
  else
    let fcs ← Decoder.byte
    tail (some fcs) (bit6 fo)

/-- Parser of the RP-ACK form: unused bits of the first octet are ignored. -/
@[req "REQ-23040-9.2.2.1-005"]
def parserAck : Decoder DeliverReport := do
  let fo ← Decoder.byte
  tail none (bit6 fo)

def decode (error : Bool) (bs : Bytes) : Except DecodeError DeliverReport :=
  runTpdu (if error then parserError else parserAck) bs

theorem tail_fields {r : DeliverReport} (h : r.params.wf) :
    tail r.failure r.udhi (r.params.pi :: r.params.fields) = .ok (r, []) := by
  unfold tail
  rw [Decoder.bind_ok (Params.decodePi_pi _ _)]
  have := Params.decodeFields_fields h []
  rw [List.append_nil] at this
  simp only []
  rw [Decoder.bind_ok this]
  rfl

theorem decode_encode {r : DeliverReport} (h : r.wf) :
    decode r.failure.isSome r.encode = .ok r := by
  apply runTpdu_of_ok
  obtain ⟨hu, h6⟩ := unusedSet_reportFirst 0 r.udhi
  cases hf : r.failure with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, encode, hf, Option.toList,
      List.nil_append, parserAck]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _), h6, ← hf]
    exact tail_fields h.1
  | some c =>
    simp only [Option.isSome_some, ite_true, encode, hf, Option.toList, List.cons_append,
      List.nil_append, parserError]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
    simp only [hu, Bool.false_eq_true, ite_false]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _), h6, ← hf]
    exact tail_fields h.1

theorem length_encode_le {r : DeliverReport} (h : r.wf) : r.encode.length ≤ 164 := by
  have hb : r.params.pid.toList.length ≤ 1 ∧ r.params.dcs.toList.length ≤ 1 := by
    cases r.params.pid <;> cases r.params.dcs <;> simp
  have hu : ((r.params.ud.map Ud.encode).getD []).length
      ≤ 1 + udLimit r.failure.isSome := by
    cases hc : r.params.ud with
    | none => simp
    | some u =>
      have := h.2 u hc
      simp [Ud.encode]; omega
  have hf : r.failure.toList.length + udLimit r.failure.isSome ≤ 159 := by
    cases r.failure <;> simp [udLimit]
  simp only [encode, Params.fields, List.length_cons, List.length_append]
  omega

end DeliverReport

/-! ## SMS-SUBMIT-REPORT (clause 9.2.2.2a) -/

/-- SMS-SUBMIT-REPORT. It carries the time the service centre received the submission;
the same value later identifies the message in its status report. -/
structure SubmitReport where
  failure : Option UInt8
  udhi : Bool
  scts : Timestamp
  params : Params
  deriving DecidableEq, Repr

namespace SubmitReport

def udLimit (error : Bool) : Nat := if error then 151 else 152

def wf (r : SubmitReport) : Prop :=
  r.params.wf ∧ ∀ u, r.params.ud = some u → u.data.length ≤ udLimit r.failure.isSome

def encode (r : SubmitReport) : Bytes :=
  reportFirst 1 r.udhi :: (r.failure.toList ++
    (r.params.pi :: (r.scts.encode ++ r.params.fields)))

def tail (failure : Option UInt8) (udhi : Bool) : Decoder SubmitReport := do
  let (pi, reserved) ← Params.decodePi
  let scts ← Timestamp.decode
  let p ← Params.decodeFields pi
  Params.discardIfReserved reserved
  return ⟨failure, udhi, scts, p⟩

/-- RP-ERROR form: with an unused bit set the other fields are not examined. The time
stamp is then unknown, so no report value is produced besides the cause. -/
@[req "REQ-23040-9.2.2.2-005"]
def cause (bs : Bytes) : Option UInt8 :=
  match bs with
  | fo :: rest => if unusedSet fo then some unspecifiedCause else rest.head?
  | [] => none

def parserError : Decoder SubmitReport := do
  let fo ← Decoder.byte
  let fcs ← Decoder.byte
  tail (some fcs) (bit6 fo)

/-- RP-ACK form: unused bits are ignored. -/
@[req "REQ-23040-9.2.2.2-009"]
def parserAck : Decoder SubmitReport := do
  let fo ← Decoder.byte
  tail none (bit6 fo)

def decode (error : Bool) (bs : Bytes) : Except DecodeError SubmitReport :=
  runTpdu (if error then parserError else parserAck) bs

theorem tail_fields {r : SubmitReport} (h : r.params.wf) :
    tail r.failure r.udhi (r.params.pi :: (r.scts.encode ++ r.params.fields)) = .ok (r, []) := by
  unfold tail
  rw [Decoder.bind_ok (Params.decodePi_pi _ _)]
  simp only []
  rw [Decoder.bind_ok (Timestamp.decode_encode _ _)]
  have := Params.decodeFields_fields h []
  rw [List.append_nil] at this
  rw [Decoder.bind_ok this]
  rfl

theorem decode_encode {r : SubmitReport} (h : r.wf) :
    decode r.failure.isSome r.encode = .ok r := by
  apply runTpdu_of_ok
  obtain ⟨_, h6⟩ := unusedSet_reportFirst 1 r.udhi
  cases hf : r.failure with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, encode, hf, Option.toList,
      List.nil_append, parserAck]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _), h6, ← hf]
    exact tail_fields h.1
  | some c =>
    simp only [Option.isSome_some, ite_true, encode, hf, Option.toList, List.cons_append,
      List.nil_append, parserError]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _), h6,
      ← hf]
    exact tail_fields h.1

theorem length_encode_le {r : SubmitReport} (h : r.wf) : r.encode.length ≤ 164 := by
  have hb : r.params.pid.toList.length ≤ 1 ∧ r.params.dcs.toList.length ≤ 1 := by
    cases r.params.pid <;> cases r.params.dcs <;> simp
  have hu : ((r.params.ud.map Ud.encode).getD []).length
      ≤ 1 + udLimit r.failure.isSome := by
    cases hc : r.params.ud with
    | none => simp
    | some u =>
      have := h.2 u hc
      simp [Ud.encode]; omega
  have hf : r.failure.toList.length + udLimit r.failure.isSome ≤ 152 := by
    cases r.failure <;> simp [udLimit]
  simp only [encode, Params.fields, List.length_cons, List.length_append,
    Timestamp.length_encode]
  omega

end SubmitReport

/-! ## SMS-STATUS-REPORT (clause 9.2.2.3) -/

/-- SMS-STATUS-REPORT, from the service centre to the mobile. -/
structure StatusReport where
  moreMessages : Bool
  loopPrevention : Bool
  /-- TP-SRQ: the report relates to an SMS-COMMAND rather than an SMS-SUBMIT. -/
  aboutCommand : Bool
  udhi : Bool
  mr : UInt8
  recipient : Address
  scts : Timestamp
  discharge : Timestamp
  status : UInt8
  /-- TP-PI and what it announces; TP-PI is mandatory when a parameter follows. -/
  params : Params
  deriving DecidableEq, Repr

namespace StatusReport

def first (s : StatusReport) : UInt8 :=
  firstOctet 2 (!s.moreMessages) (if s.loopPrevention then 1 else 0) s.aboutCommand s.udhi false

/-- TP-PI and the fields, omitted altogether when no parameter is present. -/
def optional (p : Params) : Bytes := if p.isEmpty then [] else p.pi :: p.fields

def encode (s : StatusReport) : Bytes :=
  s.first :: s.mr :: (s.recipient.encode ++ (s.scts.encode ++
    (s.discharge.encode ++ (s.status :: optional s.params))))

/-- Well formed: the whole TPDU fits in 164 octets. -/
def wf (s : StatusReport) : Prop :=
  s.recipient.wf ∧ s.params.wf ∧ s.encode.length ≤ 164

def optionalParser : Decoder Params := fun bs =>
  match bs with
  | [] => .ok ({}, [])
  | _ =>
    (do
      let (pi, reserved) ← Params.decodePi
      let p ← Params.decodeFields pi
      Params.discardIfReserved reserved
      return p) bs

def parser : Decoder StatusReport := do
  let fo ← Decoder.byte
  let mr ← Decoder.byte
  let ra ← Address.decode
  let scts ← Timestamp.decode
  let dt ← Timestamp.decode
  let st ← Decoder.byte
  let p ← optionalParser
  return ⟨!bit2 fo, bit3 fo, bit5 fo, bit6 fo, mr, ra, scts, dt, st, p⟩

def decode (bs : Bytes) : Except DecodeError StatusReport := runTpdu parser bs

theorem optionalParser_optional {p : Params} (h : p.wf) :
    optionalParser (optional p) = .ok (p, []) := by
  unfold optional
  split
  · rename_i he
    obtain ⟨a, b, c⟩ := p
    simp only [Params.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    rfl
  · simp only [optionalParser]
    rw [Decoder.bind_ok (Params.decodePi_pi _ _)]
    have := Params.decodeFields_fields h []
    rw [List.append_nil] at this
    simp only []
    rw [Decoder.bind_ok this]
    rfl

theorem decode_encode {s : StatusReport} (h : s.wf) : decode s.encode = .ok s := by
  obtain ⟨ha, hp, _⟩ := h
  obtain ⟨_, h2, _, h5, h6, _⟩ := fields_firstOctet 2 (!s.moreMessages)
    (if s.loopPrevention then 1 else 0) s.aboutCommand s.udhi false
  have h3 := bit3_firstOctet 2 (!s.moreMessages) s.loopPrevention s.aboutCommand s.udhi false
  apply runTpdu_of_ok
  unfold encode parser
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Address.decode_encode ha _),
    Decoder.bind_ok (Timestamp.decode_encode _ _),
    Decoder.bind_ok (Timestamp.decode_encode _ _),
    Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (optionalParser_optional hp)]
  simp only [first, h2, h3, h5, h6, Bool.not_not, Decoder.pure_apply]

theorem length_encode_le {s : StatusReport} (h : s.wf) : s.encode.length ≤ 164 := h.2.2

end StatusReport

/-! ## SMS-COMMAND (clause 9.2.2.4) -/

/-! ## The TP-DA of an SMS-COMMAND -/

/-- A command that is not about a specific short message has a TP-DA of address length
zero, followed by a Type-of-Address of zero. -/
@[req "REQ-23040-9.2.2.4-002"]
def commandAddressOctets : Option Address → Bytes
  | none => [0, 0]
  | some a => a.encode

/-- With an address length of zero the Type-of-Address octet is ignored. -/
def decodeCommandAddress : Decoder (Option Address)
  | 0 :: _ :: r => .ok (none, r)
  | bs => (Address.decode >>= fun a => pure (some a)) bs

def commandAddressWf (d : Option Address) : Prop := ∀ a ∈ d, a.wf ∧ a.length ≠ 0

theorem decodeCommandAddress_octets {d : Option Address} (h : commandAddressWf d)
    (rest : Bytes) : decodeCommandAddress (commandAddressOctets d ++ rest) = .ok (d, rest) := by
  cases d with
  | none => rfl
  | some a =>
    obtain ⟨hw, hn⟩ := h a rfl
    have hl : UInt8.ofNat a.length ≠ 0 := by
      intro e
      have := congrArg UInt8.toNat e
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Address.length_lt_256 hw)] at this
      exact hn this
    have e : decodeCommandAddress (a.encode ++ rest)
        = (Address.decode >>= fun a => pure (some a)) (a.encode ++ rest) := by
      unfold decodeCommandAddress Address.encode
      split
      · rename_i heq
        exact absurd (List.cons.inj heq).1 hl
      · rfl
    simp only [commandAddressOctets, e]
    rw [Decoder.bind_ok (Address.decode_encode hw _)]
    rfl

theorem length_commandAddressOctets {d : Option Address} (h : commandAddressWf d) :
    (commandAddressOctets d).length ≤ 12 := by
  cases d with
  | none => simp [commandAddressOctets]
  | some a => exact Address.length_encode_le (h a rfl).1

/-- SMS-COMMAND, from the mobile to the service centre. -/
structure Command where
  statusReportRequest : Bool
  udhi : Bool
  mr : UInt8
  pid : UInt8
  /-- TP-CT. -/
  commandType : UInt8
  /-- TP-MN: the TP-MR of the message operated on. -/
  messageNumber : UInt8
  /-- TP-DA, `none` when the command is not about a specific message. -/
  destination : Option Address
  /-- TP-CD, at most the 156 octets that fit in an RP-User-Data. -/
  data : Bytes
  deriving DecidableEq, Repr

namespace Command

def wf (c : Command) : Prop :=
  commandAddressWf c.destination
    ∧ c.data.length ≤ 146 + (12 - (commandAddressOctets c.destination).length)

def first (c : Command) : UInt8 := firstOctet 2 false 0 c.statusReportRequest c.udhi false

/-- TP-CDL is followed by TP-CD only when it is not zero. -/
@[req "REQ-23040-9.2.3.20-001"]
def encode (c : Command) : Bytes :=
  c.first :: c.mr :: c.pid :: c.commandType :: c.messageNumber ::
    (commandAddressOctets c.destination ++ (UInt8.ofNat c.data.length :: c.data))

def parser : Decoder Command := do
  let fo ← Decoder.byte
  let mr ← Decoder.byte
  let pid ← Decoder.byte
  let ct ← Decoder.byte
  let mn ← Decoder.byte
  let da ← decodeCommandAddress
  let cdl ← Decoder.byte
  let cd ← Decoder.take cdl.toNat
  return ⟨bit5 fo, bit6 fo, mr, pid, ct, mn, da, cd⟩

def decode (bs : Bytes) : Except DecodeError Command := runTpdu parser bs

theorem decode_encode {c : Command} (h : c.wf) : decode c.encode = .ok c := by
  obtain ⟨ha, hd⟩ := h
  have hl : (UInt8.ofNat c.data.length).toNat = c.data.length := by
    rw [UInt8.toNat_ofNat']; omega
  obtain ⟨_, _, _, h5, h6, _⟩ := fields_firstOctet 2 false 0 c.statusReportRequest c.udhi false
  apply runTpdu_of_ok
  unfold encode parser
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _),
    Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (decodeCommandAddress_octets ha _),
    Decoder.bind_ok (Decoder.byte_cons _ _), hl]
  have := Decoder.take_append c.data []
  rw [List.append_nil] at this
  rw [Decoder.bind_ok this]
  simp only [first, h5, h6, Decoder.pure_apply]

/-- At most 156 octets of command data, and at least 146 are always available. -/
theorem length_encode_le {c : Command} (h : c.wf) : c.encode.length ≤ 164 := by
  have := length_commandAddressOctets h.1
  have := h.2
  simp only [encode, List.length_cons, List.length_append]
  omega

end Command

/-! ## Parsing with the context -/

/-- Any TPDU. -/
inductive Tpdu where
  | deliver (d : Deliver)
  | submit (s : Submit)
  | deliverReport (r : DeliverReport)
  | submitReport (r : SubmitReport)
  | statusReport (s : StatusReport)
  | command (c : Command)
  deriving Repr, DecidableEq

/-- Direction of transfer between the mobile and the service centre. -/
inductive Direction where
  | toMs
  | toSc
  deriving Repr, DecidableEq

/-- How the relay layer carries the TPDU. -/
inductive Carrier where
  | data
  | ack
  | error
  deriving Repr, DecidableEq

/-- The six message types by direction: a mobile reading a reserved TP-MTI in data
handles it as an SMS-DELIVER (the received octets are stored unchanged). -/
@[req "REQ-23040-9.2.3.1-001"]
def mtiHandled (mti : Fin 4) : Fin 4 := if mti = 3 then 0 else mti

namespace Tpdu

/-- Decodes a TPDU given its direction and carrier. -/
def decode (dir : Direction) (car : Carrier) (bs : Bytes) : Except DecodeError Tpdu :=
  match dir, car with
  | .toMs, .data =>
    match bs.head?.map fun b => mtiHandled (mtiOf b) with
    | some 0 => (Deliver.decode bs).map .deliver
    | some 2 => (StatusReport.decode bs).map .statusReport
    | _ => .error (.invalid "TP-MTI")
  | .toSc, .data =>
    match bs.head?.map mtiOf with
    | some 1 => (Submit.decode bs).map .submit
    | some 2 => (Command.decode bs).map .command
    | _ => .error (.invalid "TP-MTI")
  | .toSc, _ => (DeliverReport.decode (car == .error) bs).map .deliverReport
  | .toMs, _ => (SubmitReport.decode (car == .error) bs).map .submitReport

def encode : Tpdu → Bytes
  | .deliver d => d.encode
  | .submit s => s.encode
  | .deliverReport r => r.encode
  | .submitReport r => r.encode
  | .statusReport s => s.encode
  | .command c => c.encode

/-- Direction and carrier of a TPDU. -/
def context : Tpdu → Direction × Carrier
  | .deliver _ => (.toMs, .data)
  | .statusReport _ => (.toMs, .data)
  | .submit _ => (.toSc, .data)
  | .command _ => (.toSc, .data)
  | .deliverReport r => (.toSc, if r.failure.isSome then .error else .ack)
  | .submitReport r => (.toMs, if r.failure.isSome then .error else .ack)

def wf : Tpdu → Prop
  | .deliver d => d.wf
  | .submit s => s.wf
  | .deliverReport r => r.wf
  | .submitReport r => r.wf
  | .statusReport s => s.wf
  | .command c => c.wf

/-- Every well-formed TPDU decodes back from its octets in its context. -/
theorem decode_encode {t : Tpdu} (h : t.wf) :
    decode t.context.1 t.context.2 t.encode = .ok t := by
  cases t with
  | deliver d =>
    have e : d.encode.head?.map (fun b => mtiHandled (mtiOf b)) = some 0 := by
      have := (fields_firstOctet 0 (!d.moreMessages) (if d.loopPrevention then 1 else 0)
        d.statusReportIndication d.udhi d.replyPath).1
      simp [Deliver.encode, Deliver.first, this, mtiHandled]
    simp only [context, decode, encode, e, Deliver.decode_encode h, Except.map]
  | submit s =>
    have e : s.encode.head?.map mtiOf = some 1 := by
      simp [Submit.encode, Submit.first, (fields_firstOctet 1 s.rejectDuplicates
        ⟨s.validity.vpf, s.validity.vpf_lt⟩ s.statusReportRequest s.udhi s.replyPath).1]
    simp only [context, decode, encode, e, Submit.decode_encode h, Except.map]
  | statusReport s =>
    have e : s.encode.head?.map (fun b => mtiHandled (mtiOf b)) = some 2 := by
      have := (fields_firstOctet 2 (!s.moreMessages) (if s.loopPrevention then 1 else 0)
        s.aboutCommand s.udhi false).1
      simp [StatusReport.encode, StatusReport.first, this, mtiHandled]
    simp only [context, decode, encode, e, StatusReport.decode_encode h, Except.map]
  | command c =>
    have e : c.encode.head?.map mtiOf = some 2 := by
      simp [Command.encode, Command.first,
        (fields_firstOctet 2 false 0 c.statusReportRequest c.udhi false).1]
    simp only [context, decode, encode, e, Command.decode_encode h, Except.map]
  | deliverReport r =>
    have e : ((if r.failure.isSome then Carrier.error else .ack) == .error) = r.failure.isSome := by
      cases r.failure.isSome <;> rfl
    have := DeliverReport.decode_encode h
    simp only [context, encode]
    cases hf : r.failure.isSome <;>
      simp only [hf, Bool.false_eq_true, ite_false, ite_true, decode] at e this ⊢ <;>
      rw [e, this] <;> rfl
  | submitReport r =>
    have e : ((if r.failure.isSome then Carrier.error else .ack) == .error) = r.failure.isSome := by
      cases r.failure.isSome <;> rfl
    have := SubmitReport.decode_encode h
    simp only [context, encode]
    cases hf : r.failure.isSome <;>
      simp only [hf, Bool.false_eq_true, ite_false, ite_true, decode] at e this ⊢ <;>
      rw [e, this] <;> rfl

/-- Every well-formed TPDU fits in the 164 octets of an RP-User-Data. -/
theorem length_encode_le {t : Tpdu} (h : t.wf) : t.encode.length ≤ 164 := by
  cases t with
  | deliver d => exact Deliver.length_encode_le h
  | submit s => exact Submit.length_encode_le h
  | deliverReport r => exact DeliverReport.length_encode_le h
  | submitReport r => exact SubmitReport.length_encode_le h
  | statusReport s => exact StatusReport.length_encode_le h
  | command c => exact Command.length_encode_le h

end Tpdu

end FiveGLean.TS23040
