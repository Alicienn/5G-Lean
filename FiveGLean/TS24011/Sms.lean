/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.FiveGs
import FiveGLean.TS24011.Cp
import FiveGLean.TS24011.Rp

/-!
# Short messages through the real relay and CM layers

A TPDU of TS 23.040 travels as the user data of an RP message (RP-DATA, RP-ACK or RP-ERROR
according to how it is carried), inside a CP-DATA, inside the payload container of a 5GS
NAS TRANSPORT message. The receiver gets the TPDU, and how it was carried, from the octets
alone.
-/

namespace FiveGLean.TS24011.Sms

open FiveGLean.Core FiveGLean.TS24007 FiveGLean.TS23040 FiveGLean.TS23040.FiveGs
open FiveGLean.TS24501.Msg FiveGLean.TS24501.MM.Transport

/-- The values the sending relay layer chooses. -/
structure RelayParams where
  ti : TI
  reference : UInt8
  /-- Address of the service centre. -/
  serviceCentre : RpAddress
  /-- Cause of an RP-ERROR. -/
  cause : Fin 128
  deriving Repr, DecidableEq

def RelayParams.wf (p : RelayParams) : Prop := p.ti.value ≤ 6 ∧ p.serviceCentre.wf

/-- The RP message that carries a TPDU: the service centre is the destination from the
mobile and the originator towards it. -/
@[req "REQ-24011-8.2.5.3-001"]
def rpMessage (dir : RpDir) (p : RelayParams) (car : Carrier) (tpdu : Bytes) : RpMessage :=
  ⟨p.reference,
    match car with
    | .data =>
      match dir with
      | .msToNetwork => .data none (some p.serviceCentre) tpdu
      | .networkToMs => .data (some p.serviceCentre) none tpdu
    | .ack => .ack (some tpdu)
    | .error => .error p.cause none (some tpdu)⟩

/-- CP-DATA holding the RP message. -/
def wrap (dir : RpDir) (p : RelayParams) (car : Carrier) (tpdu : Bytes) : Bytes :=
  CpMessage.encode ⟨p.ti, .data (RpMessage.encode dir (rpMessage dir p car tpdu))⟩

/-- The TPDU of a received CP-DATA, with the kind of RP message that held it. -/
def unwrap (dir : RpDir) (bs : Bytes) : Option (Carrier × Bytes) :=
  match CpMessage.receive bs with
  | .message ⟨_, .data rpdu⟩ =>
    match RpMessage.receive dir rpdu with
    | .message ⟨_, .data _ _ t⟩ => some (.data, t)
    | .message ⟨_, .ack (some t)⟩ => some (.ack, t)
    | .message ⟨_, .error _ _ (some t)⟩ => some (.error, t)
    | _ => none
  | _ => none

theorem rpMessage_wf (dir : RpDir) {p : RelayParams} (hp : p.wf) (car : Carrier)
    {tpdu : Bytes} (ht : tpdu.length ≤ 164) : (rpMessage dir p car tpdu).wf dir := by
  have ht' : tpdu.length ≤ 232 := by omega
  have hsc : ∀ x ∈ some p.serviceCentre, x.wf := fun x hx => by cases hx; exact hp.2
  have hud : ∀ x ∈ some tpdu, x.length ≤ 232 := fun x hx => by cases hx; exact ht'
  cases car with
  | data =>
    cases dir with
    | msToNetwork => exact ⟨fun x hx => (by cases hx), hsc, ht'⟩
    | networkToMs => exact ⟨hsc, fun x hx => (by cases hx), ht'⟩
  | ack => exact hud
  | error => exact hud

private theorem length_address_le {a : Option RpAddress} (h : ∀ x ∈ a, x.wf) :
    (addressElement a).length ≤ 12 := by
  cases a with
  | none => simp [addressElement]
  | some a =>
    have : a.digits.length ≤ 20 := h a rfl
    simp only [addressElement, List.length_cons, length_semiEncode]
    omega

theorem length_rpMessage_le (dir : RpDir) {p : RelayParams} (hp : p.wf) (car : Carrier)
    {tpdu : Bytes} (ht : tpdu.length ≤ 164) :
    (RpMessage.encode dir (rpMessage dir p car tpdu)).length ≤ 248 := by
  have hsc : (addressElement (some p.serviceCentre)).length ≤ 12 :=
    length_address_le fun x hx => by cases hx; exact hp.2
  have hn : (addressElement none).length = 1 := rfl
  cases car <;> cases dir <;>
    simp [rpMessage, RpMessage.encode, RpMessage.bodyOctets, RpMessage.userDataTlv,
      RpMessage.causeElement] <;> omega

/-- What was wrapped is what is received, with its kind. -/
theorem unwrap_wrap (dir : RpDir) {p : RelayParams} (hp : p.wf) (car : Carrier)
    {tpdu : Bytes} (ht : tpdu.length ≤ 164) :
    unwrap dir (wrap dir p car tpdu) = some (car, tpdu) := by
  have hcp : CpMessage.wf ⟨p.ti, .data (RpMessage.encode dir (rpMessage dir p car tpdu))⟩ :=
    ⟨hp.1, length_rpMessage_le dir hp car ht⟩
  unfold unwrap wrap
  rw [CpMessage.receive_encode hcp]
  simp only [RpMessage.receive_encode (rpMessage_wf dir hp car ht)]
  cases car <;> cases dir <;> rfl

theorem length_wrap_le (dir : RpDir) {p : RelayParams} (hp : p.wf) (car : Carrier)
    {tpdu : Bytes} (ht : tpdu.length ≤ 164) : (wrap dir p car tpdu).length ≤ 251 :=
  CpMessage.length_encode_le ⟨hp.1, length_rpMessage_le dir hp car ht⟩

/-- The real layers meet the assumptions of the NAS theorems of TS 23.040. -/
def relayLayer (dir : RpDir) (p : RelayParams) (hp : p.wf) (car : Carrier) : RelayLayer where
  wrap := wrap dir p car
  unwrap bs := (unwrap dir bs).map (·.2)
  unwrap_wrap b hb := by rw [unwrap_wrap dir hp car hb]; rfl
  length_wrap b hb := Nat.le_trans (length_wrap_le dir hp car hb) (by omega)

/-- The direction of the RP message of a transfer direction of the SMS transfer layer. -/
def rpDir : TS23040.Direction → RpDir
  | .toSc => .msToNetwork
  | .toMs => .networkToMs

/-- The receiving side of the SMS stack: from the octets of the CP message to the TPDU. -/
def receive (dir : TS23040.Direction) (bs : Bytes) : Option Tpdu :=
  (unwrap (rpDir dir) bs).bind fun x => (Tpdu.decode dir x.1 x.2).toOption

/-- The CP message that carries a TPDU. -/
def send (p : RelayParams) (t : Tpdu) : Bytes :=
  wrap (rpDir t.context.1) p t.context.2 t.encode

/-- **End to end through TS 24.011**: the receiver gets the TPDU from the octets of the CP
message alone. -/
theorem receive_send {p : RelayParams} (hp : p.wf) {t : Tpdu} (h : t.wf) :
    receive t.context.1 (send p t) = some t := by
  unfold receive send
  rw [unwrap_wrap _ hp _ (Tpdu.length_encode_le h), Option.bind_some, Tpdu.decode_encode h]
  rfl

theorem length_send_le {p : RelayParams} (hp : p.wf) {t : Tpdu} (h : t.wf) :
    (send p t).length ≤ 65535 :=
  Nat.le_trans (length_wrap_le _ hp _ (Tpdu.length_encode_le h)) (by omega)

/-- **From the UE to the SMSF**: a TPDU put through RP, CP and UL NAS TRANSPORT is recovered
from the octets of the NAS message body. -/
theorem smsf_gets_tpdu {p : RelayParams} (hp : p.wf) {t : Tpdu} (h : t.wf)
    (hd : t.context.1 = .toSc) :
    (payloadOfBody ulNasTransport (uplinkBody (send p t))).bind (receive .toSc) = some t := by
  rw [payloadOfBody_uplink _ (length_send_le hp h), Option.bind_some, ← hd, receive_send hp h]

/-- **From the SMSF to the UE**, through DL NAS TRANSPORT. -/
theorem ue_gets_tpdu {p : RelayParams} (hp : p.wf) {t : Tpdu} (h : t.wf)
    (hd : t.context.1 = .toMs) :
    (payloadOfBody dlNasTransport (downlinkBody (send p t))).bind (receive .toMs) = some t := by
  rw [payloadOfBody_downlink _ (length_send_le hp h), Option.bind_some, ← hd,
    receive_send hp h]

end FiveGLean.TS24011.Sms
