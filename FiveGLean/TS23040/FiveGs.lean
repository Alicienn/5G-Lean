/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Concat
import FiveGLean.TS23502.SmsTrigger
import FiveGLean.TS24501.MM.TransportNet

/-!
# SMS over NAS in the 5G system

The TPDUs of this specification travel through the NAS transport of TS 24.501: the UE puts
the SMS message in the payload container of UL NAS TRANSPORT (payload container type
"SMS"), the AMF forwards it to the SMSF, and in the downlink the SMSF's payload reaches the
UE in DL NAS TRANSPORT (procedures of TS 23.502 clause 4.13.3).

Between the TPDU and the NAS payload sit the CP and RP layers of TS 24.011, which are not
modelled: `RelayLayer` abstracts them as any lossless wrapping of bounded size. The
theorems below say that a TPDU comes out unchanged at the other end of the NAS message,
including its message body encoding (TS 24.501 clause 8 and TS 24.007).
-/

namespace FiveGLean.TS23040.FiveGs

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Mm2 FiveGLean.TS24501.Msg
open FiveGLean.TS24501.MM.Transport FiveGLean.TS24007

/-- The layers between the transfer layer and the NAS payload: CP-DATA and RP-DATA of
TS 24.011. All that is assumed is that unwrapping recovers what was wrapped, and that a
TPDU (at most 164 octets) still fits the payload container. -/
structure RelayLayer where
  wrap : Bytes → Bytes
  unwrap : Bytes → Option Bytes
  unwrap_wrap : ∀ b, unwrap (wrap b) = some b
  length_wrap : ∀ b, b.length ≤ 164 → (wrap b).length ≤ 65535

/-- A relay layer that adds nothing, showing that the assumptions can be met. -/
def RelayLayer.transparent : RelayLayer where
  wrap := id
  unwrap := some
  unwrap_wrap _ := rfl
  length_wrap b h := by simp only [id_eq]; omega

/-- The payload container contents for a TPDU. -/
def payload (R : RelayLayer) (t : Tpdu) : Bytes := R.wrap t.encode

theorem length_payload_le (R : RelayLayer) {t : Tpdu} (h : t.wf) :
    (payload R t).length ≤ 65535 :=
  R.length_wrap _ (Tpdu.length_encode_le h)

/-! ## Uplink: mobile originated -/

/-- The UL NAS TRANSPORT of payload container type "SMS" carrying a TPDU. -/
def uplink (R : RelayLayer) (t : Tpdu) : UlNasTransport :=
  { payloadType := .sms, payload := plainContainer (payload R t) }

/-- This is the message a UE builds for an SMS request. -/
theorem build_sms (e : UeBuildEnv) (R : RelayLayer) (t : Tpdu) :
    e.build (.sms (payload R t)) = some { msg := uplink R t } := rfl

/-- The AMF forwards it to the SMSF when it may (TS 24.501 clause 5.4.5.2.3). -/
theorem amf_forwards_to_smsf (cfg : AmfCfg) (c : AmfCtx) (R : RelayLayer) (t : Tpdu)
    (hb : c.t3447Block = false) (ha : c.smsfAddress = true) (hf : c.smsfForwardOk = true)
    (hs : c.satelliteNotAllowed = false) :
    (otherHandle cfg c (uplink R t)).disp = fwd .smsf (uplink R t) := by
  simp [otherHandle, uplink, hb, ha, hf, hs]

/-- The octets of the message body of a UL NAS TRANSPORT. -/
def uplinkBody (R : RelayLayer) (t : Tpdu) : Bytes :=
  Body.encode ulNasTransport (uplink R t).toView.toBody

/-- What the receiver does with a message body of type "SMS": decode the body, take the
payload container, remove the relay layers and decode the TPDU. -/
def receiveBody (s : MsgSpec) (R : RelayLayer) (dir : Direction) (car : Carrier) (bs : Bytes) :
    Option Tpdu :=
  match Body.decode s bs with
  | .error _ => none
  | .ok b =>
    match (View.ofBody s b).imp with
    | [.half n, _, .octets p] =>
      if PayloadContainerType.ofNibble n = some .sms then
        match PayloadContainer.decode .sms p with
        | some (.plain c) => (R.unwrap c.bytes).bind fun x => (Tpdu.decode dir car x).toOption
        | _ => none
      else none
    | _ => none

private theorem wellFormed_of_none {s : MsgSpec} (v : View s) (hd : s.disjointB = true)
    (hl : v.opt.length = s.knownShapes.length) (hn : ∀ x ∈ v.opt, x = none) : v.WellFormed := by
  refine ⟨s.disjointB_sound hd, hl, fun p hp x hx => ?_⟩
  have := hn p.2 (List.of_mem_zip hp).2
  rw [this] at hx
  cases hx

private theorem receiveBody_view {s : MsgSpec} (R : RelayLayer) (v : View s) (t : Tpdu)
    (h : t.wf) (hd : s.disjointB = true) (hl : v.opt.length = s.knownShapes.length)
    (hn : ∀ x ∈ v.opt, x = none) (hs : s.impShapes = [.v1, .v1, .lve])
    (hv : v.imp = [.half PayloadContainerType.sms.toNibble, .half 0, .octets (payload R t)]) :
    receiveBody s R t.context.1 t.context.2 (Body.encode s v.toBody) = some t := by
  have hw := wellFormed_of_none v hd hl hn
  have himp : ImpMatches s.impShapes v.imp := by
    rw [hs, hv]
    exact .v1 _ (.v1 _ (.lve (length_payload_le R h) .nil))
  have hdec : PayloadContainer.decode .sms (payload R t) = some (.plain ⟨payload R t⟩) := by
    simp [PayloadContainer.decode, Opaque.decode, length_payload_le R h]
  unfold receiveBody
  rw [Body.decode_encode s _ (v.toBody_wellFormed hw himp)]
  simp only [View.ofBody_toBody v hw, hv, PayloadContainerType.ofNibble_toNibble, ite_true, hdec]
  simp only [payload, R.unwrap_wrap, Option.bind_some, Tpdu.decode_encode h, Except.toOption]

/-- Every well-formed TPDU sent in UL NAS TRANSPORT is recovered from the message body by
the receiver, whatever the lossless relay layer. -/
theorem smsf_receives (R : RelayLayer) {t : Tpdu} (h : t.wf) :
    receiveBody ulNasTransport R t.context.1 t.context.2 (uplinkBody R t) = some t := by
  apply receiveBody_view R _ t h (by decide +kernel) rfl
  · intro x hx
    simp [UlNasTransport.toView, uplink] at hx
    exact hx
  · rfl
  · rfl

/-- The segments of a long message, sent as separate NAS messages, are all recovered. -/
theorem smsf_receives_all (R : RelayLayer) {ts : List Tpdu} (h : ∀ t ∈ ts, t.wf) :
    ts.map (fun t => receiveBody ulNasTransport R t.context.1 t.context.2 (uplinkBody R t)) =
      ts.map some :=
  List.map_congr_left fun t ht => smsf_receives R (h t ht)

/-! ## Downlink: mobile terminated -/

/-- The DL NAS TRANSPORT that the AMF builds for the SMSF's payload. -/
def downlink (R : RelayLayer) (t : Tpdu) : DlNasTransport := DlEnv.buildSms (payload R t)

/-- The UE hands the payload of that message to its SMS stack. -/
theorem ue_passes_to_sms (cfg : UeCfg) (f : DlFacts) (u : FiveGLean.TS24501.MM.UeMm)
    (R : RelayLayer) (t : Tpdu) :
    (Ue.single cfg f u (downlink R t)).2 = [.toSms (payload R t)] := rfl

/-- The octets of the message body of a DL NAS TRANSPORT. -/
def downlinkBody (R : RelayLayer) (t : Tpdu) : Bytes :=
  Body.encode dlNasTransport (downlink R t).toView.toBody

/-- Every well-formed TPDU sent in DL NAS TRANSPORT is recovered from the message body. -/
theorem ue_receives (R : RelayLayer) {t : Tpdu} (h : t.wf) :
    receiveBody dlNasTransport R t.context.1 t.context.2 (downlinkBody R t) = some t := by
  apply receiveBody_view R _ t h (by decide +kernel) rfl
  · intro x hx
    simp [DlNasTransport.toView, downlink, DlEnv.buildSms, DlEnv.plain] at hx
    exact hx
  · rfl
  · rfl

/-- The "last message" indication that the SMSF gives the AMF (TS 23.502 clause 4.13.3.6) is
set exactly when the SMS-DELIVER says that no more messages are waiting. -/
theorem lastMessageIndication_of_deliver (d : Deliver) :
    TS23502.Sms.lastMessageIndication (!d.moreMessages) = some true ↔
      d.moreMessages = false := by
  cases hd : d.moreMessages <;> simp [TS23502.Sms.lastMessageIndication]

end FiveGLean.TS23040.FiveGs
