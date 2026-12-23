/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24501.MM.State
import FiveGLean.TS24501.MM.Timers
import FiveGLean.TS24501.Msg.Views
import FiveGLean.TS24501.IE.Basic
import FiveGLean.TS24501.IE.Common2A
import FiveGLean.TS24501.IE.Mm2B
import FiveGLean.TS24501.IE.Mm2C
import FiveGLean.TS24501.IE.Mm2D

/-!
# TS 24.501 clause 5.4.5: NAS transport, shared types

Types shared by the UE-initiated (`TransportUe.lean`) and the network-initiated
NAS transport procedure. They describe the contents of the UL NAS TRANSPORT and
DL NAS TRANSPORT messages with the typed information elements of `IE/*.lean`:
payload container type and payload container (`PayloadContainerType`,
`PayloadContainer`), PDU session ID, old PDU session ID, request type, S-NSSAI,
DNN, MA PDU session information, additional information, 5GMM cause and back-off
timer value (a GPRS timer 3).

* `PduSessionInfo`: the "associated information" of a 5GSM payload (clause 5.4.5.1).
* `UlNasTransport`, `DlNasTransport`: the messages, with their conversion to the
  positional views of `Msg/Views.lean` (`toView`).
* `NotFwd`: the cases e) to l2) of clause 5.4.5.3.1, in which the AMF sends back a
  payload that it did not forward, with the 5GMM cause of clause 5.4.5.3.2.
* `PayloadEntry` conversion for "Multiple payloads" (`UlNasTransport.ofEntry`).
-/

namespace FiveGLean.TS24501.MM.Transport

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Mm2
  FiveGLean.TS24501.IE.Common2 FiveGLean.TS24501.Msg FiveGLean.TS24007

/-- Payload container type IE (9.11.3.40). -/
abbrev PayloadType := PayloadContainerType

/-- A 5GMM cause value (9.11.3.2). -/
abbrev MmCause := Cause5GMM

/-- Back-off timer value IE (GPRS timer 3, 9.11.2.5). -/
abbrev BackoffTimer := GprsTimer3

/-- The GPRS timer 3 (TS 24.008 clause 10.5.7.4a) for a number of seconds: the finest unit
(2 s, 30 s, 1 min, 10 min, 1 h, 10 h, 320 h) whose 5-bit value (at most 31) reaches the given
time, rounding the value up so that the timer is not shorter than `s`; longer times saturate at
31 times 320 hours. Octet: unit in bits 8 to 6, value in bits 5 to 1. -/
def timer3OfSeconds (s : Nat) : BackoffTimer :=
  let units : List (Nat × Nat) :=
    [(3, 2), (4, 30), (5, 60), (0, 600), (1, 3600), (2, 36000), (6, 1152000)]
  match units.find? (fun u => (s + u.2 - 1) / u.2 ≤ 31) with
  | some u => ⟨(u.1 * 32 + (s + u.2 - 1) / u.2).toUInt8⟩
  | none => ⟨(6 * 32 + 31).toUInt8⟩

/-- The time that a GPRS timer 3 value stands for, in seconds; `none` when the timer is
deactivated (unit 111) or the unit is reserved. -/
def timer3Seconds (t : BackoffTimer) : Option Nat :=
  let u := t.octet.toNat / 32
  let v := t.octet.toNat % 32
  match u with
  | 0 => some (v * 600) | 1 => some (v * 3600) | 2 => some (v * 36000)
  | 3 => some (v * 2) | 4 => some (v * 30) | 5 => some (v * 60) | 6 => some (v * 1152000)
  | _ => none

/-- Named 5GMM causes used by the NAS transport procedure. -/
def cause22 : MmCause := ⟨22⟩
def cause28 : MmCause := ⟨28⟩
def cause65 : MmCause := ⟨65⟩
def cause67 : MmCause := ⟨67⟩
def cause69 : MmCause := ⟨69⟩
def cause78 : MmCause := ⟨78⟩
def cause79 : MmCause := ⟨79⟩
def cause90 : MmCause := ⟨90⟩
def cause91 : MmCause := ⟨91⟩
def cause92 : MmCause := ⟨92⟩
def cause94 : MmCause := ⟨94⟩

/-- The DDX field of the Release assistance indication IE (9.11.3.46A). -/
inductive Ddx where
  | noInformation
  /-- No further uplink and no further downlink data transmission is expected. -/
  | noFurtherTransmission
  /-- Only a single downlink data transmission and no further uplink data transmission. -/
  | singleDownlink
  deriving Repr, DecidableEq

namespace Ddx
def toNibble : Ddx → Fin 16
  | noInformation => 0 | noFurtherTransmission => 1 | singleDownlink => 2
def ofNibble : Fin 16 → Option Ddx
  | 0 => some noInformation | 1 => some noFurtherTransmission | 2 => some singleDownlink
  | _ => none
theorem ofNibble_toNibble (d : Ddx) : ofNibble d.toNibble = some d := by cases d <;> rfl
end Ddx

/-- The information that goes along with a 5GSM payload (clause 5.4.5.2.2 case a):
PDU session ID, old PDU session ID, S-NSSAI (with the mapped S-NSSAI, a part of the
S-NSSAI value), DNN, request type, alternative S-NSSAI, MA PDU session information,
non-3GPP access path switching indication. -/
structure PduSessionInfo where
  psi : Option PduSessionIdentity2 := none
  oldPsi : Option PduSessionIdentity2 := none
  snssai : Option SNssai := none
  dnn : Option Dnn := none
  requestType : Option RequestType := none
  alternativeSnssai : Option SNssai := none
  maInfo : Option MaPduSessionInformation := none
  /-- The NAPS bit of the Non-3GPP access path switching indication IE (the IE is
  present when this is `some`). -/
  naps : Option Bool := none
  deriving Repr, DecidableEq

/-- The UL NAS TRANSPORT message (clause 8.2.10). -/
structure UlNasTransport where
  payloadType : PayloadType
  payload : PayloadContainer
  info : PduSessionInfo := {}
  /-- Additional information IE: routing information of the payload. -/
  additionalInfo : Option Bytes := none
  releaseAssistance : Option Ddx := none
  /-- Payload container information IE: the PRU bit. -/
  pru : Option Bool := none
  deriving Repr, DecidableEq

/-- The DL NAS TRANSPORT message (clause 8.2.11). -/
structure DlNasTransport where
  payloadType : PayloadType
  payload : PayloadContainer
  psi : Option PduSessionIdentity2 := none
  additionalInfo : Option Bytes := none
  cause : Option MmCause := none
  backoff : Option BackoffTimer := none
  deriving Repr, DecidableEq

/-- A payload container with plain contents. -/
def plainContainer (b : Bytes) : PayloadContainer := .plain ⟨b⟩

/-! ## Positional views -/

private def half (n : Fin 16) : IEVal := .half n
private def oct (b : Bytes) : IEVal := .octets b

/-- The optional IEs of a UL NAS TRANSPORT in the order of the table of clause 8.2.10. -/
def UlNasTransport.toView (m : UlNasTransport) : View ulNasTransport where
  imp := [.half m.payloadType.toNibble, .half 0, .octets m.payload.encode]
  opt := [
    m.info.psi.map (fun p => oct p.encode),
    m.info.oldPsi.map (fun p => oct p.encode),
    m.info.requestType.map (fun r => half r.toNibble),
    m.info.snssai.map (fun s => oct s.encode),
    m.info.dnn.map (fun d => oct d.encode),
    m.additionalInfo.map oct,
    m.info.maInfo.map (fun x => half x.toNibble),
    m.releaseAssistance.map (fun d => half d.toNibble),
    m.info.naps.map (fun b => oct [if b then 1 else 0]),
    m.info.alternativeSnssai.map (fun s => oct s.encode),
    m.pru.map (fun b => half (if b then 1 else 0))]

/-- The optional IEs of a DL NAS TRANSPORT in the order of the table of clause 8.2.11. -/
def DlNasTransport.toView (m : DlNasTransport) : View dlNasTransport where
  imp := [.half m.payloadType.toNibble, .half 0, .octets m.payload.encode]
  opt := [
    m.psi.map (fun p => oct p.encode),
    m.additionalInfo.map oct,
    m.cause.map (fun c => oct [c.value]),
    m.backoff.map (fun t => oct t.encode),
    none]

/-! ## Entries of "Multiple payloads" -/

/-- The payload container entry for a single payload: its type, the optional IEs
(IEIs of table 9.11.3.39.1) and the contents. -/
def UlNasTransport.toEntry (m : UlNasTransport) : PayloadEntry where
  type := m.payloadType
  optionals :=
    (m.info.psi.map fun p => (⟨0x12, p.encode⟩ : OptionalIe)).toList ++
    (m.additionalInfo.map fun a => (⟨0x24, a⟩ : OptionalIe)).toList ++
    (m.info.oldPsi.map fun p => (⟨0x59, p.encode⟩ : OptionalIe)).toList ++
    (m.info.requestType.map fun r => (⟨0x80, [r.toNibble.val.toUInt8]⟩ : OptionalIe)).toList ++
    (m.info.snssai.map fun s => (⟨0x22, s.encode⟩ : OptionalIe)).toList ++
    (m.info.dnn.map fun d => (⟨0x25, d.encode⟩ : OptionalIe)).toList ++
    (m.releaseAssistance.map fun d => (⟨0xF0, [d.toNibble.val.toUInt8]⟩ : OptionalIe)).toList ++
    (m.info.maInfo.map fun x => (⟨0xA0, [x.toNibble.val.toUInt8]⟩ : OptionalIe)).toList
  contents := m.payload.encode

private def optVal (es : List OptionalIe) (iei : UInt8) : Option Bytes :=
  (es.find? (·.iei == iei)).map (·.value)

private def nibbleOf (b : Bytes) : Option (Fin 16) :=
  match b with
  | [n] => if h : n.toNat < 16 then some ⟨n.toNat, h⟩ else none
  | _ => none

/-- The single UL NAS TRANSPORT that an AMF handles for an entry: "handle the content of
each payload container entry the same as the content of the Payload container IE and the
associated optional IEs" (clause 5.4.5.2.3 case k). Optional IEs with an unknown IEI are
ignored (`PayloadEntry.knownOptionals`). -/
@[req "REQ-24501-5.4.5.2.3-061"]
def UlNasTransport.ofEntry (e : PayloadEntry) : UlNasTransport :=
  let es := e.knownOptionals
  { payloadType := e.type
    payload := plainContainer e.contents
    info :=
      { psi := (optVal es 0x12).bind fun b => (PduSessionIdentity2.decode b)
        oldPsi := (optVal es 0x59).bind fun b => (PduSessionIdentity2.decode b)
        snssai := (optVal es 0x22).bind SNssai.decode
        dnn := (optVal es 0x25).bind Dnn.decode
        requestType := (optVal es 0x80).bind fun b => (nibbleOf b).map RequestType.ofNibble
        maInfo := (optVal es 0xA0).bind fun b => (nibbleOf b).bind MaPduSessionInformation.ofNibble }
    additionalInfo := optVal es 0x24
    releaseAssistance := (optVal es 0xF0).bind fun b => (nibbleOf b).bind Ddx.ofNibble }

/-! ## Payloads that were not forwarded (clause 5.4.5.3.1 cases e) to l2)) -/

/-- Which congestion control triggered case f) or l2). -/
inductive Congestion where
  | dnn | snssaiDnn | snssai | t3447
  deriving Repr, DecidableEq

/-- The reason why the AMF sends an uplink payload back to the UE. -/
inductive NotFwd where
  /-- e): routing failure; `dnnNotSupported` selects cause #91 instead of #90. -/
  | routing (dnnNotSupported : Bool)
  /-- f) and l2): congestion control. -/
  | congestion (c : Congestion)
  /-- h): the PLMN's maximum number of PDU sessions is reached. -/
  | maxPduSessions
  /-- h1): the maximum number of PDU sessions with user-plane resources is reached. -/
  | maxUpSessions
  /-- h2): ongoing network slice-specific authentication and authorization. -/
  | nssaa
  /-- h3): MA PDU session requested for a LADN DNN. -/
  | maLadn
  /-- h4): maximum number of UEs for the network slice reached. -/
  | maxUesSlice
  /-- h5): the UE is not allowed to request UAS services. -/
  | uasNotAllowed
  /-- h6): the UE does not support S-NSSAI location validity and is outside the NS-AoS. -/
  | outsideNsAoS
  /-- i): service area restrictions. -/
  | serviceArea
  /-- i1): satellite access not allowed at the present UE location. -/
  | satellite
  /-- l1): CIoT user data container not forwarded due to routing failure. -/
  | ciotRouting
  /-- m3): UPP-CMI container, user plane positioning not authorized. -/
  | uppNotAuthorized
  deriving Repr, DecidableEq

namespace NotFwd

/-- The 5GMM cause IE of the DL NAS TRANSPORT (clause 5.4.5.3.2). -/
@[req "REQ-24501-5.4.5.3.2-025" "REQ-24501-5.4.5.3.2-030" "REQ-24501-5.4.5.3.2-039"
  "REQ-24501-5.4.5.3.2-044" "REQ-24501-5.4.5.3.2-049" "REQ-24501-5.4.5.3.2-054"
  "REQ-24501-5.4.5.3.2-059" "REQ-24501-5.4.5.3.2-065" "REQ-24501-5.4.5.3.2-070"
  "REQ-24501-5.4.5.3.2-076" "REQ-24501-5.4.5.3.2-081" "REQ-24501-5.4.5.3.2-100"
  "REQ-24501-5.4.5.3.2-118"]
def cause : NotFwd → MmCause
  | routing true => cause91
  | routing false => cause90
  | congestion .dnn => cause22
  | congestion .t3447 => cause22
  | congestion .snssaiDnn => cause67
  | congestion .snssai => cause69
  | maxPduSessions => cause65
  | maxUpSessions => cause92
  | nssaa => cause90
  | maLadn => cause90
  | maxUesSlice => cause69
  | uasNotAllowed => cause79
  | outsideNsAoS => cause69
  | serviceArea => cause28
  | satellite => cause78
  | ciotRouting => cause90
  | uppNotAuthorized => cause94

end NotFwd

/-- The DL NAS TRANSPORT that returns an uplink payload (clause 5.4.5.3.2 cases e) to
l2)): same payload type and payload, the PDU session ID when there is one, the 5GMM
cause of the case, and the back-off timer when given. -/
def DlNasTransport.sendBack (n : NotFwd) (ul : UlNasTransport) (backoff : Option BackoffTimer) :
    DlNasTransport :=
  { payloadType := ul.payloadType, payload := ul.payload, psi := ul.info.psi,
    cause := some n.cause, backoff := backoff }

end FiveGLean.TS24501.MM.Transport
