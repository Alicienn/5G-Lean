/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29281.Gtpu

/-!
# TS 29.281 clause 7: information elements per message

Tables 7.2.1-1, 7.2.2-1, 7.2.3-1, 7.3.1-1, 7.3.2.1-1 and 7.3.3-1 as data, a
validity check for the IE list of a message, and proofs that the messages built
by the protocol entity satisfy it. These tables contain no requirement
sentences, so they carry no requirement ids.
-/

namespace FiveGLean.TS29281

open FiveGLean.Core

/-- IE types a message must carry. -/
def GtpuMsgType.mandatoryIEs : GtpuMsgType → List Nat
  | .echoResponse => [GtpuIEType.recovery]
  | .supportedExtHeadersNotification => [GtpuIEType.extHeaderTypeList]
  | .errorIndication => [GtpuIEType.teidDataI, GtpuIEType.peerAddress]
  | .tunnelStatus => [GtpuIEType.tunnelStatusInfo]
  | .echoRequest | .endMarker | .gPdu => []

/-- IE types a message may carry in addition. A G-PDU carries none. -/
def GtpuMsgType.optionalIEs : GtpuMsgType → List Nat
  | .echoRequest | .echoResponse => [GtpuIEType.recoveryTimeStamp, GtpuIEType.privateExtension]
  | .errorIndication => [GtpuIEType.recoveryTimeStamp, GtpuIEType.privateExtension]
  | .endMarker | .tunnelStatus => [GtpuIEType.privateExtension]
  | .supportedExtHeadersNotification | .gPdu => []

/-- The IE list of a message: every mandatory type present, no type outside the
message table, ascending order, and only Private Extension repeated. -/
def GtpuMsgType.validIEs (m : GtpuMsgType) (ies : List GtpuIE) : Bool :=
  let ts := ies.map GtpuIE.ieType
  m.mandatoryIEs.all ts.contains &&
  ts.all (fun t => m.mandatoryIEs.contains t || m.optionalIEs.contains t) &&
  gtpuIEsSorted ies &&
  decide ((ts.filter (· != GtpuIEType.privateExtension)).Nodup)

theorem gtpuEchoResponseIEs_valid (ts : Nat) :
    GtpuMsgType.validIEs .echoResponse [.recovery 0] = true ∧
    GtpuMsgType.validIEs .echoResponse [.recovery 0, .recoveryTimeStamp ts []] = true := by
  constructor <;> rfl

theorem gtpuErrorIndicationIEs_valid (teid : Nat) (a : GtpuIpAddr) :
    GtpuMsgType.validIEs .errorIndication [.teidDataI teid, .peerAddress a] = true := by rfl

theorem gtpuSupportedExtIEs_valid (l : List Nat) :
    GtpuMsgType.validIEs .supportedExtHeadersNotification [.extHeaderTypeList l] = true := by rfl

theorem gtpuTunnelStatusIEs_valid (spoc : Bool) :
    GtpuMsgType.validIEs .tunnelStatus [.tunnelStatusInfo spoc []] = true := by rfl

/-- A G-PDU is valid only with no information element (clause 7.1). -/
theorem gtpuGPdu_validIEs_iff (ies : List GtpuIE) :
    GtpuMsgType.validIEs .gPdu ies = true ↔ ies = [] := by
  cases ies with
  | nil => simp [GtpuMsgType.validIEs, GtpuMsgType.mandatoryIEs, gtpuIEsSorted]
  | cons a l => simp [GtpuMsgType.validIEs, GtpuMsgType.mandatoryIEs, GtpuMsgType.optionalIEs]

end FiveGLean.TS29281
