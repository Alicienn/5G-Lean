/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Engine

/-!
# NRPPa transport (TS 38.413 clause 8.10)

The four NRPPa Transport procedures carry an NRPPa PDU between the NG-RAN node
and the LMF, through the AMF, identified by a Routing ID. The AMF keeps the
Routing IDs it knows and can reach (`NodeState.routes` for non-UE associated
signalling, `NodeState.ueRoutes` for a UE).
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Spec

/-- Reception of an NRPPa Transport message. The NG-RAN node hands the NRPPa
PDU to its NRPPa layer. The AMF ignores an uplink message with an unknown
Routing ID for the UE, or (non-UE associated) with an unknown or unreachable
Routing ID. -/
@[req "REQ-38413-8.10.4-001" "REQ-38413-8.10.4-002"]
def nrppaRx (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match m.find? idRoutingID, m.find? idNRPPaPDU with
  | some rid, some pdu =>
    let deliver := (st, effs [.nrppa rid pdu m.amfUeId m.ranUeId])
    match side, m.ep with
    | .gnb, .downlinkUEAssociatedNRPPaTransport => deliver
    | .gnb, .downlinkNonUEAssociatedNRPPaTransport => deliver
    | .amf, .uplinkUEAssociatedNRPPaTransport =>
      match m.amfUeId with
      | some a => if st.ueRoutes.contains (a, rid) then deliver
                  else (st, effs [.ignored m .unknownRouting])
      | none => (st, effs [.ignored m .logicalError])
    | .amf, .uplinkNonUEAssociatedNRPPaTransport =>
      if st.routes.contains rid then deliver else (st, effs [.ignored m .unknownRouting])
    | _, _ => (st, effs [.unexpected m])
  | _, _ => (st, effs [.ignored m .logicalError])

end FiveGLean.TS38413.Misc
