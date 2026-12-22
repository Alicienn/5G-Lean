/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29281.Containers
import FiveGLean.TS29281.Messages
import FiveGLean.TS29281.N4

/-! # TS 29.281: containers, message tables and PFCP-driven forwarding tests -/

namespace FiveGLean.TS29281.N4Tests

open FiveGLean.Core

def upfIp : GtpuIpAddr := .v4 [10, 0, 1, 1]
def gnbIp : GtpuIpAddr := .v4 [10, 0, 0, 1]
def far : FiveGLean.TS29244.Forwarding.ForwardingParams := { destinationInterface := 0, outerHeaderTeid := some 0x100 }
def gnb : GtpuEntityState :=
  { localIp := gnbIp, role := .gnb, tunnels := [{ localTeid := 0x100, peerIp := upfIp, peerTeid := 7 }] }
def set5 : FiveGLean.TS38415.SetInfo := ⟨false, true, 5, 3, 1, 0, none⟩

-- PFCP outer header creation to delivery, through the byte codec
#guard ((gtpuEncapsulate far upfIp gnbIp [0x45, 0] [gtpuPduSetExt set5]).bind fun g =>
    (decodeGtpuPacket g.pkt.encode).map fun (p, _) =>
      (gtpuStep { gnb with supportedExtHeaders := [GtpuExtType.pduSetInfoNew] }
        { g with pkt := p }).2) ==
  some [.deliver 0x100 none [0x45, 0] [gtpuPduSetExt set5]]
#guard gtpuEncapsulate { destinationInterface := 0 } upfIp gnbIp [] == none

#guard GtpuMsgType.validIEs .errorIndication [.teidDataI 1, .peerAddress gnbIp]
#guard !GtpuMsgType.validIEs .errorIndication [.teidDataI 1]
#guard !GtpuMsgType.validIEs .endMarker [.recovery 0]
#guard GtpuMsgType.validIEs .endMarker [.privateExtension 1 [], .privateExtension 2 []]

end FiveGLean.TS29281.N4Tests
