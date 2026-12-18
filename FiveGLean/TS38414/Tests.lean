/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38414.Model

/-!
# TS 38.414: tests of the NG-U transport checker
-/

namespace FiveGLean.TS38414.Tests

def gnb : IpAddr := .v4 [10, 0, 0, 1]
def gnb2 : IpAddr := .v4 [10, 0, 0, 2]
def upf : IpAddr := .v4 [10, 0, 1, 1]

def cfg : Config where
  dscpMap := fun t => if t.fiveQi == 1 then 46 else 0
  localAddrs := [gnb, gnb2]

def sess : Session := { ranAddrs := [gnb, gnb2], ranTeid := 0x1111, coreAddrs := [upf], coreTeid := 0x2222 }
def voice : Traffic := { fiveQi := 1 }

def ulPkt : Packet :=
  { srcIp := gnb, dstIp := upf, dscp := 46,
    gtpu := { teid := 0x2222, exts := [{ type := 133, content := [0, 0, 0, 1] }] } }

def dlPkt : Packet :=
  { srcIp := upf, dstIp := gnb2, dscp := 46, gtpu := { teid := 0x1111 } }

#guard checkCaps cfg == []
#guard checkPacket cfg .uplink sess voice ulPkt == []
#guard checkPacket cfg .downlink sess voice dlPkt == []
-- upstream to the wrong 5GC address, downstream to an address not signalled for the session
#guard checkPacket cfg .uplink sess voice { ulPkt with dstIp := .v4 [10, 0, 1, 9] } == [.wrongDestAddr]
#guard checkPacket cfg .downlink sess voice { dlPkt with dstIp := upf } == [.wrongDestAddr]
-- direction matters: an uplink packet is not valid downstream
#guard checkPacket cfg .downlink sess voice ulPkt == [.wrongDestAddr, .wrongTeid]
-- UDP and port
#guard checkPacket cfg .uplink sess voice { ulPkt with proto := 6 } == [.notUdp]
#guard checkPacket cfg .uplink sess voice { ulPkt with dstPort := 2153 } == [.wrongUdpPort 2153]
-- DSCP
#guard checkPacket cfg .uplink sess voice { ulPkt with dscp := 0 } == [.wrongDscp]
#guard checkPacket cfg .uplink sess voice { ulPkt with dscp := 70 } == [.dscpOutOfRange, .wrongDscp]
#guard checkPacket cfg .uplink sess { fiveQi := 9 } { ulPkt with dscp := 0 } == []
-- PDU Session Container carrying a 38.415 frame
#guard ulPkt.pduSessionFrame cfg == some [0, 0, 0, 1]
#guard dlPkt.pduSessionFrame cfg == none
-- capabilities
#guard checkCaps { cfg with caps := { ipv4 := false, ipv6 := false, fragmentation := false } } ==
  [.noIp, .noFragmentation]
#guard checkCaps { cfg with localAddrs := [.v4 [1, 2, 3]] } == [.noAddress]

-- Transport Layer Address
#guard TlAddr.decode (TlAddr.v4 [1, 2, 3, 4]).encode == some (.v4 [1, 2, 3, 4])
#guard (TlAddr.both [1, 2, 3, 4] (List.replicate 16 9)).encode.length == 20
#guard TlAddr.decode (TlAddr.both [1, 2, 3, 4] (List.replicate 16 9)).encode ==
  some (.both [1, 2, 3, 4] (List.replicate 16 9))
#guard TlAddr.decode [1, 2, 3] == none
#guard (TlAddr.both [1, 2, 3, 4] (List.replicate 16 9)).addrs.length == 2

-- fragmentation
#guard (fragment 4 0 [1, 2, 3, 4, 5, 6, 7, 8, 9]).map (fun f => (f.offset, f.more, f.data.length)) ==
  [(0, true, 4), (4, true, 4), (8, false, 1)]
#guard assemble (fragment 4 0 [1, 2, 3, 4, 5, 6, 7, 8, 9]) == [1, 2, 3, 4, 5, 6, 7, 8, 9]
#guard (fragment 100 0 [1, 2, 3]).length == 1

end FiveGLean.TS38414.Tests
