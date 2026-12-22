/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29281.Gtpu

/-! # TS 29.281: GTP-U codec and protocol entity tests -/

namespace FiveGLean.TS29281.Tests

open FiveGLean.Core

def gnbIp : GtpuIpAddr := .v4 [10, 0, 0, 1]
def upfIp : GtpuIpAddr := .v4 [10, 0, 1, 1]
def v6A : GtpuIpAddr := .v6 [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def mcastV4 : GtpuIpAddr := .v4 [232, 1, 1, 1]

-- Header codec round trips (minimal 8-byte and optional 12-byte)
def hdrMin : GtpuHeader := { msgType := 255, teid := 0x01020304 }
def hdrSeq : GtpuHeader := { msgType := 1, teid := 0, seqNum := some 0x1234 }
def hdrFull : GtpuHeader :=
  { msgType := 255, teid := 0xDEADBEEF, seqNum := some 7, nPduNum := some 9,
    nextExtHdr := some GtpuExtType.pduSessionContainer }
def hdrExtOnly : GtpuHeader :=
  { msgType := 255, teid := 42, nextExtHdr := some GtpuExtType.udpPort }

#guard hdrMin.encode.length == 8
#guard hdrSeq.encode.length == 12
#guard hdrExtOnly.encode.length == 12
#guard decodeGtpuHeader (hdrMin.encode ++ [0xAA]) == some (hdrMin, [0xAA])
#guard decodeGtpuHeader (hdrSeq.encode ++ [0xBB]) == some (hdrSeq, [0xBB])
#guard decodeGtpuHeader (hdrFull.encode ++ []) == some (hdrFull, [])
#guard decodeGtpuHeader (hdrExtOnly.encode ++ [1, 2]) == some (hdrExtOnly, [1, 2])
-- Version = 1, PT = 1, spare = 0, S = 1 -> 0b0011_0010 = 0x32 = 50
#guard hdrSeq.firstOctet == 0x32
-- Spare bit ignored on receive (0x32 XOR 0x08 = 0x3A)
#guard decodeGtpuHeader (Bytes.octet 0x3A :: hdrSeq.encode.tail) == some (hdrSeq, [])
-- Unused Sequence Number and N-PDU bytes ignored when only E flag is set
#guard decodeGtpuHeaderWithLength
  ([Bytes.octet 0x34, Bytes.octet 255] ++ Bytes.beEncode 2 4 ++
   Bytes.beEncode 4 42 ++ [0xFF, 0xFF, 0xEE, Bytes.octet GtpuExtType.udpPort]) ==
  some (hdrExtOnly, 4, [])
-- Message-type header validation
#guard hdrSeq.validForMsgType == true
#guard ({ hdrSeq with teid := 1 }).validForMsgType == false
#guard ({ hdrSeq with seqNum := none }).validForMsgType == false
#guard ({ msgType := 254, teid := 5, seqNum := none } : GtpuHeader).validForMsgType == true
#guard ({ msgType := 254, teid := 5, seqNum := some 1 } : GtpuHeader).validForMsgType == false
#guard gtpuValidLocalTeid 0 == false
#guard gtpuValidLocalTeid 1 == true
#guard gtpuAcceptPeerTeid 0 == true

-- Extension header comprehension and round trips
#guard gtpuExtComprehension GtpuExtType.longPdcpPduNumNew == .notRequiredForward
#guard gtpuExtComprehension GtpuExtType.udpPort == .notRequiredDiscard
#guard gtpuExtComprehension GtpuExtType.pduSessionContainer == .requiredEndpoint
#guard gtpuExtComprehension GtpuExtType.pdcpPduNum == .requiredAll
#guard gtpuExtBackwardsCompatible GtpuExtType.udpPort == true
#guard gtpuExtBackwardsCompatible GtpuExtType.pduSessionContainer == false
-- SGW exception on 0xC0
#guard gtpuHandleUnknownExt true true GtpuExtType.pdcpPduNum true == .forwardWhole
#guard gtpuHandleUnknownExt true false GtpuExtType.pdcpPduNum true == .sendSupportedExtAndDiscard

def extUdp : GtpuExtHeader := encodeUdpPortExt 12345
def extPsc : GtpuExtHeader := { extType := GtpuExtType.pduSessionContainer, content := [0x10, 0x05] }
def extLongPdcp : GtpuExtHeader := encodeLongPdcpPduNumExt 0x3ABCD
def extSci : GtpuExtHeader := encodeSciExt { standardised := false, value := 7 }

#guard decodeUdpPortExt extUdp == some 12345
#guard decodeLongPdcpPduNumExt extLongPdcp == some 0x3ABCD
#guard decodeSciExt extSci == some { standardised := false, value := 7 }
#guard validPdcpPduNumValue .eutranX2OrS1 (2 ^ 15 - 1) == true
#guard validPdcpPduNumValue .eutranX2OrS1 (2 ^ 15) == false
#guard validPdcpPduNumValue .ngranXnOrN3 (2 ^ 12 - 1) == true
#guard validPdcpPduNumValue .ngranXnOrN3 (2 ^ 12) == false
#guard (encodeExtChain [extPsc, extUdp]).2.length == 8
#guard decodeExtChain (encodeExtChain [extPsc, extUdp]).1
  ((encodeExtChain [extPsc, extUdp]).2 ++ [99]) == some ([extPsc, extUdp], [99])

-- Complete packet codec round trip
def fullPkt : GtpuPacket :=
  { header := { msgType := 255, teid := 0xCAFE, seqNum := some 100,
                nextExtHdr := some GtpuExtType.pduSessionContainer }
    exts := [extPsc, extUdp]
    payload := [0x45, 0x00, 0x00, 0x14] }

#guard fullPkt.wirePayloadLength == 4 + 8 + 4
#guard decodeGtpuPacket (fullPkt.encode ++ [0xFF]) == some (fullPkt, [0xFF])

-- Information element codec round trips
def ieRec : GtpuIE := .recovery 99
def ieTeid : GtpuIE := .teidDataI 0x11223344
def ieAddr4 : GtpuIE := .peerAddress gnbIp
def ieAddr6 : GtpuIE := .peerAddress v6A
def ieExts : GtpuIE := .extHeaderTypeList [GtpuExtType.pduSessionContainer, GtpuExtType.udpPort]
def ieTs : GtpuIE := .tunnelStatusInfo true []
def ieRts : GtpuIE := .recoveryTimeStamp 0x12345678 []
def iePriv : GtpuIE := .privateExtension 10415 [1, 2, 3]

#guard ieRec.encode == [Bytes.octet 14, 0]
#guard decodeGtpuIE ieRec.encode == some (.recovery 0, [])
#guard decodeGtpuIE (ieTeid.encode ++ [7]) == some (ieTeid, [7])
#guard decodeGtpuIE ieAddr4.encode == some (ieAddr4, [])
#guard decodeGtpuIE ieAddr6.encode == some (ieAddr6, [])
#guard decodeGtpuIE ieExts.encode == some (ieExts, [])
#guard decodeGtpuIE ieTs.encode == some (ieTs, [])
#guard decodeGtpuIE ieRts.encode == some (ieRts, [])
#guard decodeGtpuIE iePriv.encode == some (iePriv, [])
#guard decodeGtpuIEs (encodeGtpuIEs [ieTeid, ieAddr4, ieRts, iePriv]) ==
  some [ieTeid, ieAddr4, ieRts, iePriv]
#guard gtpuIEsSorted [ieRec, ieTeid, ieAddr4, ieExts, ieTs, ieRts, iePriv] == true
#guard gtpuIEsSorted [ieAddr4, ieTeid] == false
#guard gtpuNewIeBackwardsCompatible iePriv true == true
#guard gtpuNewIeBackwardsCompatible ieTeid true == false

-- Transport layer checks
#guard mcastV4.isMulticast == true
#guard gnbIp.isMulticast == false
#guard gtpuValidUdpChecksum { srcIp := v6A, dstIp := v6A, srcPort := 2152, dstPort := 2152,
                              udpChecksumZero := true, peerSupportsZeroChecksum := false } == false
#guard gtpuValidUdpChecksum { srcIp := v6A, dstIp := v6A, srcPort := 2152, dstPort := 2152,
                              udpChecksumZero := true, peerSupportsZeroChecksum := true } == true
#guard gtpuMinReassemblyBuffer 1500 40 8 12 == 1560
#guard gtpuValidDscp 46 46 == true
#guard gtpuValidDscp 46 64 == false

-- Protocol entity behaviour: Echo Request/Response
def tun : GtpuTunnelEndpoint := { localTeid := 0x100, peerIp := gnbIp, peerTeid := 0x200 }
def upfState : GtpuEntityState := { localIp := upfIp, role := .upf, tunnels := [tun] }

def echoReqPkt : GtpuTransportPacket :=
  { transport := { srcIp := gnbIp, dstIp := upfIp, srcPort := 54321, dstPort := gtpuPort }
    pkt := { header := { msgType := 1, teid := 0, seqNum := some 77 } } }

def echoRespOut : GtpuTransportPacket := gtpuBuildEchoResponse echoReqPkt

#guard echoRespOut.pkt.header.seqNum == some 77
#guard echoRespOut.pkt.header.teid == 0
#guard echoRespOut.transport.srcIp == upfIp
#guard echoRespOut.transport.dstIp == gnbIp
#guard echoRespOut.transport.srcPort == gtpuPort
#guard echoRespOut.transport.dstPort == 54321
#guard echoRespOut.pkt.payload == [Bytes.octet 14, 0]
-- Even with empty paths, Echo Request gets an Echo Response
#guard (gtpuHandleEchoRequest { localIp := upfIp } echoReqPkt).2 == [.send echoRespOut]

-- Unknown nonzero TEID triggers Error Indication; TEID = 0 discards silently
def badTeidPkt : GtpuTransportPacket :=
  { transport := { srcIp := gnbIp, dstIp := upfIp, srcPort := 50000, dstPort := gtpuPort }
    pkt := { header := { msgType := 255, teid := 0x9999 }, payload := [1, 2, 3] } }
def zeroTeidPkt : GtpuTransportPacket :=
  { badTeidPkt with pkt := { badTeidPkt.pkt with header := { msgType := 255, teid := 0 } } }

#guard (gtpuHandleGPdu upfState badTeidPkt).2 ==
  [.discard, .send (gtpuBuildErrorIndication upfIp badTeidPkt false 0)]
#guard (gtpuHandleGPdu upfState zeroTeidPkt).2 == [.discard]

-- Unknown comprehension-required extension header triggers SEHN
def unknownExtPkt : GtpuTransportPacket :=
  { transport := { srcIp := gnbIp, dstIp := upfIp, srcPort := 50000, dstPort := gtpuPort }
    pkt := { header := { msgType := 255, teid := 0x100, nextExtHdr := some 0xFE }
             exts := [{ extType := 0xFE, content := [0, 0] }]
             payload := [1, 2] } }

#guard (gtpuHandleGPdu upfState unknownExtPkt).2 ==
  [.send (gtpuBuildSupportedExtNotif unknownExtPkt.transport 0 upfState.supportedExtHeaders),
   .discard, .logError gnbIp 0xFE]

-- End Marker: unknown TEID ignored; N19 forbidden
def emBad : GtpuTransportPacket :=
  { transport := { srcIp := gnbIp, dstIp := upfIp, srcPort := gtpuPort, dstPort := gtpuPort }
    pkt := { header := { msgType := 254, teid := 0x777 } } }
#guard (gtpuHandleEndMarker upfState emBad).2 == [.ignore]
#guard gtpuBuildEndMarker upfIp { tun with isN19 := true } none == none
#guard gtpuShouldSendEndMarkerOnErabMod 1 1 gnbIp gnbIp == false
#guard gtpuShouldSendEndMarkerOnErabMod 1 2 gnbIp gnbIp == true

-- Tunnel Status: unsupported or unknown TEID ignored
def tsPkt : GtpuTransportPacket :=
  { transport := { srcIp := gnbIp, dstIp := upfIp, srcPort := gtpuPort, dstPort := gtpuPort }
    pkt := { header := { msgType := 253, teid := 0x100 }
             payload := encodeGtpuIEs [.tunnelStatusInfo true []] } }
#guard (gtpuHandleTunnelStatus { upfState with supportsTunnelStatus := false } tsPkt).2 == [.ignore]
#guard (gtpuHandleTunnelStatus upfState { tsPkt with pkt := { tsPkt.pkt with header := { msgType := 253, teid := 999 } } }).2 == [.ignore]

-- Reliable delivery: Echo Request, T3-RESPONSE retry, N3-REQUESTS failure, duplicate response
def sentPair := gtpuSendEchoRequest upfState gnbIp 1000 40000
#guard sentPair.1.pendingReqs.length == 1
#guard gtpuCanSendEcho false false false (some 100) 159 == false
#guard gtpuCanSendEcho false false false (some 100) 160 == true
#guard gtpuCanSendEcho true false false none 100 == false

#guard (gtpuSendEchoRequest sentPair.1 gnbIp 1059).2 == []
#guard (gtpuSendEchoRequest sentPair.1 gnbIp 1060).2.length == 1
#guard (gtpuSendEchoRequest upfState mcastV4 0).2 == []

-- A version other than 1 is rejected; a GTP' packet is discarded by the entity
#guard decodeGtpuHeader (Bytes.octet 0x52 :: hdrSeq.encode.tail) == none
#guard (gtpuStep upfState { echoReqPkt with pkt :=
  { header := { echoReqPkt.pkt.header with pt := false } } }).2 == [.discard]

-- Unknown TLV information elements are skipped, unknown TV ones reject the message
#guard decodeGtpuIEs ([Bytes.octet 200, 0, 2, 9, 9] ++ ieTeid.encode) == some [ieTeid]
#guard decodeGtpuIEs ([Bytes.octet 100, 0, 0] ++ ieTeid.encode) == none
#guard decodeGtpuIEs [Bytes.octet 200, 0, 9, 1] == none

-- Unknown required extension header on an Echo Request
#guard ((gtpuStep upfState { echoReqPkt with pkt :=
  { echoReqPkt.pkt with exts := [{ extType := 0xFE, content := [0, 0] }] } }).2.drop 1) ==
  [.discard, .logError gnbIp 0xFE]

-- No Echo Response and no Error Indication towards multicast
#guard (gtpuStep upfState { echoReqPkt with transport :=
  { echoReqPkt.transport with dstIp := mcastV4 } }).2 == [.discard]
#guard (gtpuStep upfState { badTeidPkt with transport :=
  { badTeidPkt.transport with dstIp := mcastV4 } }).2 == [.discard]
#guard gtpuBuildEndMarker upfIp { tun with isMulticast := true } none == none

-- An intermediate node drops an unknown class-01 header and keeps the others
#guard gtpuForwardExts [] [extPsc, extUdp] == [extPsc]
#guard gtpuForwardExts [GtpuExtType.udpPort] [extPsc, extUdp] == [extPsc, extUdp]

-- In-sequence reorder buffer
#guard gtpuReorderInSeq 10 [] 11 [11] == (10, [(11, [11])], [])
#guard gtpuReorderInSeq 10 [(11, [11])] 10 [10] == (12, [], [(10, [10]), (11, [11])])

-- Annex A and clause 13 peer interfaces
#guard gtpuSupportsPduSessionUpProtocol .n9 == true
#guard gtpuSupportsPduSessionUpProtocol .n3mb == true
#guard gtpuSupportsPduSessionUpProtocol .n19mb == true
#guard gtpuSupportsPduSessionUpProtocol .s1u == false
#guard gtpuInterPeerInterface .pgw .pgw == some .sgi
#guard gtpuInterPeerInterface .ggsn .ggsn == some .gi

end FiveGLean.TS29281.Tests
