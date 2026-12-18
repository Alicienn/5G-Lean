/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Structure

/-!
# TS 38.323 tests: UDC, header compression parameters, DAPS receive, delay status reporting

UDC vectors use the "stored" DEFLATE (`Deflate.stored`): the codec, the checksum, the buffer and
the reset behaviour are those of the specification, only the compressor is a stand-in.
-/

namespace FiveGLean.TS38323.Tests

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS38323

/-! ## UDC -/

-- Header octet: FU, FR and the 4-bit checksum (figure B.2.1-1 layout).
#guard encodeUdcHeader .uncompressed == 0x00
#guard encodeUdcHeader (.compressed false 5) == 0x94
#guard encodeUdcHeader (.compressed true 5) == 0xD4
#guard decodeUdcHeader 0xD4 == .compressed true 5
-- Buffer on configuration: zeros, then the dictionary at the end (5.14.2).
#guard udcInitBuffer { bufferSize := 4 } == [0, 0, 0, 0]
#guard udcInitBuffer { bufferSize := 4, dictionary := some [1, 2] } == [0, 0, 1, 2]
#guard udcInitBuffer { bufferSize := 2, dictionary := some [1, 2, 3] } == [2, 3]
-- Compress then decompress against two synchronised buffers.
#guard
  let c : UdcConfig := { bufferSize := 4 }
  let tx := UdcState.init c
  let r := udcCompress Deflate.stored tx [7, 8]
  let d := udcDecompress Deflate.stored (UdcState.init c) r.2
  d.2 == .sdu [7, 8] && d.1.buf == r.1.buf
-- A checksum error: the receiver's buffer differs from the transmitter's.
#guard
  let c : UdcConfig := { bufferSize := 4 }
  let r := udcCompress Deflate.stored { UdcState.init c with buf := [1, 2, 3, 4] } [7]
  (udcDecompress Deflate.stored (UdcState.init c) r.2).2 == .error
-- After a notification with FE = 1 the buffer is zeros and the first compressed packet
-- carries FR = 1, which resynchronises the receiver (5.14.7, 5.14.8, B.1).
#guard
  let c : UdcConfig := { bufferSize := 4 }
  let tx := (UdcState.init c).onFeedback true
  let r := udcCompress Deflate.stored tx [7]
  tx.buf == [0, 0, 0, 0] && tx.resetPending &&
    (UdcPacket.decode r.2).toOption.map (·.hdr) == some (.compressed true (udcChecksum tx.buf)) &&
    (udcDecompress Deflate.stored { UdcState.init c with buf := [9, 9, 9, 9] } r.2).2 == .sdu [7]
-- No notification: nothing changes.
#guard (UdcState.init { bufferSize := 4 }).onFeedback false == UdcState.init { bufferSize := 4 }
-- The SDAP header stays in front of the UDC header (5.14.3).
#guard (udcCompressSdu Deflate.stored 1 (UdcState.init { bufferSize := 4 }) [0xAA, 7]).2 ==
  [0xAA, encodeUdcHeader (.compressed false (udcChecksum [0, 0, 0, 0])), 7]
-- UDC only on DRBs.
#guard udcAllowed (.drb true) && !udcAllowed (.mrb true) && !udcAllowed .srb

/-! ## ROHC and EHC parameters, header layout -/

#guard (rohcChannels { maxCid := 15, profiles := [1, 2] }).map (·.dir) == [.downlink, .uplink]
#guard (rohcChannels { maxCid := 15, profiles := [1], uplinkOnly := true }).map (·.dir) == [.uplink]
#guard (rohcChannels { maxCid := 16, profiles := [] }).all (·.largeCids)
#guard (rohcChannels { maxCid := 15, profiles := [] }).all (!·.largeCids)
-- The reserved CID is never given to a compressed flow.
#guard flowCids 3 0 == [1, 2, 3]
#guard assignCid 3 0 [1, 2] == some 3
#guard assignCid 2 0 [1, 2] == none
#guard rohcFeedbackRef .downlink == .uplink
#guard rohcAllowed (.drb true) && rohcAllowed (.mrb false) && !rohcAllowed .srb
#guard ehcAllowed (.drb false) && !ehcAllowed (.slDrbUnicast false)
-- ROHC header after the EHC header, UDC header after the SDAP header.
#guard ({ sdap := [1], udc := [2], ehc := [3], rohc := [4] } : HeaderStack).layout [5] == [1, 2, 3, 4, 5]
-- Several 802.1Q TAGs are all compressed.
private def eth2 : EthHeader :=
  { dst := [1, 2, 3, 4, 5, 6], src := [7, 8, 9, 10, 11, 12],
    tags := [⟨0x8100, 1⟩, ⟨0x88A8, 2⟩], etherType := 0x0800 }
#guard eth2.encode.length == 22

/-! ## DAPS receive -/

private def dcfg : PdcpConfig := { kind := .drb true, snLength := .len12 }
private def dinit : InitialValues := {}

-- A PDU from the target cell is discarded until its configuration is established.
#guard
  let m := dapsRxMachine dcfg dinit .downlink {} {} {}
  let s := (dapsRxHandle dcfg dinit .downlink {} {} ⟨⟨fun _ => none⟩, 0⟩ m.init (.input (.fromCell .target [0x80, 0]))).2.2
  s == [.discardPdu]

/-! ## Multiple entry delay status reporting -/

private def e (c : Nat) (n : Nat) : TxEntry := { count := c, sdu := { data := List.replicate n 0 }, pdu := none }

private def assoc : DsrAssoc :=
  { delay := fun x i => x.count % 3 + 1 == i, nonDelay := fun x i => x.count % 3 + 1 == i && x.count == 5,
    reportNonDelay := false }

private def st5 : TxState := { txNext := 4, buf := [e 0 10, e 1 20, e 2 30, e 3 40] }

-- SDUs are counted for the smallest threshold they are associated with only.
#guard dsrVolumes assoc 3 st5 == [10 + 40, 20, 30]
#guard (dsrVolumes assoc 3 st5).sum == dataVolume st5
-- Data to be retransmitted counts for the first threshold.
#guard dsrVolumes { assoc with retx := fun x => x.count == 2 } 3 st5 == [10 + 30 + 40, 20, 0]
-- Submitted PDUs are no longer volume.
#guard dsrVolumes assoc 3 { st5 with buf := [{ e 0 10 with submitted := true }, e 1 20] } == [0, 20, 0]

end FiveGLean.TS38323.Tests
