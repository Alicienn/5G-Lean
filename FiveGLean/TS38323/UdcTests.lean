/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Structure
import FiveGLean.TS38323.UdcEntity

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
-- The block of the packet has the Z_SYNC_FLUSH tail removed and the decompressor puts it back
-- (5.14.1): with the stored DEFLATE the stream is the SDU plus the tail.
#guard Deflate.stored.compress [0, 0, 0, 0] [7, 8] == some [7, 8, 0, 0, 0xFF, 0xFF]
#guard (udcCompress Deflate.stored (UdcState.init { bufferSize := 4 }) [7, 8]).2.drop 1 == [7, 8]
#guard udcBlockOfFlushed [7, 0, 0, 0xFF, 0xFF] == [7]
#guard udcFlushedOfBlock [7] == [7, 0, 0, 0xFF, 0xFF]
-- The SDAP header stays in front of the UDC header (5.14.3).
#guard (udcCompressSdu Deflate.stored 1 (UdcState.init { bufferSize := 4 }) [0xAA, 7]).2 ==
  [0xAA, encodeUdcHeader (.compressed false (udcChecksum [0, 0, 0, 0])), 7]
-- UDC only on DRBs.
#guard udcAllowed (.drb true) && !udcAllowed (.mrb true) && !udcAllowed .srb

/-! ## Re-establishment with UDC and header compression (5.1.2) -/

private def hcOld : HeaderCompression := { compress := fun b => b.map (· + 1) }
private def hcNew : HeaderCompression := { compress := fun b => b.map (· + 2) }

private def udcQ (cont : Bool) (contRohc : Bool := false) : UdcTxParams :=
  { tx := { cfg := { kind := .drb true, snLength := .len12, drbContinueUDC := cont,
                     drbContinueROHC := contRohc, drbContinueEHCUL := contRohc } },
    hc := hcOld, hcReset := hcNew, udc := { bufferSize := 4 }, deflate := Deflate.stored }

private def udcSec : SecurityConfig := {}

/-- Plaintexts that went through the security functions, in order, over a run. -/
private def udcPlain (q : UdcTxParams) (is : List UdcTxInput) : List (List UInt8) :=
  (secUses ((udcTxMachine q udcSec).run (udcTxMachine q udcSec).init is).2).map (·.2.2)

private def udcIns : List UdcTxInput :=
  [.pdcp (.sdu { data := [5, 6] }), .pdcp (.reestablish udcSec)]

-- Without drb-ContinueROHC/EHC-UL, header compression is redone after the reset (ROHC/EHC with
-- the freshly reset protocol), before UDC: the retransmitted PDU carries the SDU compressed
-- with the new protocol (+2), not the one stored before (+1).
#guard udcPlain (udcQ false) udcIns ==
  [encodeUdcHeader (.compressed false (udcChecksum [0, 0, 0, 0])) :: [6, 7],
   encodeUdcHeader (.compressed false (udcChecksum [0, 0, 0, 0])) :: [7, 8]]
-- With drb-ContinueROHC and drb-ContinueEHC-UL the protocol is continued (no reset).
#guard (udcPlain (udcQ false true) udcIns).getLast? ==
  some (encodeUdcHeader (.compressed false (udcChecksum [0, 0, 0, 0])) :: [6, 7])
-- With drb-ContinueUDC an SDU compressed before keeps its UDC packet as it was.
#guard (udcPlain (udcQ true) udcIns).getLast? ==
  some (encodeUdcHeader (.compressed false (udcChecksum [0, 0, 0, 0])) :: [6, 7])
-- Whether an SDU "has been compressed before" is tracked: an SDU that UDC did not compress
-- (FU = 0) is compressed again with drb-ContinueUDC, with the new header compression.
#guard
  let q := { udcQ true with deflate := { Deflate.stored with compress := fun _ _ => none } }
  (udcPlain q udcIns).getLast? == some (encodeUdcHeader .uncompressed :: [7, 8])

/-! ## ROHC and EHC parameters, header layout -/

#guard (rohcChannels { maxCid := 15, profiles := [1, 2] }).map (·.dir) == [.downlink, .uplink]
#guard (rohcChannels { maxCid := 15, profiles := [1], uplinkOnly := true }).map (·.dir) == [.uplink]
#guard (rohcChannels { maxCid := 16, profiles := [] }).all (·.largeCids)
#guard (rohcChannels { maxCid := 15, profiles := [] }).all (!·.largeCids)
-- The reserved CID is never given to a compressed flow.
#guard flowCids 3 0 == [1, 2, 3]
-- The reserved CID must lie in the CID space.
#guard (RohcConfig.valid { maxCid := 3, profiles := [], reservedCid := 4 }) == false
#guard (HcConfig.valid (.drb true) { ehc := some { maxCidUl := 3, reservedCid := 4 } }) == false
#guard (flowCids 3 2).length == 3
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
  let m := dapsRxMachine dcfg dinit .downlink {} {}
  let s := (dapsRxHandle dcfg dinit .downlink {} ⟨⟨fun _ => none⟩, 0⟩ m.init (.input (.fromCell .target [0x80, 0]))).2.2
  s == [.discardPdu]

private def hcPlus (n : UInt8) : HeaderCompression :=
  { compress := fun b => b.map (· + n), decompress := fun b => b.map (· + n) }

private def dapsCtx : TCtx RxTimer := ⟨⟨fun _ => none⟩, 0⟩

-- The configuration event establishes the header compression protocol of the target cell with
-- its configuration (5.1.5): a PDU from the target cell is decompressed with it (+10), one from
-- the source cell with the source protocol (+1).
#guard
  let m := dapsRxMachine dcfg dinit .downlink (hcPlus 1) {}
  let s1 := (dapsRxHandle dcfg dinit .downlink (hcPlus 1) dapsCtx m.init
    (.input (.configureDaps {} (hcPlus 10)))).1
  let t := (dapsRxHandle dcfg dinit .downlink (hcPlus 1) dapsCtx s1
    (.input (.fromCell .target [0x80, 0, 1]))).2.2
  let u := (dapsRxHandle dcfg dinit .downlink (hcPlus 1) dapsCtx s1
    (.input (.fromCell .source [0x80, 0, 1]))).2.2
  t == [.deliver 0 [11]] && u == [.deliver 0 [2]] && s1.hcTarget.isSome
-- Releasing the target cell drops its protocol again.
#guard
  let m := dapsRxMachine dcfg dinit .downlink (hcPlus 1) {}
  let s1 := (dapsRxHandle dcfg dinit .downlink (hcPlus 1) dapsCtx m.init
    (.input (.configureDaps {} (hcPlus 10)))).1
  (dapsRxHandle dcfg dinit .downlink (hcPlus 1) dapsCtx s1 (.input (.releaseDaps false))).1.hcTarget.isNone

-- Transmitting side: the configuration event installs the target cell's header compression
-- protocol, used for the SDUs after uplink data switching (5.7.4).
private def dapsTx : TxParams :=
  { cfg := { kind := .drb true, snLength := .len12, routing := { daps := true } }, hc := hcPlus 1 }
#guard
  let m := txMachine dapsTx {}
  let os := (m.run m.init [.sdu { data := [5] }, .configureDaps {} (hcPlus 10), .ulDataSwitch,
    .sdu { data := [5] }]).2
  -- the first SDU with the source protocol, then protected again at the switch and the next SDU
  -- with the target protocol
  (secUses os).map (·.2.2) == [[6], [15], [15]]

/-! ## Multiple entry delay status reporting -/

private def e (c : Nat) (n : Nat) : TxEntry := { count := c, sdu := { data := List.replicate n 0 }, pdu := none }

private def assoc : DsrAssoc :=
  { delay := fun x i => x.count % 3 + 1 == i, nonDelay := fun x i => x.count % 3 + 1 == i && x.count == 5,
    reportNonDelay := false }

private def st5 : TxState := { txNext := 4, buf := [e 0 10, e 1 20, e 2 30, e 3 40] }

-- SDUs are counted for the smallest threshold they are associated with only.
#guard dsrVolumes assoc (.drb true) 3 st5 == [10 + 40, 20, 30]
#guard (dsrVolumes assoc (.drb true) 3 st5).sum == dataVolume st5
-- Data to be retransmitted counts for the first threshold, besides its own association.
#guard dsrVolumes { assoc with retx := fun x => x.count == 2 } (.drb true) 3 st5 == [10 + 30 + 40, 20, 30]
-- Retransmission counts for AM DRBs only.
#guard dsrVolumes { assoc with retx := fun x => x.count == 2 } (.drb false) 3 st5 == [10 + 40, 20, 30]
-- A retransmitted SDU also associated with threshold 1 is counted once there.
#guard dsrVolumes { assoc with retx := fun x => x.count == 0 } (.drb true) 3 st5 == [10 + 40, 20, 30]
-- Submitted PDUs are no longer volume.
#guard dsrVolumes assoc (.drb true) 3 { st5 with buf := [{ e 0 10 with submitted := true }, e 1 20] } == [0, 20, 0]

end FiveGLean.TS38323.Tests
