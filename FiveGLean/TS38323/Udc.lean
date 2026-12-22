/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Pdu

/-!
# TS 38.323 clause 5.14 and annex B: uplink data compression (UDC)

In plain words: UDC squeezes the uplink packets of a DRB with DEFLATE, using
the most recent packets (a FIFO "compression buffer", optionally primed with
a pre-defined dictionary) as the history the compressor may point into. The
receiver keeps a mirror of that buffer. Each packet gets a one-octet UDC
header: one bit tells whether the packet was compressed (FU), one bit tells
that the buffer was just reset (FR), and four bits carry a checksum of the
buffer taken before the packet was added. If the checksum does not match,
the receiver sends a checksum error notification (UDC feedback with FE = 1)
and the sender resets its buffer to zeros and sets FR on its next compressed
packet.

DEFLATE itself (RFC 1951) is an abstract parameter (`Deflate`): TS 38.323
only says that it is used with the static Huffman strategy and byte-aligned
Z_SYNC_FLUSH blocks. Everything around it is executable: the header codec
(figure B.2.1-1), the checksum (B.2.2.3, with the worked example of B.2.3),
the compression buffer as a FIFO, the dictionary prefill (5.14.2, 5.14.6),
the buffer reset (5.14.7) and the notification (5.14.8).

Main theorems: `udcHeader_roundtrip` (header codec), `udc_roundtrip` (a
sound DEFLATE and two synchronised buffers give back the SDU and keep the
buffers synchronised) and `udc_resync` (after a reset, the first compressed
packet resynchronises an arbitrary receiver).
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Configuration -/

/-- UDC configuration given by upper layers (5.14.2, TS 38.331 `UplinkDataCompression`):
`bufferSize` is the size of the compression buffer in octets, `dictionary` the optional
pre-defined dictionary (5.14.6: one standard dictionary for SIP and SDP or one operator
defined dictionary). -/
structure UdcConfig where
  bufferSize : Nat
  dictionary : Option Bytes := none
  deriving Repr, DecidableEq, Inhabited

/-! ## Byte alignment (5.14.1) -/

/-- The four octets that DEFLATE's Z_SYNC_FLUSH appends and that UDC removes before
transmission (5.14.1). -/
def udcFlushTail : Bytes := [0x00, 0x00, 0xFF, 0xFF]

/-- UDC data block of a DEFLATE output flushed with Z_SYNC_FLUSH: the fixed last four octets are
removed (5.14.1: the UDC Data Block is byte aligned, the flush makes DEFLATE end on an octet
boundary and the tail is not transmitted). `udcCompress` puts exactly this into the packet. -/
@[req "REQ-38323-5.14.1-001"]
def udcBlockOfFlushed (flushed : Bytes) : Bytes :=
  if flushed.length ≥ 4 && flushed.drop (flushed.length - 4) == udcFlushTail
  then flushed.take (flushed.length - 4) else flushed

/-- What the decompressor feeds to inflate: the received block with the flush tail put back
(`udcDecompress`). -/
def udcFlushedOfBlock (block : Bytes) : Bytes := block ++ udcFlushTail

/-- Removing and restoring the flush tail is the identity on flushed DEFLATE output. -/
theorem udcFlushedOfBlock_blockOfFlushed (body : Bytes) :
    udcBlockOfFlushed (udcFlushedOfBlock body) = body := by
  simp [udcBlockOfFlushed, udcFlushedOfBlock, udcFlushTail]

/-- DEFLATE as an abstract compressor (RFC 1951, static Huffman coding, 5.14.1). `compress buf
sdu` is the DEFLATE output for `sdu` given the current compression buffer `buf`, ending with
the Z_SYNC_FLUSH tail, or `none` when the UE does not compress it (B.1 NOTE: the UE may skip
compression); `decompress buf flushed` is the SDU a flushed stream stands for. -/
structure Deflate where
  compress : Bytes → Bytes → Option Bytes
  decompress : Bytes → Bytes → Option Bytes

/-- The law a DEFLATE implementation must satisfy for UDC to be lossless: its output ends with
the Z_SYNC_FLUSH tail, and a flushed stream produced against a buffer inflates, against the same
buffer, to the original SDU. -/
def Deflate.Sound (D : Deflate) : Prop :=
  ∀ buf sdu out, D.compress buf sdu = some out →
    (∃ body, out = udcFlushedOfBlock body) ∧ D.decompress buf out = some sdu

/-- The "stored" DEFLATE: the stream is the SDU followed by the flush tail (a valid, if useless,
instance used by the tests). -/
def Deflate.stored : Deflate where
  compress _ sdu := if sdu.isEmpty then none else some (udcFlushedOfBlock sdu)
  decompress _ out := some (udcBlockOfFlushed out)

theorem Deflate.stored_sound : Deflate.stored.Sound := by
  intro buf sdu out h
  simp only [Deflate.stored] at h ⊢
  split at h
  · simp at h
  · cases h
    exact ⟨⟨sdu, rfl⟩, by simp [udcFlushedOfBlock_blockOfFlushed]⟩

theorem udcBlockOfFlushed_flushedOfBlock_flushed (out : Bytes) (h : ∃ body, out = udcFlushedOfBlock body) :
    udcFlushedOfBlock (udcBlockOfFlushed out) = out := by
  obtain ⟨body, rfl⟩ := h
  rw [udcFlushedOfBlock_blockOfFlushed]

/-! ## UDC header (annex B.2) -/

/-- UDC header (figure B.2.1-1, one octet). `uncompressed`: FU = 0, the data block is the PDCP
SDU. `compressed fr checksum`: FU = 1, FR and the 4-bit checksum are meaningful (B.1: they "are
used only if FU field is set to 1"). -/
inductive UdcHeader where
  | uncompressed
  | compressed (fr : Bool) (checksum : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Well-formed headers: a 4-bit checksum. -/
def UdcHeader.Wf : UdcHeader → Prop
  | .uncompressed => True
  | .compressed _ c => c < 16

/-- The header octet: FU in bit 7, FR in bit 6, the checksum in bits 5 to 2, reserved bits 0
(see AMB-7321). -/
@[req "REQ-38323-6.3.1-001"]
def encodeUdcHeader : UdcHeader → UInt8
  | .uncompressed => octet 0
  | .compressed fr c => octet (128 + (if fr then 64 else 0) + c % 16 * 4)

/-- Reading the header octet; reserved bits are ignored. -/
def decodeUdcHeader (b : UInt8) : UdcHeader :=
  if b.toNat / 128 % 2 == 1 then .compressed (b.toNat / 64 % 2 == 1) (b.toNat / 4 % 16)
  else .uncompressed

theorem udcHeader_roundtrip (h : UdcHeader) (hw : h.Wf) :
    decodeUdcHeader (encodeUdcHeader h) = h := by
  cases h with
  | uncompressed => simp [encodeUdcHeader, decodeUdcHeader, toNat_octet]
  | compressed fr c =>
    simp only [UdcHeader.Wf] at hw
    cases fr
    · simp only [encodeUdcHeader, decodeUdcHeader, Bool.false_eq_true, ↓reduceIte]
      rw [toNat_octet (show 128 + 0 + c % 16 * 4 < 256 by omega)]
      have : c % 16 = c := Nat.mod_eq_of_lt hw
      simp only [this]
      have h1 : (128 + 0 + c * 4) / 128 % 2 = 1 := by omega
      have h2 : (128 + 0 + c * 4) / 64 % 2 = 0 := by omega
      have h3 : (128 + 0 + c * 4) / 4 % 16 = c := by omega
      simp only [h1, h2, h3, beq_self_eq_true, ↓reduceIte]; simp
    · simp only [encodeUdcHeader, decodeUdcHeader, ↓reduceIte]
      rw [toNat_octet (show 128 + 64 + c % 16 * 4 < 256 by omega)]
      have : c % 16 = c := Nat.mod_eq_of_lt hw
      simp only [this]
      have h1 : (128 + 64 + c * 4) / 128 % 2 = 1 := by omega
      have h2 : (128 + 64 + c * 4) / 64 % 2 = 1 := by omega
      have h3 : (128 + 64 + c * 4) / 4 % 16 = c := by omega
      simp [h1, h2, h3]

/-- A UDC packet: UDC header followed by the UDC data block (B.1). -/
structure UdcPacket where
  hdr : UdcHeader
  block : Bytes
  deriving Repr, DecidableEq, Inhabited

def UdcPacket.encode (p : UdcPacket) : Bytes := encodeUdcHeader p.hdr :: p.block

def UdcPacket.decode : Bytes → Except DecodeError UdcPacket
  | [] => .error (.truncated 1 0)
  | b :: r => .ok ⟨decodeUdcHeader b, r⟩

theorem UdcPacket.decode_encode (p : UdcPacket) (hw : p.hdr.Wf) :
    UdcPacket.decode p.encode = .ok p := by
  obtain ⟨h, b⟩ := p
  simp [UdcPacket.encode, UdcPacket.decode, udcHeader_roundtrip h hw]

/-! ## Checksum (B.2.2.3) -/

/-- The checksum of a compression buffer (B.2.2.3): each of the first four and last four
octets is split into two 4-bit numbers, the sixteen numbers are added, and the checksum is the
one's complement of the four least significant bits of the sum. -/
def udcChecksum (buf : Bytes) : Nat :=
  let ends := buf.take 4 ++ buf.drop (buf.length - 4)
  15 - (ends.map fun b => b.toNat / 16 + b.toNat % 16).sum % 16

theorem udcChecksum_lt (buf : Bytes) : udcChecksum buf < 16 := by
  unfold udcChecksum; simp only []; omega

/-! ## Compression buffer (5.14.2, 5.14.6) -/

/-- The compression buffer is a FIFO of fixed size: appending data pushes the oldest octets out
(5.14.6: "the compression buffer acts as a FIFO"). -/
def fifoPush (size : Nat) (buf data : Bytes) : Bytes :=
  (buf ++ data).drop ((buf ++ data).length - size)

theorem fifoPush_length (size : Nat) (buf data : Bytes) (h : size ≤ (buf ++ data).length) :
    (fifoPush size buf data).length = size := by
  simp only [fifoPush, List.length_drop]; omega

/-- The compression buffer at configuration: all zeros, then the pre-defined dictionary put into
the tail; if the dictionary is larger than the buffer only its tail is inserted (5.14.2,
5.14.6). -/
@[req "REQ-38323-5.14.2-002" "REQ-38323-5.14.2-003"]
def udcInitBuffer (c : UdcConfig) : Bytes :=
  fifoPush c.bufferSize (List.replicate c.bufferSize 0) (c.dictionary.getD [])

/-- State of the UDC compressor or decompressor: the buffer, its configured size, and, for the
compressor, whether the next compressed packet must carry FR = 1 (B.1). -/
structure UdcState where
  size : Nat
  buf : Bytes
  resetPending : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- State on configuration of UDC (5.14.2). -/
def UdcState.init (c : UdcConfig) : UdcState := { size := c.bufferSize, buf := udcInitBuffer c }

theorem udcInitBuffer_length (c : UdcConfig) : (udcInitBuffer c).length = c.bufferSize := by
  unfold udcInitBuffer
  apply fifoPush_length
  simp

/-- The state after re-establishment without `drb-ContinueUDC` (5.1.2): buffer set to zeros and
the dictionary prefilled again; the peer does the same, so FR is not used. -/
def UdcState.reestablished (c : UdcConfig) (_ : UdcState) : UdcState := UdcState.init c

/-- UDC buffer reset for resynchronization (5.14.7): the compression buffer is set to all
zeros; the next compressed packet carries FR = 1 (B.1). -/
@[req "REQ-38323-5.14.7-001" "REQ-38323-B.1-001"]
def UdcState.reset (st : UdcState) : UdcState :=
  { st with buf := List.replicate st.size 0, resetPending := true }

/-- Checksum error notification received (UDC feedback, 5.14.8; FE bit, 6.3.14): with FE = 1 the
UE triggers the UDC buffer reset procedure. -/
@[req "REQ-38323-5.14.8-001" "REQ-38323-6.3.14-001"]
def UdcState.onFeedback (st : UdcState) (fe : Bool) : UdcState :=
  if fe then st.reset else st

/-! ## Compression (5.14.2, 5.14.4, B.1) -/

/-- Compress one PDCP SDU (without its SDAP header) into a UDC packet. When DEFLATE produces a
block, the packet is `FU = 1` with `FR` set on the first compressed packet after a reset and the
checksum of the buffer before this packet; the SDU is then pushed into the buffer ("only the
compressed packets are stored in the buffer", 5.14.3). Otherwise the packet is `FU = 0` carrying
the SDU as is and the buffer is unchanged. -/
@[req "REQ-38323-5.14.2-001" "REQ-38323-B.1-001"]
def udcCompress (D : Deflate) (st : UdcState) (sdu : Bytes) : UdcState × Bytes :=
  match D.compress st.buf sdu with
  | some out =>
    ({ st with buf := fifoPush st.size st.buf sdu, resetPending := false },
     (UdcPacket.mk (.compressed st.resetPending (udcChecksum st.buf)) (udcBlockOfFlushed out)).encode)
  | none => (st, (UdcPacket.mk .uncompressed sdu).encode)

/-- UDC on a PDCP SDU that may start with an SDAP header: the SDAP header is not compressed
(5.14.4) and the UDC header is located after it (5.14.3). -/
@[req "REQ-38323-5.14.3-001" "REQ-38323-5.14.2-001"]
def udcCompressSdu (D : Deflate) (sdapLen : Nat) (st : UdcState) (sdu : Bytes) :
    UdcState × Bytes :=
  let r := udcCompress D st (sdu.drop sdapLen)
  (r.1, sdu.take sdapLen ++ r.2)

/-- UDC is configured only on DRBs (5.14.2). -/
def udcAllowed : RbKind → Bool
  | .drb _ => true
  | _ => false

/-- Result of decompressing a UDC packet. -/
inductive UdcRx where
  /-- The SDU (the SDAP header excluded). -/
  | sdu (b : Bytes)
  /-- The checksum does not match or inflate failed: the packet is dropped and a checksum error
  notification (UDC feedback, FE = 1) is sent (5.14.3, 5.14.8, 6.3.14; see AMB-7322). -/
  | error
  deriving Repr, DecidableEq

/-- Decompress one UDC packet against the receiver's buffer: `FU = 0` hands the data block up;
`FU = 1` first resets the buffer if `FR = 1` (the compressor's buffer was reset), then compares
the checksum with that of the buffer, inflates the block and pushes the SDU into the buffer. -/
def udcDecompress (D : Deflate) (st : UdcState) (pkt : Bytes) : UdcState × UdcRx :=
  match UdcPacket.decode pkt with
  | .error _ => (st, .error)
  | .ok ⟨.uncompressed, blk⟩ => (st, .sdu blk)
  | .ok ⟨.compressed fr cs, blk⟩ =>
    let st1 := if fr then { st with buf := List.replicate st.size 0 } else st
    if cs == udcChecksum st1.buf then
      match D.decompress st1.buf (udcFlushedOfBlock blk) with
      | some sdu => ({ st1 with buf := fifoPush st1.size st1.buf sdu }, .sdu sdu)
      | none => (st1, .error)
    else (st1, .error)

/-- Decompression of a PDCP SDU that starts with an SDAP header. -/
def udcDecompressSdu (D : Deflate) (sdapLen : Nat) (st : UdcState) (sdu : Bytes) :
    UdcState × UdcRx :=
  let r := udcDecompress D st (sdu.drop sdapLen)
  (r.1, match r.2 with
    | .sdu b => .sdu (sdu.take sdapLen ++ b)
    | .error => .error)

/-! ## Theorems -/

/-- The SDAP header stays in front, untouched, and the UDC header follows it. -/
theorem udcCompressSdu_layout (D : Deflate) (sdapLen : Nat) (st : UdcState) (sdu : Bytes)
    (h : sdapLen ≤ sdu.length) :
    (udcCompressSdu D sdapLen st sdu).2.take sdapLen = sdu.take sdapLen ∧
    (udcCompressSdu D sdapLen st sdu).2.drop sdapLen = (udcCompress D st (sdu.drop sdapLen)).2 := by
  have hl : (sdu.take sdapLen).length = sdapLen := by simp [List.length_take]; omega
  simp only [udcCompressSdu]
  exact ⟨by rw [List.take_left' hl],
    by rw [List.drop_left' hl]⟩

/-- Two states are synchronised when their buffers and sizes agree. -/
def UdcState.Sync (a b : UdcState) : Prop := a.size = b.size ∧ a.buf = b.buf

/-- **Round trip.** With a sound DEFLATE, a receiver whose buffer mirrors the compressor's (and
whose compressor was not just reset) recovers every SDU and stays synchronised. -/
theorem udc_roundtrip (D : Deflate) (hD : D.Sound) (tx rx : UdcState) (sdu : Bytes)
    (hs : tx.Sync rx) (hr : tx.resetPending = false) (_hw : tx.size ≤ 2 ^ 32) :
    let c := udcCompress D tx sdu
    let d := udcDecompress D rx c.2
    d.2 = .sdu sdu ∧ c.1.Sync d.1 ∨
      (D.compress tx.buf sdu = none ∧ d.2 = .sdu sdu ∧ c.1.Sync d.1) := by
  obtain ⟨hsz, hbuf⟩ := hs
  simp only [udcCompress]
  cases hc : D.compress tx.buf sdu with
  | none =>
    right
    simp [UdcPacket.encode, UdcPacket.decode, udcDecompress, decodeUdcHeader, encodeUdcHeader,
      toNat_octet, UdcState.Sync, hsz, hbuf]
  | some blk =>
    left
    obtain ⟨hfl, hd0⟩ := hD _ _ _ hc
    have hd : D.decompress tx.buf (udcFlushedOfBlock (udcBlockOfFlushed blk)) = some sdu := by
      rw [udcBlockOfFlushed_flushedOfBlock_flushed blk hfl]; exact hd0
    have hck := udcChecksum_lt tx.buf
    simp only [UdcPacket.encode, UdcPacket.decode, udcDecompress, hr]
    have hh : decodeUdcHeader (encodeUdcHeader (.compressed false (udcChecksum tx.buf))) =
        .compressed false (udcChecksum tx.buf) := udcHeader_roundtrip _ hck
    simp only [hh, Bool.false_eq_true, ↓reduceIte, ← hbuf, beq_self_eq_true, hd, UdcState.Sync,
      ← hsz]
    simp

/-- **Resynchronization.** After a reset the compressor's buffer is all zeros and the first
compressed packet carries FR = 1, which makes any receiver (whatever its buffer held) zero its
buffer too: the pair is synchronised again after that packet. -/
theorem udc_resync (D : Deflate) (hD : D.Sound) (tx rx : UdcState) (sdu blk : Bytes)
    (hsz : tx.size = rx.size) (hc : D.compress (tx.reset.buf) sdu = some blk) :
    let c := udcCompress D tx.reset sdu
    let d := udcDecompress D rx c.2
    d.2 = .sdu sdu ∧ c.1.Sync d.1 ∧ c.1.resetPending = false := by
  obtain ⟨hfl, hd0⟩ := hD _ _ _ hc
  have hd : D.decompress tx.reset.buf (udcFlushedOfBlock (udcBlockOfFlushed blk)) = some sdu := by
    rw [udcBlockOfFlushed_flushedOfBlock_flushed blk hfl]; exact hd0
  have hck := udcChecksum_lt tx.reset.buf
  have hh : decodeUdcHeader (encodeUdcHeader (.compressed true (udcChecksum tx.reset.buf))) =
      .compressed true (udcChecksum tx.reset.buf) := udcHeader_roundtrip _ hck
  have hres : tx.reset.size = tx.size := rfl
  simp only [udcCompress, hc, UdcPacket.encode, UdcPacket.decode, udcDecompress]
  have hp : tx.reset.resetPending = true := rfl
  rw [hp]
  simp only [hh, ↓reduceIte]
  have hb : tx.reset.buf = List.replicate tx.size 0 := rfl
  rw [hb] at hd ⊢
  simp only [← hsz, beq_self_eq_true, hd, UdcState.Sync, UdcState.reset]
  simp

/-- A checksum error notification makes the next compressed packet carry FR = 1. -/
theorem onFeedback_sets_fr (st : UdcState) : (st.onFeedback true).resetPending = true := by
  simp [UdcState.onFeedback, UdcState.reset]

theorem onFeedback_false (st : UdcState) : st.onFeedback false = st := rfl

/-- A reset sets the buffer to zeros of the configured size. -/
theorem reset_buf (st : UdcState) : st.reset.buf = List.replicate st.size 0 := rfl

end FiveGLean.TS38323
