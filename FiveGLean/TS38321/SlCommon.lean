/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.PduSl
import FiveGLean.TS38321.UlCommon

/-!
# TS 38.321 sidelink: shared types and Layer-2 / Layer-1 identifier arithmetic

In plain words: two UEs talk directly over the sidelink (PC5). Every
transmission carries a 24-bit Source Layer-2 ID and a 24-bit Destination
Layer-2 ID; the sidelink control information (SCI) only carries a short form of
them (the Layer-1 IDs: the 8 least significant bits of the source and the 16
least significant bits of the destination), and the SL-SCH subheader carries the
rest (the 16 most significant bits of the source and the 8 most significant bits
of the destination, figure 6.1.6-1). This module defines the cast type, the
identifier splitting and the receiver-side matching rules of clause 5.22.2.2.2
and 5.22.2.4, which the other sidelink modules share.

All names of the sidelink modules start with `sl` so that they do not clash with
the uplink modules. Random and implementation-dependent choices of the
specification are inputs ("oracles") of the functions that need them.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- Cast type indicator of the SCI. -/
inductive SlCast where
  | broadcast
  | groupcast
  | unicast
  deriving Repr, DecidableEq, Inhabited

/-- Sidelink resource allocation: mode 1 (network scheduled) or mode 2 (UE
autonomous selection). For SL-PRS the same distinction is called scheme 1 or 2. -/
inductive SlMode where
  | mode1
  | mode2
  deriving Repr, DecidableEq, Inhabited

/-- Transmission method of resource selection in mode 2. -/
inductive SlSelection where
  | fullSensing
  | partialSensing
  | randomSelection
  deriving Repr, DecidableEq, Inhabited

/-- Layer-1 source ID: the 8 least significant bits of the Source Layer-2 ID. -/
def slL1Src (src : Nat) : Nat := src % 2 ^ 8

/-- Layer-1 destination ID: the 16 least significant bits of the Destination
Layer-2 ID. -/
def slL1Dst (dst : Nat) : Nat := dst % 2 ^ 16

/-- The SRC field of the SL-SCH subheader: the 16 most significant bits of the
24-bit Source Layer-2 ID. -/
def slSrcMsb (src : Nat) : Nat := src / 2 ^ 8

/-- The DST field of the SL-SCH subheader: the 8 most significant bits of the
24-bit Destination Layer-2 ID. -/
def slDstMsb (dst : Nat) : Nat := dst / 2 ^ 16

/-- The 12 least significant bits of a Layer-2 ID (SL-PRS on the Dedicated SL-PRS
resource pool with a 12-bit source ID). -/
def slL2Lsb12 (id : Nat) : Nat := id % 2 ^ 12

/-- A 24-bit Layer-2 ID is recovered from its two parts. -/
theorem slSrc_split (src : Nat) :
    slSrcMsb src * 2 ^ 8 + slL1Src src = src := by
  unfold slSrcMsb slL1Src; omega

theorem slDst_split (dst : Nat) :
    slDstMsb dst * 2 ^ 16 + slL1Dst dst = dst := by
  unfold slDstMsb slL1Dst; omega

/-- The 8-bit DST field and the 16-bit destination L1 ID determine the 24-bit
destination Layer-2 ID, so a receiver can match the pair against its own IDs. -/
theorem slDst_inj (a b : Nat)
    (h1 : slDstMsb a = slDstMsb b) (h2 : slL1Dst a = slL1Dst b) : a = b := by
  have := slDst_split a; have := slDst_split b; omega

theorem slSrc_inj (a b : Nat)
    (h1 : slSrcMsb a = slSrcMsb b) (h2 : slL1Src a = slL1Src b) : a = b := by
  have := slSrc_split a; have := slSrc_split b; omega

/-- The UE's own Layer-2 IDs, as relevant for reception. -/
structure SlOwnIds where
  /-- Source Layer-2 IDs of the UE. -/
  src : List Nat
  /-- Destination Layer-2 IDs of the UE. -/
  dst : List Nat
  deriving Repr

/-- The part of an SCI that the reception rules use. -/
structure SlSciRx where
  /-- Source ID of the SCI (Layer-1, 8 bits). -/
  srcId : Nat
  /-- Destination ID of the SCI (Layer-1, 16 bits). -/
  dstId : Nat
  cast : SlCast
  deriving Repr

/-- Some Layer-2 ID of the list has the given most significant part and the
given least significant part. -/
def slAnyId (ids : List Nat) (msb lsb : Nat → Nat) (m l : Nat) : Bool :=
  ids.any fun x => msb x == m && lsb x == l

/-- Whether the DST and SRC fields of a decoded MAC PDU of the SL-SCH let it be delivered to
the disassembly and demultiplexing entity (clause 5.22.2.2.2); `slRxDelivers` adds the
condition on the first successful decoding. `firstTbLcid01`: the TB corresponds to the logical
channel with LCID 0 or 1 and is determined to be the first TB of the pair; `lcid58`: the TB
corresponds to the LCID 58. -/
def slDeliver (own : SlOwnIds) (sci : SlSciRx) (sh : SlschSubheader)
    (firstTbLcid01 lcid58 : Bool) : Bool :=
  match sci.cast with
  | .unicast =>
    slAnyId own.src slDstMsb slL1Dst sh.dst sci.dstId
      && (slAnyId own.dst slSrcMsb slL1Src sh.src sci.srcId || firstTbLcid01)
  | _ =>
    slAnyId own.dst slDstMsb slL1Dst sh.dst sci.dstId
      || (lcid58 && slAnyId own.src slDstMsb slL1Dst sh.dst sci.dstId)

/-- SL-PRS received on the Shared SL-PRS resource pool (clause 5.22.2.2.2): the
physical layer is instructed to receive the SL-PRS when the SCI indicates an
SL-PRS transmission and the decoded subheader matches (unicast: DST and SRC
fields match the UE's IDs; groupcast and broadcast: DST matches a destination
Layer-2 ID). -/
@[req "REQ-38321-5.22.2.2.2-004" "REQ-38321-5.22.2.2.2-005"]
def slPrsSharedRx (sciIndicatesSlPrs : Bool) (own : SlOwnIds) (sci : SlSciRx)
    (sh : SlschSubheader) : Bool :=
  sciIndicatesSlPrs &&
  match sci.cast with
  | .unicast =>
    slAnyId own.src slDstMsb slL1Dst sh.dst sci.dstId
      && slAnyId own.dst slSrcMsb slL1Src sh.src sci.srcId
  | _ => slAnyId own.dst slDstMsb slL1Dst sh.dst sci.dstId

/-- Without an SL-PRS transmission indicated by the SCI, no SL-PRS is received. -/
theorem slPrsSharedRx_not_indicated (own : SlOwnIds) (sci : SlSciRx) (sh : SlschSubheader) :
    slPrsSharedRx false own sci sh = false := rfl

/-- A decoded SL-SCH TB is disassembled and demultiplexed as defined in clause 6.1.6: the SL-SCH
subheader and the subPDUs of `PduSl.lean`. -/
def slDisassemble (tb : List UInt8) := decodeSlsch tb

/-- Assembly and disassembly are inverse on well-formed SL-SCH PDUs. -/
theorem slDisassemble_assemble (p : SlschPdu) (h : p.Wf) :
    slDisassemble (encodeSlsch p) = .ok p := decodeSlsch_encodeSlsch p h

/-- Source ID length of the SL-PRS on the Dedicated SL-PRS resource pool
(`sl-SRC-ID-LenDedicatedSL-PRS-RP`). -/
inductive SlPrsSrcIdLen where
  | bits12
  | bits24
  deriving Repr, DecidableEq

/-- Reception of an SL-PRS occasion on the Dedicated SL-PRS resource pool
(clause 5.22.2.4): the physical layer is instructed to receive when the IDs of
the SCI match the UE's IDs. `ownSrc` and `ownDst` are the UE's source and
destination Layer-2 IDs of the session. -/
@[req "REQ-38321-5.22.2.4-002" "REQ-38321-5.22.2.4-003" "REQ-38321-5.22.2.4-004"]
def slPrsDedicatedRx (cast : SlCast) (len : SlPrsSrcIdLen) (sciDst sciSrc : Nat)
    (ownSrc ownDst : Nat) : Bool :=
  match cast with
  | .unicast =>
    match len with
    | .bits12 => sciDst == ownSrc && sciSrc == slL2Lsb12 ownDst
    | .bits24 => sciDst == ownSrc && sciSrc == ownDst
  | _ => sciDst == ownDst

end FiveGLean.TS38321
