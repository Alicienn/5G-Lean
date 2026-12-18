/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38415.Procedures

/-!
# TS 38.415: tests on hand-built frames

TS 38.415 has no test vectors. The frames below are built octet by octet from the
figures 5.5.2.1-1, 5.5.2.2-1 and 6.5.2.1-1 and the field descriptions of clause 5.5.3
(all frame lengths are `n * 4 - 2` octets, clause 5.5.3.5).
-/

namespace FiveGLean.TS38415.Tests

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Octets from numbers. -/
def ub (l : List Nat) : Bytes := l.map UInt8.ofNat

def dl0 : DlInfo := ⟨false, 0, none, none, none, none⟩

/-! ## DL PDU SESSION INFORMATION -/

-- PDU type 0, RQI = 1, QFI = 9: octet 1 = 0x00, octet 2 = 0b0100_1001.
#guard ({ dl0 with rqi := true, qfi := 9 } : DlInfo).encode = ub [0x00, 0x49]
#guard DlInfo.decodeFrame (ub [0x00, 0x49]) = .ok ({ dl0 with rqi := true, qfi := 9 }, [])
#guard DlInfo.decode (ub [0x00, 0x49, 0xAB, 0xCD]) =
  .ok ({ dl0 with rqi := true, qfi := 9 }, ub [0xAB, 0xCD])

-- PPP = 1, PPI = 5, QFI = 1: three octets, one more padding to 6 = 2 * 4 - 2 octets.
#guard ({ dl0 with qfi := 1, paging := some ⟨5, none, none⟩ } : DlInfo).encode =
  ub [0x00, 0x81, 0xA0, 0, 0, 0]
#guard DlInfo.decodeFrame (ub [0x00, 0x81, 0xA0, 0, 0, 0]) =
  .ok ({ dl0 with qfi := 1, paging := some ⟨5, none, none⟩ }, ub [0, 0, 0])

-- QMP = 1 with a DL Sending Time Stamp (RFC 5905 64-bit time stamp), QFI = 5.
#guard ({ dl0 with qfi := 5, qmp := some 0x0102030405060708 } : DlInfo).encode =
  ub [0x08, 0x05, 1, 2, 3, 4, 5, 6, 7, 8]

-- SNP = 1: DL QFI Sequence Number 0x010203 (3 octets), 5 octets + 1 padding.
#guard ({ dl0 with qfi := 63, snp := some 0x010203 } : DlInfo).encode =
  ub [0x04, 0x3F, 1, 2, 3, 0]

-- MSNP = 1: DL MBS QFI Sequence Number (4 octets), 6 octets, no padding.
#guard ({ dl0 with qfi := 2, msnp := some 0xA0B0C0D0 } : DlInfo).encode =
  ub [0x02, 0x02, 0xA0, 0xB0, 0xC0, 0xD0]

-- Everything: QMP, SNP, MSNP, PPP, RQI; PPI = 7, BSSI and TTNBI; octets
-- 2 + 1 + 8 + 3 + 4 + 3 + 2 = 23, padding 3 (26 = 7 * 4 - 2).
def dlFull : DlInfo :=
  ⟨true, 33, some 0x1122334455667788, some 0xFFFFFF, some 0x01020304,
    some ⟨7, some 0x000100, some 0x0200⟩⟩

#guard dlFull.encode =
  ub [0x0E, 0xE1, 0xE3, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0xFF, 0xFF, 0xFF,
    1, 2, 3, 4, 0, 1, 0, 2, 0, 0, 0, 0]
#guard dlFull.encode.length % 4 = 2
#guard DlInfo.decode (dlFull.encode ++ ub [9]) = .ok (dlFull, ub [9])
#guard DlInfo.decodeFrame dlFull.encode = .ok (dlFull, ub [0, 0, 0])

-- Spare bit of octet 1 set: ignored by the receiver.
#guard DlInfo.decodeFrame (ub [0x01, 0x49]) = .ok ({ dl0 with rqi := true, qfi := 9 }, [])
-- Spare bits of octet 3 set: ignored.
#guard DlInfo.decodeFrame (ub [0x00, 0x81, 0xBC, 0, 0, 0]) =
  .ok ({ dl0 with qfi := 1, paging := some ⟨5, none, none⟩ }, ub [0, 0, 0])
-- Future extension followed by padding is removed; the defined fields are unchanged.
#guard DlInfo.decodeFrame ({ dl0 with qfi := 4 } : DlInfo).encode =
  .ok ({ dl0 with qfi := 4 }, [])
#guard ({ dl0 with qfi := 4 } : DlInfo).encodeExt (ub [0xAA, 0xBB, 0xCC]) =
  ub [0x00, 0x04, 0xAA, 0xBB, 0xCC, 0]
#guard DlInfo.decodeFrame (({ dl0 with qfi := 4 } : DlInfo).encodeExt (ub [0xAA, 0xBB, 0xCC])) =
  .ok ({ dl0 with qfi := 4 }, ub [0xAA, 0xBB, 0xCC, 0])

-- Errors: wrong PDU type, truncated frames.
#guard DlInfo.decodeFrame (ub [0x10, 0x00]) =
  .error (.invalid "PDU type is not 0 (DL PDU SESSION INFORMATION)")
#guard DlInfo.decodeFrame (ub [0x00]) = .error (.truncated 1 0)
#guard DlInfo.decodeFrame (ub [0x08, 0x00, 1, 2, 3]) = .error (.truncated 8 3)
#guard DlInfo.decodeFrame [] = .error (.truncated 1 0)

/-! ## UL PDU SESSION INFORMATION -/

def ul0 : UlInfo := ⟨0, none, none, none, none, none, none⟩

-- PDU type 1, QFI = 3, nothing else.
#guard ({ ul0 with qfi := 3 } : UlInfo).encode = ub [0x10, 0x03]
#guard UlInfo.decodeFrame (ub [0x10, 0x03]) = .ok ({ ul0 with qfi := 3 }, [])

-- QMP, DL Delay Ind., UL Delay Ind.: three time stamps and two delay results.
def ulQmp : UlInfo :=
  { ul0 with qfi := 7, qmp := some ⟨1, 2, 3⟩, dlDelay := some 0x0A0B0C0D, ulDelay := some 20 }
#guard ulQmp.encode =
  ub ([0x1E, 0x07] ++ [0,0,0,0,0,0,0,1] ++ [0,0,0,0,0,0,0,2] ++ [0,0,0,0,0,0,0,3] ++
    [0x0A, 0x0B, 0x0C, 0x0D] ++ [0, 0, 0, 20])
#guard ulQmp.encode.length = 34
#guard UlInfo.decode (ulQmp.encode ++ ub [5]) = .ok (ulQmp, ub [5])

-- SNP, N3/N9 Delay Ind.: UL QFI Sequence Number (3 octets) then N3/N9 Delay Result (4).
def ulSn : UlInfo := { ul0 with qfi := 1, ulSn := some 0x00AABB, n3n9 := some 77 }
#guard ulSn.encode = ub [0x11, 0x81, 0, 0xAA, 0xBB, 0, 0, 0, 77, 0]
#guard UlInfo.decodeFrame ulSn.encode = .ok (ulSn, ub [0])

-- New IE Flag = 1 with every new IE: D1, UL/DL Congestion (9574 = 95.74 %), UL/DL bitrate.
def ulNew : UlInfo :=
  ⟨63, none, none, some 5, none, none,
    some ⟨[], some true, some 9574, some 0, some 4000000000, some 1⟩⟩
#guard ulNew.encode =
  ub [0x12, 0x7F, 0, 0, 0, 5, 0x1F, 0x01, 0x25, 0x66, 0, 0, 0xEE, 0x6B, 0x28, 0x00, 0, 0, 0, 1, 0, 0]
#guard ulNew.encode.length % 4 = 2
#guard UlInfo.decodeFrame ulNew.encode = .ok (ulNew, ub [0, 0])
#guard percent 9574 = (95, 74)

-- New IE flags octet with no new IE; extension octets of the flags (E = 1).
def ulFlagsOnly : UlInfo := { ul0 with qfi := 2, newIe := some ⟨[], none, none, none, none, none⟩ }
#guard ulFlagsOnly.encode = ub [0x10, 0x42, 0x00, 0, 0, 0]
#guard UlInfo.decodeFrame ulFlagsOnly.encode = .ok (ulFlagsOnly, ub [0, 0, 0])
def ulExt : UlInfo := { ul0 with qfi := 2, newIe := some ⟨[0x05, 0x7F], some false, none, none, none, none⟩ }
#guard ulExt.encode = ub [0x10, 0x42, 0x81, 0x85, 0x7F, 0x00]
#guard UlInfo.decodeFrame ulExt.encode = .ok (ulExt, [])

-- Spare bits of the D1 octet set: ignored.
#guard UlInfo.decodeFrame (ub [0x10, 0x42, 0x01, 0xFF, 0, 0]) =
  .ok ({ ul0 with qfi := 2, newIe := some ⟨[], some true, none, none, none, none⟩ }, ub [0, 0])

-- Errors.
#guard UlInfo.decodeFrame (ub [0x00, 0x03]) =
  .error (.invalid "PDU type is not 1 (UL PDU SESSION INFORMATION)")
#guard UlInfo.decodeFrame (ub [0x18, 0x03]) = .error (.truncated 8 0)
-- An extension chain that does not terminate is rejected.
#guard UlInfo.decodeFrame (ub [0x10, 0x40, 0x80, 0x80]) =
  .error (.invalid "New IE Flags extension too long")

/-! ## DL PDU SET INFORMATION -/

def set0 : SetInfo := ⟨false, false, 0, 0, 0, 0, none⟩
-- EDB = 1, EPDU = 1, QFI = 10, PSSN = 0x2AB, PSI = 3, PSN = 4, PSSize = 0x000102.
def setEx : SetInfo := ⟨true, true, 10, 0x2AB, 3, 4, some 0x000102⟩
#guard setEx.encode = ub [0x0E, 0x2A, 0xAB, 0x03, 0x04, 0, 1, 2, 0, 0]
#guard SetInfo.decodeFrame setEx.encode = .ok (setEx, ub [0, 0])
#guard setEx.encode.length % 4 = 2
#guard SetInfo.decodeFrame (ub [0x10, 0, 0, 0, 0, 0]) =
  .error (.invalid "PDU type is not 0 (DL PDU SET INFORMATION)")

-- The sender assigns the PSN: 0 for the first PDU of each set, +1 for the following ones.
private def req (e : Bool) : PduReq := ⟨false, e, 1, 1, none⟩
#guard ((setSender.run {} [req false, req false, req true, req true, req false]).2.map
  (fun f => (f.pssn, f.psn))) == [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]
-- a set longer than the PSN range cannot be sent
#guard ((setSender.run {} ((List.replicate 257 (req false)))).2.length) == 256

/-! ## Procedures -/

def ranCfg : RanCfg := ⟨fun q => q == 9, fun q => q == 5, fun q => q == 33⟩
def invalidDrop : DecodeError → List DlAction := fun _ => []

-- RQI used only where RQA is configured (QFI 9), not for QFI 1.
#guard ((dlReceiver ranCfg invalidDrop).step {} (ub [0x00, 0x49], false)) =
  ({ accepted := 1 }, [.qosFlow 9, .reflectiveQos 9 true])
#guard ((dlReceiver ranCfg invalidDrop).step {} (ub [0x00, 0x41], false)).2 = [.qosFlow 1]
-- QoS monitoring only for QFI 5; propagation to a peer when needed.
#guard ((dlReceiver ranCfg invalidDrop).step {}
    (({ dl0 with qfi := 5, qmp := some 42 } : DlInfo).encode, true)).2 =
  [.qosFlow 5, .qosMonitor 5 42, .propagate ({ dl0 with qfi := 5, qmp := some 42 } : DlInfo).encode]
#guard ((dlReceiver ranCfg invalidDrop).step {}
    (({ dl0 with qfi := 6, qmp := some 42 } : DlInfo).encode, false)).2 = [.qosFlow 6]
-- Full frame at QFI 33 (redundant transport bearer eligible).
#guard ((dlReceiver ranCfg invalidDrop).step {} (dlFull.encode, false)).2 =
  [.qosFlow 33, .pagingPolicy 33 7, .eliminateDuplicates 33 0xFFFFFF, .pdcpCount 33 0x01020304]
#guard ((dlReceiver ranCfg invalidDrop).step {} (dlFull.encode, false)).1.accepted = 1
-- Invalid frame: counted, handled by the policy.
#guard ((dlReceiver ranCfg (fun e => [.rejected e])).step {} (ub [0x10, 0x00], true)) =
  ({ invalid := 1 }, [.rejected (.invalid "PDU type is not 0 (DL PDU SESSION INFORMATION)")])
-- Sender and receiver agree.
#guard (dlSender.step () dlFull).2 = [dlFull.encode]
-- Data forwarding paths.
#guard DlPath.upfToRan.allowed false && !DlPath.ranToRan.allowed false && DlPath.ranToUpf.allowed true

def upfCfg : UpfCfg := ⟨true, fun q => q == 1⟩
def ulDrop : DecodeError → List UlAction := fun _ => []

#guard ((ulReceiver upfCfg ulDrop).step {} ulQmp.encode).2 =
  [.calculateDelay 7 ⟨some ⟨1, 2, 3⟩, some 0x0A0B0C0D, some 20, none, none⟩]
#guard ((ulReceiver upfCfg ulDrop).step {} ulSn.encode).2 =
  [.calculateDelay 1 ⟨none, none, none, some 77, none⟩, .eliminateDuplicates 1 0xAABB]
-- D1 is reported when the UL Delay Ind. is set, and the new IEs are exposed.
#guard ((ulReceiver upfCfg ulDrop).step {} ulNew.encode).2 =
  [.calculateDelay 63 ⟨none, none, some 5, none, some true⟩,
   .congestion 63 (some 9574) (some 0), .availableBitrate 63 (some 4000000000) (some 1)]
-- A UPF that does not support the information only does what is mandatory.
#guard ((ulReceiver ⟨false, fun _ => false⟩ ulDrop).step {} ulNew.encode).2 = []
def req0 : UlRequest := ⟨false, false, false, false, true⟩
-- The sender removes what was not requested.
#guard (ulSender req0).step () ulNew =
  ((), [({ ulNew with ulDelay := none, newIe := some ⟨[], some true, none, none, none, none⟩ } :
    UlInfo).encode])
-- AMB-6504: the other reading of REQ-38415-5.4.2.1-009 does not remove the Available Bitrate
-- fields when the request was not made.
#guard (ulSender { req0 with bitrateOnlyWhenRequested := false }).step () ulNew =
  ((), [({ ulNew with ulDelay := none, newIe := ulNew.newIe.map (fun n => { n with ulCong := none, dlCong := none }) } :
    UlInfo).encode])
-- With the request made, both readings send them.
#guard (ulSender { req0 with bitrateRequested := true, bitrateOnlyWhenRequested := false }).step () ulNew =
  (ulSender { req0 with bitrateRequested := true }).step () ulNew

#guard ((setReceiver (fun _ => [])).step {} setEx.encode).2 = [.qosFlow 10, .setInfo setEx]

end FiveGLean.TS38415.Tests
