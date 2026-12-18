/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38425.Frames

/-!
# Executable checks of the NR user plane frames

Frames built by hand from the layouts of TS 38.425 figures 5.5.2.1-1,
5.5.2.2-1 and 5.5.2.3-1, encoded, compared with the expected octets and decoded
back.
-/

namespace FiveGLean.TS38425

private def dl0 : DlUserData :=
  { reportPolling := false, discardSn := none, discardBlocks := none, reqOutOfSeq := false,
    reportSn := none, userDataExists := false, assistPolling := false, retransFlag := false,
    nruSn := 1, bssize := none, ttnb := none, retransSn := none, retransBlocks := none,
    rtPolling := none }

-- Minimal DL USER DATA: two flag octets, a 3-octet NR-U SN, one padding octet.
#guard (Frame.dlUserData dl0).encode = [0x00, 0x00, 0x00, 0x00, 0x01, 0x00]
#guard Frame.decode (Frame.dlUserData dl0).encode = .ok (.dlUserData dl0)

-- Report polling, DL Flush with DL discard SN 2.
private def dl1 : DlUserData := { dl0 with reportPolling := true, discardSn := some 2 }
#guard (Frame.dlUserData dl1).encode = [0x03, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x02, 0x00, 0x00]
#guard Frame.decode (Frame.dlUserData dl1).encode = .ok (.dlUserData dl1)

-- New IE Flags octet with a retransmission SN and the remaining-time polling indicator.
private def dl2 : DlUserData := { dl0 with retransSn := some 7, rtPolling := some true }
#guard (Frame.dlUserData dl2).encode =
  [0x00, 0x80, 0x00, 0x00, 0x01, 0x05, 0x00, 0x00, 0x07, 0x01]
#guard Frame.decode (Frame.dlUserData dl2).encode = .ok (.dlUserData dl2)

private def dds0 : DlDataDeliveryStatus :=
  { highestTransmitted := none, highestDelivered := none, finalFrame := true, lostRanges := none,
    feedbackDelay := none, pollingFrameSn := none, deliveredRanges := none, desiredRate := none,
    retransmittedSn := none, deliveredRetransSn := none, cause := none, desiredBuffer := 0x1000 }

#guard (Frame.dlDataDeliveryStatus dds0).encode = [0x12, 0x00, 0x00, 0x00, 0x10, 0x00]
#guard Frame.decode (Frame.dlDataDeliveryStatus dds0).encode = .ok (.dlDataDeliveryStatus dds0)

private def dds1 : DlDataDeliveryStatus :=
  { dds0 with lostRanges := some [(3, 5)], highestDelivered := some 9, cause := some 1 }
#guard Frame.decode (Frame.dlDataDeliveryStatus dds1).encode = .ok (.dlDataDeliveryStatus dds1)
#guard (Frame.dlDataDeliveryStatus dds1).encode.length % 4 = 2

private def ai0 : AssistanceInfo :=
  { pdcpDuplSuggestion := none, entries := none, ulDelay := some 5, dlDelay := none,
    ulCongestion := none, dlCongestion := none, ulBitrate := none, dlBitrate := none,
    psiDiscard := none }
#guard (Frame.assistanceInfo ai0).encode = [0x22, 0x00, 0x00, 0x00, 0x00, 0x05]
#guard Frame.decode (Frame.assistanceInfo ai0).encode = .ok (.assistanceInfo ai0)

private def ai1 : AssistanceInfo :=
  { ai0 with ulDelay := none, entries := some [(1, [7])], pdcpDuplSuggestion := some true,
             psiDiscard := some false }
#guard (Frame.assistanceInfo ai1).encode = [0x2C, 0x11, 0x01, 0x01, 0x01, 0x07]
#guard Frame.decode (Frame.assistanceInfo ai1).encode = .ok (.assistanceInfo ai1)

-- Reserved PDU types and empty input are rejected.
#guard Frame.decode [0x30, 0x00] = .error (.invalid "reserved PDU type")
#guard Frame.decode [] = .error (.truncated 1 0)

-- Octets after the known fields (Future Extension) are ignored.
#guard Frame.decode ((Frame.dlDataDeliveryStatus dds0).encode ++ [0xAA, 0xBB]) =
  .ok (.dlDataDeliveryStatus dds0)

end FiveGLean.TS38425
