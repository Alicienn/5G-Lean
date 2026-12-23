/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Apps
import FiveGLean.TS23040.FiveGs
import FiveGLean.TS23040.Hlr
import FiveGLean.TS23040.Lzss
import FiveGLean.TS23040.Placement

/-!
# TS 23.040: executable checks
-/

namespace FiveGLean.TS23040

open FiveGLean.Core

-- The worked example of annex F.1.3 (LZSS): literals and back references.
#guard Lzss.compress [1, 2, 3, 1, 2, 3, 4, 1, 2, 3, 1, 2, 3, 1, 2, 3] =
  [0x83, 1, 2, 3, 0x06, 0x03, 0x81, 4, 0x0C, 0x07, 0x06, 0x0D]

#guard Lzss.decompress [0x83, 1, 2, 3, 0x06, 0x03, 0x81, 4, 0x0C, 0x07, 0x06, 0x0D] =
  some [1, 2, 3, 1, 2, 3, 4, 1, 2, 3, 1, 2, 3, 1, 2, 3]

-- The correlation identifier of an IMSI and a sender.
#guard Hlr.correlationId [2, 3, 4] [1, 5] [1, 2, 3, 4, 5, 6, 7, 8, 9, 0]
    [5, 6, 9, 1, 2, 3, 0, 0, 6] =
  [2, 3, 4, 1, 5, 1, 5, 6, 9, 1, 2, 3, 0, 0, 6]

-- Sixteen quarters of an hour west of Greenwich: tens in the low nibble with the sign.
#guard tzValue (tzOctet ⟨true, 16⟩) = ⟨true, 16⟩
#guard tzOctet ⟨true, 16⟩ = 0x69

-- A 200-character text needs two segments of a 153-character capacity.
#guard (split (fun _ => 1) 153 (List.replicate 200 'a')).map List.length = [153, 47]

-- A submit carried in UL NAS TRANSPORT is recovered by the SMSF.
private def submit : Tpdu :=
  .submit { rejectDuplicates := false, statusReportRequest := true, udhi := false,
            replyPath := false, mr := 7, destination := ⟨1, 1, .digits [3, 3, 6, 1, 2]⟩, pid := 0, dcs := 0,
            validity := .relative 167, ud := ⟨5, [0xE8, 0x32, 0x9B, 0xFD, 0x06]⟩ }

#guard FiveGs.receiveBody FiveGLean.TS24501.Msg.ulNasTransport .transparent .toSc .data
    (FiveGs.uplinkBody (FiveGs.payload .transparent submit)) = some submit

end FiveGLean.TS23040
