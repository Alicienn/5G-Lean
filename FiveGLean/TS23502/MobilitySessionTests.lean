/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Atsss
import FiveGLean.TS23502.ISmf
import FiveGLean.TS23502.CIoTData
import FiveGLean.TS23502.ContextTransfer

/-! Executable tests of the ATSSS, I-SMF, CIoT and context transfer models. -/

namespace FiveGLean.TS23502.MobilitySessionTests

open Atsss ISmf CIoT ContextTransfer

#guard !amfAcceptsMa ⟨true, false, false⟩
#guard !amfAcceptsMa ⟨false, true, true⟩
#guard !mayEstablish .threeGpp true false
#guard mayEstablish .nonThreeGpp true false
#guard downlinkAccess (some 10) (some 5) == some .nonThreeGpp
#guard smfUpgrade ⟨true, true, false, true, true, true⟩
#guard onHrMove .changeVplmn { hSupportsVsmfChange := false } == .release
#guard targetDnai [1, 2, 3] (· == 2) == some 2
#guard endMarkers [7, 8] 1 == [7, 8]
#guard segment 2 [1, 2, 3, 4, 5] == [[1, 2], [3, 4], [5]]
#guard afterUplink .noFurtherData false == .endIndication
#guard wakeUpCells none 3 == []
#guard activeAt { enabled := true, activeTimes := [(1, 5)] } 6 == false

end FiveGLean.TS23502.MobilitySessionTests
