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
#guard downlinkByReport (· == .nonThreeGpp) .threeGpp == some .nonThreeGpp
#guard releaseAfterMoveToEps false (some .threeGpp) ⟨some .epc, some .epc⟩ == ⟨none, some .epc⟩
#guard releaseAfterMoveToEps true (some .threeGpp) ⟨some .epc, some .epc⟩ == ⟨some .epc, some .epc⟩
#guard allowedUeProcedures false == []
#guard homeRoutedAtsss .ethernet .rejectSession ⟨true, false, false, true⟩ == none
#guard pathSwitchSteps false true true true [4] ==
  [.releaseUserPlane 4, .releaseOldContext, .registerOnNew]
#guard pathSwitchSteps true true true true [4] == [.registerOnNew]
#guard (resourceTransfers .threeGpp false [] []).length == 1
#guard mayProvideAtsss false ⟨some .epc, some .fiveGc⟩ == false
#guard smfUpgrade ⟨true, true, false, true, true, true⟩
#guard onVsmfChange true { hSupportsVsmfChange := false } == .release
#guard targetDnais [1, 2, 3] (· != 2) (some 3) == [3]
#guard decideDnai (some 2) [1, 3] == none
#guard (endMarkers true [7, 8] 0).map (·.tunnel) == [7, 8]
#guard endMarkers false [7] 0 == []
#guard segment 2 [1, 2, 3, 4, 5] == [[1, 2], [3, 4], [5]]
#guard (endReply true .noFurtherData false true).map (·.endIndication) == some true
#guard endReply false .noFurtherData false true == none
#guard wakeUpCells true true true none 3 == []
#guard wakeUpCells true false true (some []) 3 == []
#guard extendedBufferingTime (some 9) true 4 == some 9
#guard activeAt { enabled := true, activeTimes := [(1, 5)] } 6 == false
#guard sendReconnection true false ==
  some ("UE", "UE Configuration Update", "UE reconnection indication")
#guard sendReconnection false true == none

end FiveGLean.TS23502.MobilitySessionTests
