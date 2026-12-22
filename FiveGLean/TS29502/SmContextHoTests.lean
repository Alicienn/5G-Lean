/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.SmContextHo

/-! # TS 29.502 handover transition examples -/

namespace FiveGLean.TS29502.SmContextHoTests

open FiveGLean.TS29502

def oldTunnel : HoTunnel := { address := 1, teid := 10 }
def newTunnel : HoTunnel := { address := 2, teid := 20 }
def initial : HoContext :=
  { activeDownlink := oldTunnel, previousDownlink := oldTunnel,
    targetDownlink := some newTunnel, targetServingNfId := some 7,
    servingNfId := some 3 }

#guard (hoBeginPreparation initial { targetId := 9, targetServingNfId := some 7 }).hoState == .preparing
#guard (hoPrepared initial newTunnel).hoState == .prepared
#guard (hoComplete initial).activeDownlink == newTunnel
#guard (hoComplete initial).targetServingNfId == none
#guard (hoCancel initial).activeDownlink == oldTunnel
#guard (hoCancel initial).targetServingNfId == none
#guard (hoPreparationTimeout initial).userPlaneActive == false
#guard (hoChangeAccess initial .accessNon3gpp).access == .accessNon3gpp
#guard hoLadnPresence true none == false
#guard hoLadnPresence false none == true

end FiveGLean.TS29502.SmContextHoTests
