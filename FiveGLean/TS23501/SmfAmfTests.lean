/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.SmfAmf

/-!
# Tests for TS 23.501 AMF/SMF interaction, roaming, packet filters, and PDU-set QoS
-/

namespace FiveGLean.TS23501.Tests

open FiveGLean.TS23501

#guard SmfAmfMayEstablish .registered
#guard !SmfAmfMayEstablish .deregistered
#guard SmfAmfN2Participants .sessionHandover 7 7 == (true, true)
#guard SmfAmfN2Participants .qosFlowChange 7 8 == (true, false)
#guard !SmfAmfSendDlNotification
  { ueUnreachable := true, reachableOnlyRegulatory := false,
    sessionRegulatoryPrioritized := false }
#guard !SmfAmfSendDlNotification
  { ueUnreachable := false, reachableOnlyRegulatory := true,
    sessionRegulatoryPrioritized := false }
#guard SmfAmfSendDlNotification
  { ueUnreachable := false, reachableOnlyRegulatory := true,
    sessionRegulatoryPrioritized := true }
#guard SmfAmfRequestLocation true false
#guard !SmfAmfRequestLocation true true
#guard SmfAmfWlanAccessPoint.wf
  { ssid := some "network", bssid := some "00:11:22:33:44:55" }
#guard SmfAmfIpFilterSupport.length == 7
#guard SmfAmfEthernetFilterSupport.length == 6
#guard SmfAmfPduSetHandlingEnabled { ulPsihi := some true }
#guard SmfAmfPduSetHandlingEnabled
  { ulPsdb := some 10, dlPserNumerator := some 1 }
#guard !SmfAmfPduSetHandlingEnabled { ulPsdb := some 10 }
#guard SmfAmfPsdbUpperBound 20 19
#guard !SmfAmfPsdbUpperBound 20 21

end FiveGLean.TS23501.Tests
