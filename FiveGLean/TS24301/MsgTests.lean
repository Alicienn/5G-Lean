/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.MsgUeRequests
import FiveGLean.TS24301.MsgTauAccept
import FiveGLean.TS24301.MsgNetwork
import FiveGLean.TS24301.MsgEsm
import FiveGLean.TS24301.MsgCoding
import FiveGLean.TS24301.MsgStorage

/-! Tests of the conditional message elements, coding rules and storage. -/

namespace FiveGLean.TS24301.Messages

#guard attachPsm { ueIncludedT3324 := true, supportsPsm := true, acceptsPsm := true } = [.t3324]
#guard attachPsm { supportsPsm := true, acceptsPsm := true } = []
private def wusCase : Accept :=
  { ueSupportsWus := true, mmeSupportsWus := true, mmeAcceptsWus := true, emergency := true }
#guard attachWus wusCase = []
#guard (t3412Rule .normal false).mandatory
#guard (t3412Rule .periodic true).mandatory
#guard featureSupport none = ⟨0, none⟩
#guard t3423Value none 54 = 54
private def signatureCase : Ue :=
  { holdsPtmsiSignature := true, holdsPtmsiRai := true, tinDeleted := true }
#guard attachSignature signatureCase = [.oldPtmsiSignature]
#guard attachSignature { signatureCase with attachWithImsi := true, newPlmn := true } = []
#guard tauCapabilities {} {} = [.ueNetworkCapability]
#guard (tauSrvcc {} {}) = [.oldGutiType]
#guard failureParameter 21 [1] = some [1]
#guard failureParameter 20 [1] = none
#guard serviceRejectTimers { cause := 39 } = [.t3442]
#guard Esm.connectivityRejectBackoff 28 (some 5) = none
#guard Esm.connectivityRejectBackoff 26 (some 5) = some 5
#guard Esm.connectivityRejectReattempt 66 false
#guard !Esm.connectivityRejectReattempt 26 true
#guard Esm.requestElements { wishesProtectedData := true } = [.pco]
#guard Esm.requestElements { wishesProtectedData := true, nbS1 := true } = [.extendedPco]
#guard Esm.extendedQosIe true [10, 300] 255
#guard !Esm.extendedQosIe true [10] 255
#guard Coding.interpretHeader 14 = 12
#guard Coding.selectableEbi false 3 = false
#guard Coding.wellRepeated [] [1, 2, 1] = false
#guard Coding.toEutraOctet7 true 5 = 13
#guard (Storage.addDcn [⟨1, 2⟩] ⟨1, 3⟩) = [⟨1, 3⟩]
#guard Storage.usableValue 1 2 7 = none
#guard Storage.indicate [(7, 3), (8, 1)] [7, 8] = .category 1
#guard Storage.indicate [] [7] = .uncategorized
#guard !Storage.allowedWhileBarred 2 (.category 2)
#guard Storage.allowedWhileBarred 2 (.category 1)

end FiveGLean.TS24301.Messages
