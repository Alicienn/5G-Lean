/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.System

/-!
# Executed EN-DC scenarios over X2

SgNB addition with the LTE UE, modification, timer expiries, release and change, run through
the MeNB, en-gNB and UE models.
-/

namespace FiveGLean.TS36423.EnDc.Tests

open FiveGLean.TS36423.EnDc

/-- A split bearer with its PDCP entity at the en-gNB (option 3x). -/
def bearer : ErabToAdd :=
  { id := 5, config := ⟨true, true, true⟩, security := some .preferred, dlForwarding := true,
    s1UlTunnel := some 100, meNbDlAtMcg := some 200 }

def request : AdditionRequest :=
  { erabs := [bearer], capabilities := ⟨[1, 2], [1, 2]⟩, ies := { securityKey := some 42 } }

/-- The network after an SgNB addition. -/
def addedNet : Net := Net.settle {} 10 (Net.mnStep {} {} (.addSn request))

-- The SgNB is added: the en-gNB holds the bearer, no timer runs and no message is in flight.
#guard addedNet.mn.added && addedNet.mn.tdcPrep.isNone && addedNet.sn.tdcOverall.isNone
#guard addedNet.sn.erabs == [(5, ⟨true, true, true⟩)] && addedNet.mn.erabs == addedNet.sn.erabs
#guard addedNet.toSn.isEmpty && addedNet.toMn.isEmpty
-- The UE has the NR secondary cell group.
#guard (ueRun addedNet.ue).1.st.cfg.endc.scg
-- The first configured algorithms that the UE supports are chosen.
#guard (addedNet.sn.context.bind (·.ciphering)) == some 2
#guard (addedNet.sn.context.bind (·.integrity)) == some 2

/-- Without the answer of the en-gNB, `TDCprep` expires and the MeNB releases. -/
def lostAnswer : Net :=
  Net.run {} {} [.mn (.addSn request), .deliver, .mn .tdcPrepExpiry]

#guard lostAnswer.mn.tdcPrep.isNone && lostAnswer.mn.releasing
#guard lostAnswer.toSn == [.releaseRequest { cause := .tDcPrepExpiry }]

/-- Without `SGNB RECONFIGURATION COMPLETE`, `TDCoverall` expires and the en-gNB asks for the
release, which the MeNB confirms. -/
def lostComplete : Net :=
  Net.run {} {} [.mn (.addSn request), .deliver, .sn .tdcOverallExpiry]

#guard lostComplete.sn.releasing
#guard (Net.settle {} 10 lostComplete).mn.added == false
#guard (Net.settle {} 10 lostComplete).sn.context.isNone

/-- A MeNB initiated release after the addition: the en-gNB context goes away. -/
def releasedNet : Net := Net.settle {} 10 (Net.mnStep {} addedNet (.releaseSn {}))

#guard releasedNet.sn.context.isNone && !releasedNet.mn.added && releasedNet.mn.releaseClock
#guard releasedNet.snLog.contains .stopUserData

/-- The cause of a rejection. -/
def rejection {α : Type} : Except Cause α → Option Cause
  | .error c => some c
  | .ok _ => none

/-- A duplicated E-RAB ID fails that E-RAB, and with no other E-RAB the request is
rejected. -/
def duplicatedRequest : AdditionRequest := { request with erabs := [bearer, bearer] }

#guard rejection (handleAddition {} duplicatedRequest) == some .multipleErabIdInstances

/-- Integrity protection "required" on an en-gNB without support rejects the bearer. -/
def requiredRequest : AdditionRequest :=
  { request with erabs := [{ bearer with security := some .required }] }

#guard rejection (handleAddition { supportsIntegrity := false } requiredRequest) ==
  some .upIntegrityProtectionNotPossible

/-- An en-gNB without a common algorithm rejects the request. -/
def noAlgorithmRequest : AdditionRequest := { request with capabilities := ⟨[1], []⟩ }

#guard rejection (handleAddition {} noAlgorithmRequest) ==
  some .encryptionAndOrIntegrityProtectionAlgorithmsNotSupported

/-- An SgNB initiated change: confirmed, the en-gNB stops providing user data. -/
def changedNet : Net :=
  Net.settle {} 10 (Net.snStep {} addedNet (.startChange { target := 7 }))

#guard !changedNet.sn.userData && changedNet.sn.tdcOverall.isNone
#guard changedNet.snLog.contains .stopUserData

/-- During a handover the MeNB refuses a change. -/
def refusedNet : Net :=
  Net.settle {} 10
    (Net.snStep {} (Net.mnStep {} addedNet .handoverStarted) (.startChange { target := 7 }))

#guard refusedNet.sn.userData && refusedNet.sn.tdcOverall.isNone

/-- An SgNB initiated modification that the MeNB confirms. -/
def snModifiedNet : Net :=
  Net.settle {} 10 (Net.snStep {} addedNet
    (.startModification { toModify := [{ id := 5, config := ⟨true, false, true⟩ }] }))

#guard snModifiedNet.sn.tdcOverall.isNone && snModifiedNet.mn.erabs == [(5, ⟨true, false, true⟩)]

/-- An en-gNB that offers a duplication tunnel the MeNB did not provide: the MeNB sends its
tunnel with a modification before the reconfiguration completes, and the E-RAB stays. -/
def duplicationNet : Net :=
  let p : NetPolicy := { sn := { unsolicitedDuplication := fun _ => true } }
  let mnBearer : ErabToAdd := { id := 3, config := ⟨false, true, true⟩ }
  Net.settle p 10 (Net.mnStep p {} (.addSn { request with erabs := [mnBearer] }))

#guard duplicationNet.sn.erabs == [(3, ⟨false, true, true⟩)]
#guard duplicationNet.sn.awaitingMeNbTunnel.isEmpty

/-- The same without the MeNB tunnel before the reconfiguration completes: the en-gNB releases
the E-RAB. -/
def unansweredNet : Net :=
  let p : NetPolicy := { sn := { unsolicitedDuplication := fun _ => true } }
  let mnBearer : ErabToAdd := { id := 3, config := ⟨false, true, true⟩ }
  Net.run p {} [.mn (.addSn { request with erabs := [mnBearer] }), .deliver,
    .sn (.rx (.reconfigurationComplete none))]

#guard unansweredNet.sn.erabs.isEmpty && unansweredNet.snLog.contains (.releaseErab 3)

/-! ## Sequences that the audit found mishandled -/

-- After a confirmed SgNB initiated modification both nodes hold the same configuration.
#guard snModifiedNet.sn.erabs == snModifiedNet.mn.erabs

/-- The MeNB releases the SgNB before the addition is acknowledged. -/
def releasedEarlyNet : Net :=
  Net.settle {} 10 (Net.run {} {} [.mn (.addSn request), .mn (.releaseSn {})])

-- The late acknowledgement does not bring the SgNB back.
#guard !releasedEarlyNet.mn.added && releasedEarlyNet.mn.tdcPrep.isNone
#guard releasedEarlyNet.sn.context.isNone

end FiveGLean.TS36423.EnDc.Tests
