/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.SeNB.Machines

/-!
# LTE dual connectivity: executable scenarios (TS 36.423 clause 8.6)
-/

namespace FiveGLean.TS36423.SeNB

/-- Addition accepted, then reported by the MeNB: `TDcoverall` is started and stopped. -/
def additionRun : SeNbUe × List SeNbAction :=
  let (s, a) := ({} : SeNbUe).onAdditionAccepted
  let (s', b) := s.onReconfigurationComplete
  (s', a ++ b)

#guard additionRun.2 == [.startTdcOverall, .stopTdcOverall]
#guard additionRun.1.context && additionRun.1.tdcOverall.isNone

#guard (({} : SeNbUe).onAdditionAccepted.1.onOverallExpiry).2 ==
  [.reconfigurationNotApplied, .startRelease]

#guard (({} : SeNbUe).onReleaseRequest false false).2 == []

#guard (({ context := true, userData := true } : SeNbUe).onReleaseRequest false true).2 ==
  [.stopUserData, .makeBeforeBreak, .releaseResources]

#guard (({ context := true } : SeNbUe).onReleaseRequest true false).1.context

#guard (({} : MeNbUe).onRequest .addition).1.onPrepExpiry.2 == [.startRelease]

#guard (({} : MeNbUe).onRequired true false []).2 == [.confirm]

#guard (({ prepared := true } : MeNbUe).onRequired true false []).2 == [.refuse]

#guard releaseTunnels true (some 1) (some 2) == (none, some 2)

#guard acceptableWhileModifying true false false false
#guard !acceptableWhileModifying true false false true

-- No E-RAB can be admitted: the addition is rejected, not acknowledged.
#guard match handleAddition { ciphering := [1, 0], admits := fun _ => false }
    { erabs := [{ id := 1 }], ciphering := [1], securityKey := 0 } with
  | .error .noRadioResources => true
  | _ => false

-- A modification that only changes the security algorithms is not rejected.
#guard modificationRejection { ciphering := [1, 0] } { ciphering := some [1] } == none

-- After a reconfigured modification the SeNB initiated modification is confirmed again.
#guard ((((({} : MeNbUe).step (.request .modification)).1.step (.ack 1 [])).1.step
  .reconfigurationDone).1.step (.required true false [])).2 == [.confirm]

-- After the release a late acknowledgement is ignored.
#guard ((((({} : MeNbUe).step (.request .addition)).1.step .startRelease).1.step
  (.ack 1 [1])).2 == [])

end FiveGLean.TS36423.SeNB
