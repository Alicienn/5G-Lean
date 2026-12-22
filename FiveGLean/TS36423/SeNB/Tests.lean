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

end FiveGLean.TS36423.SeNB
