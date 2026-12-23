/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.Mobility.Admission
import FiveGLean.TS36423.Mobility.Context
import FiveGLean.TS36423.Mobility.Status
import FiveGLean.TS36423.Mobility.Release

/-!
# Executed X2 handover scenarios (TS 36.423 clause 8.2)
-/

namespace FiveGLean.TS36423.Mobility.Tests

open FiveGLean.TS36423.Mobility

private def policy : TargetPolicy := { ciphering := [2, 1, 0], integrity := [2, 1] }

private def cell : TargetCell := { plmns := [1] }

private def request : HandoverRequest :=
  { targetCell := 5
    capabilities := { ciphering := [1, 2], integrity := [1, 2, 7] }
    restrictedPlmn := some 1
    erabs := [{ id := 1, dlForwarding := true }, { id := 2, gbrQci := true },
      { id := 3, integrity := some .required }, { id := 4 }, { id := 4 }] }

private def answer (r : HandoverRequest) : Option (List Nat × List Reason × Option Reason) :=
  match handleRequest policy cell (fun _ _ => false) r with
  | .ok a => some (a.admitted.map (·.id.val), a.notAdmitted.map (·.2), none)
  | .error f => some ([], [], some f.reason)

/- A GBR bearer without GBR information and a duplicated ID, listed once, are not admitted. -/
#guard answer request = some ([1, 3], [.invalidQosCombination, .multipleErabIdInstances], none)
#guard answer { request with restrictedPlmn := some 9 } = some ([], [], some .plmnNotSupported)
#guard answer { request with erabs := [{ id := 2, gbrQci := true, gbrInfo := true }] }
  = some ([], [], some .noNonGbrErab)
#guard answer { request with cho := some { newEnbUeId := some 3, replace := true } }
  = some ([], [], some .choNotPrepared)

private def source : SourceUe := {}

/- Immediate handover: acknowledged, then released. -/
#guard (source.run [.prepare 5 false, .ack 5 none]).overall
#guard (source.run [.prepare 5 false, .ack 5 none, .contextRelease]).context = false
/- A second immediate handover does not start while one is pending. -/
#guard (source.run [.prepare 5 false, .prepare 6 false]).preparing = [5]
/- After expiry, the late acknowledgement is ignored. -/
#guard (source.run [.prepare 5 false, .prepExpiry 5, .ack 5 none]).prepared = []
/- Conditional handover: several cells, up to the target's maximum. -/
#guard (source.run [.prepare 5 true, .ack 5 (some 2), .prepare 6 true, .ack 6 none,
  .prepare 7 true]).prepared = [6, 5]
#guard (source.run [.prepare 5 true, .prepare 6 true, .ack 5 none, .ack 6 none,
  .handoverSuccess 6 true]).prepared = [6]
/- A conditional cancel before the success means that the UE executed the handover. -/
#guard (source.run [.prepare 5 true, .ack 5 none, .condCancel none,
  .handoverSuccess 5 false]).executed

private def prepared : Prepared :=
  [{ oldUeId := 1, newUeId := 2, cells := [5, 6], conditional := true }]

#guard (cancelPreparation prepared (handoverCancel 1 (some 2) 0 (some [5]))).map (·.cells)
  = [[6]]
#guard cancelPreparation prepared (handoverCancel 1 (some 2) 0 none) = []
#guard cancelPreparation prepared (handoverCancel 9 none 0 none) = prepared
#guard earlyStatusAccepted prepared 2
#guard statusAccepted prepared 3 = false

private def items : List StatusItem :=
  [{ erab := 1, dlCount := some { base := ⟨10, 0⟩, extended := some ⟨40000, 0⟩ } }]

#guard (useStatus {} items).map (·.firstDlSn) = [some 40000]
#guard (useStatus { supportsExtended := false } items).map (·.firstDlSn) = [some 10]
#guard useStatus { fullConfiguration := true } items = []
#guard mayDeliverUl (some 3) 2 = false

/-! ## Sequences that the audit found mishandled -/

/-- Two candidate cells at the maximum, then a replacement of one of them. -/
def choReplaceRun : SourceUe :=
  ({} : SourceUe).run [.prepare 1 true, .ack 1 (some 2), .prepare 2 true, .ack 2 (some 2),
    .prepare 1 true, .ack 1 (some 2)]

-- The replacement is possible at the maximum and the cell is listed once.
#guard choReplaceRun.prepared == [1, 2]

-- The UE returns, then the target's release arrives late: the source goes on serving.
#guard (({} : SourceUe).run
  [.prepare 1 false, .ack 1 none, .ueReturns, .contextRelease]).context

-- A cancel that names the New eNB UE X2AP ID leaves the other preparation of the same Old ID.
#guard cancelPreparation [{ oldUeId := 1, newUeId := 2, cells := [5] },
    { oldUeId := 1, newUeId := 3, cells := [6] }]
    { oldUeId := 1, newUeId := some 2, cause := 0 } ==
  [{ oldUeId := 1, newUeId := 3, cells := [6] }]

end FiveGLean.TS36423.Mobility.Tests
