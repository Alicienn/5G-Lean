/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.Global.ConfigUpdate
import FiveGLean.TS36423.Global.Load
import FiveGLean.TS36423.Global.Other
import FiveGLean.TS36423.Global.ResourceStatus

/-!
# Executed scenarios of the X2 global procedures (TS 36.423 clauses 8.3 to 8.5)
-/

namespace FiveGLean.TS36423.Global.Tests

open FiveGLean.TS36423.Global

private def load : LoadState :=
  ({} : LoadState).receive { abs := some [3], naics := some (.active 7), comp := some ⟨1, none⟩ }

#guard isAlmostBlank load 3
/- An update without ABS keeps it, inactive NAICS drops it. -/
#guard isAlmostBlank (load.receive { naics := some .inactive }) 3
#guard (load.receive { naics := some .inactive }).info.naics = none
/- A CoMP update applies from its start subframe on. -/
private def later : LoadState := load.receive { comp := some ⟨2, some 100⟩ }
#guard (validAt later.info.comp later.previousComp 50).map (·.value) = some 1
#guard (validAt later.info.comp later.previousComp 100).map (·.value) = some 2

private def peer : EnbPeer :=
  { config := { cells := [{ ecgi := 1 }, { ecgi := 2 }], guGroupIds := [5] } }

private def update : EnbConfigUpdate :=
  { add := [{ ecgi := 3 }], modify := [(2, { ecgi := 2, neighbours := [(9, none)] })],
    delete := [1], guGroupAdd := [6], guGroupDelete := [5],
    coverage := [{ cell := 2, coverageState := 1, planned := true },
      { cell := 3, coverageState := 2 }] }

private def updated : EnbPeer := applyEnbUpdate update peer

#guard updated.config.cells.map (·.ecgi) = [2, 3]
#guard updated.config.guGroupIds = [6]
#guard updated.planned = [(2, 1)]
#guard updated.active = [(3, 2)]
#guard applyEnbUpdate {} peer = peer

private def request : EnbStatusRequest :=
  { registration := .start, enb1Id := 1, reports := [.radioResource, .rsrp], cells := [1],
    periodicity := some 10, rsrpPeriodicity := some 10 }

private def measurements : List EnbMeasurement := (handleEnbStatus (· != .rsrp) 4 [] request).1

private def cause (r : EnbStatusRequest) (l : List EnbMeasurement) : Option StatusCause :=
  match (handleEnbStatus (fun _ => true) 4 l r).2 with
  | .ok _ => none
  | .error c => some c

/- Without the Partial Success Indicator a partial admission fails. -/
#guard measurements = []
#guard (handleEnbStatus (· != .rsrp) 4 [] { request with partialSuccess := true }).1.map
    (·.reports) = [[.radioResource]]
#guard cause request [] = none
#guard cause { request with reports := [] } [] = some .reportCharacteristicsEmpty
#guard cause { request with periodicity := none } [] = some .noReportPeriodicity
#guard cause request (handleEnbStatus (fun _ => true) 4 [] request).1
    = some .existingMeasurementId
#guard cause { registration := .add, enb1Id := 1, cells := [1] } [] =
    some .unknownEnbMeasurementId
#guard cause { registration := .add, enb1Id := 1, enb2Id := some 4, cells := [1] }
    (handleEnbStatus (fun _ => true) 4 [] request).1 = some .cellNotAvailable

#guard (identify [{ resumeId := 1, cRnti := 2, shortMacI := 3, pci := 4, servingPlmn := 5 }]
    { cRnti := some 2, resumeId := some 9, shortMacI := 3, failureCellPci := 4, newCell := 0,
      newPlmn := 6 }).isSome

end FiveGLean.TS36423.Global.Tests
