/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.ConfigUpdate
import FiveGLean.TS36423.EnDc.Coordination
import FiveGLean.TS36423.EnDc.Management
import FiveGLean.TS36423.EnDc.Signalling

/-!
# Executed scenarios of the EN-DC interface procedures (TS 36.423 clause 8.7)
-/

namespace FiveGLean.TS36423.EnDc.InterfaceTests

open FiveGLean.TS36423.EnDc

private def cellA : ServedCell := { cgi := 1, neighbours := [7, 8] }
private def cellB : ServedCell := { cgi := 2, sulInfo := some 3, tddConfig := some 4 }
private def gnb : LocalNode := { cells := [cellA, cellB], maxPeerCells := 2 }
private def request : SetupRequest :=
  { cells := [{ cgi := 10 }], wantedCells := some [2] }

private def answer (r : SetupRequest) : Option (List Nat × Bool × Option Nat) :=
  match respondSetup {} gnb true r with
  | .ok (_, a) => some (a.cells.map (·.cgi), a.partialList, none)
  | .error f => some ([], false, f.maxServedCells)

/- A partial list is announced as such. -/
#guard answer request = some ([2], true, none)
#guard answer { request with wantedCells := none } = some ([1, 2], false, none)
/- A too large request fails with the maximum, and a larger retry is refused. -/
#guard answer { cells := [cellA, cellB, { cgi := 3 }] } = some ([], false, some 2)
#guard (({} : Initiator SetupRequest).failed 0
    { cause := .unspecified, maxServedCells := some 2 }).mayInitiate 0 request 3 = false
#guard (({} : Initiator SetupRequest).failed 10
    { cause := .unspecified, timeToWait := some 5 }).mayInitiate 14 request 1 = false
#guard (({} : Initiator SetupRequest).failed 10
    { cause := .unspecified, timeToWait := some 5 }).mayInitiate 15 request 1 = true

private def peer : PeerState :=
  { data := { cells := [cellA, cellB] }, associations := [{ endpoint := ⟨5, 36422⟩ }] }

private def update : ConfigUpdate :=
  { modify := [(2, { cgi := 2, neighbours := [9] })]
    delete := [1]
    add := [{ cgi := 3 }]
    tnlaRemove := [{ ip := 5 }]
    tnlaAdd := [{ ip := 6 }, { ip := 7, port := some 1 }] }

private def updated : PeerState := applyUpdate {} (fun e => e.port == 36422) update peer

#guard updated.data.cells.map (·.cgi) = [2, 3]
/- The modified cell keeps the TDD configuration and takes the new neighbour list. -/
#guard updated.data.cells.head? = some { cgi := 2, tddConfig := some 4, neighbours := [9] }
#guard updated.associations.map (·.endpoint) = [⟨6, 36422⟩]
#guard tnlaReport (fun e => e.port == 36422) update.tnlaAdd = ([⟨6, 36422⟩], [⟨7, 1⟩])

#guard (match activateCells (· == 1) [1, 2] with | .ok l => l == [1] | .error _ => false)
#guard (match activateCells (fun _ => false) [1] with | .error _ => true | .ok _ => false)

private def ues : List (EndcUe Unit) :=
  [{ sgnbUeId := some 1, s1apId := 11, ue := () },
   { sgnbUeId := some 2, s1apId := 12, ue := () }]

#guard (ues.filter (fun u => !listed [{ sgnbUeId := some 2 }, { s1apId := some 99 }] u)).map
    (·.s1apId) = [11]

#guard [true, true, false].foldl overloadStep false = false

private def measure : StatusRequest :=
  { measurement := 1, registration := .start, reports := enGnbReportBits, cells := [1] }

private def measurements : List Measurement := (handleStatusRequest (· < 5) [] measure).1

#guard measurements.map (·.cells) = [[1]]
#guard (handleStatusRequest (· < 5) measurements
    { measurement := 1, registration := .add, cells := [1, 2] }).1.map (·.cells) = [[1, 2]]
#guard (handleStatusRequest (· < 5) measurements
    { measurement := 1, registration := .add, cells := [9] }).2 = false
#guard (reportUpdate measurements 1).isSome
#guard (reportUpdate (stopMeasurement measurements 1) 1).isNone

#guard snReceiveRrc true true false { splitSrb := some 3 } = [.toUe 3]
#guard snReceiveRrc true true false { splitSrb := some 3, deliveryStatus := some 1 } = []
#guard mnReceiveRrc true [1, 2, 3] { deliveryStatus := some 2 } = ([3], false)

end FiveGLean.TS36423.EnDc.InterfaceTests
