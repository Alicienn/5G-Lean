/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.Fr22
import FiveGLean.TS37213.Sidelink

/-!
# Executable checks for the TS 37.213 models
-/

namespace FiveGLean.TS37213

private def idle : Obs := { idle := true }
private def busy : Obs := { idle := false }

-- Priority class 1 DL: m_p = 1, so T_d is 25 µs and 2 sensing slots.
#guard deferUs (dlRow .p1).mp = 25
-- N_init = 2: defer (2 slots), then two counted slots.
#guard lbtRun 2 (lbtStart 2 2) [idle, idle, idle, idle] = .granted
#guard lbtRun 2 (lbtStart 2 2) [idle, idle, idle] = .counting 1
-- A busy slot freezes the counter and needs a new defer duration.
#guard lbtRun 2 (lbtStart 2 2) [idle, idle, busy] = .deferring 2 1
#guard lbtRun 2 (lbtStart 2 2) [idle, idle, busy, idle, busy, idle, idle, idle] = .granted
-- Zero counter: the defer duration alone.
#guard lbtRun 4 (lbtStart 4 0) [idle, idle, idle, idle] = .granted
-- The counter is not decremented during the node's own discovery burst.
#guard lbtRun 1 (.counting 3) [{ idle := true, ownDiscovery := true }] = .counting 3

-- Contention windows.
#guard nextAllowed (dlRow .p3) 15 = 31
#guard nextAllowed (dlRow .p3) 63 = 63
#guard (increaseAll dlRow (resetAll dlRow)) .p4 = 31
#guard (drawWithK (dlRow .p1) 2 ⟨7, 1⟩ 100).2 = ⟨3, 0⟩
#guard (drawWithK (dlRow .p1) 2 ⟨7, 0⟩ 100).2 = ⟨7, 1⟩
#guard enbHarqDecision [true, true, true, true, false] = .increase
#guard enbHarqDecision [true, true, true, false, false] = .reset
#guard responses (.otherCell false) [.dtx, .nackDtx] 2 = [true, true]
#guard enbUlOnlyDecision 0 10 [(1, false), (2, false)] = .increase
#guard gnbDecision { feedback := some { tb := [false, true] } } = .reset
#guard gnbDecision { feedback := some { cbg := false :: List.replicate 9 true } } = .reset
#guard gnbDecision { feedback := none, includesRetx := true } = .increase
#guard gnbDecision { feedback := none, includesRetx := true, withinTw := true } = .keep
#guard refDurationEnd [⟨14, 28, false, true⟩, ⟨28, 40, true, true⟩] = some 28
#guard twMs false 3 = 5 ∧ twMs false 6 = 7
#guard recompute (resetAll ulRow) [false, false] .p3 = 63
#guard slDecision (.groupcastRatio 8 10 80) = .reset
#guard slDecision (.unicast [true, false]) = .increase

-- Occupancy time and bursts: gaps of 20 µs are counted, and split bursts.
#guard occupancyTime cotGapMax [⟨0, 100⟩, ⟨120, 200⟩, ⟨250, 260⟩] = 100 + 20 + 80 + 10
#guard (bursts [⟨0, 100⟩, ⟨116, 200⟩, ⟨217, 260⟩]).length = 2

-- Energy detection: 20 MHz, 23 dBm transmit power, no discovery burst.
#guard dlMax false none false false false 23000 0 = -71990
#guard dlMax false none false false false 13000 0 = -61990
#guard clearedMax none 0 = -51990
#guard fr22Max 40000 40000 0 = -80000

-- Multiple channels.
#guard typeA2Counter [3, 15, 7] [1, 20, 2] = [4, 4, 4]
#guard carrierTransmittable false [true, false] = [false, false]
#guard otherChannelIdle [(true, true), (false, false)]

-- Uplink.
#guard ulAccessType .configuredPusch (some .type2a) = .type1
#guard ulAccessType .grantPusch (some .type2a) = .type2a
#guard nextAttemptType .type2b .type1 = .type2a
#guard ongoingForPusch .p2 .p3 = .terminate
#guard ongoingForPusch .p3 .p2 = .useForDci
#guard tco .p1 false [10, 30, 100] = 2000 + 130
#guard indicableType2 16 = [.type2b, .type2c]

-- Semi-static: period of 4 ms, idle 200 µs.
#guard idleUs 4000 = 200 ∧ maxCotUs 4000 = 3800
#guard gnbPeriodStartsUs 4 = [0, 4000, 8000, 12000, 16000]
#guard gnbInitiates 4000 4000 true ⟨4000, 6000⟩
#guard associate ⟨false, true, true, true, false⟩ = .gnbCot
#guard associate ⟨true, false, false, false, false⟩ = .drop
#guard crossUeMid true true 20 = .sendIfIdle .immediately

-- FR2-2.
#guard Fr22.run 2 [idle, idle, idle] = .granted
#guard Fr22.reverseDirection false 20 8 = .t2
#guard Fr22.exemptionBudgetOk [⟨0, 6000⟩, ⟨50000, 54000⟩]
#guard !Fr22.exemptionBudgetOk [⟨0, 6000⟩, ⟨50000, 55000⟩]

-- Sidelink.
#guard Sl.highestCapc [.p2, .p4, .p1] = .p4
#guard Sl.shareWindow (Sl.mkCotInfo ⟨1, 2⟩ .unicast .p2 5 [0]) 10 1 = some (12, 15)
#guard Sl.unicastAfterUnicast (Sl.mkCotInfo ⟨1, 2⟩ .unicast .p2 5 [0]) ⟨2, 1⟩

end FiveGLean.TS37213
