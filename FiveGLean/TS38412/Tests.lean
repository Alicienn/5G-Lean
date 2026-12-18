/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38412.Machine

/-!
# TS 38.412: tests of the transport checker and of the monitor
-/

namespace FiveGLean.TS38412.Tests

/-- A conforming configuration: two associations (the second added at the AMF's request
on a dynamic port, restricted to UE-associated signalling), one non UE-associated stream
pair on the first and two UE-associated pairs. -/
def good : Config where
  assocs := [{ id := 1 }, { id := 2, dynamic := true, destPort := 50000, restriction := .ueOnly }]
  reservations :=
    [{ assoc := 1, stream := 0, kind := .nonUe },
     { assoc := 1, stream := 1, kind := .ue }, { assoc := 2, stream := 1, kind := .ue }]

#guard checkNgc good == []
#guard shallViolations good == []

-- PPID in little-endian, wrong port, AMF-initiated association
#guard checkAssoc {} { id := 1, ppidWire := [60, 0, 0, 0] } == [.ppidByteOrder 1]
#guard checkAssoc {} { id := 1, ppidWire := [0, 0, 0, 61] } == [.wrongPpid 1]
#guard checkAssoc {} { id := 3, destPort := 50000 } == [.wrongDestPort 3]
#guard checkAssoc {} { id := 3, initiator := .amf } == [.notEstablishedByRan 3]
-- DTLS over SCTP uses its own PPID
#guard checkAssoc {} { id := 3, dtls := true, ppidWire := [0, 0, 0, 47] } == []
#guard ppidBE 60 == [0, 0, 0, 60]
#guard ppidBE 4294967295 == [255, 255, 255, 255]

-- stream reservations
#guard checkStreams [{ id := 1 }] [] == [.noNonUeStream, .noUeStream]
#guard checkStreams [{ id := 1 }]
    [{ assoc := 1, stream := 0, kind := .nonUe }, { assoc := 1, stream := 1, kind := .ue }]
  == [.fewUeStreams]
#guard checkStreams [{ id := 1 }, { id := 2 }]
    [{ assoc := 1, stream := 0, kind := .nonUe }, { assoc := 2, stream := 3, kind := .nonUe },
     { assoc := 1, stream := 1, kind := .ue }, { assoc := 1, stream := 2, kind := .ue }]
  == [.manyNonUePairs]
-- AMB-6501: the same configuration under both readings of "a single pair"
#guard checkStreams [{ id := 1 }, { id := 2 }]
    [{ assoc := 1, stream := 0, kind := .nonUe }, { assoc := 2, stream := 3, kind := .nonUe },
     { assoc := 1, stream := 1, kind := .ue }, { assoc := 1, stream := 2, kind := .ue }]
    { pairScope := .acrossAssocs }
  == [.manyNonUePairs]
#guard checkStreams [{ id := 1 }, { id := 2 }]
    [{ assoc := 1, stream := 0, kind := .nonUe }, { assoc := 2, stream := 3, kind := .nonUe },
     { assoc := 1, stream := 1, kind := .ue }, { assoc := 1, stream := 2, kind := .ue }]
    { pairScope := .perAssoc }
  == []
-- two stream numbers on one association: reported under both readings
#guard checkStreams [{ id := 1 }]
    [{ assoc := 1, stream := 0, kind := .nonUe }, { assoc := 1, stream := 3, kind := .nonUe },
     { assoc := 1, stream := 1, kind := .ue }, { assoc := 1, stream := 2, kind := .ue }]
    { pairScope := .perAssoc }
  == [.manyNonUePairs]
-- AMB-6502: reservation on a restricted association, both readings
#guard checkStreams [{ id := 1, restriction := .ueOnly }]
    [{ assoc := 1, stream := 0, kind := .nonUe }, { assoc := 1, stream := 1, kind := .ue },
     { assoc := 1, stream := 2, kind := .ue }] { restrictionBinds := false }
  == []
#guard checkStreams [{ id := 1, restriction := .ueOnly }]
    [{ assoc := 1, stream := 0, kind := .nonUe }, { assoc := 1, stream := 1, kind := .ue },
     { assoc := 1, stream := 2, kind := .ue }]
  == [.reservationRestricted 1 0]

-- capabilities
#guard checkCaps { ipv4 := false, ipv6 := false } == [.noIp]
#guard checkCaps { dscp := false, multiEndpoints := false } == [.noDscp, .noMultiEndpoints]
#guard (checkNgc { good with caps := { multiEndpoints := false } }).map Violation.strength
  == [.should]
#guard shallViolations { good with caps := { multiEndpoints := false } } == []
#guard shallViolations { good with caps := { sctp := false } } == [.noSctp]

/-! ## Monitor runs -/

abbrev run (evs : List Ev) := ((machine good).run {} evs)

private def estab1 : Ev := .establish { id := 1 } .ngRan
private def estab2 : Ev := .establish { id := 2, dynamic := true, destPort := 50000,
                                         restriction := .ueOnly } .ngRan
-- an additional TNLA added by the NG-RAN node (not at the AMF's request)
private def estab3 : Ev := .establish { id := 3 } .ngRan

-- nominal: setup on association 1, UE signalling on a reserved stream, repeated
#guard (run [estab1, .nonUeMsg 1 0, .ueMsg 7 1 1, .ueMsg 7 1 1]).2 == [[], [], [], []]
-- the same UE on another association or stream is reported
#guard (run [estab1, estab2, .ueMsg 7 1 1, .ueMsg 7 2 1]).2.getLast? ==
  some [.dyn (.ueStreamChanged 7)]
-- ... unless the association failed, a TNL binding update happened or the UE ended
#guard (run [estab1, estab2, .ueMsg 7 1 1, .down 1, .ueMsg 7 2 1]).2.getLast? == some []
#guard (run [estab1, estab2, .ueMsg 7 1 1, .tnlBindingUpdate 7, .ueMsg 7 2 1]).2.getLast? == some []
#guard (run [estab1, estab2, .ueMsg 7 1 1, .ueEnd 7, .ueMsg 7 2 1]).2.getLast? == some []
-- non UE-associated message on a UE stream, on a restricted association
#guard (run [estab1, estab2, .nonUeMsg 1 1]).2.getLast? == some [.dyn (.wrongStream 1 1)]
#guard (run [estab1, estab2, .nonUeMsg 2 1]).2.getLast? ==
  some [.dyn (.wrongStream 2 1), .dyn (.restricted 2)]
-- AMF restriction request
#guard (run [estab1, .restrict 1 .nonUeOnly, .ueMsg 7 1 1]).2.getLast? ==
  some [.dyn (.restricted 1)]
-- AMB-6502 on the monitor: no report when the restriction is not enforced
#guard ((machine { good with params := { restrictionBinds := false } }).run {}
  [estab1, .restrict 1 .nonUeOnly, .ueMsg 7 1 1]).2.getLast? == some []
-- AMB-6503: the rebinding report is a `shall` by default and advisory in the other reading
#guard DViol.strength {} (.ueStreamChanged 7) == .shall
#guard DViol.strength { ueRebindIsShall := false } (.ueStreamChanged 7) == .should
#guard ((machine { good with params := { ueRebindIsShall := false } }).run {}
  [estab1, estab2, .ueMsg 7 1 1, .ueMsg 7 2 1]).2.getLast? == some [.dyn (.ueStreamChanged 7)]
-- additional TNLA: first procedure must be RAN Configuration Update with the RAN node ID
#guard (run [estab1, estab3, .proc 3 .other none]).2.getLast? ==
  some [.dyn (.firstProcNotRanConfigUpdate 3)]
#guard (run [estab1, estab3, .proc 3 .ranConfigurationUpdate none]).2.getLast? ==
  some [.dyn (.missingGlobalRanNodeId 3)]
#guard (run [estab1, estab3, .proc 3 .ranConfigurationUpdate (some 99), .proc 3 .other none]).2
  == [[], [], [.base (.associated 3 99)], []]
-- any message on a pending TNLA is reported, not only procedures
#guard (run [estab1, estab3, .nonUeMsg 3 0]).2.getLast? ==
  some [.dyn (.msgBeforeRanConfigUpdate 3), .dyn (.wrongStream 3 0)]
#guard (run [estab1, estab3, .ueMsg 7 3 1]).2.getLast? ==
  some [.dyn (.msgBeforeRanConfigUpdate 3), .dyn (.wrongStream 3 1)]
-- ... and no longer after the RAN Configuration Update
#guard (run [estab1, estab3, .proc 3 .ranConfigurationUpdate (some 99), .nonUeMsg 3 0]).2.getLast?
  == some [.dyn (.wrongStream 3 0)]
-- an association added at the AMF's request is not additional
#guard (run [estab1, estab2, .proc 2 .other none, .ueMsg 7 2 1]).2 == [[], [], [], []]
-- without support of multiple endpoints no TNLA is additional
#guard ((machine { good with caps := { multiEndpoints := false } }).run {}
  [estab1, estab3, .proc 3 .other none]).2.getLast? == some []
-- SCTP congestion control: informative, never a violation
#guard (run [estab1, .congestion 1, .nonUeMsg 1 0]).2 == [[], [], []]
#guard (run [.congestion 9]).2 == [[.dyn (.unknownAssoc 9)]]
-- the first association is set up by NG Setup, no constraint
#guard (run [estab1, .proc 1 .ngSetup none]).2 == [[], []]
-- establishment by the AMF, port outside the allowed set
#guard (run [.establish { id := 1 } .amf]).2 == [[.base (.viol (.notEstablishedByRan 1))]]
#guard (run [.establish { id := 1, destPort := 50000 } .ngRan]).2 ==
  [[.base (.viol (.wrongDestPort 1))]]
-- INIT on an established association
#guard (run [estab1, .initOnEstablished 1]).2 == [[], []]

end FiveGLean.TS38412.Tests
