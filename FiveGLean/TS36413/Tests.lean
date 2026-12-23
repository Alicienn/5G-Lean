/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Elements
import FiveGLean.TS36413.ErrorHandling
import FiveGLean.RanAp.S1.Link

/-!
# Executable checks of the S1AP model

The criticality checks run over every message of the generated S1AP table, the link monitor over
a UE connection from S1 Setup to release.
-/

namespace FiveGLean.TS36413

open FiveGLean.RanAp FiveGLean.RanAp.ErrorHandling

-- Every message without error is executed without report.
#guard cleanOk S1.procedures S1.messages
-- Unknown IEs: "ignore" is silent, "reject" stops the procedure, "notify" is executed.
#guard unknownIeReaction S1.procedures S1.messages .ignore ignoreOk
#guard unknownIeReaction S1.procedures S1.messages .reject rejectOk
#guard unknownIeReactionInit S1.procedures S1.messages .notify fun v => v.execute
-- An error in an Error Indication never triggers an Error Indication.
#guard errorIndicationLocal S1.procedures S1.messages

/-- Runs the link monitor over PDUs given by procedure name and returns the last verdict. -/
def runLink (pdus : List (String × MsgKind × Option UeRef)) : Option Bool :=
  let step (acc : LinkState × Option Bool) (p : String × MsgKind × Option UeRef) :
      LinkState × Option Bool :=
    match lookupName S1.procedures p.1 with
    | none => (acc.1, none)
    | some d =>
      let r := linkStep S1.spec acc.1 { code := d.code, kind := p.2.1, ue := p.2.2 }
      (r.1, some (r.2 == .accepted))
  (pdus.foldl step ({}, none)).2

/-- S1 Setup, then a UE connection with a context setup and release. -/
def ueFlow : List (String × MsgKind × Option UeRef) :=
  [("s1Setup", .initiating, none), ("s1Setup", .successful, none),
   ("initialUEMessage", .initiating, some { b := some 7 }),
   ("initialContextSetup", .initiating, some { a := some 1, b := some 7 }),
   ("initialContextSetup", .successful, some { a := some 1, b := some 7 }),
   ("uEContextRelease", .initiating, some { a := some 1, b := some 7 }),
   ("uEContextRelease", .successful, some { a := some 1, b := some 7 })]

#guard runLink ueFlow == some true
-- A UE-associated message before the interface is set up is rejected.
#guard runLink [("uplinkNASTransport", .initiating, some { a := some 1, b := some 7 })]
  == some false
-- After the release the connection is gone.
#guard runLink (ueFlow ++ [("uplinkNASTransport", .initiating, some { a := some 1, b := some 7 })])
  == some false

-- IMSI coding: an odd number of digits ends with the filler.
#guard encodeImsi [2, 0, 8, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] ==
  [0x02, 0x08, 0x11, 0x32, 0x54, 0x76, 0x98, 0xF0]

end FiveGLean.TS36413
