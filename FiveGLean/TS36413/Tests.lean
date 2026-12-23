/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Context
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

/-! ## The UE context over a sequence of messages -/

/-- An eNB where QCI 1 to 4 are GBR. -/
def testNode : CtxNode :=
  { policy := { gbrQci := fun q => q < 5 }, allowed := { ciphering := [], integrity := [] } }

/-- A voice bearer (QCI 1) with its GBR information, and a default bearer (QCI 9). -/
def testBearers : List SetupItem :=
  [{ id := 5, qos := { qci := 9, arp := ⟨9, false, false⟩ } },
   { id := 6, qos := { qci := 1, arp := ⟨2, true, false⟩, gbrInfo := some ⟨64, 64, 64, 64⟩ } }]

def testFlow : List CtxEvent :=
  [.downlinkNas { a := some 1, b := some 7 } [(.ueRadioCapability, 42)] none,
   .erabSetup testBearers none,
   .erabModify [{ id := 6, qos := { qci := 1, arp := ⟨1, true, false⟩ } }] none,
   .suspendResponse,
   .erabRelease [5] none,
   .resumeResponse (fun _ => true) (fun _ => true)]

-- The release sent while suspended is ignored, and both bearers are resumed.
#guard (testNode.run none testFlow).map (fun u => u.erabs.map (·.id.val)) == some [5, 6]
-- The modification without GBR information keeps the bit rates of the voice bearer.
#guard (testNode.run none testFlow).map (fun u => u.erabs.map (·.qos.gbrInfo.isSome))
  == some [false, true]
-- The capability received first is still stored.
#guard (testNode.run none testFlow).bind (·.info .ueRadioCapability) == some 42
-- A reset of another UE keeps the context, a reset of this one removes it.
#guard (testNode.run none (testFlow ++ [.reset (.part [{ a := some 2 }])])).isSome
#guard (testNode.run none (testFlow ++ [.reset (.part [{ a := some 1 }])])).isNone

end FiveGLean.TS36413
