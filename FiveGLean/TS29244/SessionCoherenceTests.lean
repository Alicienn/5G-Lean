/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.SessionCoherence

/-!
# TS 29.244: executable N4 scenarios between a CP and a UP function
-/

namespace FiveGLean.TS29244

private def smf : SessionProcState :=
  { nodeId := "smf.example", localIp := "10.0.0.1", recoveryTimestamp := 1, isUp := false }

private def upf : SessionProcState :=
  { nodeId := "upf.example", localIp := "10.0.0.2", recoveryTimestamp := 1, isUp := true }

private def pdr : PfcpRule :=
  { ruleId := 1, kind := .pdr, pdi := some { sourceInterface := 0 },
    refs := [(.far, 1), (.urr, 1)] }

private def far : PfcpRule := { ruleId := 1, kind := .far }

private def urr : PfcpRule := { ruleId := 1, kind := .urr }

/-- Association, establishment and 100 octets of traffic. -/
private def started : N4Pair :=
  [.setup none, .establish [pdr, far, urr] (fun _ => true), .measure 1 1 100].foldl
    N4Pair.step { cp := smf, up := upf }

#guard started.cp.sessions.length == 1
#guard started.up.sessions.length == 1
#guard started.measured == 100
#guard pendingVolume started.up == 100

/-- Removing the URR returns its usage in the Session Modification Response. -/
private def urrRemoved : N4Pair :=
  started.step (.modify 1 [.remove .urr 1] (fun _ => true) [] false)

#guard reportedVolume urrRemoved.cp == 100
#guard pendingVolume urrRemoved.up == 0

/-- A query returns the usage without removing anything. -/
private def queried : N4Pair := started.step (.modify 1 [] (fun _ => true) [1] false)

#guard reportedVolume queried.cp == 100
#guard (queried.up.sessions.map (·.2.rules.length)) == [3]

/-- Deleting the session returns what is pending. -/
private def deleted : N4Pair := started.step (.delete 1)

#guard deleted.cp.sessions.isEmpty && deleted.up.sessions.isEmpty
#guard reportedVolume deleted.cp == 100

/-- A UP restart followed by a new setup empties both functions; the usage is lost. -/
private def restarted : N4Pair := (restartUp started).step (.setup none)

#guard restarted.cp.sessions.isEmpty && restarted.up.sessions.isEmpty
#guard restarted.discarded == 100

/-- A second MAR in a PDR is refused. -/
private def twoMars : N4Pair :=
  [.setup none,
    .establish [{ pdr with refs := [(.mar, 1), (.mar, 2)] },
      { ruleId := 1, kind := .mar }, { ruleId := 2, kind := .mar }] (fun _ => true)].foldl
    N4Pair.step { cp := smf, up := upf }

#guard twoMars.up.sessions.isEmpty && twoMars.cp.sessions.isEmpty

end FiveGLean.TS29244
