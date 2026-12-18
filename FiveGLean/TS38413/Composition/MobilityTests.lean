/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.MobilityGate
import FiveGLean.TS38413.Mobility.Tests

/-!
# Counterexamples to the naive agreement of the UE NGAP ID pairs, and timer scenarios

The naive form "the NG-RAN node has a prepared target handover `(x, r)` iff the AMF has the pair
`(x, r)`" is false in the direction NG-RAN node => AMF: the NG-RAN node holds the pair from the
allocation on, the AMF from the HANDOVER REQUEST ACKNOWLEDGE on, and the acknowledge may be in
flight or, on a lossy link, lost. The true form (`Inv.agreeT`, `Inv.agreeP`) is AMF => NG-RAN node.
-/

namespace FiveGLean.TS38413.Composition.Mob.Tests

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Mobility FiveGLean.TS38413.Mobility.Tests

/-- The target scenario on a lossy link. -/
def lsys := Machine.connect .lossy
  ((gnb cfg amfId ranId .canonical).comap gnbInput) (amf cfg 0 0 70)

def lrun (is : List Inp) := lsys.run lsys.init is

/-- Allocation done, acknowledge still in flight. -/
def ackInFlight : List Inp :=
  [A (.requestHandover 40 reqC), .deliverBA,
   G (.allocation (allocRes (.done [(1, .admitted [20])] [4] []))) ]

-- reliable link: the NG-RAN node has the pair (40, 55), the AMF has not (it is still `requested`)
#guard (trun ackInFlight).1.a.st.tgt matches .prepared 40 55 false
#guard (trun ackInFlight).1.b.tgt matches .requested 40 _ _
-- once the acknowledge is delivered, both have the pair
#guard (trun (ackInFlight ++ [.deliverAB])).1.b.tgt == .acked 40 55

-- lossy link: the acknowledge is lost, the NG-RAN node keeps a prepared handover that the AMF never
-- learns (the pair is never established at the AMF)
#guard (lrun (ackInFlight ++ [.loseAB])).1.a.st.tgt matches .prepared 40 55 false
#guard (lrun (ackInFlight ++ [.loseAB])).1.b.tgt matches .requested 40 _ _
#guard (lrun (ackInFlight ++ [.loseAB, .deliverAB])).1.b.tgt matches .requested 40 _ _

-- the path switch pair: the AMF is `done` while the NG-RAN node waits for the answer
#guard (trun [G (.startPathSwitch psStart), .deliverAB, A (.pathSwitchResult psRes)]).1.b.ps matches .done _ _
#guard (trun [G (.startPathSwitch psStart), .deliverAB, A (.pathSwitchResult psRes)]).1.a.st.ps matches .requested _ _
-- the true direction holds at the end
#guard (trun [G (.startPathSwitch psStart), .deliverAB, A (.pathSwitchResult psRes), .deliverBA]).1.a.st.ps matches .done _ _

end FiveGLean.TS38413.Composition.Mob.Tests
