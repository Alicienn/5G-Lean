/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.Node
import FiveGLean.TS38413.Composition.Net
import FiveGLean.TS38413.Composition.Table
import FiveGLean.TS38413.Composition.NodeInv
import FiveGLean.TS38413.Composition.Invariant
import FiveGLean.TS38413.Composition.Setup
import FiveGLean.TS38413.Composition.Ids
import FiveGLean.TS38413.Composition.Reaction
import FiveGLean.TS38413.Composition.PduSessionLedger
import FiveGLean.TS38413.Composition.PduSession
import FiveGLean.TS38413.Composition.PduSessionGate
import FiveGLean.TS38413.Composition.PduSessionJoint
import FiveGLean.TS38413.Composition.UeContext
import FiveGLean.TS38413.Composition.MobilityTests

/-!
# End-to-end properties of the connected NG-RAN node and AMF (TS 38.413 clauses 8.5 to 8.8)

Umbrella of the `Composition` group: theorems about `Iface.link kind cg ca` (the `Iface` NG-RAN node
and AMF machines connected by `Machine.connect`, reliable or lossy link) over all input sequences.

* `Setup.lean`: NG Setup precedes every UE-associated procedure.
* `Ids.lean`: UE NGAP ID consistency.
* `Reaction.lean`: every delivered message gets exactly one reaction; totality of the criticality
  handling on the delivered messages.

See `FiveGLean/TS38413/Composition/Notes.md` for what is proved on the real machines.
-/
