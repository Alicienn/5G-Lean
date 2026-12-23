/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Gen.ASN1.TS36413
import FiveGLean.Gen.ASN1.TS36423
import FiveGLean.Gen.ASN1.TS37483
import FiveGLean.Gen.ASN1.TS38423
import FiveGLean.Gen.ASN1.TS38473
import FiveGLean.RanAp.E1.Messages
import FiveGLean.RanAp.F1.Messages
import FiveGLean.RanAp.S1.Messages
import FiveGLean.RanAp.X2.Messages
import FiveGLean.RanAp.Xn.Messages

/-!
# The message tables of the RAN application protocols are the object sets of their ASN.1

The error handling of F1AP, E1AP, XnAP, X2AP and S1AP decides from `RanAp.MsgDesc` tables which
IEs a message has, with which criticality and presence, and in which order. Each table is compared
here with the object sets of the generated schema of the same specification.
-/

namespace InteropCheck

open FiveGLean.RanAp

/-- A row of an object set: IE id, criticality and presence, numbered as in the schemas. -/
def tableRow (i : IEDesc) : Nat × Nat × Nat :=
  (i.id,
   match i.criticality with | .reject => 0 | .ignore => 1 | .notify => 2,
   match i.presence with | .mandatory => 0 | .optional => 1 | .conditional => 2)

/-- The messages of `tbl` whose IEs differ from the object set in `rows`. -/
def differing (rows : Array (String × Nat × Nat × Nat)) (tbl : List MsgDesc) : List String :=
  (tbl.filter fun m =>
    m.ies.map tableRow != (rows.toList.filter (·.1 == m.name)).map (·.2)).map (·.name)

#guard differing FiveGLean.Gen.ASN1.TS38473.ieRows F1.messages = []
#guard differing FiveGLean.Gen.ASN1.TS37483.ieRows E1.messages = []
#guard differing FiveGLean.Gen.ASN1.TS38423.ieRows Xn.messages = []
#guard differing FiveGLean.Gen.ASN1.TS36423.ieRows X2.messages = []
#guard differing FiveGLean.Gen.ASN1.TS36413.ieRows S1.messages = []

end InteropCheck
