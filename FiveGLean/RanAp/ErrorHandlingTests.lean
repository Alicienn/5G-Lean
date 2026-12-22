/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.ErrorHandling

/-!
# Executable checks of the F1AP, E1AP, XnAP and X2AP error handling

The checks run over every message of every procedure table (97 + 42 + 61
procedures, and the 62 of X2AP), not over hand-picked examples.
-/

namespace FiveGLean.RanAp.ErrorHandling

open FiveGLean.RanAp

-- A message made of its non-optional IEs is executed with no report.
#guard cleanOk F1.procedures F1.messages
#guard cleanOk E1.procedures E1.messages
#guard cleanOk Xn.procedures Xn.messages
#guard cleanOk X2.procedures X2.messages

-- An unknown "ignore" IE is ignored.
#guard unknownIeReaction F1.procedures F1.messages .ignore ignoreOk
#guard unknownIeReaction E1.procedures E1.messages .ignore ignoreOk
#guard unknownIeReaction Xn.procedures Xn.messages .ignore ignoreOk
#guard unknownIeReaction X2.procedures X2.messages .ignore ignoreOk

-- An unknown "reject" IE stops the procedure.
#guard unknownIeReaction F1.procedures F1.messages .reject rejectOk
#guard unknownIeReaction E1.procedures E1.messages .reject rejectOk
#guard unknownIeReaction Xn.procedures Xn.messages .reject rejectOk
#guard unknownIeReaction X2.procedures X2.messages .reject rejectOk

-- An unknown "notify" IE of an initiating message is executed and reported.
#guard unknownIeReactionInit F1.procedures F1.messages .notify fun v => v.execute
#guard unknownIeReactionInit E1.procedures E1.messages .notify fun v => v.execute
#guard unknownIeReactionInit Xn.procedures Xn.messages .notify fun v => v.execute
#guard unknownIeReactionInit X2.procedures X2.messages .notify fun v => v.execute

-- An error in an Error Indication message never triggers an Error Indication.
#guard errorIndicationLocal F1.procedures F1.messages
#guard errorIndicationLocal E1.procedures E1.messages
#guard errorIndicationLocal Xn.procedures Xn.messages
#guard errorIndicationLocal X2.procedures X2.messages

-- F1 Setup (procedure code 1) without its mandatory "reject" Transaction ID IE:
-- the procedure is not executed and the failure message is used (class 1 with an
-- unsuccessful outcome).
#guard
  match lookupCode F1.procedures 1 with
  | none => false
  | some d =>
    let m := cleanMsg F1.messages d .initiating
    match ((receiver F1.procedures F1.messages).receive {}
      (.msg { m with ies := m.ies.filter (·.id != 78) })) with
    | ⟨false, .failureMsg _ dg⟩ => dg.ies.any (·.iEId == 78)
    | _ => false

-- An unknown procedure code is handled by the procedure code criticality.
#guard !((receiver F1.procedures F1.messages).receive {}
  (.msg { procCode := 9999, procCrit := .reject, kind := .initiating, ies := [] })).execute

end FiveGLean.RanAp.ErrorHandling
