/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38401.Flow
import FiveGLean.Core.Spec

/-!
# Recurring step sequences of the gNB-CU/gNB-DU flows
-/

namespace FiveGLean.TS38401

/-- An RRC message from the UE, relayed by a gNB-DU to the gNB-CU. -/
def ulRrc (d c : Node) (m : String) : Flow :=
  [rrc .ue d m, f1 d c "ULRRCMessageTransfer"]

/-- An RRC message from the gNB-CU, delivered to the UE by a gNB-DU. -/
def dlRrc (c d : Node) (m : String) : Flow :=
  [f1 c d "DLRRCMessageTransfer", rrc d .ue m]

/-- UE Context Setup (F1). -/
def ctxSetup (c d : Node) : Flow :=
  [f1 c d "UEContextSetupRequest", f1 d c "UEContextSetupResponse"]

/-- UE Context Modification (F1, gNB-CU initiated). -/
def ctxMod (c d : Node) : Flow :=
  [f1 c d "UEContextModificationRequest", f1 d c "UEContextModificationResponse"]

/-- UE Context Release (F1, gNB-CU initiated). -/
def ctxRelease (c d : Node) : Flow :=
  [f1 c d "UEContextReleaseCommand", f1 d c "UEContextReleaseComplete"]

/-- Bearer Context Setup (E1). -/
def bearerSetup (cp up : Node) : Flow :=
  [e1 cp up "BearerContextSetupRequest", e1 up cp "BearerContextSetupResponse"]

/-- Bearer Context Modification (E1, gNB-CU-CP initiated). -/
def bearerMod (cp up : Node) : Flow :=
  [e1 cp up "BearerContextModificationRequest", e1 up cp "BearerContextModificationResponse"]

/-- Bearer Context Release (E1, gNB-CU-CP initiated). -/
def bearerRelease (cp up : Node) : Flow :=
  [e1 cp up "BearerContextReleaseCommand", e1 up cp "BearerContextReleaseComplete"]

/-- All the steps of a sequence, made optional. -/
def optional (f : Flow) : Flow := f.map (·.o)

/-- Every accepted trace of an optional block may skip it. -/
theorem mandatory_optional (f : Flow) : mandatory (optional f) = [] := by
  simp [mandatory, optional, Step.o]

end FiveGLean.TS38401
