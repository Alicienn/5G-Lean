/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.SmContextMore
import FiveGLean.TS29502.SmContextMoreTests
import FiveGLean.TS29502.SmContextMisc
import FiveGLean.TS29502.SmContextMiscTests
import FiveGLean.TS29502.SmContextHo
import FiveGLean.TS29502.SmContextHoTests
import FiveGLean.TS29502.SmContextUpdate
import FiveGLean.TS29502.SmContextUpdateTests
import FiveGLean.TS29502.SmContextCreate
import FiveGLean.TS29502.SmContextCreateTests
import FiveGLean.TS29502.DataRules
import FiveGLean.TS29502.DataSmContextCreateData
import FiveGLean.TS29502.DataSmContextUpdateData
import FiveGLean.TS29502.DataSmContextReplies
import FiveGLean.TS29502.DataSmContextOther
import FiveGLean.TS29502.DataPduSessionCreateData
import FiveGLean.TS29502.DataPduSessionCreatedData
import FiveGLean.TS29502.DataHsmfUpdateData
import FiveGLean.TS29502.DataPduSessionUpdatedData
import FiveGLean.TS29502.DataVsmfData
import FiveGLean.TS29502.DataQosFlowData
import FiveGLean.TS29502.DataContextAndErrorData
import FiveGLean.TS29502.DataSmContextData
import FiveGLean.TS29502.DataAuxiliaryData
import FiveGLean.TS29502.DataOffloadData
import FiveGLean.TS29502.Api
import FiveGLean.TS29502.Enums
import FiveGLean.TS29502.Features
import FiveGLean.TS29502.ProcUpdate
import FiveGLean.TS29502.ProcUpdateDown
import FiveGLean.TS29502.ProcNasTransfer
import FiveGLean.TS29502.Protocol
import FiveGLean.TS29502.ProcReleaseNotifyRetrieve
import FiveGLean.TS29502.ProcCreate
import FiveGLean.TS29502.ProcPduSession
import FiveGLean.TS29502.SimpleTypes

/-! Umbrella for TS 29.502 SM Context procedure models in this worktree. -/

/-! TS 29.502 SM context miscellaneous Update procedures. -/

/-! # TS 29.502: SM Context handover procedures in clauses 5.2.2.3.4 and 5.2.2.3.5 -/


/-! # TS 29.502: SM Context handover procedures in clauses 5.2.2.3.4 and 5.2.2.3.5 -/




/-!
# TS 29.502: 5G System; Session Management Services

Umbrella module for the TS 29.502 formalization:

* `FiveGLean.TS29502.SmContextCreate`: Nsmf_PDUSession Create SM Context service
  operation (clause 5.2.2.2);
* `FiveGLean.TS29502.SmContextCreateTests`: executable `#guard` and `decide` tests.

* `FiveGLean.TS29502.SmContextUpdate`: Update SM Context, user plane activation and deactivation
  (clauses 5.2.2.3.1 to 5.2.2.3.3).

* `FiveGLean.TS29502.DataRules` and `FiveGLean.TS29502.Data*`: the attribute tables of the data
  model (clause 6.1.6) as executable presence and value rules.

Waivers and abstractions: `FiveGLean/TS29502/WaiversSmContextCreate.md`,
`FiveGLean/TS29502/WaiversSmContextUpdate.md`.
Waivers and abstractions: `FiveGLean/TS29502/WaiversSmContextCreate.md`.
-/
