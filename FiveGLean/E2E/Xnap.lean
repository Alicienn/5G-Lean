import FiveGLean.TS38423.Handover

/-!
# The XnAP machines inside the end-to-end network

The Xn handover runs the source and target NG-RAN node models of TS 38.423
(`Ho.sourceStep`, `Ho.targetRequest`, `Ho.acceptsSnStatus`): an immediate handover of one PDU
session in one slice. The timers `TXnRELOCprep` and `TXnRELOCoverall` are started by the machine;
their expiry is run in `FiveGLean.E2E.HandoverLoss`.
-/

namespace FiveGLean.TS38423.Ho

deriving instance DecidableEq for Request
deriving instance DecidableEq for Target

end FiveGLean.TS38423.Ho

namespace FiveGLean.E2E.Xnap

open FiveGLean.TS38423

/-- The identifier of the source node in the XnAP messages. -/
def srcId : Nat := 1

/-- The candidate cell of the target node. -/
def targetCell : Nat := 2

/-- The one slice, supported by the target. -/
def slice : Nat := 1

/-- The configuration of the target node: the null algorithms are allowed. -/
def targetCfg : Ho.TargetCfg := { slices := [slice], allowedEnc := [0], allowedInt := [0] }

/-- The HANDOVER REQUEST of the source for the PDU session `id`. -/
def request (id : Nat) : Ho.Request :=
  { srcId, cell := targetCell, kind := .immediate, ueEnc := [], ueInt := [],
    sessions := [{ id, snssai := slice }] }

/-- A step of the source node, refused when the machine ignores the event. -/
def sourceStepOk (s : Ho.Source) (e : Ho.SrcEvent) : Option (Ho.Source × List Ho.SrcOutput) :=
  let r := Ho.sourceStep s e
  if r.2.contains .ignored then none else some r

/-- The target node on a request: its new state and answer, refused when the answer is not an
acknowledge that admits every requested session. -/
def targetAdmit (t : Ho.Target) (r : Ho.Request) : Option (Ho.Target × Ho.TgtOutput) :=
  match Ho.targetRequest targetCfg t r with
  | (t', .acknowledge i adm rest) =>
    if adm = r.sessions.map (·.id) ∧ rest = [] then some (t', .acknowledge i adm rest) else none
  | _ => none

end FiveGLean.E2E.Xnap
