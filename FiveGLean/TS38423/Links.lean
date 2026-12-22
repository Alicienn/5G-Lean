/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38423.Handover
import FiveGLean.RanAp.Xn.Messages
import FiveGLean.TS38401.Flows.Mobility

/-!
# Links between the XnAP machines, the XnAP message tables and TS 38.401

* every message the handover machines send exists in the ASN.1 message table;
* an immediate Xn handover played by the two machines is a trace that the inter gNB handover
  flow of TS 38.401 accepts, restricted to its XnAP steps.
-/

namespace FiveGLean.TS38423.Links

open FiveGLean.TS38423.Ho
open FiveGLean.TS38401 (Node Msg Flow accepts interGnbHandoverCuUp)

/-- The XnAP name of a message sent by the source. -/
def sourceName : SrcOutput → Option String
  | .handoverRequest .. => some "HandoverRequest"
  | .handoverCancel _ => some "HandoverCancel"
  | .snStatusTransfer => some "SNStatusTransfer"
  | _ => none

/-- The XnAP name of a message sent by the target. -/
def targetName : TgtOutput → Option String
  | .acknowledge .. => some "HandoverRequestAcknowledge"
  | .failure .. => some "HandoverPreparationFailure"
  | .ignored => none

#guard (["HandoverRequest", "HandoverCancel", "SNStatusTransfer", "HandoverRequestAcknowledge",
  "HandoverPreparationFailure", "UEContextRelease"].all fun n =>
    FiveGLean.RanAp.Xn.messages.any (·.name == n))

/-- A message from the source CU-CP to the target CU-CP. -/
def fromSource (name : String) : Msg := ⟨.cucp, .tCucp, .xnap, name⟩

/-- A message from the target CU-CP to the source CU-CP. -/
def fromTarget (name : String) : Msg := ⟨.tCucp, .cucp, .xnap, name⟩

/-- The XnAP steps of a flow. -/
def xnOnly (f : Flow) : Flow := f.filter (·.msg.proto == .xnap)

/-- The XnAP messages of an immediate handover: the source asks, the target answers and,
when it admits the request, the source transfers the SN status and the target releases
the source context after the path switch. -/
def immediateTrace (cfg : TargetCfg) (t : Target) (r : Request) : List Msg :=
  let (src, out₁) := sourceStep {} (.request r.cell .immediate)
  let sent := (out₁.filterMap sourceName).map fromSource
  match (targetRequest cfg t r).2 with
  | .acknowledge i adm rest =>
      let out₂ := (sourceStep src (.acknowledge r.cell none)).2
      sent ++ ((targetName (.acknowledge i adm rest)).toList.map fromTarget) ++
        (out₂.filterMap sourceName).map fromSource ++ [fromTarget "UEContextRelease"]
  | out => sent ++ (targetName out).toList.map fromTarget

/-- An admitted immediate handover is accepted by the inter gNB handover flow of
TS 38.401. -/
theorem immediate_conforms (cfg : TargetCfg) (t : Target) (r : Request)
    (h : rejection cfg t r = none) :
    accepts (xnOnly interGnbHandoverCuUp) (immediateTrace cfg t r) = true := by
  have hk : (targetRequest cfg t r).2 = .acknowledge (r.replaces.getD t.nextId)
      ((r.sessions.filter (admissible cfg)).map (·.id))
      ((r.sessions.filter fun p => !admissible cfg p).map (·.id)) := by
    simp [targetRequest, h]
  unfold immediateTrace
  rw [hk]
  rfl

/-- A rejected request produces the request and the failure, and leaves nothing behind. -/
theorem rejected_trace (cfg : TargetCfg) (t : Target) (r : Request) (f : Failure)
    (h : rejection cfg t r = some f) :
    immediateTrace cfg t r =
        [fromSource "HandoverRequest", fromTarget "HandoverPreparationFailure"] ∧
      (targetRequest cfg t r).1 = t := by
  refine ⟨?_, rejected_unchanged cfg t r f h⟩
  have hk : (targetRequest cfg t r).2 = failureMessage r f := by simp [targetRequest, h]
  unfold immediateTrace
  rw [hk]
  rfl

/-- After the release the source holds no context and no timer runs. -/
theorem immediate_releases (cell : Nat) :
    let s := sourceRun {} [.request cell .immediate, .acknowledge cell none, .contextRelease]
    s.phase = .released ∧ s.tPrep = false ∧ s.tOverall = false ∧ s.cells = [] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end FiveGLean.TS38423.Links
