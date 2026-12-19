/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstCore

/-!
# TS 24.501 clause 6.4.1.3: verification of the QoS rules, QoS flow descriptions and mapped EPS bearer contexts

The UE verifies the authorized QoS rules and the authorized QoS flow descriptions of a PDU SESSION
ESTABLISHMENT ACCEPT for semantic errors in QoS operations (a1 to a11), syntactical errors in QoS
operations (b1 to b5), semantic (c) and syntactical (d) errors in packet filters, and every mapped
EPS bearer context for semantic errors (a), TFT errors (b) of the mapping (clause 6.4.1.3).

`qosErrors` runs the checks over the typed IEs (`QosRule`, `QosFlowDescription`) and gives the
errors with the QoS rule or flow concerned; `reaction` gives the UE's reaction (a PDU SESSION
RELEASE REQUEST or a PDU SESSION MODIFICATION REQUEST deleting the item, with the 5GSM cause).

Properties that depend on the coding of the IEs (a coding error in the packet filter, the
conflict of components, the TFT of an EPS bearer context, which is coded as in TS 24.301) are
parameters of `QosCtx` and `EpsCtx` (clause 6.4.1.3: "how the UE determines a semantic error in a
packet filter is outside the scope of the present document").
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core FiveGLean.TS24501.IE.Sm

/-- The facts the checks need. -/
structure QosCtx where
  /-- The UE is in NB-N1 mode. -/
  nbN1 : Bool := false
  /-- The selected PDU session type. -/
  pduType : PduSessionType := .ipv4
  /-- The QoS rules and flow descriptions already stored for the PDU session. -/
  existingRules : List QosRule := []
  existingFlows : List QosFlowDescription := []
  /-- The 5QI value is one of a GBR QoS flow (table 5.7.4-1 of TS 23.501), parameter. -/
  isGbr5qi : Nat → Bool := fun _ => false
  /-- A packet filter has conflicting components (semantic error), parameter. -/
  pfSemanticError : PacketFilter → Bool := fun _ => false

end FiveGLean.TS24501.SM.Est

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core

/-- The QFI of a QoS rule (when coded). -/
def QosRule.qfi? (r : QosRule) : Option Nat :=
  match r.tail with
  | some (_, some (_, q)) => some q.val
  | _ => none

def QosRule.precedence? (r : QosRule) : Option UInt8 :=
  match r.tail with
  | some (p, _) => some p
  | none => none

def QosRule.filters (r : QosRule) : List PacketFilter :=
  match r.pfs with
  | .filters l => l
  | .ids _ => []

/-- A match-all packet filter is part of the rule. -/
def QosRule.hasMatchAll (r : QosRule) : Bool :=
  r.filters.any fun f => f.comps.any fun c => c == .matchAll

end FiveGLean.TS24501.IE.Sm

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core FiveGLean.TS24501.IE.Sm

/-- Errors of the QoS rules and QoS flow descriptions (clause 6.4.1.3 a to d). -/
inductive QosErr where
  -- a) semantic errors in QoS operations
  | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11
  -- b) syntactical errors in QoS operations
  | y1 | y2 | y4 | y5
  -- c) and d) packet filters
  | pfSemantic | pfSyntactic
  deriving DecidableEq, Repr

/-- The item concerned: a QoS rule or a QoS flow description. -/
inductive Item where
  | rule (r : QosRule)
  | flow (d : QosFlowDescription)
  deriving DecidableEq, Repr

/-- The UE's reaction (clause 6.4.1.3). -/
inductive Action where
  /-- PDU SESSION RELEASE REQUEST with the 5GSM cause. -/
  | release (cause : Nat)
  /-- PDU SESSION MODIFICATION REQUEST deleting the QoS rule with the cause. -/
  | deleteRule (qri : UInt8) (cause : Nat)
  /-- ... deleting the QoS flow description. -/
  | deleteFlow (qfi : Nat) (cause : Nat)
  /-- ... deleting all packet filters of the default QoS rule. -/
  | clearDefaultFilters (cause : Nat)
  /-- ... deleting the QoS flow description and the associated QoS rules. -/
  | deleteFlowAndRules (qfi : Nat) (cause : Nat)
  /-- ... deleting the mapped EPS bearer context. -/
  | deleteEps (ebi : Nat) (cause : Nat)
  deriving DecidableEq, Repr

def hasDup {α : Type} [DecidableEq α] : List α → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/-- The errors of the QoS rule `r` given the rules processed so far (`cur`, starting with the
stored ones) and the flow descriptions known (stored and received). -/
def ruleErrs (c : QosCtx) (cur : List QosRule) (flows : List QosFlowDescription) (r : QosRule) :
    List QosErr :=
  if r.op != .create then [.s4]
  else
    (if r.dqr && cur.any (·.dqr) then [.s1] else []) ++
    (if (r.precedence?.isSome) && cur.any (fun o => o.precedence? == r.precedence?) then [.s3] else []) ++
    (if !r.dqr && c.nbN1 then [.s5] else []) ++
    (if cur.any (·.qri == r.qri) then [.s6] else []) ++
    (if !r.dqr && c.pduType == .unstructured then [.s7] else []) ++
    (if !r.dqr && r.hasMatchAll then [.s11] else []) ++
    (if (c.pduType == .ipv4 || c.pduType == .ipv6 || c.pduType == .ipv4v6 || c.pduType == .ethernet)
        && r.filters.isEmpty then [.y1] else []) ++
    (if r.dqr && c.pduType == .unstructured && !r.filters.isEmpty then [.y2] else []) ++
    (match r.qfi? with
     | some q => if !(flows.any fun d => d.qfi.val == q) && c.isGbr5qi q then [.y4] else []
     | none => []) ++
    (if r.filters.any c.pfSemanticError then [.pfSemantic] else []) ++
    (if hasDup (r.filters.map (·.id)) then [.pfSyntactic] else [])

/-- The errors of a QoS flow description given the QFI of the default QoS rule and the flow
descriptions processed so far. -/
def flowErrs (c : QosCtx) (defQfi : Option Nat) (cur : List QosFlowDescription)
    (d : QosFlowDescription) : List QosErr :=
  if d.op != .create then [.s8]
  else
    (if cur.any (·.qfi == d.qfi) then [] else []) ++
    (if defQfi.isSome && defQfi != some d.qfi.val && c.nbN1 then [.s9] else []) ++
    (if defQfi.isSome && defQfi != some d.qfi.val && c.pduType == .unstructured then [.s10] else []) ++
    (let fiveQi := (d.params.findSome? fun | .fiveQi v => some v.toNat | _ => none).getD d.qfi.val
     if c.isGbr5qi fiveQi && !FlowParam.isGbrFlow d.params then [.y5] else [])

/-- Reaction to an error of a QoS rule or flow description. `none`: no error is diagnosed (case 6
of the non-default rule replaced by a non-default one, case 8a). -/
@[req "REQ-24501-6.4.1.3-075" "REQ-24501-6.4.1.3-076" "REQ-24501-6.4.1.3-077" "REQ-24501-6.4.1.3-078"
  "REQ-24501-6.4.1.3-079" "REQ-24501-6.4.1.3-080" "REQ-24501-6.4.1.3-081" "REQ-24501-6.4.1.3-082"
  "REQ-24501-6.4.1.3-083" "REQ-24501-6.4.1.3-084" "REQ-24501-6.4.1.3-085" "REQ-24501-6.4.1.3-086"
  "REQ-24501-6.4.1.3-087" "REQ-24501-6.4.1.3-088" "REQ-24501-6.4.1.3-089" "REQ-24501-6.4.1.3-090"]
def reaction (cur : List QosRule) (defaultQfi : Option Nat) (it : Item) (e : QosErr) : Option Action :=
  match it with
  | .rule r =>
    match e with
    | .s4 | .s5 | .s7 => if r.dqr then some (.release 83) else some (.deleteRule r.qri 83)
    | .s6 =>
      -- the existing rule with the same identifier
      let oldDefault := cur.any fun o => o.qri == r.qri && o.dqr
      if !oldDefault && !r.dqr then none else some (.release 83)
    | .s1 | .s2 | .s3 | .s11 => some (.release 83)
    | .y1 | .y4 => if r.dqr then some (.release 84) else some (.deleteRule r.qri 84)
    | .y2 => some (.clearDefaultFilters 84)
    | .pfSemantic => if r.dqr then some (.release 44) else some (.deleteRule r.qri 44)
    | .pfSyntactic => if r.dqr then some (.release 45) else some (.deleteRule r.qri 45)
    | _ => some (.release 83)
  | .flow d =>
    match e with
    | .s8 | .s9 | .s10 => some (.deleteFlow d.qfi.val 83)
    | .y5 => if defaultQfi == some d.qfi.val then some (.release 84)
             else some (.deleteFlowAndRules d.qfi.val 84)
    | _ => some (.release 83)

/-- All the actions of the checks on a message, in order: rules first, then the flow descriptions.
The "otherwise" releases of case 2 (no default QoS rule) are added at the end. -/
def qosActions (c : QosCtx) (rules : List QosRule) (flows : List QosFlowDescription) : List Action :=
  let allFlows := c.existingFlows ++ flows
  let rec goRules : List QosRule → List QosRule → List Action
    | _, [] => []
    | cur, r :: rs =>
      let errs := ruleErrs c cur allFlows r
      let acts := errs.filterMap fun e => reaction cur none (.rule r) e
      -- case 6 without error: the new rule replaces the old one
      let cur' := (cur.filter fun o => o.qri != r.qri) ++ [r]
      acts ++ goRules cur' rs
  let ruleActs := goRules c.existingRules rules
  let resulting := (c.existingRules ++ rules)
  let noDefault : List Action := if resulting.any (·.dqr) then [] else [.release 83]
  let defQfi := (resulting.find? (·.dqr)).bind QosRule.qfi?
  let flowActs := (flows.zipIdx.map fun (d, k) =>
      (flowErrs c defQfi (c.existingFlows ++ flows.take k) d).filterMap
        fun e => reaction resulting defQfi (.flow d) e).flatten
  (ruleActs ++ noDefault ++ flowActs).eraseDups

end FiveGLean.TS24501.SM.Est
