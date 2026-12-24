/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModUeEps

/-!
# TS 24.501 clause 6.3.2.4: the UE checks the QoS rules and the QoS flow descriptions of the command

The UE processes the QoS rules sequentially and checks the QoS rules and QoS flow descriptions
for semantic errors in QoS operations (a1 to a18), syntactical errors in QoS operations (b1 to
b8), semantic errors in packet filters (c1) and syntactical errors in packet filters (d1, d2).
The reaction (`Reac`) is a rejection of the command (PDU SESSION MODIFICATION COMMAND REJECT), a
release of the PDU session (PDU SESSION RELEASE REQUEST, at once or after the PDU SESSION
MODIFICATION COMPLETE), or, after that COMPLETE, a PDU SESSION MODIFICATION REQUEST that deletes
the erroneous item; an inconsistency
that is resolved without diagnosing an error gives no reaction.

The properties that depend on the coding of the IEs are parameters of `QCtx` (as for clause
6.4.1.3, `Est.QosCtx`).
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.IE.Sm FiveGLean.Spec

/-- The facts the checks need. -/
structure QCtx where
  nbN1 : Bool := false
  pduType : PduSessionType := .ipv4
  existingRules : List QosRule := []
  existingFlows : List QosFlowDescription := []
  /-- The 5QI is one of a GBR QoS flow (table 5.7.4-1 of TS 23.501). -/
  isGbr5qi : Nat → Bool := fun _ => false
  /-- A packet filter has conflicting components (c1). -/
  pfSemanticError : PacketFilter → Bool := fun _ => false
  /-- Other syntactical errors in the coding of a packet filter (d2). -/
  pfCodingError : PacketFilter → Bool := fun _ => false
  /-- Other syntactical errors in the coding of a rule or a flow description (b5). -/
  ruleCodingError : QosRule → Bool := fun _ => false
  flowCodingError : QosFlowDescription → Bool := fun _ => false

/-- The error kinds, named as in the clause. -/
inductive QErr where
  | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12 | a13 | a14 | a15 | a16
  | a17 | a18
  | b1 | b2 | b3 | b5 | b6 | b7 | b8
  | c1 | d1 | d2
  deriving DecidableEq, Repr

/-- The reaction of the UE. -/
inductive Reac where
  /-- PDU SESSION MODIFICATION COMMAND REJECT with the cause. -/
  | reject (cause : Nat)
  /-- PDU SESSION RELEASE REQUEST with the cause. -/
  | release (cause : Nat)
  /-- After the COMPLETE: PDU SESSION MODIFICATION REQUEST deleting the QoS rule. -/
  | deleteRule (qri : Nat) (cause : Nat)
  /-- ... deleting the QoS flow description. -/
  | deleteFlow (qfi : Nat) (cause : Nat)
  /-- ... deleting all the packet filters of the default QoS rule. -/
  | clearDefaultFilters (cause : Nat)
  /-- ... deleting the QoS flow description and its QoS rules. -/
  | deleteFlowAndRules (qfi : Nat) (cause : Nat)
  /-- After the COMPLETE: PDU SESSION RELEASE REQUEST with the cause. -/
  | releaseAfterCompletion (cause : Nat)
  deriving DecidableEq, Repr

def Reac.isTerminal : Reac → Bool
  | .reject _ | .release _ => true
  | _ => false

def Reac.cause : Reac → Nat
  | .reject c | .release c | .deleteRule _ c | .deleteFlow _ c | .clearDefaultFilters c
  | .deleteFlowAndRules _ c | .releaseAfterCompletion c => c

/-- The cause of a release of the PDU session that follows the completion of the modification. -/
def Reac.releaseCause? : Reac → Option Nat
  | .releaseAfterCompletion c => some c
  | _ => none

namespace Q

def isModify (o : RuleOp) : Bool :=
  o == .modifyAdd || o == .modifyReplace || o == .modifyDelete || o == .modifyKeep

def ipOrEth (t : PduSessionType) : Bool :=
  t == .ipv4 || t == .ipv6 || t == .ipv4v6 || t == .ethernet

def pfIds (r : QosRule) : List Nat :=
  match r.pfs with
  | .ids l => l.map (·.val)
  | .filters l => l.map (·.id.val)

def pfCount (r : QosRule) : Nat := r.pfs.length

def oldRule (cur : List QosRule) (r : QosRule) : Option QosRule := cur.find? (·.qri == r.qri)

def hasDup (l : List Nat) : Bool := l.eraseDups.length != l.length

/-- The 5QI of a flow description (the QFI when it carries no 5QI). -/
def fiveQi (d : QosFlowDescription) : Nat :=
  (d.params.findSome? fun | .fiveQi v => some v.toNat | _ => none).getD d.qfi.val

end Q

/-- The errors of a QoS rule given the rules `cur` known so far (the stored ones, updated by the
rules processed) and the flow descriptions known (stored and received). -/
def ruleErrs (c : QCtx) (cur : List QosRule) (flows : List QosFlowDescription) (r : QosRule) :
    List QErr :=
  let old := Q.oldRule cur r
  let oldDefault := old.any (·.dqr)
  let isMod := Q.isModify r.op
  let nonDelete := r.op != .delete
  let resultDefault := r.dqr || oldDefault
  let newFilters : List PacketFilter := match r.pfs with | .filters l => l | .ids _ => []
  (if isMod && oldDefault && !r.dqr then [.a1] else []) ++
  (if isMod && old.isSome && !oldDefault && r.dqr then [.a2] else []) ++
  (if r.op == .create && r.dqr && cur.any (fun o => o.dqr && o.qri != r.qri) then [.a3] else []) ++
  (if r.op == .delete && oldDefault then [.a4] else []) ++
  (if nonDelete && !c.nbN1 && r.precedence?.isSome &&
      cur.any (fun o => o.qri != r.qri && o.precedence? == r.precedence?) then [.a5] else []) ++
  (if r.op == .modifyDelete && Q.ipOrEth c.pduType &&
      (old.any fun o => (o.filters.map (·.id.val)).all fun i => (Q.pfIds r).contains i)
   then [.a6] else []) ++
  (if r.op == .create && old.isSome && !c.nbN1 then [.a7] else []) ++
  (if isMod && old.isNone && !c.nbN1 then [.a8] else []) ++
  (if nonDelete && !r.dqr && c.nbN1 then [.a9] else []) ++
  (if r.op == .create && !r.dqr && c.pduType == .unstructured then [.a10] else []) ++
  (if r.op == .delete && old.isNone then [.a11] else []) ++
  (if r.op == .modifyAdd && r.hasMatchAll && resultDefault &&
      (old.any (·.hasMatchAll)) then [.a17] else []) ++
  (if ((r.op == .create && !r.dqr) ||
       ((r.op == .modifyAdd || r.op == .modifyReplace) && old.any (!·.dqr))) &&
      r.hasMatchAll then [.a18] else []) ++
  (if (r.op == .create || r.op == .modifyAdd || r.op == .modifyReplace || r.op == .modifyDelete) &&
      Q.ipOrEth c.pduType && Q.pfCount r == 0 then [.b1] else []) ++
  ((if (r.op == .delete || r.op == .modifyKeep) && Q.pfCount r != 0 then [.b2] else [])) ++
  (if r.op == .modifyDelete && old.any (fun o => (Q.pfIds r).any fun i =>
        !(o.filters.map (·.id.val)).contains i) then [.b3] else []) ++
  (if c.ruleCodingError r then [.b5] else []) ++
  (if (r.op == .modifyAdd || r.op == .modifyReplace) && r.dqr && c.pduType == .unstructured &&
      Q.pfCount r != 0 then [.b6] else []) ++
  (if nonDelete then
     (match r.qfi? with
      | some q => if !(flows.any fun d => d.qfi.val == q) && c.isGbr5qi q then [.b7] else []
      | none => [])
   else []) ++
  (if newFilters.any c.pfSemanticError then [.c1] else []) ++
  ((if (r.op == .create || r.op == .modifyAdd || r.op == .modifyReplace) &&
       (Q.hasDup (Q.pfIds r) || (r.op == .modifyAdd && old.any fun o =>
          (o.filters.map (·.id.val)).any fun i => (Q.pfIds r).contains i)) then [.d1] else [])) ++
  (if newFilters.any c.pfCodingError then [.d2] else [])

/-- The errors of a QoS flow description given the flow descriptions known so far and the QFI of
the default QoS rule. -/
def flowErrs (c : QCtx) (defQfi : Option Nat) (cur : List QosFlowDescription)
    (d : QosFlowDescription) : List QErr :=
  let old := cur.find? (·.qfi == d.qfi)
  let notDefault := defQfi != some d.qfi.val
  (if d.op == .create && old.isSome && !c.nbN1 then [.a12] else []) ++
  (if d.op == .modify && old.isNone && !c.nbN1 then [.a13] else []) ++
  (if d.op == .delete && old.isNone then [.a14] else []) ++
  (if d.op != .delete && notDefault && c.nbN1 then [.a15] else []) ++
  ((if (d.op == .create || d.op == .modify) && notDefault && c.pduType == .unstructured
    then [.a16] else [])) ++
  (if c.flowCodingError d then [.b5] else []) ++
  (if (d.op == .create || d.op == .modify) && c.isGbr5qi (Q.fiveQi d) &&
      !FlowParam.isGbrFlow d.params then [.b8] else [])

/-- The reaction to an error of a rule. `otherValid`: the IE contains at least one other valid
QoS rule or flow description. The "otherwise" of each item is the rejection with the cause of the
group (#83 semantic, #84 syntactical, #44, #45). -/
@[req "REQ-24501-6.3.2.4-010" "REQ-24501-6.3.2.4-011" "REQ-24501-6.3.2.4-012"
  "REQ-24501-6.3.2.4-013" "REQ-24501-6.3.2.4-014" "REQ-24501-6.3.2.4-015" "REQ-24501-6.3.2.4-017"
  "REQ-24501-6.3.2.4-018" "REQ-24501-6.3.2.4-023" "REQ-24501-6.3.2.4-025" "REQ-24501-6.3.2.4-026"
  "REQ-24501-6.3.2.4-027" "REQ-24501-6.3.2.4-028" "REQ-24501-6.3.2.4-032" "REQ-24501-6.3.2.4-033"
  "REQ-24501-6.3.2.4-034" "REQ-24501-6.3.2.4-036"]
def ruleReaction (cur : List QosRule) (otherValid : Bool) (r : QosRule) : QErr → Option Reac
  | .a4 => some (.release 83)
  | .a5 =>
    let clash := cur.filter fun o => o.qri != r.qri && o.precedence? == r.precedence?
    if clash.any (·.dqr) then some (.release 83)
    else clash.head?.map fun o => .deleteRule o.qri.toNat 83
  | .a6 => if r.dqr || (Q.oldRule cur r).any (·.dqr) then some (.release 83)
           else some (.deleteRule r.qri.toNat 83)
  | .a7 =>
    let oldRule := Q.oldRule cur r
    if oldRule.any (fun o => !o.dqr) && !r.dqr then none else some (.reject 83)
  | .a9 | .a10 => some (.deleteRule r.qri.toNat 83)
  | .a11 | .b3 => none
  | .a1 | .a2 | .a3 | .a8 | .a17 | .a18 => some (.reject 83)
  | .b6 => some (.clearDefaultFilters 84)
  | .b7 =>
    if !otherValid then some (.reject 84)
    else if r.dqr then some (.releaseAfterCompletion 84)
    else some (.deleteRule r.qri.toNat 84)
  | .b1 | .b2 | .b5 | .b8 => some (.reject 84)
  | .c1 => some (.reject 44)
  | .d1 => if Q.hasDup (Q.pfIds r) then some (.reject 45) else none
  | .d2 => some (.reject 45)
  | _ => some (.reject 83)

/-- The reaction to an error of a flow description. -/
def flowReaction (defQfi : Option Nat) (otherValid : Bool) (d : QosFlowDescription) :
    QErr → Option Reac
  | .a12 | .a14 => none
  | .a13 => some (.reject 83)
  | .a15 | .a16 => some (.deleteFlow d.qfi.val 83)
  | .b5 => some (.reject 84)
  | .b8 =>
    if defQfi == some d.qfi.val then some (.release 84)
    else if otherValid then some (.deleteFlowAndRules d.qfi.val 84) else some (.reject 84)
  | _ => some (.reject 83)

/-- The rule list after processing a rule. -/
def stepRules (cur : List QosRule) (r : QosRule) : List QosRule :=
  match r.op with
  | .create => (cur.filter fun o => o.qri != r.qri) ++ [r]
  | .delete => cur.filter fun o => o.qri != r.qri
  | _ => cur

/-- Is there, besides the flow description `d`, a QoS rule or another QoS flow description of the
command without error? -/
def otherValidItem (c : QCtx) (defQfi : Option Nat) (rules : List QosRule)
    (flows : List QosFlowDescription) (d : QosFlowDescription) : Bool :=
  (flows.filter (· != d)).any (fun o => (flowErrs c defQfi (c.existingFlows ++ flows) o).isEmpty) ||
    rules.any fun o => (ruleErrs c c.existingRules (c.existingFlows ++ flows) o).isEmpty

/-- All the reactions to the rules of the command, then to its flow descriptions, in the order of
processing. -/
@[req "REQ-24501-6.3.2.4-008"]
def reactions (c : QCtx) (rules : List QosRule) (flows : List QosFlowDescription) : List Reac :=
  let allFlows := c.existingFlows ++ flows
  let rec goRules : List QosRule → List QosRule → List Reac
    | _, [] => []
    | cur, r :: rs =>
      let errs := ruleErrs c cur allFlows r
      let others := (rules.filter (· != r)).any fun o => (ruleErrs c cur allFlows o).isEmpty
      (errs.filterMap (ruleReaction cur others r)) ++ goRules (stepRules cur r) rs
  let ruleReacs := goRules c.existingRules rules
  let resulting := rules.foldl stepRules c.existingRules
  let defQfi := (resulting.find? (·.dqr)).bind QosRule.qfi?
  let flowReacs := (flows.zipIdx.map fun (d, k) =>
    let others := otherValidItem c defQfi rules flows d
    ((flowErrs c defQfi (c.existingFlows ++ flows.take k) d).filterMap
      (flowReaction defQfi others d))).flatten
  ruleReacs ++ flowReacs

/-- The overall result: the first terminal reaction decides (rejection or release); otherwise the
command is accepted, and the deletions or a deferred release are requested after the
COMPLETE. -/
inductive Verdict where
  | reject (cause : Nat)
  | release (cause : Nat)
  | accept (after : List Reac)
  deriving DecidableEq, Repr

def verdictOf (rs : List Reac) : Verdict :=
  match rs.find? Reac.isTerminal with
  | some (.reject c) => .reject c
  | some (.release c) => .release c
  | _ => .accept rs.eraseDups

def qosVerdict (c : QCtx) (rules : List QosRule) (flows : List QosFlowDescription) : Verdict :=
  verdictOf (reactions c rules flows)

/-- The single PDU SESSION MODIFICATION REQUEST sent after the COMPLETE to delete the erroneous
QoS rules (and optionally mapped EPS bearer contexts): its 5GSM cause is always included and is one
of the causes the clause allows (the UE's choice, the first is taken). -/
def deletionRequestCause (rs : List Reac) (epsCauses : List Nat) : Option Nat :=
  combinedCause (((rs.filter fun r => !r.isTerminal && r.releaseCause?.isNone).map Reac.cause)
    ++ epsCauses)

end FiveGLean.TS24501.SM.NetMod
