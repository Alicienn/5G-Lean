/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EpsMap

/-!
# TS 24.501 clause 6.1.4.1: QoS rule and QoS flow description checks in EPS SM messages

The UE checks the QoS rules and QoS flow descriptions that the network provides in the
(extended) protocol configuration options of MODIFY EPS BEARER CONTEXT REQUEST,
ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST and ACTIVATE DEDICATED EPS BEARER CONTEXT REQUEST.
This module is a validator that returns, for each message, the 5GSM cause (#44, #45, #83 or
#84) the UE puts in the ACCEPT message, if any, and the action taken for each operation.

Abstractions (the inputs of the checks are already parsed):

* `Store` is the UE's view of the QoS rules and flow descriptions of the PDN connection;
  `flowEbi` of a rule is the EPS bearer context of the flow description it is associated with;
* an operation is a `RuleIn` or a `FlowIn`; the codings that clause 9.11.4 makes
  syntactically wrong are flags (`codingError`, `pfCodingError`), the semantic error in a packet
  filter is a flag (`pfSemantic`: "how the UE determines it is outside the scope");
* whether a QFI used as 5QI denotes a GBR flow (TS 23.501 table 5.7.4-1) is `Ctx.gbr`;
* when different errors are detected a single cause is sent (NOTE 4 and NOTE 8: the selection
  is up to the UE): `Pick` is that selection.

Several cases may apply to one operation; the cases are tested in the order of the clause
(semantic, syntactical, packet filter semantic, packet filter syntactical) and the first
decides the action of the operation, all the causes found are offered to `Pick` (AMB
24501-SM-Eps-3).
-/

namespace FiveGLean.TS24501.SM.Eps

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE.Sm

/-- Which message the QoS parameters were received in. -/
inductive Mode where
  | modify | actDefault | actDedicated
  deriving DecidableEq, Repr

/-- The 5GSM causes of the QoS checks. -/
def causeSemPf : Cause5GSM := ⟨44⟩
def causeSynPf : Cause5GSM := ⟨45⟩
def causeSemQos : Cause5GSM := ⟨83⟩
def causeSynQos : Cause5GSM := ⟨84⟩

/-- A stored QoS rule. -/
structure RuleRec where
  qri : Nat
  qfi : Nat
  precedence : Nat
  dqr : Bool
  /-- the EPS bearer context of the QoS flow description the rule is associated with. -/
  flowEbi : Option Nat
  pfIds : List Nat
  hasMatchAll : Bool
  deriving DecidableEq, Repr

/-- A stored QoS flow description with the EPS bearer context it is stored for. -/
structure FlowRec where
  qfi : Nat
  ebi : Nat
  deriving DecidableEq, Repr

/-- The QoS rules and flow descriptions of the PDN connection. -/
structure Store where
  rules : List RuleRec
  flows : List FlowRec
  deriving DecidableEq, Repr

/-- The context of the check: message, EPS bearer context, PDN type and local information. -/
structure Ctx where
  mode : Mode
  ebi : Nat
  isDefaultBearer : Bool
  pdnType : PdnType
  info : Option LocalPduInfo
  gbr : Nat → Bool

/-- A PDN connection of type IPv4, IPv6, IPv4v6 or Ethernet, or "non-IP" with local information
"Ethernet": packet filters are required. -/
def Ctx.needsPfs (c : Ctx) : Bool := c.pdnType != .nonIp || c.info == some .ethernet

/-- A PDN connection of type "non-IP" with local information "Unstructured". -/
def Ctx.unstructured (c : Ctx) : Bool := c.pdnType == .nonIp && c.info == some .unstructured

/-- A QoS rule operation, as received. `matchAllNew` is the number of match-all packet filters in
the packet filter list, `precedence` the precedence of the resultant rule. -/
structure RuleIn where
  op : RuleOp
  qri : Nat
  dqr : Bool
  precedence : Nat
  qfi : Nat
  pfIds : List Nat
  matchAllNew : Nat
  codingError : Bool
  pfCodingError : Bool
  pfSemantic : Bool
  deriving DecidableEq, Repr

/-- A QoS flow description operation, as received. -/
structure FlowIn where
  op : FlowOp
  qfi : Nat
  ebi : Option Nat
  gbrMissingParam : Bool
  codingError : Bool
  deriving DecidableEq, Repr

/-- One operation of a message. -/
inductive Item where
  | rule (r : RuleIn)
  | flow (f : FlowIn)
  deriving DecidableEq, Repr

/-- The category of an error case of the clause. -/
inductive Cat where
  | qosSem | qosSyn | pfSem | pfSyn
  deriving DecidableEq, Repr

/-- An error case `n` (`sub` 1 and 2 for the sub-cases 6A and 6B of the syntactical errors). -/
structure Case where
  cat : Cat
  n : Nat
  sub : Nat := 0
  deriving DecidableEq, Repr

/-- The action on one operation. -/
inductive Act where
  | proceed
  /-- no error diagnosed, process, then delete the old rule / flow description / packet filters. -/
  | proceedReplaceOld
  /-- no error diagnosed, further process the delete; the target is considered deleted. -/
  | proceedDeleted
  /-- delete the QoS rule, no cause. -/
  | deleteRule
  /-- delete the target (the QoS rule, or the QoS flow description with its QoS rules) and
  report the cause. -/
  | deleteRuleCause
  | reject
  deriving DecidableEq, Repr

/-- The verdict on one operation: the action and the 5GSM cause to report, if any. -/
structure Verdict where
  act : Act
  cause : Option Cause5GSM
  deriving DecidableEq, Repr

def Store.rule? (s : Store) (qri : Nat) : Option RuleRec := s.rules.find? (·.qri == qri)

def Store.hasFlow (s : Store) (qfi ebi : Nat) : Bool := s.flows.any fun f => f.qfi == qfi && f.ebi == ebi

def isModifyOp (o : RuleOp) : Bool :=
  o == .modifyAdd || o == .modifyReplace || o == .modifyDelete || o == .modifyKeep

def hasDup (l : List Nat) : Bool := l.eraseDups.length != l.length

/-- Packet filter identifiers that the resultant QoS rule would have. -/
def resultantPfIds (ex : Option RuleRec) (r : RuleIn) : List Nat :=
  match r.op with
  | .create | .modifyReplace => r.pfIds
  | .modifyAdd => r.pfIds ++ (ex.map (·.pfIds)).getD []
  | .modifyDelete => ((ex.map (·.pfIds)).getD []).filter (fun i => !r.pfIds.contains i)
  | _ => (ex.map (·.pfIds)).getD []

/-- Cases of clause 6.1.4.1 a) (semantic errors in QoS operations) that apply to a rule
operation, for the message of `c`. -/
def ruleSemCases (c : Ctx) (s : Store) (r : RuleIn) : List Case :=
  let ex := s.rule? r.qri
  let isDefEx := (ex.map (·.dqr)).getD false
  let others := s.rules.filter (·.qri != r.qri)
  let precClash := others.any (·.precedence == r.precedence)
  let createLike := r.op == .create || isModifyOp r.op
  let sameQriMine := ex.any fun e => e.flowEbi == some c.ebi || e.flowEbi == none
  let otherBearerQri := ex.any fun e => e.flowEbi.any (· != c.ebi)
  let flowOtherBearer := s.flows.any fun f => f.qfi == r.qfi && f.ebi != c.ebi
  let q (n : Nat) : Case := { cat := .qosSem, n := n }
  match c.mode with
  | .modify =>
    (if isModifyOp r.op && ex.isSome && isDefEx && !r.dqr then [q 1] else []) ++
    (if isModifyOp r.op && ex.isSome && !isDefEx && r.dqr then [q 2] else []) ++
    (if r.op == .create && r.dqr && others.any (·.dqr) then [q 3] else []) ++
    (if r.op == .delete && isDefEx then [q 4] else []) ++
    (if createLike && precClash then [q 5] else []) ++
    (if r.op == .modifyDelete && c.needsPfs && (resultantPfIds ex r).isEmpty then [q 6] else []) ++
    (if r.op == .create && ex.isSome && sameQriMine then [q 7] else []) ++
    (if isModifyOp r.op && !(ex.any fun e => e.flowEbi == some c.ebi) then [q 8] else []) ++
    (if r.op == .delete && !(ex.any fun e => e.flowEbi == some c.ebi) then [q 9] else []) ++
    (if r.op == .create && otherBearerQri then [q 14] else []) ++
    (if createLike && flowOtherBearer then [q 16] else []) ++
    (if r.op == .create && !r.dqr && c.unstructured then [q 17] else []) ++
    (if r.op == .modifyAdd && r.matchAllNew > 0 && r.dqr && (ex.any (·.hasMatchAll)) then [q 19]
     else []) ++
    (if (r.op == .create && !r.dqr || (r.op == .modifyAdd || r.op == .modifyReplace) && !isDefEx)
        && r.matchAllNew > 0 then [q 20] else [])
  | _ =>
    (if r.op == .create && r.dqr && s.rules.any (·.dqr) then [q 1] else []) ++
    (if r.op == .create && precClash then [q 3] else []) ++
    (if r.op != .create then [q 4] else []) ++
    (if c.mode == .actDedicated && r.op == .create && otherBearerQri then [q 8] else []) ++
    (if c.mode == .actDedicated && r.op == .create && flowOtherBearer then [q 9] else []) ++
    (if r.op == .create && !r.dqr && r.matchAllNew > 0 then [q 10] else []) ++
    (if r.op == .create && ex.isSome && sameQriMine then [q 12] else [])

/-- Cases of b) (syntactical errors in QoS operations) for a rule operation. -/
def ruleSynCases (c : Ctx) (s : Store) (r : RuleIn) : List Case :=
  let ex := s.rule? r.qri
  let q (n : Nat) (sub : Nat := 0) : Case := { cat := .qosSyn, n := n, sub := sub }
  let gbrNoFlow := (r.op == .create || (c.mode == .modify && isModifyOp r.op)) && c.gbr r.qfi &&
    !(s.flows.any (·.qfi == r.qfi))
  (if (r.op == .create || r.op == .modifyAdd || r.op == .modifyReplace || r.op == .modifyDelete) &&
      r.pfIds.isEmpty && c.needsPfs && (c.mode == .modify || r.op == .create) then [q 1] else []) ++
  (if c.mode == .modify && (r.op == .delete || r.op == .modifyKeep) && !r.pfIds.isEmpty
   then [q 2] else []) ++
  (if c.mode == .modify && r.op == .modifyDelete &&
      r.pfIds.any (fun i => !((ex.map (·.pfIds)).getD []).contains i) then [q 3] else []) ++
  (if r.codingError then [q 5] else []) ++
  (if gbrNoFlow then [q 6 1] else []) ++
  (if c.mode == .modify && (r.op == .create || r.op == .modifyAdd || r.op == .modifyReplace) &&
      !r.pfIds.isEmpty && r.dqr && c.unstructured then [q 8] else [])

/-- Cases of b) for a flow description operation. -/
def flowSynCases (c : Ctx) (s : Store) (f : FlowIn) : List Case :=
  let q (n : Nat) (sub : Nat := 0) : Case := { cat := .qosSyn, n := n, sub := sub }
  (if f.codingError then [q 5] else []) ++
  (if c.mode == .modify && f.op == .delete && c.gbr f.qfi && s.rules.any (·.qfi == f.qfi)
   then [q 6 2] else []) ++
  (if f.op != .delete && c.gbr f.qfi && f.gbrMissingParam then [q 7] else [])

/-- Cases of a) for a flow description operation. -/
def flowSemCases (c : Ctx) (s : Store) (f : FlowIn) : List Case :=
  let q (n : Nat) : Case := { cat := .qosSem, n := n }
  let mine := s.hasFlow f.qfi c.ebi
  let other := s.flows.any fun x => x.qfi == f.qfi && x.ebi != c.ebi
  match c.mode with
  | .modify =>
    (if f.op == .create && mine then [q 10] else []) ++
    (if f.op == .modify && !mine then [q 11] else []) ++
    (if f.op == .delete && !mine then [q 12] else []) ++
    (if f.op == .create && other then [q 15] else [])
  | .actDefault | .actDedicated =>
    (if f.op != .create then [q 5] else []) ++
    (if c.mode == .actDedicated && f.op == .create && other then [q 7] else []) ++
    (if f.op == .create && mine then [q 11] else [])

/-- Packet filter cases c) and d). -/
def pfCases (c : Ctx) (s : Store) (r : RuleIn) : List Case :=
  let ex := s.rule? r.qri
  (if r.pfSemantic then [{ cat := .pfSem, n := 1 }] else []) ++
  (if c.mode == .modify && (r.op == .modifyAdd || r.op == .modifyReplace) &&
      hasDup (resultantPfIds ex r) then [{ cat := .pfSyn, n := 1 }] else []) ++
  (if r.op == .create && hasDup r.pfIds then [{ cat := .pfSyn, n := 2 }] else []) ++
  (if r.pfCodingError then [{ cat := .pfSyn, n := 3 }] else [])

/-- The cause of the category of an error case. -/
def Cat.cause : Cat → Cause5GSM
  | .qosSem => causeSemQos
  | .qosSyn => causeSynQos
  | .pfSem => causeSemPf
  | .pfSyn => causeSynPf

/-- All the cases detected for an operation, in the order of the clause. -/
def cases (c : Ctx) (s : Store) : Item → List Case
  | .rule r => ruleSemCases c s r ++ ruleSynCases c s r ++ pfCases c s r
  | .flow f => flowSemCases c s f ++ flowSynCases c s f

/-- Handling of one error case (the special rules of the clause, otherwise the cause of the
category). -/
@[req "REQ-24501-6.1.4.1-053" "REQ-24501-6.1.4.1-054" "REQ-24501-6.1.4.1-055"
  "REQ-24501-6.1.4.1-056" "REQ-24501-6.1.4.1-057" "REQ-24501-6.1.4.1-058" "REQ-24501-6.1.4.1-059"
  "REQ-24501-6.1.4.1-060" "REQ-24501-6.1.4.1-061" "REQ-24501-6.1.4.1-062" "REQ-24501-6.1.4.1-064"
  "REQ-24501-6.1.4.1-065" "REQ-24501-6.1.4.1-066" "REQ-24501-6.1.4.1-067" "REQ-24501-6.1.4.1-068"
  "REQ-24501-6.1.4.1-100" "REQ-24501-6.1.4.1-101" "REQ-24501-6.1.4.1-102" "REQ-24501-6.1.4.1-103"
  "REQ-24501-6.1.4.1-104" "REQ-24501-6.1.4.1-105" "REQ-24501-6.1.4.1-106" "REQ-24501-6.1.4.1-107"
  "REQ-24501-6.1.4.1-108"]
def handle (c : Ctx) (s : Store) (it : Item) (k : Case) : Verdict :=
  let err : Verdict := ⟨.reject, some k.cat.cause⟩
  let ok (a : Act) : Verdict := ⟨a, none⟩
  match c.mode, k.cat, k.n, it with
  -- modify, a) case 5: the old rule must be non-default and associated with a stored flow
  -- description of this EPS bearer context
  | .modify, .qosSem, 5, .rule r =>
    let old := s.rules.find? fun e => e.qri != r.qri && e.precedence == r.precedence
    if old.any (fun e => !e.dqr && e.flowEbi == some c.ebi) then ok .proceedReplaceOld else err
  | .modify, .qosSem, 6, .rule r =>
    if (s.rule? r.qri).any (·.dqr) then err else ok .deleteRule
  | .modify, .qosSem, 7, .rule r =>
    if (s.rule? r.qri).any (fun e => !e.dqr) && !r.dqr then ok .proceedReplaceOld else err
  | .modify, .qosSem, 9, _ => ok .proceedDeleted
  | .modify, .qosSem, 10, _ => ok .proceedReplaceOld
  | .modify, .qosSem, 12, _ => ok .proceedDeleted
  | .modify, .qosSyn, 3, _ => ok .proceedDeleted
  | .modify, .pfSyn, 1, .rule r =>
    if hasDup r.pfIds then err else ok .proceedReplaceOld
  -- activation: case 4 (non-create operation), 11 and 12
  | _, .qosSem, 4, .rule r =>
    if r.dqr || (s.rule? r.qri).any (·.dqr) then err else ok .deleteRule
  | .actDefault, .qosSem, 11, _ | .actDedicated, .qosSem, 11, _ => ok .proceedReplaceOld
  | .actDefault, .qosSem, 12, .rule r | .actDedicated, .qosSem, 12, .rule r =>
    if (s.rule? r.qri).any (fun e => !e.dqr) && !r.dqr then ok .proceedReplaceOld else err
  | .actDefault, .pfSyn, _, _ | .actDedicated, .pfSyn, _, _ => ⟨.deleteRuleCause, some causeSynPf⟩
  | _, _, _, _ => err

/-- A flow description whose EPS bearer identity is another bearer's is deleted locally with its
rules and reported with #84. Otherwise it is stored for the bearer. -/
@[req "REQ-24501-6.1.4.1-048" "REQ-24501-6.1.4.1-049" "REQ-24501-6.1.4.1-050"
  "REQ-24501-6.1.4.1-095" "REQ-24501-6.1.4.1-096" "REQ-24501-6.1.4.1-097"]
def flowEbiCheck (c : Ctx) (f : FlowIn) : Verdict :=
  match f.ebi with
  | none => ⟨.proceed, none⟩
  | some e => if e == c.ebi then ⟨.proceed, none⟩ else ⟨.deleteRuleCause, some causeSynQos⟩

/-- The cause of the EPS bearer identity check of an operation, if it fails. -/
def ebiCause (c : Ctx) : Item → Option Cause5GSM
  | .flow f => (flowEbiCheck c f).cause
  | .rule _ => none

/-- The verdict on an operation: the failed EPS bearer identity check of a flow description,
else no case, or the handling of the first case. -/
@[req "REQ-24501-6.1.4.1-052" "REQ-24501-6.1.4.1-099"]
def verdict (c : Ctx) (s : Store) (it : Item) : Verdict :=
  match ebiCause c it with
  | some x => ⟨.deleteRuleCause, some x⟩
  | none =>
    match cases c s it with
    | [] => ⟨.proceed, none⟩
    | k :: _ => handle c s it k

/-- The causes of all the errors detected for an operation (they are offered to `Pick`). -/
def causesOf (c : Ctx) (s : Store) (it : Item) : List Cause5GSM :=
  match ebiCause c it with
  | some x => [x]
  | none => (cases c s it).filterMap fun k => (handle c s it k).cause

/-- Effect of a verdict on the store (simplified: creation, deletion and replacement of rules
and flow descriptions; modification of an existing rule updates its fields). A new flow
description takes the rules with its QFI to the EPS bearer context. Replacing the old
rules never removes the rule that a modify operation changes, and of two packet filters with
the same identifier only the new one is kept. -/
def Store.apply (s : Store) (c : Ctx) (it : Item) (v : Verdict) : Store :=
  match v.act, it with
  | .reject, _ => s
  | .deleteRuleCause, .rule r => { s with rules := s.rules.filter (·.qri != r.qri) }
  | .deleteRule, .rule r => { s with rules := s.rules.filter (·.qri != r.qri) }
  | _, .rule r =>
    let kept (e : RuleRec) : Bool :=
      if isModifyOp r.op then e.qri == r.qri || e.precedence != r.precedence
      else e.qri != r.qri && e.precedence != r.precedence
    let s' := if v.act == .proceedReplaceOld then { s with rules := s.rules.filter kept } else s
    match r.op with
    | .delete => { s' with rules := s'.rules.filter (·.qri != r.qri) }
    | .create =>
      { s' with rules := ⟨r.qri, r.qfi, r.precedence, r.dqr,
        if s'.hasFlow r.qfi c.ebi then some c.ebi else none, r.pfIds, r.matchAllNew > 0⟩ :: s'.rules }
    | _ =>
      { s' with rules := s'.rules.map fun e =>
        if e.qri == r.qri then
          { e with pfIds := (resultantPfIds (some e) r).eraseDups, precedence := r.precedence }
        else e }
  | _, .flow f =>
    if v.act == .deleteRuleCause then
      { rules := s.rules.filter (·.qfi != f.qfi), flows := s.flows.filter (·.qfi != f.qfi) }
    else match f.op with
    | .delete => { s with flows := s.flows.filter fun x => !(x.qfi == f.qfi && x.ebi == c.ebi) }
    | .create =>
      { rules := s.rules.map fun e => if e.qfi == f.qfi then { e with flowEbi := some c.ebi } else e,
        flows := ⟨f.qfi, c.ebi⟩ :: s.flows.filter fun x => !(x.qfi == f.qfi && x.ebi == c.ebi) }
    | .modify => s

/-- At most one of the rules parameters and one of the flow descriptions parameters is
provided: the "length of two octets" variant excludes the other. -/
@[req "REQ-24501-6.1.4.1-046" "REQ-24501-6.1.4.1-047" "REQ-24501-6.1.4.1-093"
  "REQ-24501-6.1.4.1-094"]
def onlyOneParameter (plain long_ : Bool) : Bool := !(plain && long_)

/-- Message level cases 13 and 6 of the semantic errors: the default EPS bearer context has flows
but no default QoS rule, or a dedicated one has the default QoS rule. -/
def bearerDefaultRuleError (c : Ctx) (s : Store) : Bool :=
  let hasFlows := s.flows.any (·.ebi == c.ebi)
  let hasDefault := s.rules.any fun e => e.dqr && e.flowEbi == some c.ebi
  hasFlows && (if c.isDefaultBearer then !hasDefault else hasDefault)

/-- Case 2 of the activation (default bearer): no create operation has the DQR bit set. -/
def noDefaultRuleInMessage (c : Ctx) (items : List Item) : Bool :=
  c.mode == .actDefault && items.any (fun | .rule r => r.op == .create | _ => false) &&
    !(items.any fun | .rule r => r.op == .create && r.dqr | _ => false)

/-- The selection of the single cause among those detected (a UE choice); it must pick one of
the detected causes. -/
structure Pick where
  sel : List Cause5GSM → Option Cause5GSM
  mem : ∀ l c, sel l = some c → c ∈ l
  none_iff : ∀ l, sel l = none ↔ l = []

/-- The first cause. -/
def Pick.first : Pick where
  sel l := l.head?
  mem l c h := by cases l <;> simp_all
  none_iff l := by cases l <;> simp

/-- Result of the check of a message. -/
structure Result where
  /-- the single 5GSM cause of the ACCEPT message, if any. -/
  cause : Option Cause5GSM
  verdicts : List Verdict
  store : Store

/-- Processes the items of a message sequentially (rules first, then flow descriptions, each
starting with the first) and returns the single 5GSM cause. A GBR QoS rule whose flow
description comes in the same message does not lack it. -/
@[req "REQ-24501-6.1.4.1-051" "REQ-24501-6.1.4.1-098" "REQ-24501-6.1.4.1-069"
  "REQ-24501-6.1.4.1-109"]
def validate (p : Pick) (c : Ctx) (s : Store) (items : List Item) : Result :=
  let incoming : List Nat := items.filterMap fun it =>
    match it with
    | .flow f => if f.op == .create && (ebiCause c it).isNone then some f.qfi else none
    | .rule _ => none
  let ctxOf : Item → Ctx
    | .rule _ => { c with gbr := fun q => c.gbr q && !incoming.contains q }
    | .flow _ => c
  let step : Store × List Verdict × List Cause5GSM → Item → Store × List Verdict × List Cause5GSM :=
    fun (st, vs, cs) it =>
      let v := verdict (ctxOf it) st it
      (st.apply c it v, vs ++ [v], cs ++ causesOf (ctxOf it) st it)
  let (st, vs, cs) := items.foldl step (s, [], [])
  let extra : List Cause5GSM :=
    (if bearerDefaultRuleError c st || noDefaultRuleInMessage c items then [causeSemQos] else [])
  { cause := p.sel (cs ++ extra), verdicts := vs, store := st }

end FiveGLean.TS24501.SM.Eps
