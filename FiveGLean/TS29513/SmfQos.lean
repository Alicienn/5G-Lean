/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29513.PcfQos

/-!
# TS 29.513 clauses 7.4 and 7.5: per QoS flow parameters and MBS mapping

Tables 7.4.1.1 (SMF, per QoS flow), 7.4.2.1 (SMF+PGW-C, per EPS bearer), 7.5.2-1, 7.5.2-2 and
7.5.3-1 (MBS). Bit rates are in bit/s.
-/

namespace FiveGLean.TS29513.SmfQos

open FiveGLean.Spec FiveGLean.TS29513.PcfQos

/-- The rates of one PCC rule in one direction, with its sharing key, if any. -/
structure RuleRate where
  rate : Nat
  sharingKey : Option Nat := none
  deriving DecidableEq, Repr

/-- The highest rate among the rules with the sharing key `k`. -/
def sharedMax (rules : List RuleRate) (k : Nat) : Nat :=
  ((rules.filter (·.sharingKey == some k)).map (·.rate)).foldr max 0

/-- The sharing keys present, each once. -/
def keys (rules : List RuleRate) : List Nat :=
  (rules.filterMap (·.sharingKey)).eraseDups

/-- The rate of a QoS flow (or EPS bearer): the sum over the rules without sharing key, plus
for each sharing key the highest rate among its rules, counted once. -/
def flowRate (rules : List RuleRate) : Nat :=
  ((rules.filter (·.sharingKey.isNone)).map (·.rate)).sum + ((keys rules).map (sharedMax rules)).sum

/-- Without sharing keys the flow rate is the plain sum of the rule rates. -/
theorem flowRate_unshared (rules : List RuleRate) (h : ∀ r ∈ rules, r.sharingKey = none) :
    flowRate rules = (rules.map (·.rate)).sum := by
  have hf : rules.filter (·.sharingKey.isNone) = rules :=
    List.filter_eq_self.2 (fun r hr => by simp [h r hr])
  have hk : rules.filterMap (·.sharingKey) = [] := List.filterMap_eq_nil_iff.2 h
  simp [flowRate, keys, hf, hk]

/-- Maximum Authorized Bandwidth per QoS flow; the highest MBR of rules that share a key may
be used for the common MBR. -/
@[req "REQ-29513-7.4.1-001"]
def mbrPerFlow (rules : List RuleRate) : Nat := flowRate rules

/-- Guaranteed rate per QoS flow; the highest GBR of rules that share a key is used. -/
@[req "REQ-29513-7.4.1-002"]
def gbrPerFlow (rules : List RuleRate) : Nat := flowRate rules

/-- The same at EPS bearer level in the SMF+PGW-C (interworking). -/
@[req "REQ-29513-7.4.2-001"]
def mbrPerBearer (rules : List RuleRate) : Nat := flowRate rules

@[req "REQ-29513-7.4.2-002"]
def gbrPerBearer (rules : List RuleRate) : Nat := flowRate rules

#guard flowRate [⟨10, some 1⟩, ⟨30, some 1⟩, ⟨5, none⟩, ⟨7, some 2⟩] == 42

/-- The maximum packet loss rate of a GBR QoS flow is the maximum among its rules. -/
def packetLossPerFlow (rules : List Nat) : Option Nat := rules.max?

/-- QCI of an EPS bearer: standardized 5QIs map one to one (identity here), the subscribed
default 5QI maps to the subscribed default QCI, other values follow the operator policy. -/
def qciOf (standardized : Nat → Bool) (defaultFiveQi defaultQci : Nat)
    (operator : Nat → Nat) (fiveQi : Nat) : Nat :=
  if fiveQi = defaultFiveQi then defaultQci
  else if standardized fiveQi then fiveQi
  else operator fiveQi

/-! ### MBS mapping at the PCF, table 7.5.2-1 (downlink only) -/

/-- The service information of one MBS service data flow. -/
inductive MbsInput where
  | mediaInfo (maxReqBw minReqBw : Option Nat)
  | qosReq (maxBitRate guarBitRate : Option Nat)
  | qosRef (configuredMax configuredGua : Nat)
  deriving Repr

/-- Maximum Authorized Data Rate DL of an MBS service data flow. `policy` covers the operator
special policy, then the application and codec specific algorithms. -/
def mbsMaxRate (policy : Option Nat) (operator : Nat) : MbsInput → Nat :=
  fun i => policy.getD <| match i with
    | .mediaInfo m _ => m.getD operator
    | .qosReq m _ => m.getD operator
    | .qosRef m _ => m

/-- Guaranteed rate DL: the requested minimum, else the operator value, else the maximum for a
GBR 5QI and zero otherwise. -/
def mbsGuaRate (policy operatorGua : Option Nat) (gbr : Bool) (maximum : Nat) :
    MbsInput → Nat :=
  fun i => policy.getD <| match i with
    | .mediaInfo _ m => (m <|> operatorGua).getD (if gbr then maximum else 0)
    | .qosReq _ g => (g <|> operatorGua).getD (if gbr then maximum else 0)
    | .qosRef _ g => g

theorem mbsGuaRate_nonGbr (max : Nat) :
    mbsGuaRate none none false max (.qosReq (some max) none) = 0 := rfl

/-- The PCF derives the MBS authorized QoS from service information of either service:
Npcf_MBSPolicyAuthorization (AF/NEF/MBSF) or Npcf_MBSPolicyControl (MB-SMF). -/
@[req "REQ-29513-7.5.2-001" "REQ-29513-7.5.2-002" "REQ-29513-7.5.2-003"]
def mbsAuthorizedMax (policy : Option Nat) (operator : Nat) (flows : List MbsInput) : Nat :=
  (flows.map (mbsMaxRate policy operator)).sum

/-- Stored per ongoing MBS session, per service data flow. -/
@[req "REQ-29513-7.5.2-004"]
def mbsStore (flows : List (Nat × Nat)) : Nat → Option Nat := fun i => flows.lookup i

/-- Table 7.5.2-2: the rates of the flows of an MBS PCC rule are summed. -/
@[req "REQ-29513-7.5.2-005"]
def mbsCombined (rates : List Nat) : Nat := rates.sum

/-- ARP sources of table 7.5.2-2, in order of precedence. -/
def mbsArp (operatorPolicy application requested sdfPriority configured : Option Nat) :
    Option Nat :=
  operatorPolicy <|> application <|> requested <|> sdfPriority <|> configured

/-- Table 7.5.3-1: per QoS flow rates in the MB-SMF are sums over the bound MBS PCC rules. -/
def mbsPerFlow (rules : List Nat) : Nat := rules.sum

end FiveGLean.TS29513.SmfQos
