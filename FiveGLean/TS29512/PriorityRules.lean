/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.PccRules

/-!
# TS 29.512 clauses 4.2.6.2.9, 4.2.6.2.10 and 4.2.6.2.12: priority sharing,
binding to the default QoS flow and multimedia priority services
-/

namespace FiveGLean.TS29512

/-! ## Priority sharing (4.2.6.2.9) -/

/-- A derived rule as seen by priority sharing. A lower priority level means a
higher priority. -/
structure PriorityRule where
  pccRuleId : String
  fiveQi : Nat
  arp : Arp
  sharing : Bool := false
  active : Bool := true
  deriving DecidableEq, Repr

/-- The preemption values suggested by the AF may be taken into account. -/
@[req "REQ-29512-4.2.6.2.9-001"]
def withSuggestion (arp : Arp) (cap vuln : Option Bool) : Arp :=
  { arp with preemptCap := cap.getD arp.preemptCap, preemptVuln := vuln.getD arp.preemptVuln }

/-- The rules that share priority for a 5QI. -/
def sharingGroup (fiveQi : Nat) (l : List PriorityRule) : List PriorityRule :=
  l.filter fun r => r.sharing && r.fiveQi == fiveQi

/-- The shared ARP: lowest level, preemption capability if any rule has it,
vulnerability only if all have it. -/
@[req "REQ-29512-4.2.6.2.9-002" "REQ-29512-4.2.6.2.9-003" "REQ-29512-4.2.6.2.9-004"
  "REQ-29512-4.2.6.2.9-005"]
def sharedArp (first : PriorityRule) (rest : List PriorityRule) : Arp :=
  { priorityLevel := rest.foldl (fun a r => min a r.arp.priorityLevel) first.arp.priorityLevel
    preemptCap := (first :: rest).any (·.arp.preemptCap)
    preemptVuln := (first :: rest).all (·.arp.preemptVuln) }

/-- The rules with their ARP rederived; it is computed again from the derived
rules whenever a 5QI or ARP changes, and provisioned. -/
@[req "REQ-29512-4.2.6.2.9-006" "REQ-29512-4.2.6.2.9-007"]
def rederive (l : List PriorityRule) : List PriorityRule :=
  l.map fun r =>
    if r.sharing then
      match sharingGroup r.fiveQi l with
      | [] => r
      | x :: xs => { r with arp := sharedArp x xs }
    else r

/-- Outcome of preemption control after a resource reservation failure. -/
inductive PreemptionOutcome where
  /-- Notify the AF that the allocation failed. -/
  | notifyFailure
  /-- Remove a rule and retry the failed one. -/
  | removeAndRetry (pccRuleId : String)
  /-- Pre-emption control is not supported or does not apply. -/
  | notApplicable
  deriving DecidableEq, Repr

/-- The vulnerable active rules that used priority sharing. -/
def preemptable (active : List PriorityRule) : List PriorityRule :=
  active.filter fun r => r.active && r.sharing && r.arp.preemptVuln

/-- The rules of a list with the highest level. -/
def lowestPriority (l : List PriorityRule) : List PriorityRule :=
  l.filter fun r => l.all fun x => x.arp.priorityLevel ≤ r.arp.priorityLevel

/-- Preemption control on the derived rule (before priority sharing), with the
"MCPTT-Preemption" feature; `preferred` is the AF preemption control
information, choosing among rules of equal level. -/
@[req "REQ-29512-4.2.6.2.9-008" "REQ-29512-4.2.6.2.9-009" "REQ-29512-4.2.6.2.9-010"
  "REQ-29512-4.2.6.2.9-011"]
def preemption (supported applies : Bool)
    (preferred : List PriorityRule → Option PriorityRule) (failed : PriorityRule)
    (active : List PriorityRule) : PreemptionOutcome :=
  let pick := fun (l : List PriorityRule) =>
    match preferred l with
    | some r => PreemptionOutcome.removeAndRetry r.pccRuleId
    | none => .notifyFailure
  if !(supported && applies) then .notApplicable
  else if !failed.arp.preemptCap then .notifyFailure
  else
    let vulnerable := preemptable active
    let lower := vulnerable.filter fun r => failed.arp.priorityLevel < r.arp.priorityLevel
    match lower with
    | [r] => .removeAndRetry r.pccRuleId
    | [] =>
      let equal := vulnerable.filter fun r => r.arp.priorityLevel == failed.arp.priorityLevel
      if equal.isEmpty then .notifyFailure else pick equal
    | _ =>
      match lowestPriority lower with
      | [r] => .removeAndRetry r.pccRuleId
      | l => pick l

/-- Without any vulnerable active rule the failure is notified. -/
@[req "REQ-29512-4.2.6.2.9-012" "REQ-29512-4.2.6.2.9-019" "REQ-29512-4.2.6.2.9-020"]
theorem preemption_none (p f active) (h : preemptable active = []) :
    preemption true true p f active = .notifyFailure := by
  unfold preemption
  simp [h]

/-- A single rule of lower priority is removed. -/
@[req "REQ-29512-4.2.6.2.9-013" "REQ-29512-4.2.6.2.9-014" "REQ-29512-4.2.6.2.9-015"]
theorem preemption_single (p f active r) (hc : f.arp.preemptCap = true)
    (h : (preemptable active).filter (fun x => f.arp.priorityLevel < x.arp.priorityLevel) = [r]) :
    preemption true true p f active = .removeAndRetry r.pccRuleId := by
  simp [preemption, hc, h]

/-- With several, the one with the highest level is removed, the AF information
deciding among equal ones; the same information decides among rules of the level
of the failed rule. -/
@[req "REQ-29512-4.2.6.2.9-016" "REQ-29512-4.2.6.2.9-017" "REQ-29512-4.2.6.2.9-018"]
theorem lowestPriority_max (l : List PriorityRule) :
    ∀ r ∈ lowestPriority l, ∀ x ∈ l, x.arp.priorityLevel ≤ r.arp.priorityLevel := by
  intro r hr x hx
  simp only [lowestPriority, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hr
  exact hr.2 x hx

/-! ## Binding to the default QoS flow (4.2.6.2.10) -/

/-- The QoS data as far as the binding is concerned. -/
structure BindingQos where
  defQosFlowIndication : Bool := false
  fiveQi : Option Nat := none
  arp : Option Arp := none
  deriving DecidableEq, Repr

/-- Where the rule goes. -/
inductive FlowBinding where
  | defaultFlow
  | byQos (fiveQi : Option Nat) (arp : Option Arp)
  deriving DecidableEq, Repr

/-- With "defQosFlowIndication" the rule stays on the default flow and the other
QoS attributes are ignored; without it the full QoS is evaluated. -/
@[req "REQ-29512-4.2.6.2.10-001" "REQ-29512-4.2.6.2.10-002" "REQ-29512-4.2.6.2.10-005"
  "REQ-29512-4.2.6.2.10-006"]
def bindRule (q : BindingQos) : FlowBinding :=
  if q.defQosFlowIndication then .defaultFlow else .byQos q.fiveQi q.arp

theorem bindRule_ignores (a b : BindingQos) (ha : a.defQosFlowIndication = true)
    (hb : b.defQosFlowIndication = true) : bindRule a = bindRule b := by
  simp [bindRule, ha, hb]

/-- The PCF turns the binding on or off by setting the indication. -/
@[req "REQ-29512-4.2.6.2.10-004" "REQ-29512-4.2.6.2.10-007" "REQ-29512-4.2.6.2.10-009"
  "REQ-29512-4.2.6.2.10-010"]
def setDefaultBinding (on : Bool) (q : BindingQos) : BindingQos :=
  { q with defQosFlowIndication := on }

@[req "REQ-29512-4.2.6.2.10-003" "REQ-29512-4.2.6.2.10-008"]
theorem bindRule_off (q : BindingQos) :
    bindRule (setDefaultBinding false q) = .byQos q.fiveQi q.arp := rfl

/-! ## Multimedia priority services (4.2.6.2.12) -/

/-- The priority information of the user and of the session. -/
structure PriorityContext where
  /-- Support of priority PDU connectivity and its MPS level, from the UDR. -/
  mpsSupport : Bool := false
  mpsLevel : Option Nat := none
  imsPriority : Bool := false
  imsDnn : Bool := false
  /-- Invocation received from the AF. -/
  afInvoked : Bool := false
  deriving DecidableEq, Repr

/-- Whether priority PDU connectivity is invoked. -/
@[req "REQ-29512-4.2.6.2.12.1-006" "REQ-29512-4.2.6.2.12.1-008" "REQ-29512-4.2.6.2.12.2-001"]
def priorityInvoked (c : PriorityContext) : Bool :=
  (c.mpsSupport && c.mpsLevel.isSome) || c.afInvoked

/-- IMS signalling priority applies only on a DNN dedicated to IMS. -/
@[req "REQ-29512-4.2.6.2.12.1-011"]
def imsSignallingPriority (c : PriorityContext) : Bool := c.imsPriority && c.imsDnn

/-- With IMS signalling priority the default flow and the rules of the IMS
signalling flow get the priority ARP. -/
@[req "REQ-29512-4.2.6.2.12.1-010"]
def imsSignallingArp (c : PriorityContext) (priority defaultArp : Arp)
    (signalling : List Arp) : Arp × List Arp :=
  if imsSignallingPriority c then (priority, signalling.map fun _ => priority)
  else (defaultArp, signalling)

/-- QoS of the default flow and of the rules, with the MPS flag of a rule. -/
structure MpsRule where
  mps : Bool
  qos : DefaultQos
  deriving DecidableEq, Repr

/-- The default flow ARP is at least as high as that of any MPS rule, and has
preemption capability when one of them has it. -/
@[req "REQ-29512-4.2.6.2.12.1-013" "REQ-29512-4.2.6.2.12.1-014"]
def defaultArpForMps (normal : Arp) (rules : List MpsRule) : Arp :=
  let mine := (rules.filter (·.mps)).map (·.qos.arp)
  { normal with
    priorityLevel := mine.foldl (fun a x => min a x.priorityLevel) normal.priorityLevel
    preemptCap := normal.preemptCap || mine.any (·.preemptCap) }

theorem foldl_min_le (l : List Arp) (a : Nat) :
    l.foldl (fun a x => min a x.priorityLevel) a ≤ a ∧
    ∀ x ∈ l, l.foldl (fun a x => min a x.priorityLevel) a ≤ x.priorityLevel := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (min a y.priorityLevel)
    refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans h1 (Nat.min_le_right _ _)
    · exact h2 x hx

/-- The default flow is never of lower priority than an MPS rule. -/
@[req "REQ-29512-4.2.6.2.12.1-013"]
theorem defaultArpForMps_dominates (n : Arp) (l : List MpsRule) :
    ∀ r ∈ l, r.mps = true →
      (defaultArpForMps n l).priorityLevel ≤ r.qos.arp.priorityLevel := by
  intro r hr hm
  refine (foldl_min_le _ _).2 _ ?_
  simp only [List.mem_map, List.mem_filter]
  exact ⟨r, ⟨hr, hm⟩, rfl⟩

/-- Deriving rules: priority QoS for MPS rules, normal procedures for the
others. -/
@[req "REQ-29512-4.2.6.2.12.1-001" "REQ-29512-4.2.6.2.12.1-002" "REQ-29512-4.2.6.2.12.1-005"
  "REQ-29512-4.2.6.2.12.1-009"]
def deriveMpsRule (prioritized normal : DefaultQos) (mps : Bool) : MpsRule :=
  { mps := mps, qos := if mps then prioritized else normal }

/-- The authorized QoS may use a standardized 5QI, with or without priority
level, or a non-standardized one with signalled characteristics. -/
inductive MpsQosKind where
  | standardized (withPriorityLevel : Bool) | nonStandardized
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.2.12.1-003" "REQ-29512-4.2.6.2.12.1-004"]
def mpsQos (kind : MpsQosKind) (fiveQi level : Nat) (arp : Arp) : DefaultQos :=
  match kind with
  | .standardized false | .nonStandardized => { fiveQi := fiveQi, arp := arp }
  | .standardized true => { fiveQi := fiveQi, arp := arp, priorityLevel := some level }

/-- The session QoS. -/
structure MpsState where
  defQos : DefaultQos
  rules : List MpsRule
  deriving DecidableEq, Repr

/-- Invocation: the default flow and the rules installed before get the priority
ARP and, when required, 5QI. -/
@[req "REQ-29512-4.2.6.2.12.2-002" "REQ-29512-4.2.6.2.12.2-003" "REQ-29512-4.2.6.2.12.2-004"
  "REQ-29512-4.2.6.2.12.2-005"]
def invokeMps (priority : DefaultQos) (change5qi : Bool) (s : MpsState) : MpsState :=
  { defQos := priority
    rules := s.rules.map fun r =>
      { r with qos := { r.qos with
                        arp := priority.arp
                        fiveQi := if change5qi then priority.fiveQi else r.qos.fiveQi } } }

@[req "REQ-29512-4.2.6.2.12.2-006"]
theorem invokeMps_fiveQi (p s) : ∀ r ∈ (invokeMps p true s).rules, r.qos.fiveQi = p.fiveQi := by
  intro r hr
  simp only [invokeMps, List.mem_map] at hr
  obtain ⟨x, _, rfl⟩ := hr
  simp

/-- Revocation: the priority rules are deleted and the normal QoS restored. -/
@[req "REQ-29512-4.2.6.2.12.2-007" "REQ-29512-4.2.6.2.12.2-008" "REQ-29512-4.2.6.2.12.2-009"
  "REQ-29512-4.2.6.2.12.2-010"]
def revokeMps (normal : DefaultQos) (restore : MpsRule → DefaultQos) (s : MpsState) : MpsState :=
  { defQos := normal
    rules := (s.rules.filter fun r => !r.mps).map fun r => { r with qos := restore r } }

@[req "REQ-29512-4.2.6.2.12.2-011" "REQ-29512-4.2.6.2.12.2-012"]
theorem revokeMps_restores (n f s) : ∀ r ∈ (revokeMps n f s).rules, r.mps = false := by
  intro r hr
  simp only [revokeMps, List.mem_map, List.mem_filter] at hr
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hr
  simpa using hx

/-- The PCF provisions the rules and the default flow QoS after both. -/
@[req "REQ-29512-4.2.6.2.12.2-013" "REQ-29512-4.2.6.2.12.2-014" "REQ-29512-4.2.6.2.12.2-015"]
def provisionMps (s : MpsState) : Option DefaultQos × List DefaultQos :=
  (some s.defQos, s.rules.map (·.qos))

/-- A change of the subscription from the UDR leads to a new decision, with the
changed ARP and 5QI, sent to the SMF by UpdateNotify. -/
@[req "REQ-29512-4.2.6.2.12.1-007" "REQ-29512-4.2.6.2.12.1-012"]
def onPrioritySubscriptionChange (old new : PriorityContext) (priority normal : DefaultQos) :
    Option DefaultQos :=
  if old = new then none
  else some (if priorityInvoked new || imsSignallingPriority new then priority else normal)

/-! ### IMS multimedia priority -/

/-- An MPS session indication with priority level from the P-CSCF, or an active
IMS priority service, leads to the IMS priority rules. -/
@[req "REQ-29512-4.2.6.2.12.3-001" "REQ-29512-4.2.6.2.12.3-002"]
def imsMpsRules (mpsSession : Option Nat) (imsActive : Bool) (qos : Nat → DefaultQos)
    (defaultLevel : Nat) : List MpsRule :=
  match mpsSession with
  | some p => [{ mps := true, qos := qos p }]
  | none => if imsActive then [{ mps := true, qos := qos defaultLevel }] else []

/-- On invocation the default flow and the IMS signalling rules get the priority
QoS too. -/
@[req "REQ-29512-4.2.6.2.12.3-001"]
def applyImsMps (priority : DefaultQos) (signalling : List MpsRule) :
    DefaultQos × List MpsRule :=
  (priority, signalling.map fun r => { r with qos := priority })

/-- Once all MPS sessions are released and IMS priority is off, the IMS priority
rules are deleted and the default flow and signalling rules get normal QoS. -/
@[req "REQ-29512-4.2.6.2.12.3-003" "REQ-29512-4.2.6.2.12.3-004" "REQ-29512-4.2.6.2.12.3-005"]
def releaseImsMps (sessions : Nat) (imsActive : Bool) (current normal : DefaultQos)
    (signalling media : List MpsRule) : DefaultQos × List MpsRule :=
  if sessions == 0 && !imsActive then
    (normal,
     (signalling.map fun _ => { mps := false, qos := normal }) ++ media.filter fun r => !r.mps)
  else (current, signalling ++ media)

/-! ### MPS for DTS -/

/-- An MPS for DTS invocation or revocation received from the AF, with
"MPSforDTS", changes the default QoS and is sent by UpdateNotify. -/
@[req "REQ-29512-4.2.6.2.12.4-001" "REQ-29512-4.2.6.2.12.4-002" "REQ-29512-4.2.6.2.12.4-003"
  "REQ-29512-4.2.6.2.12.4-004"]
def mpsForDts (f : Features) (invoke : Bool) (priority normal : DefaultQos) :
    Option DefaultQos :=
  if f.has "MPSforDTS" then some (if invoke then priority else normal) else none

/-- Revocation gives the default flow the QoS decided by the PCF. -/
@[req "REQ-29512-4.2.6.2.12.4-005" "REQ-29512-4.2.6.2.12.4-006"]
theorem mpsForDts_revoke (f : Features) (h : f.has "MPSforDTS" = true) (p n : DefaultQos) :
    mpsForDts f false p n = some n := by simp [mpsForDts, h]

/-- When the AF asks for the outcome, the SMF confirms the allocation with
"SUCC_QOS_UPDATE", which the PCF forwards; failures are reported as session rule
errors. -/
@[req "REQ-29512-4.2.6.2.12.4-007" "REQ-29512-4.2.6.2.12.4-008" "REQ-29512-4.2.6.2.12.4-009"]
def mpsOutcome (afWantsOutcome success : Bool) : List String :=
  if !afWantsOutcome then []
  else if success then ["SUCC_QOS_UPDATE", "inform AF"]
  else ["session rule error report"]

end FiveGLean.TS29512
