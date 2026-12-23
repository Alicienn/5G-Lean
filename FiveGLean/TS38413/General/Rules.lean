/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Compose
import FiveGLean.TS38413.Criticality
import FiveGLean.TS38413.General.Layout

/-!
# General principles of NGAP (TS 38.413 clauses 4.1, 6, 9.0, 9.1 and 10.1)

* 4.1: how the procedure text is to be read: behaviour of the originating node must be
  observable, "shall" and "shall, if supported" functionality of the receiving node, optional IEs
  in responses;
* 6: services expected from the signalling transport (in-sequence delivery, notification of a
  broken connection);
* 9.0 to 9.1.2: ASN.1 versus tabular format, the presence column, the criticality column;
* 10.1: the minimum content of an error report.
-/

namespace FiveGLean.TS38413.General

open FiveGLean.Spec FiveGLean.Core

/-! ## Clause 4.1: reading the procedure text -/

/-- A rule on the behaviour of the originating node is a function of what is visible at the
interface: the sequence of NGAP messages exchanged, nothing of the node's internal state. By
its type, such a rule cannot depend on invisible information. -/
structure OriginatorRule where
  name : String
  /-- Whether the observed trace (oldest message first) respects the rule. -/
  check : List NgMsg → Bool

/-- Example: a successful or unsuccessful outcome of a class 1 procedure is preceded by the
initiating message of the same procedure. -/
def outcomeAfterRequest (ep : EP) : OriginatorRule where
  name := "outcome after request"
  check := fun trace =>
    let rec go : List NgMsg → Bool → Bool
      | [], _ => true
      | m :: rest, seen =>
        if m.ep = ep then
          (if m.kind = .initiating then go rest true else seen && go rest seen)
        else go rest seen
    go trace false

/-- The kinds of functionality of the procedure text. -/
inductive Obligation where
  /-- Functionality which "shall" be executed. -/
  | shall
  /-- Functionality which "shall, if supported" be executed. -/
  | shallIfSupported
  deriving DecidableEq, Repr

/-- What the receiving node does with functionality Y requested in a request. -/
inductive Decision where
  /-- The condition of the procedure text does not hold: Y is not asked for. -/
  | notRequired
  /-- Y is performed. -/
  | perform
  /-- The message used to report the unsuccessful outcome is sent, with a cause. -/
  | reportUnsuccessful (cause : Cause)
  /-- The procedure is executed without Y, the requesting node is told. -/
  | proceedInforming
  /-- The procedure is executed without Y, the requesting node is not told. -/
  | proceedSilently
  /-- Y cannot be performed in a class 2 procedure, which has no unsuccessful outcome message. -/
  | skipLocally
  deriving DecidableEq, Repr

/-- The receiving node supports procedure X and the procedure text asks it to perform Y under a
condition `cond`. `supportsY`: the node implements Y; `canPerformY`: Y can be performed now;
`inform`: the node chooses to tell the requesting node about a not supported function;
`cause`: the appropriate cause value of an unsuccessful outcome. -/
@[req "REQ-38413-4.1-003" "REQ-38413-4.1-004" "REQ-38413-4.1-006" "REQ-38413-4.1-007"]
def decideFunctionality (cls : EPClass) (ob : Obligation) (cond supportsY canPerformY inform : Bool)
    (cause : Cause) : Decision :=
  if !cond then .notRequired
  else match ob with
    | .shall =>
        if canPerformY then .perform
        else match cls with
          | .class1 => .reportUnsuccessful cause
          | .class2 => .skipLocally
    | .shallIfSupported =>
        if supportsY then
          (if canPerformY then .perform
           else match cls with
             | .class1 => .reportUnsuccessful cause
             | .class2 => .skipLocally)
        else if inform then .proceedInforming else .proceedSilently

/-- A class 1 request with a "shall" function that cannot be performed is answered with the
unsuccessful outcome message. -/
theorem shall_class1_unsuccessful (cond : Bool) (hc : cond = true) (s i : Bool) (c : Cause) :
    decideFunctionality .class1 .shall cond s false i c = .reportUnsuccessful c := by
  subst hc; simp [decideFunctionality]

/-- A "shall, if supported" function that is not supported never makes the procedure fail. -/
theorem shallIfSupported_unsupported_proceeds (cls : EPClass) (c p i : Bool) (x y : Cause) :
    decideFunctionality cls .shallIfSupported c false p i x ≠ .reportUnsuccessful y := by
  unfold decideFunctionality
  cases c <;> cases i <;> simp

/-- The optional IEs of a response are only those that the procedure text explicitly asks for
(`explicit`, IE identifiers), plus the *Criticality Diagnostics* IE (clause 10, identifier 19).
`specs` is the definition of the response message. -/
@[req "REQ-38413-4.1-008"]
def responseOptionalOk (specs : List IESpec) (explicit : List Nat) (m : NgMsg) : Bool :=
  m.ies.all fun ie =>
    match specs.find? (·.id == ie.id) with
    | some s => s.presence != .optional || explicit.contains ie.id || ie.id == 19
    | none => true

theorem responseOptionalOk_mono (specs : List IESpec) (e e' : List Nat) (hs : ∀ x, x ∈ e → x ∈ e')
    (m : NgMsg) (h : responseOptionalOk specs e m = true) : responseOptionalOk specs e' m = true := by
  unfold responseOptionalOk at *
  rw [List.all_eq_true] at *
  intro ie hie
  have := h ie hie
  cases hf : specs.find? (·.id == ie.id) with
  | none => rfl
  | some s =>
    rw [hf] at this
    simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at this ⊢
    rcases this with (h1 | h1) | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (hs _ h1))
    · exact Or.inr h1

/-- A response without any optional IE satisfies the rule. -/
theorem responseOptionalOk_of_no_optional (specs : List IESpec) (explicit : List Nat) (m : NgMsg)
    (h : ∀ ie ∈ m.ies, ∀ s ∈ specs, s.id = ie.id → s.presence ≠ .optional) :
    responseOptionalOk specs explicit m = true := by
  unfold responseOptionalOk
  rw [List.all_eq_true]
  intro ie hie
  cases hf : specs.find? (·.id == ie.id) with
  | none => rfl
  | some s =>
    have hs := List.mem_of_find?_eq_some hf
    have hid : s.id = ie.id := by simpa using List.find?_some hf
    have := h ie hie s hs hid
    simp only [Bool.or_eq_true]
    exact Or.inl (Or.inl (by revert this; cases s.presence <;> decide))

/-! ## Clause 6: services of the signalling transport -/

/-- In-sequence delivery: what is received is a prefix of what was sent, in order. -/
def InSequence {α : Type} (sent received : List α) : Prop := received <+: sent

/-- On a reliable signalling connection, the NGAP messages received by each node are in sequence:
a prefix of the messages sent to it. -/
@[req "REQ-38413-6-001"]
theorem signalling_in_sequence {σa σb ιa ιb οa οb mab mba : Type}
    (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa)) (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb))
    (is : List (NetInput ιa ιb)) :
    let n := ((Machine.connect .reliable A B).run (Machine.connect .reliable A B).init is).1
    InSequence n.sentAB n.recvAB ∧ InSequence n.sentBA n.recvBA :=
  Machine.reliable_recv_prefix A B is

/-- Inputs of the signalling connection seen by NGAP. -/
inductive ConnEvent where
  | breaks
  | established
  deriving DecidableEq, Repr

/-- What the signalling connection tells NGAP. -/
inductive ConnNotice where
  | connectionBroken
  deriving DecidableEq, Repr

/-- The signalling connection: the state is whether it is up; NGAP is notified when it breaks. -/
@[req "REQ-38413-6-002"]
def signallingConnection : Machine Bool ConnEvent ConnNotice where
  init := true
  step up
    | .breaks => (false, if up then [.connectionBroken] else [])
    | .established => (true, [])

theorem break_notifies_ngap : signallingConnection.step true .breaks = (false, [.connectionBroken]) := rfl

/-- NGAP is notified exactly once per break: no notice when the connection is already down. -/
theorem no_notice_when_down : signallingConnection.step false .breaks = (false, []) := rfl

/-! ## Clauses 9.0 and 9.1: tabular format and ASN.1 -/

/-- What the two forms of the definition of an IE give: criticality, presence and the truth of the
condition of a conditional IE. -/
structure IEDef where
  crit : Criticality
  presence : Presence
  cond : Bool
  deriving DecidableEq, Repr

/-- When the tabular format and the ASN.1 definition contradict each other, the ASN.1 takes
precedence, except for the conditions of presence of conditional IEs where the tabular format
takes precedence. -/
@[req "REQ-38413-9.0-001"]
def resolveIEDef (asn1 tabular : IEDef) : IEDef :=
  { crit := asn1.crit, presence := asn1.presence, cond := tabular.cond }

theorem resolve_asn1_precedence (a t : IEDef) :
    (resolveIEDef a t).crit = a.crit ∧ (resolveIEDef a t).presence = a.presence := ⟨rfl, rfl⟩

theorem resolve_condition_from_tabular (a t : IEDef) : (resolveIEDef a t).cond = t.cond := rfl

/-- Table 9.1.1-1. An IE marked Mandatory shall always be included; Optional may or may not be;
Conditional shall be included only if the condition is satisfied. -/
@[req "REQ-38413-9.1.1-001"]
def mandatoryIncluded (p : Presence) (included : Bool) : Bool :=
  match p with
  | .mandatory => included
  | _ => true

@[req "REQ-38413-9.1.1-002"]
def optionalFree (p : Presence) (_included : Bool) : Bool :=
  match p with
  | .optional => true
  | _ => true

@[req "REQ-38413-9.1.1-003"]
def conditionalOnlyIfSatisfied (p : Presence) (cond included : Bool) : Bool :=
  match p with
  | .conditional => !included || cond
  | _ => true

/-- Otherwise (condition not satisfied) a conditional IE shall not be included. -/
@[req "REQ-38413-9.1.1-004"]
def conditionalOtherwiseExcluded (p : Presence) (cond included : Bool) : Bool :=
  match p with
  | .conditional => cond || !included
  | _ => true

/-- The "shall be present if ..." sentence of a conditional IE: when its condition is satisfied
the IE is included (the sentences of the IE semantics, see `Semantics`). -/
def conditionalRequiredWhenSatisfied (p : Presence) (cond included : Bool) : Bool :=
  match p with
  | .conditional => !cond || included
  | _ => true

/-- The presence column holds for an IE. -/
def presenceOk (p : Presence) (cond included : Bool) : Bool :=
  mandatoryIncluded p included && optionalFree p included &&
  conditionalOnlyIfSatisfied p cond included && conditionalOtherwiseExcluded p cond included &&
  conditionalRequiredWhenSatisfied p cond included

theorem presenceOk_mandatory (cond included : Bool) :
    presenceOk .mandatory cond included = included := by
  cases included <;> simp [presenceOk, mandatoryIncluded, optionalFree,
    conditionalOnlyIfSatisfied, conditionalOtherwiseExcluded, conditionalRequiredWhenSatisfied]

theorem presenceOk_optional (cond included : Bool) : presenceOk .optional cond included = true := by
  simp [presenceOk, mandatoryIncluded, optionalFree, conditionalOnlyIfSatisfied,
    conditionalOtherwiseExcluded, conditionalRequiredWhenSatisfied]

theorem presenceOk_conditional (cond included : Bool) :
    presenceOk .conditional cond included = (included == cond) := by
  cases cond <;> cases included <;> simp [presenceOk, mandatoryIncluded, optionalFree,
    conditionalOnlyIfSatisfied, conditionalOtherwiseExcluded, conditionalRequiredWhenSatisfied]

/-- The message satisfies the presence column of its definition. -/
def msgPresenceOk (specs : List IESpec) (m : NgMsg) : Bool :=
  specs.all fun s => !s.supported || presenceOk s.presence s.condHolds (m.has s.id)

/-- A message whose IEs satisfy the presence column has no missing IE in the sense of clause
10.3.5. -/
theorem presence_ok_no_missing (specs : List IESpec) (m : NgMsg)
    (h : msgPresenceOk specs m = true) : missingIEs specs m.toRx.ies = [] := by
  unfold missingIEs RanAp.Crit.missingIEs
  rw [List.filterMap_eq_nil_iff]
  intro s hs
  unfold msgPresenceOk at h
  rw [List.all_eq_true] at h
  have hs' := h s hs
  by_cases hr : requiredSpec s = true
  · have hsup : s.supported = true := by
      unfold requiredSpec at hr; exact (Bool.and_eq_true _ _ |>.mp hr).1
    have hs'' : presenceOk s.presence s.condHolds (m.has s.id) = true := by simpa [hsup] using hs'
    have hin : m.has s.id = true := by
      cases hp : s.presence
      · simp (config := {decide := true}) [requiredSpec, hsup, hp] at hr
      · have hc : s.condHolds = true := by
          simpa (config := {decide := true}) [requiredSpec, hsup, hp] using hr
        rw [hp, presenceOk_conditional, hc] at hs''
        simpa using hs''
      · rw [hp, presenceOk_mandatory] at hs''; exact hs''
    have h1 : (m.ies.find? (·.id == s.id)).isSome = true := by
      simpa [NgMsg.has, NgMsg.find?] using hin
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    have hb1 := List.mem_of_find?_eq_some hb
    have hb2 := List.find?_some hb
    have hany : (m.toRx.ies.any fun ie => ie.id == s.id) = true := by
      simp only [NgMsg.toRx, List.any_map, List.any_eq_true]
      exact ⟨b, hb1, by simpa [Function.comp] using hb2⟩
    simp [hr, hany]
  · simp [hr]

/-- Table 9.1.2-1: the criticality column. -/
inductive CriticalityColumn where
  /-- "-": no criticality information is applied explicitly. -/
  | none
  /-- "YES": applied; usable only for non-repeatable IEs. -/
  | yes
  /-- "GLOBAL": the IE and all its repetitions have one common criticality; repeatable IEs only. -/
  | global
  /-- "EACH": each repetition has its own criticality, all of the same value; repeatable IEs only. -/
  | each
  deriving DecidableEq, Repr

/-- Whether the entry can be used for an IE that is repeatable (a list with range above 1). -/
@[req "REQ-38413-9.1.2-001"]
def criticalityColumnUsable (c : CriticalityColumn) (repeatable : Bool) : Bool :=
  match c with
  | .none => true
  | .yes => !repeatable
  | .global | .each => repeatable

/-- EACH: it is not allowed to assign different criticality values to the repetitions. -/
def eachConsistent (crits : List Criticality) : Bool :=
  match crits with
  | [] => true
  | c :: rest => rest.all (· == c)

theorem yes_not_repeatable : criticalityColumnUsable .yes true = false := rfl

/-! ## Clause 10.1: minimum content of an error report -/

/-- The information of clauses 10.2 to 10.4 (the IEs `required`, by identifier) is what at minimum
shall be included in the message that reports an error. -/
@[req "REQ-38413-10.1-001"]
def reportMinimal (required : List Nat) (m : NgMsg) : Bool := required.all m.has

/-- Other optional IEs within the message may also be included, if available. -/
@[req "REQ-38413-10.1-002"]
theorem report_extra_ie_ok (required : List Nat) (m : NgMsg) (ie : NgIE)
    (h : reportMinimal required m = true) :
    reportMinimal required { m with ies := m.ies ++ [ie] } = true := by
  unfold reportMinimal at *
  rw [List.all_eq_true] at *
  intro x hx
  have := h x hx
  simp only [NgMsg.has, NgMsg.find?, Option.isSome_map] at this ⊢
  rw [Option.isSome_iff_exists] at this ⊢
  obtain ⟨a, ha⟩ := this
  refine ⟨a, ?_⟩
  rw [List.find?_append, ha]; rfl

/-- The report may include IEs beyond those of clause 4.1's explicit list: an error report sent as
a response message is an exception to the optional IE rule of clause 4.1. -/
def reportResponseOk (specs : List IESpec) (explicit required : List Nat) (m : NgMsg) : Bool :=
  responseOptionalOk specs (explicit ++ required) m && reportMinimal required m

end FiveGLean.TS38413.General
