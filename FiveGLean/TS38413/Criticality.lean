/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.RanAp.Crit
import FiveGLean.TS38413.Procedure
import FiveGLean.TS38413.ApId

/-!
# NGAP error handling (TS 38.413 clause 10)

A generic model of what a node does with a received NGAP message that has a
transfer syntax error, an abstract syntax error (not comprehended IEs, missing
IEs, wrong order, erroneously present conditional IEs) or a logical error.

The model is a pure function from the received message (its procedure code, the
criticality sent with each IE, the order of the IEs) and from the receiver's
knowledge (which procedures and IEs it comprehends, the definition of each
message in the specification version it uses) to a `Verdict`: does the
receiver execute the procedure with the IEs it understands, and how does it
report the problem (response message, unsuccessful outcome message, Error
Indication, or local error handling).

The model itself is the application-protocol-generic `FiveGLean.RanAp.Crit`;
this module instantiates it for NGAP (`ProcInfo EP`) and re-exports every
declaration under its historical name, with the requirement links.

Implementation-dependent points are parameters, never fixed arbitrarily:
* `Receiver.sufficient`: whether the information of the received message is
  sufficient to build the message that reports the outcome (clauses 10.3.4.2,
  10.3.5, 10.3.6);
* `Receiver.peerKnown`: whether the receiver of the report can be determined
  (clause 10.5);
* `Policy.falselyConstructedFirst`: which cause value is returned when a
  message has both a not comprehended "reject" IE and a structural error
  (the specification does not order the two; see `ambiguities.md`).
-/

namespace FiveGLean.TS38413

open FiveGLean.Spec

instance : RanAp.Crit.ProcInfo EP where
  cls := EP.cls
  hasFailure := EP.hasFailure
  isErrorIndication ep := ep == .errorIndication

/-! ## Receiver knowledge and received messages -/

export RanAp.Crit (IESpec RxIE RxMsg Policy IEReaction Report Verdict)

/-- What a receiving node knows and can do (NGAP instance). -/
abbrev Receiver := RanAp.Crit.Receiver EP

/-- What a node gets from its lower layer for one NGAP-PDU. -/
abbrev Rx := RanAp.Crit.Rx EP

export RanAp.Crit (comprehends notUnderstood requiredSpec specIndex strictlyIncreasing
  structuralError eiDiag respDiag diagsOf hasReject undecodableVerdict unknownTypeVerdict)

@[req "REQ-38413-10.3.2-001" "REQ-38413-10.3.2-002" "REQ-38413-10.3.2-003"]
abbrev reactionOf := RanAp.Crit.reactionOf

@[req "REQ-38413-10.3.5-001"]
abbrev missingIEs := RanAp.Crit.missingIEs

/-- Abstract syntax error, case 3 of clause 10.3.1: the IEs that are not received although
their specified presence says they should have been (mandatory, or conditional with a true
condition), whatever their criticality. -/
@[req "REQ-38413-10.3.1-001"]
def absentRequired (specs : List IESpec) (ies : List RxIE) : List IESpec :=
  specs.filter fun s =>
    (s.presence == .mandatory || (s.presence == .conditional && s.condHolds)) &&
      !(ies.any fun ie => ie.id == s.id)

@[req "REQ-38413-10.3.6-007"]
abbrev orderedOk := RanAp.Crit.orderedOk

@[req "REQ-38413-10.3.1-002"]
abbrev erroneouslyPresent := RanAp.Crit.erroneouslyPresent

@[req "REQ-38413-10.3.4.1-001" "REQ-38413-10.3.4.1-002" "REQ-38413-10.3.4.1-003"
  "REQ-38413-10.3.4.1-004"]
abbrev procCodeVerdict := RanAp.Crit.procCodeVerdict

/-- Termination of a received initiating message (NGAP instance). -/
abbrev terminate (r : Receiver) (ep : EP) (m : RxMsg) (cause : Cause)
    (ies : List IEDiag) : Verdict := RanAp.Crit.terminate r ep m cause ies

/-- Reports ignored IEs while the procedure continues (NGAP instance). -/
abbrev notifyOnly (r : Receiver) (ep : EP) (m : RxMsg) (ies : List IEDiag) : Verdict :=
  RanAp.Crit.notifyOnly r ep m ies

/-- Handling of a message of a comprehended procedure (clauses 10.3.4.2, 10.3.5 and 10.3.6):
every detected abstract syntax error of the whole message is acted on according to the
criticality and presence information. The behaviour of each case is stated by the theorems
below. -/
@[req "REQ-38413-10.3.4.2-001" "REQ-38413-10.3.6-001"]
abbrev iesVerdict (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg) : Verdict :=
  RanAp.Crit.iesVerdict r pol ep m

/-- Abstract syntax errors including case 2 of clause 10.3.1: a received IE for which
`violated` holds has a value outside its logical range, so it is handled as not comprehended,
by the criticality sent by the originator; the other cases are those of `iesVerdict`. A
conditional IE that should be absent stays a case 5 error. -/
@[req "REQ-38413-10.3.1-003"]
def iesVerdictRanged (r : Receiver) (pol : Policy) (ep : EP) (violated : Nat → Bool)
    (m : RxMsg) : Verdict :=
  iesVerdict { r with spec := fun e k => (r.spec e k).map fun s =>
    { s with supported := s.supported &&
        !(violated s.id && (m.ies.any fun ie => ie.id == s.id) &&
          !(s.presence == .conditional && !s.condHolds)) } } pol ep m

/-- Precedence rules of clause 10.5 (NGAP instance). -/
@[req "REQ-38413-10.5-001" "REQ-38413-10.5-002" "REQ-38413-10.5-003"]
abbrev applyPrecedence (r : Receiver) (isEI : Bool) (v : Verdict) : Verdict :=
  RanAp.Crit.applyPrecedence r isEI v

/-- The complete reaction of a receiver to one NGAP-PDU (clause 10). A procedure that the
receiver does not support has no entry in `r.epOf`, so it is handled as not comprehended. -/
@[req "REQ-38413-10.3.2-004"]
def Receiver.receive (r : Receiver) (pol : Policy) (rx : Rx) : Verdict :=
  RanAp.Crit.Receiver.receive r pol rx

/-- Reception of a UE-associated message (clauses 10.5 and 10.6): an AP ID error
takes precedence over every other error handling. When the AP ID check raises an
Error Indication, the message is not executed and the Error Indication carries
the received AP IDs' cause; otherwise the usual handling applies. -/
@[req "REQ-38413-10.5-005"]
def Receiver.receiveUe (r : Receiver) (pol : Policy) (tbl : List Conn) (fresh : Nat)
    (apCause : Cause) (ap : ApMsg) (rx : Rx) : ApResult × Verdict :=
  let a := apReceive tbl fresh apCause ap
  match a.errorIndication with
  | some (_, c) => (a, ⟨false, .errorIndication c ⟨none, none, none, []⟩⟩)
  | none => (a, r.receive pol rx)

/-- Reaction to a logical error found in a comprehended message (clause 10.4). The criticality
of the IEs holding the erroneous values is not an argument. -/
@[req "REQ-38413-10.4-001"]
abbrev logicalErrorVerdict (r : Receiver) (ep : EP) (m : RxMsg) (cause : Cause) : Verdict :=
  RanAp.Crit.logicalErrorVerdict r ep m cause

/-! ## The cases of clause 10 -/

/-- The message holds an IE of criticality `c` that the receiver does not comprehend. -/
def NotComprehended (specs : List IESpec) (ies : List RxIE) (c : Criticality) : Prop :=
  ∃ ie ∈ ies, comprehends specs ie.id = false ∧ ie.crit = c

/-- An IE that the receiver requires, specified with criticality `c`, is missing. -/
def MissingIE (specs : List IESpec) (ies : List RxIE) (c : Criticality) : Prop :=
  ∃ s ∈ specs, requiredSpec s = true ∧ (∀ ie ∈ ies, ie.id ≠ s.id) ∧ s.crit = c

theorem notComprehended_mem (specs : List IESpec) (ies : List RxIE) (ie : RxIE)
    (hm : ie ∈ ies) (hc : comprehends specs ie.id = false) (h : ie.crit ≠ .ignore) :
    ⟨ie.crit, ie.id, .notUnderstood⟩ ∈ diagsOf specs ies := by
  refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨ie, hm, ?_⟩)
  unfold RanAp.Crit.reactionOf
  cases hcr : ie.crit <;> simp_all

theorem missing_mem (specs : List IESpec) (ies : List RxIE) (s : IESpec) (hs : s ∈ specs)
    (hr : requiredSpec s = true) (hn : ∀ ie ∈ ies, ie.id ≠ s.id) (h : s.crit ≠ .ignore) :
    ⟨s.crit, s.id, .missing⟩ ∈ diagsOf specs ies := by
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨s, hs, ?_⟩)
  have ha : (ies.any fun ie => ie.id == s.id) = false := by
    rw [List.any_eq_false]
    intro ie hie
    simpa using hn ie hie
  cases hcr : s.crit <;> simp_all

theorem hasReject_iff (specs : List IESpec) (ies : List RxIE) :
    hasReject (diagsOf specs ies) = true ↔
      NotComprehended specs ies .reject ∨ MissingIE specs ies .reject := by
  constructor
  · intro h
    obtain ⟨d, hd, hc⟩ := List.any_eq_true.mp h
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨ie, hie, he⟩ := List.mem_filterMap.mp hd
      refine Or.inl ⟨ie, hie, ?_⟩
      unfold RanAp.Crit.reactionOf at he
      cases hcm : RanAp.Crit.comprehends specs ie.id <;> cases hcr : ie.crit <;>
        simp_all <;> subst he <;> exact absurd hc Bool.false_ne_true
    · obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hd
      split at he
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcond
        refine Or.inr ⟨s, hs, hcond.1, fun ie hie => by simpa using hcond.2 ie hie, ?_⟩
        cases hcr : s.crit <;> simp_all <;> subst he <;> exact absurd hc Bool.false_ne_true
      · simp at he
  · rintro (⟨ie, hie, hc, hcr⟩ | ⟨s, hs, hr, hn, hcr⟩)
    · have := notComprehended_mem specs ies ie hie hc (by simp [hcr])
      exact List.any_eq_true.mpr ⟨_, this, by rw [hcr]; rfl⟩
    · have := missing_mem specs ies s hs hr hn (by simp [hcr])
      exact List.any_eq_true.mpr ⟨_, this, by rw [hcr]; rfl⟩

theorem no_reject (specs : List IESpec) (ies : List RxIE)
    (h₁ : ¬NotComprehended specs ies .reject) (h₂ : ¬MissingIE specs ies .reject) :
    hasReject (diagsOf specs ies) = false := by
  rw [Bool.eq_false_iff, Ne, hasReject_iff]
  exact fun h => h.elim h₁ h₂

/-- Without any abstract syntax error, a message is executed and nothing is
reported. -/
theorem iesVerdict_clean (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (hd : diagsOf (r.spec ep m.kind) m.ies = [])
    (hs : structuralError (r.spec ep m.kind) m.ies = false) :
    iesVerdict r pol ep m = ⟨true, .none⟩ :=
  RanAp.Crit.iesVerdict_clean r pol ep m hd hs

/-- A message that initiates a procedure is not executed whenever a "reject"
diagnostic exists. -/
theorem iesVerdict_reject_not_executed (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.ies) = true) :
    (iesVerdict r pol ep m).execute = false :=
  RanAp.Crit.iesVerdict_reject_not_executed r pol ep m hk hr

section Cases

variable (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)

/-- A "reject" IE that is not comprehended or is missing in an initiating message: none of the
functional requests of the message is executed. -/
@[req "REQ-38413-10.3.4.2-002" "REQ-38413-10.3.5-002"]
theorem reject_ie_not_executed (hk : m.kind = .initiating)
    (h : NotComprehended (r.spec ep m.kind) m.ies .reject ∨
      MissingIE (r.spec ep m.kind) m.ies .reject) :
    (iesVerdict r pol ep m).execute = false :=
  iesVerdict_reject_not_executed r pol ep m hk ((hasReject_iff _ _).mpr h)

/-- The same message, when the procedure has an unsuccessful outcome message and enough
information is known for it: the procedure is rejected with that message, which reports the
IEs. (With a structural error as well, the cause is the one of clause 10.3.6.) -/
@[req "REQ-38413-10.3.4.2-003" "REQ-38413-10.3.5-003"]
theorem reject_ie_failure_message (hk : m.kind = .initiating)
    (h : NotComprehended (r.spec ep m.kind) m.ies .reject ∨
      MissingIE (r.spec ep m.kind) m.ies .reject)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hf : ep.hasFailure = true) (hi : r.sufficient m = true) :
    iesVerdict r pol ep m = ⟨false, .failureMsg (.protocol .abstractSyntaxErrorReject)
      (respDiag (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  have hr := (hasReject_iff _ _).mpr h
  have hf' : RanAp.Crit.ProcInfo.hasFailure ep = true := hf
  rw [hk] at hs hr ⊢
  unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.terminate
  simp [hk, hs, hr, hf', hi]

/-- ... and when the procedure has no unsuccessful outcome message, or the information is not
sufficient to build it: the procedure is terminated with the Error Indication procedure. -/
@[req "REQ-38413-10.3.4.2-004" "REQ-38413-10.3.4.2-005" "REQ-38413-10.3.5-004"
  "REQ-38413-10.3.5-005"]
theorem reject_ie_error_indication (hk : m.kind = .initiating)
    (h : NotComprehended (r.spec ep m.kind) m.ies .reject ∨
      MissingIE (r.spec ep m.kind) m.ies .reject)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hf : ep.hasFailure = false ∨ r.sufficient m = false) :
    iesVerdict r pol ep m = ⟨false, .errorIndication (.protocol .abstractSyntaxErrorReject)
      (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  have hr := (hasReject_iff _ _).mpr h
  have hf' : (RanAp.Crit.ProcInfo.hasFailure ep && r.sufficient m) = false := by
    have : RanAp.Crit.ProcInfo.hasFailure ep = ep.hasFailure := rfl
    rcases hf with hf | hf <;> simp [this, hf]
  rw [hk] at hs hr ⊢
  unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.terminate
  simp [hk, hs, hr, hf']

/-- A response message with a "reject" IE that is not comprehended or is missing: the procedure
is unsuccessfully terminated and local error handling is initiated. -/
@[req "REQ-38413-10.3.4.2-006" "REQ-38413-10.3.5-006"]
theorem response_reject_unsuccessful (hk : m.kind ≠ .initiating)
    (h : NotComprehended (r.spec ep m.kind) m.ies .reject ∨
      MissingIE (r.spec ep m.kind) m.ies .reject) :
    iesVerdict r pol ep m = ⟨false, .localError⟩ := by
  have hr := (hasReject_iff _ _).mpr h
  unfold iesVerdict RanAp.Crit.iesVerdict
  cases hc : m.kind <;> simp_all

/-- An initiating class 1 message with only "notify" errors: the procedure continues and they
are reported in the response message. -/
@[req "REQ-38413-10.3.4.2-007" "REQ-38413-10.3.5-007"]
theorem notify_reported_in_response (hk : m.kind = .initiating)
    (h₁ : ¬NotComprehended (r.spec ep m.kind) m.ies .reject)
    (h₂ : ¬MissingIE (r.spec ep m.kind) m.ies .reject)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hn : diagsOf (r.spec ep m.kind) m.ies ≠ [])
    (hc : ep.cls = .class1) (hi : r.sufficient m = true) :
    iesVerdict r pol ep m =
      ⟨true, .inResponse (respDiag (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  have hr := no_reject _ _ h₁ h₂
  have he : (diagsOf (r.spec ep m.kind) m.ies).isEmpty = false := by simpa using hn
  have hc' : RanAp.Crit.ProcInfo.cls ep = .class1 := hc
  rw [hk] at hs hr he ⊢
  unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.notifyOnly
  simp [hk, hs, hr, he, hc', hi]

/-- ... unless the information is not sufficient to build the response message. -/
@[req "REQ-38413-10.3.4.2-008" "REQ-38413-10.3.5-008"]
theorem notify_insufficient_error_indication (hk : m.kind = .initiating)
    (h₁ : ¬NotComprehended (r.spec ep m.kind) m.ies .reject)
    (h₂ : ¬MissingIE (r.spec ep m.kind) m.ies .reject)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hn : diagsOf (r.spec ep m.kind) m.ies ≠ [])
    (hc : ep.cls = .class1) (hi : r.sufficient m = false) :
    iesVerdict r pol ep m = ⟨false, .errorIndication
      (.protocol .abstractSyntaxErrorIgnoreAndNotify)
      (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  have hr := no_reject _ _ h₁ h₂
  have he : (diagsOf (r.spec ep m.kind) m.ies).isEmpty = false := by simpa using hn
  have hc' : RanAp.Crit.ProcInfo.cls ep = .class1 := hc
  rw [hk] at hs hr he ⊢
  unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.notifyOnly
  simp [hk, hs, hr, he, hc', hi]

/-- A class 2 message with only "notify" errors: the procedure continues and they are reported
with the Error Indication procedure. -/
@[req "REQ-38413-10.3.4.2-009" "REQ-38413-10.3.5-009"]
theorem notify_class2_error_indication (hk : m.kind = .initiating)
    (h₁ : ¬NotComprehended (r.spec ep m.kind) m.ies .reject)
    (h₂ : ¬MissingIE (r.spec ep m.kind) m.ies .reject)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hn : diagsOf (r.spec ep m.kind) m.ies ≠ [])
    (hc : ep.cls = .class2) :
    iesVerdict r pol ep m = ⟨true, .errorIndication
      (.protocol .abstractSyntaxErrorIgnoreAndNotify)
      (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  have hr := no_reject _ _ h₁ h₂
  have he : (diagsOf (r.spec ep m.kind) m.ies).isEmpty = false := by simpa using hn
  have hc' : RanAp.Crit.ProcInfo.cls ep = .class2 := hc
  rw [hk] at hs hr he ⊢
  unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.notifyOnly
  simp [hk, hs, hr, he, hc']

/-- A response message with only "notify" errors: the procedure continues and the Error
Indication procedure is initiated. -/
@[req "REQ-38413-10.3.4.2-010" "REQ-38413-10.3.5-010"]
theorem response_notify_error_indication (hk : m.kind ≠ .initiating)
    (h₁ : ¬NotComprehended (r.spec ep m.kind) m.ies .reject)
    (h₂ : ¬MissingIE (r.spec ep m.kind) m.ies .reject)
    (hs : structuralError (r.spec ep m.kind) m.ies = false)
    (hn : diagsOf (r.spec ep m.kind) m.ies ≠ []) :
    iesVerdict r pol ep m = ⟨true, .errorIndication
      (.protocol .abstractSyntaxErrorIgnoreAndNotify)
      (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  have hr := no_reject _ _ h₁ h₂
  have he : (diagsOf (r.spec ep m.kind) m.ies).isEmpty = false := by simpa using hn
  unfold iesVerdict RanAp.Crit.iesVerdict
  cases h : m.kind <;> simp_all

/-- A message whose only errors have criticality "ignore" (so nothing is to be reported): the
procedure continues with the understood IEs, whatever the kind of the message. -/
@[req "REQ-38413-10.3.4.2-011" "REQ-38413-10.3.4.2-012" "REQ-38413-10.3.5-011"
  "REQ-38413-10.3.5-012"]
theorem ignore_only_continues
    (h₁ : ∀ ie ∈ m.ies, comprehends (r.spec ep m.kind) ie.id = false → ie.crit = .ignore)
    (h₂ : ∀ s ∈ r.spec ep m.kind, requiredSpec s = true → (∀ ie ∈ m.ies, ie.id ≠ s.id) →
      s.crit = .ignore)
    (hs : structuralError (r.spec ep m.kind) m.ies = false) :
    iesVerdict r pol ep m = ⟨true, .none⟩ := by
  refine iesVerdict_clean r pol ep m ?_ hs
  refine List.append_eq_nil_iff.mpr ⟨?_, ?_⟩
  · refine List.filterMap_eq_nil_iff.mpr fun ie hie => ?_
    unfold RanAp.Crit.reactionOf
    cases hc : RanAp.Crit.comprehends (r.spec ep m.kind) ie.id
    · simp [h₁ ie hie hc]
    · simp
  · refine List.filterMap_eq_nil_iff.mpr fun s hsm => ?_
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcond
      simp [h₂ s hsm hcond.1 fun ie hie => by simpa using hcond.2 ie hie]
    · rfl

/-- A report in a response message carries the Information Element Criticality Diagnostics of
every "reject" or "notify" IE that is not comprehended or is missing. -/
@[req "REQ-38413-10.3.4.2-013" "REQ-38413-10.3.5-013"]
theorem response_message_diagnostics (c : Cause) (d : CritDiag)
    (h : (iesVerdict r pol ep m).report = .inResponse d ∨
      (iesVerdict r pol ep m).report = .failureMsg c d) :
    (∀ ie ∈ m.ies, comprehends (r.spec ep m.kind) ie.id = false → ie.crit ≠ .ignore →
      ⟨ie.crit, ie.id, .notUnderstood⟩ ∈ d.ies) ∧
    (∀ s ∈ r.spec ep m.kind, requiredSpec s = true → (∀ ie ∈ m.ies, ie.id ≠ s.id) →
      s.crit ≠ .ignore → ⟨s.crit, s.id, .missing⟩ ∈ d.ies) := by
  have hd : d = respDiag (diagsOf (r.spec ep m.kind) m.ies) := by
    unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.terminate RanAp.Crit.notifyOnly at h
    cases hk : m.kind <;> cases hcl : RanAp.Crit.ProcInfo.cls ep <;>
      cases h1 : structuralError (r.spec ep m.kind) m.ies <;>
      cases h2 : hasReject (diagsOf (r.spec ep m.kind) m.ies) <;>
      cases h3 : RanAp.Crit.ProcInfo.hasFailure ep <;> cases h4 : r.sufficient m <;>
      cases h5 : pol.falselyConstructedFirst <;>
      cases h6 : (diagsOf (r.spec ep m.kind) m.ies).isEmpty <;>
      simp_all
  subst hd
  exact ⟨fun ie hie hc hn => notComprehended_mem _ _ ie hie hc hn,
    fun s hsm hrq hno hn => missing_mem _ _ s hsm hrq hno hn⟩

/-- A report with the Error Indication procedure carries the Procedure Code, the Triggering
Message, the Procedure Criticality and the diagnostics of every reported IE. -/
@[req "REQ-38413-10.3.4.2-014" "REQ-38413-10.3.5-014"]
theorem error_indication_diagnostics (c : Cause) (d : CritDiag)
    (h : (iesVerdict r pol ep m).report = .errorIndication c d) :
    d.procedureCode = some m.procCode ∧ d.triggeringMessage = some m.kind ∧
      d.procedureCriticality = some m.procCrit ∧ d.ies = diagsOf (r.spec ep m.kind) m.ies := by
  have hd : d = eiDiag m (diagsOf (r.spec ep m.kind) m.ies) := by
    unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.terminate RanAp.Crit.notifyOnly at h
    cases hk : m.kind <;> cases hcl : RanAp.Crit.ProcInfo.cls ep <;>
      cases h1 : structuralError (r.spec ep m.kind) m.ies <;>
      cases h2 : hasReject (diagsOf (r.spec ep m.kind) m.ies) <;>
      cases h3 : RanAp.Crit.ProcInfo.hasFailure ep <;> cases h4 : r.sufficient m <;>
      cases h5 : pol.falselyConstructedFirst <;>
      cases h6 : (diagsOf (r.spec ep m.kind) m.ies).isEmpty <;>
      simp_all
  subst hd
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An initiating message with IEs in the wrong order, too many occurrences or an erroneously
present IE: none of its functional requests is executed. -/
@[req "REQ-38413-10.3.6-002"]
theorem structural_not_executed (hk : m.kind = .initiating)
    (hs : structuralError (r.spec ep m.kind) m.ies = true) :
    (iesVerdict r pol ep m).execute = false := by
  rw [hk] at hs
  unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.terminate
  simp only [hk, hs]
  repeat' split
  all_goals simp_all

/-- ... it is rejected with the unsuccessful outcome message and the cause "Abstract Syntax
Error (Falsely Constructed Message)". (With a "reject" IE as well the two clauses name different
causes and `pol.falselyConstructedFirst` chooses, AMB-6001.) -/
@[req "REQ-38413-10.3.6-003"]
theorem structural_failure_message (hk : m.kind = .initiating)
    (hs : structuralError (r.spec ep m.kind) m.ies = true)
    (h₁ : ¬NotComprehended (r.spec ep m.kind) m.ies .reject)
    (h₂ : ¬MissingIE (r.spec ep m.kind) m.ies .reject)
    (hf : ep.hasFailure = true) (hi : r.sufficient m = true) :
    iesVerdict r pol ep m = ⟨false, .failureMsg
      (.protocol .abstractSyntaxErrorFalselyConstructedMessage)
      (respDiag (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  have hr := no_reject _ _ h₁ h₂
  have hf' : RanAp.Crit.ProcInfo.hasFailure ep = true := hf
  rw [hk] at hs hr ⊢
  unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.terminate
  simp [hk, hs, hr, hf', hi]

/-- ... and with no unsuccessful outcome message, or not enough information to build it, the
procedure is terminated with the Error Indication procedure and the same cause. -/
@[req "REQ-38413-10.3.6-004" "REQ-38413-10.3.6-005"]
theorem structural_error_indication (hk : m.kind = .initiating)
    (hs : structuralError (r.spec ep m.kind) m.ies = true)
    (h₁ : ¬NotComprehended (r.spec ep m.kind) m.ies .reject)
    (h₂ : ¬MissingIE (r.spec ep m.kind) m.ies .reject)
    (hf : ep.hasFailure = false ∨ r.sufficient m = false) :
    iesVerdict r pol ep m = ⟨false, .errorIndication
      (.protocol .abstractSyntaxErrorFalselyConstructedMessage)
      (eiDiag m (diagsOf (r.spec ep m.kind) m.ies))⟩ := by
  have hr := no_reject _ _ h₁ h₂
  have hf' : (RanAp.Crit.ProcInfo.hasFailure ep && r.sufficient m) = false := by
    have : RanAp.Crit.ProcInfo.hasFailure ep = ep.hasFailure := rfl
    rcases hf with hf | hf <;> simp [this, hf]
  rw [hk] at hs hr ⊢
  unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.terminate
  simp [hk, hs, hr, hf']

/-- A response message with such a structural error: the procedure is unsuccessfully terminated
and local error handling is initiated. -/
@[req "REQ-38413-10.3.6-006"]
theorem response_structural_unsuccessful (hk : m.kind ≠ .initiating)
    (hs : structuralError (r.spec ep m.kind) m.ies = true) :
    iesVerdict r pol ep m = ⟨false, .localError⟩ := by
  unfold iesVerdict RanAp.Crit.iesVerdict
  cases h : m.kind <;> simp_all

/-- When an error terminates the procedure, the returned cause is the one of that error, even if
"ignore and notify" abstract syntax errors were also found: a rejected or falsely constructed
initiating message returns that cause, and a logical error found in the message returns its own
cause, whatever the message held. -/
@[req "REQ-38413-10.5-004"]
theorem terminating_cause (cause : Cause) :
    (m.kind = .initiating →
      hasReject (diagsOf (r.spec ep m.kind) m.ies) = true ∨
        structuralError (r.spec ep m.kind) m.ies = true →
      ∃ c d, ((iesVerdict r pol ep m).report = .failureMsg c d ∨
          (iesVerdict r pol ep m).report = .errorIndication c d) ∧
        (c = .protocol .abstractSyntaxErrorReject ∨
          c = .protocol .abstractSyntaxErrorFalselyConstructedMessage) ∧
        (structuralError (r.spec ep m.kind) m.ies = false →
          c = .protocol .abstractSyntaxErrorReject)) ∧
    (∀ c d, (logicalErrorVerdict r ep m cause).report = .failureMsg c d ∨
        (logicalErrorVerdict r ep m cause).report = .errorIndication c d → c = cause) := by
  constructor
  · intro hk h
    rw [hk] at h ⊢
    unfold iesVerdict RanAp.Crit.iesVerdict RanAp.Crit.terminate
    simp only [hk]
    repeat' split
    all_goals simp_all
  · intro c d
    unfold logicalErrorVerdict RanAp.Crit.logicalErrorVerdict RanAp.Crit.applyPrecedence
    cases RanAp.Crit.ProcInfo.cls ep <;> cases m.kind <;>
      cases RanAp.Crit.ProcInfo.hasFailure ep <;>
      cases RanAp.Crit.ProcInfo.isErrorIndication ep <;> cases r.peerKnown <;>
      simp [RanAp.Crit.Report.isSent] <;> intro h _ <;> exact h.symm

/-! ### Logical errors (clause 10.4) -/

/-- Logical error in the request of a class 1 procedure that has an unsuccessful outcome
message: that message is sent with the cause. -/
@[req "REQ-38413-10.4-002"]
theorem logical_request_failure_message (cause : Cause) (hp : r.peerKnown = true)
    (he : ep ≠ .errorIndication) (hc : ep.cls = .class1) (hk : m.kind = .initiating)
    (hf : ep.hasFailure = true) :
    logicalErrorVerdict r ep m cause = ⟨false, .failureMsg cause (respDiag [])⟩ := by
  have he' : RanAp.Crit.ProcInfo.isErrorIndication ep = false := by
    change (ep == .errorIndication) = false
    cases ep <;> first | rfl | exact absurd rfl he
  have hc' : RanAp.Crit.ProcInfo.cls ep = .class1 := hc
  have hf' : RanAp.Crit.ProcInfo.hasFailure ep = true := hf
  unfold logicalErrorVerdict RanAp.Crit.logicalErrorVerdict RanAp.Crit.applyPrecedence
  simp [hc', hk, hf', he', hp, RanAp.Crit.Report.isSent]

/-- ... without such a message, the procedure is terminated with the Error Indication procedure,
whose Criticality Diagnostics identify the message (Procedure Code and Triggering Message). -/
@[req "REQ-38413-10.4-003" "REQ-38413-10.4-004"]
theorem logical_request_error_indication (cause : Cause) (hp : r.peerKnown = true)
    (he : ep ≠ .errorIndication) (hc : ep.cls = .class1) (hk : m.kind = .initiating)
    (hf : ep.hasFailure = false) :
    logicalErrorVerdict r ep m cause = ⟨false, .errorIndication cause
      ⟨some m.procCode, some m.kind, some m.procCrit, []⟩⟩ := by
  have he' : RanAp.Crit.ProcInfo.isErrorIndication ep = false := by
    change (ep == .errorIndication) = false
    cases ep <;> first | rfl | exact absurd rfl he
  have hc' : RanAp.Crit.ProcInfo.cls ep = .class1 := hc
  have hf' : RanAp.Crit.ProcInfo.hasFailure ep = false := hf
  unfold logicalErrorVerdict RanAp.Crit.logicalErrorVerdict RanAp.Crit.applyPrecedence
  simp [hc', hk, hf', he', hp, RanAp.Crit.eiDiag, RanAp.Crit.Report.isSent]

/-- Logical error in a response message of a class 1 procedure: unsuccessfully terminated, local
error handling. -/
@[req "REQ-38413-10.4-005"]
theorem logical_response_local (cause : Cause) (hc : ep.cls = .class1)
    (hk : m.kind ≠ .initiating) :
    logicalErrorVerdict r ep m cause = ⟨false, .localError⟩ := by
  have hc' : RanAp.Crit.ProcInfo.cls ep = .class1 := hc
  unfold logicalErrorVerdict RanAp.Crit.logicalErrorVerdict RanAp.Crit.applyPrecedence
  cases h : m.kind <;> simp_all [RanAp.Crit.Report.isSent]

/-- Logical error in a message of a class 2 procedure: terminated with the Error Indication
procedure, identifying the message. -/
@[req "REQ-38413-10.4-006" "REQ-38413-10.4-007"]
theorem logical_class2_error_indication (cause : Cause) (hp : r.peerKnown = true)
    (he : ep ≠ .errorIndication) (hc : ep.cls = .class2) :
    logicalErrorVerdict r ep m cause = ⟨false, .errorIndication cause
      ⟨some m.procCode, some m.kind, some m.procCrit, []⟩⟩ := by
  have he' : RanAp.Crit.ProcInfo.isErrorIndication ep = false := by
    change (ep == .errorIndication) = false
    cases ep <;> first | rfl | exact absurd rfl he
  have hc' : RanAp.Crit.ProcInfo.cls ep = .class2 := hc
  unfold logicalErrorVerdict RanAp.Crit.logicalErrorVerdict RanAp.Crit.applyPrecedence
  simp [hc', he', hp, RanAp.Crit.eiDiag, RanAp.Crit.Report.isSent]

/-- When the Error Indication procedure rejects or reports a procedure that is not comprehended,
it carries the Procedure Code, the Triggering Message and the Procedure Criticality. -/
@[req "REQ-38413-10.3.4.1-005"]
theorem procCode_diagnostics (c : Cause) (d : CritDiag)
    (h : (procCodeVerdict m).report = .errorIndication c d) :
    d.procedureCode = some m.procCode ∧ d.triggeringMessage = some m.kind ∧
      d.procedureCriticality = some m.procCrit := by
  unfold procCodeVerdict RanAp.Crit.procCodeVerdict at h
  split at h <;> simp at h <;> obtain ⟨-, rfl⟩ := h <;> exact ⟨rfl, rfl, rfl⟩

end Cases

/-! ## Properties -/

/-- Every received IE gets exactly one reaction (clause 10.3.2). -/
theorem reaction_total (specs : List IESpec) (ies : List RxIE) :
    (ies.map (reactionOf specs)).length = ies.length :=
  RanAp.Crit.reaction_total specs ies

/-- An IE is accepted exactly when it is comprehended. -/
theorem reaction_accepted_iff (specs : List IESpec) (ie : RxIE) :
    reactionOf specs ie = .accepted ↔ comprehends specs ie.id = true :=
  RanAp.Crit.reaction_accepted_iff specs ie

/-- Terminating a procedure reports the cause it is given. -/
theorem terminate_cause (r : Receiver) (ep : EP) (m : RxMsg) (c : Cause)
    (ies : List IEDiag) :
    (∃ d, (terminate r ep m c ies).report = .failureMsg c d) ∨
      (∃ d, (terminate r ep m c ies).report = .errorIndication c d) :=
  RanAp.Crit.terminate_cause r ep m c ies

/-- An error in an Error Indication message never triggers an Error Indication
(clause 10.5): the report is the local error handling or nothing. -/
theorem ei_never_answers_ei (r : Receiver) (v : Verdict) :
    (applyPrecedence r true v).report = .none ∨
      (applyPrecedence r true v).report = .localError :=
  RanAp.Crit.ei_never_answers_ei r v

/-- Transfer syntax error (clause 10.2): a receiver that follows the "should" of the clause and
names the cause of the clause, "Transfer Syntax Error" (the default policy), does not execute the
PDU and initiates the Error Indication procedure with that protocol cause. -/
@[req "REQ-38413-10.2-001"]
theorem transfer_syntax_error_indication (r : Receiver) (falselyFirst : Bool)
    (hp : r.peerKnown = true) :
    r.receive { falselyConstructedFirst := falselyFirst } (.undecodable none) =
      ⟨false, .errorIndication (.protocol .transferSyntaxError) ⟨none, none, none, []⟩⟩ := by
  simp [Receiver.receive, RanAp.Crit.Receiver.receive, RanAp.Crit.applyPrecedence,
    RanAp.Crit.undecodableVerdict, hp, RanAp.Crit.Report.isSent]

/-- When the type of message cannot be decoded, the Error Indication procedure is initiated,
whatever the policy. -/
@[req "REQ-38413-10.3.4.1A-001"]
theorem unknown_type_error_indication (r : Receiver) (pol : Policy) (hp : r.peerKnown = true) :
    r.receive pol (.unknownType none) =
      ⟨false, .errorIndication pol.undecodableCause ⟨none, none, none, []⟩⟩ := by
  simp [Receiver.receive, RanAp.Crit.Receiver.receive, RanAp.Crit.applyPrecedence,
    RanAp.Crit.unknownTypeVerdict, hp, RanAp.Crit.Report.isSent]

/-- Whatever the cause, an undecodable PDU is never executed. -/
theorem undecodable_not_executed (pol : Policy) : (undecodableVerdict pol).execute = false := by
  unfold undecodableVerdict; rfl

end FiveGLean.TS38413
