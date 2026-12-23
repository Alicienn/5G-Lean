/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.PER
import FiveGLean.TS38413.Criticality
import FiveGLean.TS38413.General.Layout

/-!
# NGAP message construction and transfer syntax (TS 38.413 clauses 9.4 and 9.5)

* 9.4.1: the additional rules a sending entity follows when it constructs a message: IEs in the
  order of the object set, mandatory IEs exactly once, optional and conditional IEs at most once,
  IE container lists with one kind of element; a message that is not so constructed is an
  abstract syntax error handled as in clause 10.3.6.
* 9.4.2: private messages are not used for basic functionality.
* 9.5: the transfer syntax is the ASN.1 BASIC-PER Aligned variant; the codec is `ASN1.PER`
  (`aperEncode` / `aperDecode`) applied to the NGAP-PDU type of the ASN.1 environment, a parameter.
-/

namespace FiveGLean.TS38413.General

open FiveGLean.ASN1 FiveGLean.Spec

/-! ## Clause 9.4.1: construction rules -/

/-- How many times an IE with this presence may appear: mandatory exactly once, optional or
conditional at most once. -/
@[req "REQ-38413-9.4.1-003"]
def occurrenceBounds : Presence → Nat × Nat
  | .mandatory => (1, 1)
  | .optional => (0, 1)
  | .conditional => (0, 1)

/-- The number of occurrences of the IE `id` in the container. -/
def occurrences (ies : List RxIE) (id : Nat) : Nat := (ies.filter (·.id == id)).length

/-- An IE shall appear exactly once if its presence is "mandatory". -/
@[req "REQ-38413-9.4.1-004"]
def mandatoryExactlyOnce (specs : List IESpec) (ies : List RxIE) : Bool :=
  specs.all fun s => s.presence != .mandatory || occurrences ies s.id == 1

/-- An IE may appear at most once if its presence is "optional" or "conditional". -/
@[req "REQ-38413-9.4.1-005"]
def optionalAtMostOnce (specs : List IESpec) (ies : List RxIE) : Bool :=
  specs.all fun s => s.presence == .mandatory || decide (occurrences ies s.id ≤ 1)

/-- IEs are ordered in the order in which they appear in the object set definition. -/
@[req "REQ-38413-9.4.1-002"]
def inObjectSetOrder (specs : List IESpec) (ies : List RxIE) : Bool := orderedOk specs ies

/-- The message is constructed according to the PDU definitions module and the additional rules
of clause 9.4.1 (`specs` are the object set entries of the message). -/
def wellConstructed (specs : List IESpec) (ies : List RxIE) : Bool :=
  inObjectSetOrder specs ies && mandatoryExactlyOnce specs ies && optionalAtMostOnce specs ies

/-- A message not constructed as defined is an abstract syntax error (case of clause 10.3.6):
here the order and multiplicity part, which is what `structuralError` of clause 10 detects. -/
def constructionError (specs : List IESpec) (ies : List RxIE) : Bool := structuralError specs ies

theorem misordered_is_construction_error (specs : List IESpec) (ies : List RxIE)
    (h : inObjectSetOrder specs ies = false) : constructionError specs ies = true := by
  simp [constructionError, structuralError, inObjectSetOrder] at *
  simp [h]

/-- A received message not constructed as defined (wrong order or too many occurrences) is an
abstract syntax error handled as clause 10.3.6 says: an initiating message is not executed and
is terminated with the cause "Falsely Constructed Message" (or "Reject", when there is also a
not comprehended "reject" IE and the policy returns that cause first, AMB-6001); a response
message ends the procedure unsuccessfully with local error handling. -/
@[req "REQ-38413-9.4.1-010"]
theorem not_constructed_handled_as_10_3_6 (r : Receiver) (pol : Policy) (ep : EP) (m : RxMsg)
    (h : inObjectSetOrder (r.spec ep m.kind) m.ies = false) :
    (m.kind = .initiating → ∃ c, (c = .protocol .abstractSyntaxErrorFalselyConstructedMessage ∨
        c = .protocol .abstractSyntaxErrorReject) ∧
      iesVerdict r pol ep m =
        terminate r ep m c (diagsOf (r.spec ep m.kind) m.ies)) ∧
    (m.kind ≠ .initiating → iesVerdict r pol ep m = ⟨false, .localError⟩) := by
  have hs : structuralError (r.spec ep m.kind) m.ies = true :=
    misordered_is_construction_error _ _ h
  constructor
  · intro hk
    rw [hk] at hs ⊢
    unfold iesVerdict terminate RanAp.Crit.iesVerdict
    simp only [hk, hs, Bool.true_and]
    split
    · exact ⟨_, Or.inl rfl, rfl⟩
    · split
      · exact ⟨_, Or.inr rfl, rfl⟩
      · exact ⟨_, Or.inl rfl, rfl⟩
  · intro hk
    unfold iesVerdict RanAp.Crit.iesVerdict
    cases hc : m.kind <;> simp_all

/-- An IE container list: a top-level IE whose value is a list. The container list is an IE of its
own (it carries its own `ProtocolIE-ID`) and holds the list elements. -/
@[req "REQ-38413-9.4.1-006" "REQ-38413-9.4.1-008"]
def listContainer (m : NgMsg) (id : Nat) : Option (List Val) :=
  match m.find? id with
  | some (.seqOf es) => some es
  | _ => none

/-- The list elements of a container list, each with the identifier of its kind, when the elements
are IE fields (second part of the definition). -/
@[req "REQ-38413-9.4.1-007"]
def listElements (es : List Val) : List (Option Nat) := es.map fun e => (itemOfVal e).map (·.1)

/-- For this version of the standard an IE container list contains only one kind of list element. -/
@[req "REQ-38413-9.4.1-009"]
def oneKindOnly (es : List Val) : Bool :=
  match listElements es with
  | [] => true
  | k :: rest => rest.all (· == k)

theorem listContainer_is_ie (m : NgMsg) (id : Nat) (es : List Val)
    (h : listContainer m id = some es) : m.has id = true := by
  unfold listContainer at h
  cases hf : m.find? id with
  | none => simp [hf] at h
  | some v => simp [NgMsg.has, hf]

/-! ## Clause 9.4.2: private messages -/

/-- The two uses the specification names for the private message mechanism. -/
inductive PrivateUse where
  | operatorSpecific
  | vendorResearch
  deriving DecidableEq, Repr

/-- The private message mechanism may be used for operator or vendor specific features outside
the basic functionality and by vendors for research purposes; it shall not be used for basic
functionality (`basic`), which shall be standardised. -/
@[req "REQ-38413-9.4.2-001" "REQ-38413-9.4.2-002" "REQ-38413-9.4.2-003"]
def privateMessageAllowed (_use : PrivateUse) (basic : Bool) : Bool := !basic

/-- Basic functionality is standardised, that is carried by the standard elementary procedures,
never by the private message. -/
def basicFunctionalityCarrier (m : NgMsg) (basic : Bool) : Bool :=
  !basic || decide (m.ep ≠ .privateMessage)

theorem basic_not_private (m : NgMsg) (h : m.ep = .privateMessage)
    (hb : basicFunctionalityCarrier m true = true) : False := by
  simp [basicFunctionalityCarrier, h] at hb

/-! ## Clause 9.5: transfer syntax -/

/-- The transfer syntax of NGAP: the ASN.1 environment of the NGAP module and the index of the
`NGAP-PDU` type in it. Both are parameters of the model. -/
structure TransferSyntax where
  env : Env
  pdu : Ty

/-- Encoding of an NGAP-PDU value with the BASIC-PER Aligned variant. -/
@[req "REQ-38413-9.5-001"]
def TransferSyntax.encode (ts : TransferSyntax) (v : Val) : Option (List UInt8) :=
  PER.aperEncode ts.env ts.pdu v

/-- Decoding of an NGAP-PDU with the BASIC-PER Aligned variant. -/
@[req "REQ-38413-9.5-001"]
def TransferSyntax.decode (ts : TransferSyntax) (os : List UInt8) : Option Val :=
  PER.aperDecode ts.env ts.pdu os

/-- The transfer syntax is the aligned variant (alignment flag `true`), not the unaligned one. -/
theorem encode_is_aligned (ts : TransferSyntax) (v : Val) :
    ts.encode v = PER.encodeBytes ts.env true PER.defaultFuel ts.pdu v := rfl

end FiveGLean.TS38413.General
