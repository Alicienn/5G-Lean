/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.X2.Procedures
import FiveGLean.TS38413.General.Rules
import FiveGLean.TS38413.General.Syntax

/-!
# X2AP message construction and transfer syntax (TS 36.423 clauses 9.3 and 9.4)

X2AP states the same construction rules as NGAP, so the functions of
`FiveGLean.TS38413.General` are used, linked here to the X2AP sentences.
-/

namespace FiveGLean.TS36423.Ies

open FiveGLean.ASN1 (Val)
open FiveGLean.TS38413 (Presence)
open FiveGLean.RanAp.Crit (IESpec RxIE)
open FiveGLean.TS38413.General (IEDef TransferSyntax PrivateUse resolveIEDef occurrenceBounds
  mandatoryExactlyOnce optionalAtMostOnce inObjectSetOrder wellConstructed constructionError
  privateMessageAllowed oneKindOnly listElements)

/-! ## Clause 9.3.1 -/

/-- ASN.1 takes precedence over the tabular format, except for the conditions of conditional
IEs. -/
@[req "REQ-36423-9.3.1-001"]
def x2apIeDef (asn1 tabular : IEDef) : IEDef := resolveIEDef asn1 tabular

/-- A sending entity follows the PDU definitions and the additional rules: object set order,
mandatory IEs exactly once, optional and conditional IEs at most once. -/
@[req "REQ-36423-9.3.1-002" "REQ-36423-9.3.1-003"]
def x2apWellConstructed (specs : List IESpec) (ies : List RxIE) : Bool := wellConstructed specs ies

/-- The object set definitions say how many times IEs appear. -/
@[req "REQ-36423-9.3.1-004" "REQ-36423-9.3.1-005" "REQ-36423-9.3.1-006"]
def x2apOccurrenceBounds (p : Presence) : Nat × Nat := occurrenceBounds p

theorem x2apWellConstructed_occurrences (specs : List IESpec) (ies : List RxIE)
    (h : x2apWellConstructed specs ies = true) :
    mandatoryExactlyOnce specs ies = true ∧ optionalAtMostOnce specs ies = true := by
  simp only [x2apWellConstructed, wellConstructed, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- The two parts of an IE container list: the list, an IE of its own, and its elements, of one
kind only. -/
@[req "REQ-36423-9.3.1-007" "REQ-36423-9.3.1-008" "REQ-36423-9.3.1-009"
  "REQ-36423-9.3.1-010"]
def x2apContainerList (elements : List Val) : Bool := oneKindOnly elements

/-- A message not constructed as defined is an abstract syntax error, handled as in clause
10. -/
@[req "REQ-36423-9.3.1-011"]
def x2apConstructionError (specs : List IESpec) (ies : List RxIE) : Bool :=
  constructionError specs ies

/-! ## Clause 9.3.2: private messages -/

/-- The private message mechanism may be used by vendors, for example for research, and not for
basic functionality, which is standardised. -/
@[req "REQ-36423-9.3.2-001" "REQ-36423-9.3.2-002" "REQ-36423-9.3.2-003"]
def x2apPrivateAllowed (use : PrivateUse) (basic : Bool) : Bool := privateMessageAllowed use basic

/-- Basic functionality is carried by a standard procedure, never by `privateMessage`. -/
@[req "REQ-36423-9.3.2-004"]
def x2apBasicCarrier (procedureCode : Nat) (basic : Bool) : Bool :=
  !basic ||
    RanAp.X2.procedures.any fun p => p.code == procedureCode && p.name != "privateMessage"

theorem x2apBasicCarrier_not_private : x2apBasicCarrier 11 true = false := by decide

/-! ## Clause 9.4: transfer syntax -/

/-- X2AP messages are encoded with BASIC-PER Aligned: `ts` holds the ASN.1 environment and the
`X2AP-PDU` type. -/
@[req "REQ-36423-9.4-001"]
def x2apEncode (ts : TransferSyntax) (v : Val) : Option (List UInt8) := ts.encode v

theorem x2apEncode_aligned (ts : TransferSyntax) (v : Val) :
    x2apEncode ts v = ASN1.PER.encodeBytes ts.env true ASN1.PER.defaultFuel ts.pdu v := rfl

end FiveGLean.TS36423.Ies
