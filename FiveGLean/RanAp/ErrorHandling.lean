/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Proc
import FiveGLean.RanAp.Crit
import FiveGLean.RanAp.Link
import FiveGLean.RanAp.F1.Procedures
import FiveGLean.RanAp.F1.Messages
import FiveGLean.RanAp.E1.Procedures
import FiveGLean.RanAp.E1.Messages
import FiveGLean.RanAp.Xn.Procedures
import FiveGLean.RanAp.Xn.Messages
import FiveGLean.RanAp.X2.Procedures
import FiveGLean.RanAp.X2.Messages

/-!
# Error handling of F1AP, E1AP, XnAP and X2AP (clause 10)

TS 38.473 clause 10, TS 37.483 clause 10 and TS 38.423 clause 10 apply the error
handling of TS 38.413 clause 10 (criticality of IEs, abstract syntax errors,
logical errors) with additions for non-UE-associated procedures; TS 36.423 clause 10 applies
that of TS 36.413 clause 10, the S1AP framework of the same structure. The generic,
AP-agnostic model is `FiveGLean.RanAp.Crit`; this module instantiates it with
the generated procedure and message tables of each AP: the receiver comprehends
the procedures of the table, and the definition of each message is the list of
its top-level IEs (identifier, criticality, presence).
-/

namespace FiveGLean.RanAp.ErrorHandling

open FiveGLean.RanAp

/-- Conversion of the criticality of the AP tables. -/
def critToCrit : RanAp.Criticality → FiveGLean.TS38413.Criticality
  | .reject => .reject
  | .ignore => .ignore
  | .notify => .notify

/-- Conversion of the presence of an IE. -/
def presToPres : RanAp.Presence → FiveGLean.TS38413.Presence
  | .optional => .optional
  | .conditional => .conditional
  | .mandatory => .mandatory

/-- Conversion of the kind of a message. -/
def kindToKind : RanAp.MsgKind → FiveGLean.TS38413.MsgKind
  | .initiating => .initiating
  | .successful => .successful
  | .unsuccessful => .unsuccessful

/-- Conversion of the procedure class. -/
def clsToCls : RanAp.ProcClass → FiveGLean.TS38413.EPClass
  | .class1 => .class1
  | .class2 => .class2

/-- The procedure descriptors of the tables are the procedures of the generic
error handling model. -/
instance : Crit.ProcInfo ProcDesc where
  cls d := clsToCls d.cls
  hasFailure d := d.unsuccessful.isSome
  isErrorIndication d := d.name == "errorIndication"

/-- Definition of a message for the receiver: its IEs in table order. -/
def ieSpecs (msgs : List MsgDesc) (d : ProcDesc) (k : RanAp.MsgKind) : List Crit.IESpec :=
  match (ApSpec.msgName d k).bind (lookupMsg msgs) with
  | none => []
  | some m => m.ies.map fun ie => { id := ie.id, crit := critToCrit ie.criticality,
                                     presence := presToPres ie.presence }

/-- The receiver of an AP: it comprehends the procedures of the table.
`sufficient` and `peerKnown` are the implementation-dependent parameters of
clauses 10.3.4.2 and 10.5. -/
def receiver (procs : List ProcDesc) (msgs : List MsgDesc)
    (sufficient : Crit.RxMsg → Bool := fun _ => true) (peerKnown : Bool := true) :
    Crit.Receiver ProcDesc where
  epOf c := lookupCode procs c
  spec d k := ieSpecs msgs d (match k with
    | .initiating => .initiating | .successful => .successful | .unsuccessful => .unsuccessful)
  sufficient := sufficient
  peerKnown := peerKnown

/-- A received message made of the non-optional IEs of its definition, as sent
by a compliant originator (table order and table criticalities). -/
def cleanMsg (msgs : List MsgDesc) (d : ProcDesc) (k : RanAp.MsgKind) : Crit.RxMsg :=
  { procCode := d.code, procCrit := critToCrit d.criticality, kind := kindToKind k,
    ies := ((ieSpecs msgs d k).filter (·.presence != .optional)).map
      fun s => { id := s.id, crit := s.crit } }

/-- The messages of a procedure table, with their kinds. -/
def allMessages (procs : List ProcDesc) : List (ProcDesc × RanAp.MsgKind) :=
  procs.flatMap fun d =>
    [(d, .initiating)] ++ (if d.successful.isSome then [(d, .successful)] else []) ++
      (if d.unsuccessful.isSome then [(d, .unsuccessful)] else [])

/-- Every message of the table, sent without error, is executed without
report. -/
def cleanOk (procs : List ProcDesc) (msgs : List MsgDesc) : Bool :=
  (allMessages procs).all fun (d, k) =>
    (receiver procs msgs).receive {} (.msg (cleanMsg msgs d k)) == ⟨true, .none⟩

/-- An unknown IE of the given criticality added at the end of every message. -/
def unknownIeReaction (procs : List ProcDesc) (msgs : List MsgDesc)
    (c : FiveGLean.TS38413.Criticality) (ok : Crit.Verdict → Bool) : Bool :=
  (allMessages procs).all fun (d, k) =>
    let m := cleanMsg msgs d k
    ok ((receiver procs msgs).receive {} (.msg { m with ies := m.ies ++ [⟨999999, c⟩] }))

/-- Same as `unknownIeReaction`, for the initiating messages only and without the
Error Indication procedure (clause 10.5: an error in an Error Indication message
never triggers an Error Indication, see `errorIndicationLocal`). -/
def unknownIeReactionInit (procs : List ProcDesc) (msgs : List MsgDesc)
    (c : FiveGLean.TS38413.Criticality) (ok : Crit.Verdict → Bool) : Bool :=
  procs.all fun d =>
    d.name == "errorIndication" ||
    let m := cleanMsg msgs d .initiating
    ok ((receiver procs msgs).receive {} (.msg { m with ies := m.ies ++ [⟨999999, c⟩] }))

/-- An unknown "reject" IE in an Error Indication message is handled locally. -/
def errorIndicationLocal (procs : List ProcDesc) (msgs : List MsgDesc) : Bool :=
  match lookupName procs "errorIndication" with
  | none => false
  | some d =>
    let m := cleanMsg msgs d .initiating
    (receiver procs msgs).receive {} (.msg { m with ies := m.ies ++ [⟨999999, .reject⟩] }) ==
      ⟨false, .localError⟩

/-- An unknown "ignore" IE is silently ignored: executed, no report. -/
def ignoreOk (v : Crit.Verdict) : Bool := v == ⟨true, .none⟩

/-- An unknown "reject" IE: the procedure is not executed. -/
def rejectOk (v : Crit.Verdict) : Bool := !v.execute

end FiveGLean.RanAp.ErrorHandling
