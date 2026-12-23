/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.Schema
import FiveGLean.TS38413.Criticality

/-!
# NGAP messages as seen by the procedure machines

A decoded NGAP-PDU is an `NgMsg`: the elementary procedure, the message kind and
the list of top-level IEs, each with its identifier, the criticality sent with
it and its abstract value (`ASN1.Val`, the output of the generic PER decoder).
The two UE NGAP IDs are lifted out for convenience.

Typed views of the IEs a procedure needs are written by the procedure modules
as functions `NgMsg → Option View` that read the `Val` with the IE
identifiers of `Ids.lean`.
-/

namespace FiveGLean.TS38413

open FiveGLean.ASN1

/-- A top-level IE of an NGAP message. -/
structure NgIE where
  id : Nat
  crit : Criticality
  val : Val
  deriving Repr, Inhabited, BEq

/-- The IEs in the order `order` of their object set, which a sender keeps (TS 38.413
clause 9.4.1). IEs that `order` does not list stay at the end. Used where a message takes
further IEs from the environment, which may belong anywhere in the set. -/
def inSetOrder (order : List Nat) (ies : List NgIE) : List NgIE :=
  order.flatMap (fun i => ies.filter (·.id == i)) ++
    ies.filter fun x => !order.contains x.id

/-- An NGAP message with decoded content. -/
structure NgMsg where
  ep : EP
  kind : MsgKind
  /-- `AMF-UE-NGAP-ID` (0..2^40-1) when the message carries it. -/
  amfUeId : Option Nat := none
  /-- `RAN-UE-NGAP-ID` (0..2^32-1) when the message carries it. -/
  ranUeId : Option Nat := none
  ies : List NgIE := []
  deriving Repr, Inhabited, BEq

namespace NgMsg

/-- The value of the IE with identifier `id`, if present. -/
def find? (m : NgMsg) (id : Nat) : Option Val :=
  (m.ies.find? (·.id == id)).map NgIE.val

/-- Whether the IE with identifier `id` is present. -/
def has (m : NgMsg) (id : Nat) : Bool := (m.find? id).isSome

/-- The received view used by the error handling of clause 10. -/
def toRx (m : NgMsg) : RxMsg :=
  ⟨m.ep.code, m.ep.crit, m.kind, m.ies.map fun i => ⟨i.id, i.crit⟩⟩

/-- The message with only the IEs satisfying `p` (used to drop the IEs that were
not comprehended before a procedure machine looks at the message). -/
def keep (m : NgMsg) (p : Nat → Bool) : NgMsg := { m with ies := m.ies.filter (p ·.id) }

end NgMsg

/-- The UE NGAP ID pair of a message, as the AP ID rules of clause 10.6 see it. -/
def NgMsg.apIds (m : NgMsg) : Option (Nat × Nat) :=
  match m.amfUeId, m.ranUeId with
  | some a, some r => some (a, r)
  | _, _ => none

/-- The abstract value of a `Cause` IE (choice index = cause group, ASN.1 order). -/
def Cause.toVal : Cause → Val
  | .radioNetwork v => .choice 0 (.enum v)
  | .transport v => .choice 1 (.enum v)
  | .nas v => .choice 2 (.enum v)
  | .protocol c => .choice 3 (.enum c.idx)
  | .misc v => .choice 4 (.enum v)

end FiveGLean.TS38413
