/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# NGAP basic vocabulary (TS 38.413)

Criticality, presence, elementary procedure classes, message kinds and the
cause values of the protocol group that the error handling of clause 10 uses.
The numeric values follow the ASN.1 enumerations of TS 38.413 clause 9.4.
-/

namespace FiveGLean.TS38413

/-- Criticality information of an IE, IE group or procedure code
(clause 10.2): "Reject IE", "Ignore IE and Notify Sender", "Ignore IE". -/
inductive Criticality where
  | reject
  | ignore
  | notify
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Presence of an IE or IE group (clause 10.3.3). -/
inductive Presence where
  | optional
  | conditional
  | mandatory
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Class of an elementary procedure (clause 3.1). -/
inductive EPClass where
  | class1
  | class2
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Which message of an elementary procedure is meant. The values mirror the
ASN.1 `TriggeringMessage` enumeration. -/
inductive MsgKind where
  | initiating
  | successful
  | unsuccessful
  deriving DecidableEq, Repr, Inhabited, BEq

/-- `TypeOfError` of the criticality diagnostics. -/
inductive TypeOfError where
  | notUnderstood
  | missing
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The cause values of the protocol group (`CauseProtocol`). -/
inductive CauseProtocol where
  | transferSyntaxError
  | abstractSyntaxErrorReject
  | abstractSyntaxErrorIgnoreAndNotify
  | messageNotCompatibleWithReceiverState
  | semanticError
  | abstractSyntaxErrorFalselyConstructedMessage
  | unspecified
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Causes. Only the protocol group is given a structure here; the other groups
are carried by their numeric ASN.1 value so that the model can transport any
cause. -/
inductive Cause where
  | radioNetwork (v : Nat)
  | transport (v : Nat)
  | nas (v : Nat)
  | protocol (c : CauseProtocol)
  | misc (v : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- One item of the *Information Element Criticality Diagnostics*. -/
structure IEDiag where
  /-- Criticality of the reported IE or IE group as received or specified. -/
  iECriticality : Criticality
  /-- The `ProtocolIE-ID`. -/
  iEId : Nat
  typeOfError : TypeOfError
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The *Criticality Diagnostics* IE (clause 9.3.1.3). -/
structure CritDiag where
  procedureCode : Option Nat := none
  triggeringMessage : Option MsgKind := none
  procedureCriticality : Option Criticality := none
  ies : List IEDiag := []
  deriving DecidableEq, Repr, Inhabited, BEq

end FiveGLean.TS38413
