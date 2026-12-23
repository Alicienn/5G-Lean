/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.ForwardRelocation

/-!
# TS 29.274 clauses 7.3.8 to 7.3.12: identification, access context and detach

The Identification exchange asks an old node for the identity of a UE, Forward
Access Context Notification moves radio state, and Detach Notification tells the
other node of an ISR pair that the UE detached.
-/

namespace FiveGLean.TS29274.MobilityNotices

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.ContextTransfer
open FiveGLean.TS29274.MobilityRules (Node DetachCause DetachReason detachCause)
open FiveGLean.TS29274.Transport (Interface)

/-! ## Identification Request -/

/-- An MME or SGSN asks when the UE uses a temporary identity and changed node
since it detached; a new AMF may ask an MME during a registration. -/
@[req "REQ-29274-7.3.8-001" "REQ-29274-7.3.8-002"]
def identificationSent (sender : Node) (temporaryIdentity changedNode : Bool) : Presence :=
  if eps sender && temporaryIdentity && changedNode then .shall
  else if sender == .amf && temporaryIdentity then .may
  else .none

/-- What an MME puts in the request: GUTI and the attach request for an old MME,
otherwise the RAI, P-TMSI and signature mapped from the GUTI. -/
@[req "REQ-29274-7.3.8-003" "REQ-29274-7.3.8-010"]
def mmeElements (oldIsMme : Bool) : List Element :=
  if oldIsMme then [.guti, .completeTauRequest] else [.rai, .ptmsi, .ptmsiSignature]

/-- An AMF builds the GUTI from the old 5G-GUTI the UE sent. -/
@[req "REQ-29274-7.3.8-009"]
def amfGuti (toEps : Nat → Nat) (oldFiveGGuti : Nat) : Nat := toEps oldFiveGGuti

/-- GUTI and the Complete Attach Request from a new MME or AMF on S10 and N26. -/
@[req "REQ-29274-7.3.8-015" "REQ-29274-7.3.8-019"]
def overMme (sender : Node) (guti : Nat) (attachRequest : List UInt8) (i : Interface) :
    Option (Nat × List UInt8) :=
  if (sender == .mme || sender == .amf) && (i == .s10 || i == .n26) then
    some (guti, attachRequest)
  else none

/-- RAI, P-TMSI and the signature received from the UE, on S3 and S16. -/
@[req "REQ-29274-7.3.8-016" "REQ-29274-7.3.8-017" "REQ-29274-7.3.8-018"]
def overSgsn (oldIsSgsn : Bool) (rai ptmsi : Nat) (signatureFromUe : Option Nat)
    (i : Interface) : Option Nat × Option Nat × Option Nat :=
  if i == .s3 || i == .s16 then
    (if oldIsSgsn then some rai else none, some ptmsi, signatureFromUe)
  else (none, none, none)

/-- The fields an SGSN pool handles when it relays the request. -/
structure Relayed where
  oldAddress : Option Nat
  udpPort : Option Nat
  hopCounter : Option Nat
  deriving DecidableEq, Repr

/-- The relaying SGSN adds the source address and port if they are absent, and
counts the hop. -/
@[req "REQ-29274-7.3.8-020" "REQ-29274-7.3.8-021" "REQ-29274-7.3.8-023"]
def relay (maximum sourceAddress sourcePort : Nat) (addCounter : Bool) (m : Relayed) : Relayed :=
  { oldAddress := some (m.oldAddress.getD sourceAddress)
    udpPort := some (m.udpPort.getD sourcePort)
    hopCounter := match m.hopCounter with
      | some n => some (n - 1)
      | none => if addCounter then some (maximum - 1) else none }

/-! ## Identification Response -/

/-- The MM context goes when the integrity or P-TMSI signature check of the
attach request succeeds. -/
@[req "REQ-29274-7.3.9-005"]
def contextOnCheck (checkSucceeded : Bool) (context : List UInt8) : Option (List UInt8) :=
  if checkSucceeded then some context else none

/-- The trace element, as in the Context Response. -/
@[req "REQ-29274-7.3.9-006" "REQ-29274-7.3.9-014"]
def identificationTrace (active : Bool) (i : Interface) : Option TraceElement :=
  traceElement active i

/-- The UE Usage Type, as in the Context Response. -/
@[req "REQ-29274-7.3.9-007" "REQ-29274-7.3.9-008" "REQ-29274-7.3.9-009"]
def identificationUsageType (sender : Node) (dedicatedCore : Bool) (subscribed : Option Nat)
    (i : Interface) : Option (Option Nat) :=
  usageType sender dedicatedCore subscribed i

/-- Monitoring events, as in the Context Response. -/
@[req "REQ-29274-7.3.9-010" "REQ-29274-7.3.9-012"]
def identificationMonitoring (events extensions : List Nat) (i : Interface) :
    List Nat × List Nat :=
  monitoring events extensions i

/-- The Trace Collection Entity URI, as in the Context Response. -/
@[req "REQ-29274-7.3.9-015" "REQ-29274-7.3.9-016"]
def identificationTraceUri (active traceIncluded : Bool) (consumer : Option (List UInt8))
    (i : Interface) : Option (List UInt8) :=
  traceUri active traceIncluded consumer i

/-! ## Forward Access Context Notification -/

/-- The old SGSN sends it on the RANAP message Forward SRNS Context, or on PS
handover Required when the bearer uses acknowledged LLC or delivery order. -/
@[req "REQ-29274-7.3.10-002" "REQ-29274-7.3.10-004"]
def notificationTriggered (forwardSrnsContext psHandoverRequired acknowledgedLlc
    deliveryOrder : Bool) : Bool :=
  forwardSrnsContext || (psHandoverRequired && (acknowledgedLlc || deliveryOrder))

/-- The new SGSN passes it to the radio access, in a PS handover only towards Iu
mode. -/
@[req "REQ-29274-7.3.10-003" "REQ-29274-7.3.10-005"]
def relayedToRadio (psHandover toIuMode : Bool) : Bool := !psHandover || toIuMode

/-- On S16: an element for each RAB context received, with the source RNC PDCP
context info when available. -/
@[req "REQ-29274-7.3.10-007" "REQ-29274-7.3.10-009" "REQ-29274-7.3.10-010"]
def radioContexts (rabContexts : List Nat) (pdcp : Option Nat) (i : Interface) :
    List Nat × Option Nat :=
  if i == .s16 then (rabContexts, pdcp) else ([], none)

/-- The PDU numbers for a bearer with acknowledged LLC or delivery order. -/
@[req "REQ-29274-7.3.10-011"]
def pduNumbers (acknowledgedLlc deliveryOrder : Bool) (numbers : Nat × Nat) : Option (Nat × Nat) :=
  if acknowledgedLlc || deliveryOrder then some numbers else none

/-- The eNB status and early status containers go over S10, with container
type 3. -/
@[req "REQ-29274-7.3.10-012" "REQ-29274-7.3.10-013" "REQ-29274-7.3.10-014"
  "REQ-29274-7.3.10-015"]
def enbContainers (status early : Option (List UInt8)) (i : Interface) :
    List (Nat × List UInt8) :=
  if i == .s10 then (status.toList ++ early.toList).map (3, ·) else []

/-! ## Detach Notification -/

/-- An MME or SGSN notifies the other in a detach when ISR is activated. -/
@[req "REQ-29274-7.3.12-001" "REQ-29274-7.3.12-002"]
def detachNotified (sender : Node) (isrActivated : Bool) : Bool := eps sender && isrActivated

/-- A complete detach removes the other node's registration too; a local or IMSI
only detach does not. -/
@[req "REQ-29274-7.3.12-003" "REQ-29274-7.3.12-006"]
def otherRegistrationDetached (cause : DetachCause) : Bool := cause == .completeDetach

/-- The cause follows the detach procedure, as in `detachCause`. -/
@[req "REQ-29274-7.3.12-004" "REQ-29274-7.3.12-015"]
def causeOfProcedure (reason : DetachReason) : DetachCause := detachCause reason

/-- An SGSN adds a Detach Type to a complete detach of a combined IMSI/EPS
attached UE with ISR activated. -/
@[req "REQ-29274-7.3.12-010" "REQ-29274-7.3.12-017"]
def detachTypePresent (sender : Node) (cause : DetachCause) (combinedAttached isrActivated : Bool) :
    Bool :=
  sender == .sgsn && cause == .completeDetach && combinedAttached && isrActivated

end FiveGLean.TS29274.MobilityNotices
