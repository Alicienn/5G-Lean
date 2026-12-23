/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.ChangeNotification
import FiveGLean.TS29274.Conditions.MobilityNotices

/-!
# TS 29.274 clauses 7.3.16 to 7.3.22 and 7.4.1

Relocation Cancel, Configuration Transfer Tunnel, RAN Information Relay, ISR
Status Indication, UE Registration Query and Suspend Notification.
-/

namespace FiveGLean.TS29274.SignallingNotices

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.ChangeNotification (ImsiUse)
open FiveGLean.TS29274.MobilityRules (Node)
open FiveGLean.TS29274.Transport (Interface)

/-! ## Relocation Cancel -/

/-- The IMSI, with emergency or RLOS attach treated alike. -/
@[req "REQ-29274-7.3.16-002" "REQ-29274-7.3.16-003"]
def cancelImsiUse (emergency rlos uiccless authenticated : Bool) : ImsiUse :=
  ChangeNotification.imsiUse (emergency || rlos) uiccless authenticated

/-- The ME identity for such a UE without UICC or authenticated IMSI. -/
@[req "REQ-29274-7.3.16-004"]
def cancelMeiSent (emergency rlos uiccless authenticated : Bool) : Bool :=
  ChangeNotification.meiSent (emergency || rlos) uiccless authenticated

/-- The Indication element is sent when one of its flags is set. -/
@[req "REQ-29274-7.3.16-005"]
def cancelIndicationSent (flags : List Bool) : Bool := ContextTransfer.indicationPresent flags

/-- The Unauthenticated IMSI flag for an emergency or RLOS attached UE. -/
@[req "REQ-29274-7.3.16-006"]
def cancelUnauthenticatedFlag (imsiPresent authenticated emergency rlos : Bool) : Bool :=
  ChangeNotification.unauthenticatedImsiFlag imsiPresent authenticated (emergency || rlos)

/-- In an SRNS relocation cancel, the cause the source RNC sent over Iu. -/
@[req "REQ-29274-7.3.16-007" "REQ-29274-7.3.16-008"]
def ranapCause (srnsCancel : Bool) (fromSourceRnc : Nat) : Option Nat :=
  if srnsCancel then some fromSourceRnc else none

/-- A Relocation Cancel Response answers a previous request: there is one only for
a sequence number that is waiting. -/
@[req "REQ-29274-7.3.17-001"]
def cancelResponse (pending : List Nat) (sequence : Nat) : Option Nat :=
  if pending.contains sequence then some sequence else none

/-! ## Configuration Transfer Tunnel -/

/-- The interface a configuration transfer is tunnelled over, between two
nodes. -/
@[req "REQ-29274-7.3.18-001"]
def tunnelInterface : Node → Node → Option Interface
  | .mme, .mme => some .s10
  | .mme, .amf => some .n26
  | .amf, .mme => some .n26
  | _, _ => none

/-- The kinds of SON configuration transfer. -/
inductive SonTransfer where
  | son | enDcSon | interSystemSon
  deriving DecidableEq, Repr

/-- The Container Type of each. -/
@[req "REQ-29274-7.3.18-006" "REQ-29274-7.3.18-007" "REQ-29274-7.3.18-008"
  "REQ-29274-7.3.18-009"]
def containerType : SonTransfer → Nat
  | .son => 3
  | .enDcSon => 5
  | .interSystemSon => 6

/-- What is being transferred, as far as the target identifier depends on it. -/
inductive Purpose where
  | sonWithoutEnDc | discoveryRequest | discoveryResponse | gnbToEnodeb | enodebToGnb
  deriving DecidableEq, Repr

/-- The node the target identifier names. -/
inductive TargetNode where
  | enodeb | enGnb | gnb
  deriving DecidableEq, Repr

/-- An en-gNB for a discovery request of a candidate en-gNB, an eNodeB for its
response and for a transfer without EN-DC, and between a gNB and an eNodeB the
receiving one, on N26. -/
@[req "REQ-29274-7.3.18-010" "REQ-29274-7.3.18-011" "REQ-29274-7.3.18-012"
  "REQ-29274-7.3.18-013"]
def targetNode : Purpose → Interface → Option TargetNode
  | .discoveryRequest, i => if i == .s10 || i == .n26 then some .enGnb else none
  | .sonWithoutEnDc, i => if i == .s10 then some .enodeb else none
  | .discoveryResponse, i => if i == .s10 || i == .n26 then some .enodeb else none
  | .gnbToEnodeb, i => if i == .n26 then some .enodeb else none
  | .enodebToGnb, i => if i == .n26 then some .gnb else none

/-- The connected eNodeB of the target en-gNB, in a discovery request, if the
source eNodeB gave it. -/
@[req "REQ-29274-7.3.18-014"]
def connectedTarget (p : Purpose) (provided : Option Nat) : Option Nat :=
  if p == .discoveryRequest then provided else none

/-! ## RAN Information Relay -/

/-- The BSS Container: the whole RIM PDU from its PDU type on, with Container
Type 2. -/
@[req "REQ-29274-7.3.19-003" "REQ-29274-7.3.19-004"]
def bssContainer (rimPdu : List UInt8) : Nat × List UInt8 := (2, rimPdu)

/-- The elements of a RAN Information Relay. -/
inductive RelayElement where
  | bssContainer | rimRoutingAddress
  deriving DecidableEq, Repr

/-- The RIM Routing Address is there when the source RAN node's message had it. -/
@[req "REQ-29274-7.3.19-005"]
def relayElements (sourceAddress : Option (List UInt8)) : List RelayElement :=
  .bssContainer :: (if sourceAddress.isSome then [.rimRoutingAddress] else [])

/-! ## ISR Status Indication -/

/-- What the ISR associated node is asked to do. -/
inductive IsrAction where
  | deactivation | paging | pagingStop
  deriving DecidableEq, Repr

/-- The value of the Action Indication. -/
@[req "REQ-29274-7.3.20-004"]
def actionValue : IsrAction → Nat
  | .deactivation => 1
  | .paging => 2
  | .pagingStop => 3

/-! ## UE Registration Query -/

/-- The S4-SGSN asks every MME that may hold the context, when the RAN asked for
it and the UE is not registered in the SGSN. -/
@[req "REQ-29274-7.3.21-003"]
def registrationQueries (queryMmes registeredInSgsn : Bool) (candidates : List Nat) : List Nat :=
  if queryMmes && !registeredInSgsn then candidates else []

/-- The answer to a query. -/
structure RegistrationAnswer where
  imsi : List UInt8
  accepted : Bool
  operator : Option Nat
  deriving DecidableEq

/-- The answer repeats the IMSI, says whether the UE is registered in the MME and,
if so, with which core network operator. -/
@[req "REQ-29274-7.3.22-001" "REQ-29274-7.3.22-002" "REQ-29274-7.3.22-003"]
def registrationAnswer (operatorOf : List UInt8 → Option Nat) (imsi : List UInt8) :
    RegistrationAnswer :=
  { imsi := imsi, accepted := (operatorOf imsi).isSome, operator := operatorOf imsi }

/-! ## Suspend Notification -/

/-- The IMSI is sent on S11 only. -/
@[req "REQ-29274-7.4.1-007"]
def suspendImsi (i : Interface) : Bool := i == .s11

/-- The Routeing Area Identity on S3 and S16 only. -/
@[req "REQ-29274-7.4.1-008" "REQ-29274-7.4.1-009"]
def suspendRai (i : Interface) : Bool := i == .s3 || i == .s16

/-- The LBI naming the default bearer, on S11 and S4. -/
@[req "REQ-29274-7.4.1-010"]
def suspendBearer (bearer : Nat) (i : Interface) : Option Nat :=
  if fromCore i then some bearer else none

/-- The P-TMSI on S3 and S16 only. -/
@[req "REQ-29274-7.4.1-011" "REQ-29274-7.4.1-012"]
def suspendPtmsi (i : Interface) : Bool := i == .s3 || i == .s16

/-- The Originating Node before a detach, when ISR was active and the node was in
connected state: the MME on S11, the S4-SGSN on S4. -/
@[req "REQ-29274-7.4.1-013" "REQ-29274-7.4.1-014"]
def originatingNode (isrActive connected : Bool) (i : Interface) : Option Node :=
  if isrActive && connected then
    if i == .s11 then some .mme else if i == .s4 then some .sgsn else none
  else none

/-- An SGSN of the pool relaying to the old SGSN adds the source address and port
if absent and counts the hop. -/
@[req "REQ-29274-7.4.1-015" "REQ-29274-7.4.1-016" "REQ-29274-7.4.1-018"]
def relaySuspend (maximum sourceAddress sourcePort : Nat) (addCounter : Bool)
    (m : MobilityNotices.Relayed) : MobilityNotices.Relayed :=
  MobilityNotices.relay maximum sourceAddress sourcePort addCounter m

/-- The old SGSN acknowledges to the relayed source port. -/
@[req "REQ-29274-7.4.1-017"]
def acknowledgePort (relayedPort : Option Nat) (usual : Nat) : Nat :=
  ContextTransfer.responsePort relayedPort usual

/-- The sender's F-TEID, the last value sent to the peer, on S11, S4, S5 and
S8. -/
@[req "REQ-29274-7.4.1-019"]
def suspendSenderFteid (lastSent : Nat) (i : Interface) : Option Nat :=
  if fromCore i || toPgw i then some lastSent else none

/-- A message with a sender F-TEID is handled only if it is the last one received
on the interface. -/
@[req "REQ-29274-7.4.1-020"]
def handlesSuspend (senderFteid : Option Nat) (lastReceived : Nat) : Bool :=
  senderFteid.all (· == lastReceived)

end FiveGLean.TS29274.SignallingNotices
