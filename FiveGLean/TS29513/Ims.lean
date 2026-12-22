/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29513.SdpMapping

/-!
# TS 29.513 Annex B: policy control for IMS sessions

Gating of IP flows from the SDP, the session release triggers, subscriptions at IMS
registration, RLOS, and the P-CSCF reactions to failures. The Diameter messages of Rx are
those of TS 29.214.
-/

namespace FiveGLean.TS29513.Ims

open FiveGLean.Spec FiveGLean.TS29513.Sdp

/-- Which directions of the IP flows are open (uplink, downlink). -/
structure Gates where
  uplink : Bool
  downlink : Bool
  deriving DecidableEq, Repr

/-- Gates from the direction of the latest SDP of the media: a unidirectional media opens one
direction, an inactive one none. `side` is the side that sent the SDP. -/
@[req "REQ-29513-B.3.2-001" "REQ-29513-B.3.2-002" "REQ-29513-B.3.2-003"]
def gates (side : SdpSide) : Direction → Gates
  | .sendrecv => ⟨true, true⟩
  | .inactive => ⟨false, false⟩
  | .sendonly => if side == .ueOriginated then ⟨true, false⟩ else ⟨false, true⟩
  | .recvonly => if side == .ueOriginated then ⟨false, true⟩ else ⟨true, false⟩

/-- Putting a media on hold: inactive disables both directions, a unidirectional attribute only
the deactivated one. -/
@[req "REQ-29513-B.3.3-001" "REQ-29513-B.3.3-002" "REQ-29513-B.3.3-003"]
def onHold (side : SdpSide) (d : Direction) : Gates := gates side d

theorem onHold_inactive (s : SdpSide) : onHold s .inactive = ⟨false, false⟩ := rfl

theorem sendonly_one_direction (s : SdpSide) :
    (gates s .sendonly).uplink ≠ (gates s .sendonly).downlink := by
  cases s <;> decide

/-- How the P-CSCF asks the PCF to open or close gates. -/
inductive GateRequest where
  | n5Update | rxAar
  deriving DecidableEq, Repr

@[req "REQ-29513-B.3.2-004" "REQ-29513-B.3.2-005" "REQ-29513-B.3.3-004" "REQ-29513-B.3.3-005"]
def gateRequest (usesN5 : Bool) : GateRequest := if usesN5 then .n5Update else .rxAar

/-- The messages that release an IMS session. -/
inductive SipMessage where
  | bye
  | response (code : Nat) (toInitialInvite : Bool)
  deriving DecidableEq, Repr

@[req "REQ-29513-B.4.1-001"]
def releasesSession : SipMessage → Bool
  | .bye => true
  | .response c initial => (300 ≤ c && c < 400) || (initial && 400 ≤ c && c < 700)

#guard releasesSession (.response 486 true)
#guard !releasesSession (.response 200 true)

/-- A QoS flow release concerns some or all of the IP flows of the IMS session. -/
@[req "REQ-29513-B.4.2-001"]
def lostFlows (released : Nat) (flows : List (Nat × Nat)) : List Nat :=
  (flows.filter (·.2 == released)).map (·.1)

/-- The events the PCF needs from the PDU session, subscribed once. -/
inductive PduEvent where
  | qosNotification | accessTypeChange | plmnChange
  deriving DecidableEq, Repr

@[req "REQ-29513-B.5-001" "REQ-29513-B.7-001" "REQ-29513-B.8-001"]
def ensureSubscribed (subscribed : List PduEvent) (e : PduEvent) : List PduEvent :=
  if subscribed.contains e then subscribed else e :: subscribed

theorem ensureSubscribed_mem (s : List PduEvent) (e : PduEvent) :
    e ∈ ensureSubscribed s e := by
  unfold ensureSubscribed
  split
  · rename_i h
    simpa using h
  · exact List.mem_cons_self

theorem ensureSubscribed_idempotent (s : List PduEvent) (e : PduEvent) :
    ensureSubscribed (ensureSubscribed s e) e = ensureSubscribed s e := by
  have h := ensureSubscribed_mem s e
  generalize ensureSubscribed s e = t at h ⊢
  simp [ensureSubscribed, h]

/-! ### Emergency and Restricted Local Operator Services, clause B.10 -/

inductive Service where
  | emergency | rlos
  deriving DecidableEq, Repr

structure ServiceNames where
  indication : String
  session : String
  dnn : String
  callBack : Bool
  eutranOnly : Bool
  deriving DecidableEq, Repr

/-- RLOS follows the emergency procedures of clause B.1 with these differences. -/
@[req "REQ-29513-B.10-001" "REQ-29513-B.10-002" "REQ-29513-B.10-003" "REQ-29513-B.10-004"]
def names : Service → ServiceNames
  | .emergency => ⟨"emergency indication", "emergency session", "emergency DNN", true, false⟩
  | .rlos => ⟨"RLOS indication", "RLOS session", "RLOS DNN", false, true⟩

@[req "REQ-29513-B.10-005" "REQ-29513-B.10-006" "REQ-29513-B.10-007"]
theorem rlos_names : (names .rlos).session = "RLOS session" ∧ (names .rlos).dnn = "RLOS DNN" ∧
    (names .rlos).callBack = false := ⟨rfl, rfl, rfl⟩

/-- The P-CSCF may require UE identities, over N5 or Rx. -/
@[req "REQ-29513-B.1-001"]
def requestsIdentities (required : Bool) : List String :=
  if required then ["SUPI", "GPSI"] else []

/-! ### Failure handling, clause B.15.2 -/

/-- When the SMF fails and a failure detection feature is supported, the PCF terminates the
session over N5 (notification) or Rx (ASR). -/
inductive Termination where
  | n5Notify | rxAsr
  deriving DecidableEq, Repr

@[req "REQ-29513-B.15.2-001" "REQ-29513-B.15.2-002"]
def onSmfFailure (usesN5 smfFailureDetection pcefFailureDetection : Bool) :
    Option Termination :=
  if usesN5 then if smfFailureDetection then some .n5Notify else none
  else if pcefFailureDetection then some .rxAsr else none

/-- The satellite identifier serving the UE is requested over the existing Rx session. -/
@[req "REQ-29513-B.14-001"]
def satelliteRequest (rxSessionExists : Bool) : Option GateRequest :=
  if rxSessionExists then some .rxAar else none

/-! ### Provisioning of service information, clauses B.2 and B.3 -/

/-- The phase of the SDP exchange from which the service information is derived. -/
inductive Phase where
  /-- From the SDP offer only: preliminary, still to be negotiated. -/
  | offer
  /-- From the offer and answer exchange. -/
  | answer
  deriving DecidableEq, Repr

inductive Side where
  | originating | terminating
  deriving DecidableEq, Repr

/-- Why the originating P-CSCF provisions already from the offer. -/
inductive OfferReason where
  | allowRejection | locationInOffer | roamingAuthentication | psapCallback | preAuthorization
  deriving DecidableEq, Repr

/-- The reasons that apply to each side at session establishment. -/
@[req "REQ-29513-B.2.1-003" "REQ-29513-B.2.1-004" "REQ-29513-B.2.1-005"
  "REQ-29513-B.2.1-006"]
def originatingReasons : List OfferReason :=
  [.allowRejection, .locationInOffer, .roamingAuthentication, .psapCallback]

@[req "REQ-29513-B.2.2-004" "REQ-29513-B.2.2-005"]
def terminatingReasons : List OfferReason := [.allowRejection, .preAuthorization]

/-- The same two reasons at session modification. -/
@[req "REQ-29513-B.3.1-003" "REQ-29513-B.3.1-004"]
def modificationReasons : List OfferReason := terminatingReasons

/-- Provisioning from the offer is optional: it happens when a reason of the side applies. -/
@[req "REQ-29513-B.2.1-002" "REQ-29513-B.2.2-003" "REQ-29513-B.3.1-002"]
def provisionsAtOffer (side : Side) (wanted : List OfferReason) : Bool :=
  wanted.any fun r => match side with
    | .originating => originatingReasons.contains r
    | .terminating => terminatingReasons.contains r

/-- What the PCF does with the service information of a phase: from the offer alone it checks
and authorizes but provisions no PCC rules. -/
structure PcfActions where
  authorize : Bool
  bindSession : Bool
  provisionRules : Bool
  deriving DecidableEq, Repr

def pcfActions : Phase → PcfActions
  | .offer => ⟨true, true, false⟩
  | .answer => ⟨true, true, true⟩

/-- Updated service information may imply PCC rule provisioning, authorized QoS, and enabling
or disabling IP flows. -/
@[req "REQ-29513-B.3.1-001" "REQ-29513-B.3.1-005" "REQ-29513-B.3.1-006"]
def implications (old new : Gates) (bandwidthChanged : Bool) : Bool × Bool :=
  (bandwidthChanged || old != new, old != new)

/-- The P-CSCF may ask for access network information and the EPS fallback indication, at the
latest step where it was not requested before. -/
@[req "REQ-29513-B.2.2-006" "REQ-29513-B.2.2-007" "REQ-29513-B.2.2-008"]
def mayRequestInfo (alreadyRequested : Bool) : Bool := !alreadyRequested

/-- By local configuration the P-CSCF may include the EPS fallback indication in the SIP
messages it sends on. -/
@[req "REQ-29513-B.2.1-001" "REQ-29513-B.2.2-002" "REQ-29513-B.2.2-009"]
def forwardsEpsFallback (configured : Bool) (indication : Option Unit) : Bool :=
  configured && indication.isSome

/-- With NF failure checking, a terminating P-CSCF whose UE does not answer may check the 5GC
functions as in clause B.15. -/
@[req "REQ-29513-B.2.2-001"]
def checksNfFailure (supportsRecovery answerTimedOut : Bool) : Bool :=
  supportsRecovery && answerTimedOut

end FiveGLean.TS29513.Ims
