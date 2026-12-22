/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.ImsGate

/-!
# TS 29.514 clauses B.3 to B.7: forking, early media, signalling flows and emergency sessions
-/

namespace FiveGLean.TS29514.Ims.Session

open FiveGLean.Spec FiveGLean.TS29514

/-- The P-CSCF handles forking when the IMS_SBI feature is supported. -/
@[req "REQ-29514-B.3.0-001"]
def handlesForking (features : List String) : Bool := features.contains "IMS_SBI"

/-- `sipForkInd` of an update: several dialogues for every early dialogue after the first. -/
@[req "REQ-29514-B.3.1-001" "REQ-29514-B.3.1-002" "REQ-29514-B.3.1-003" "REQ-29514-B.3.1-004"]
def forkIndication (earlyDialogue : Nat) : Option String :=
  if earlyDialogue = 0 then none else some "SEVERAL_DIALOGUES"

/-- The authorisation of one flow: bandwidth and whether its gate is open. -/
structure Authorized where
  bandwidth : Nat
  open_ : Bool
  deriving DecidableEq, Repr

/-- Another forked dialogue never sums bandwidths: the authorisation is the maximum. -/
@[req "REQ-29514-B.3.1-005" "REQ-29514-B.3.1-006" "REQ-29514-B.3.1-007" "REQ-29514-B.3.1-008"]
def forkBandwidth (current requested : Nat) : Nat := max current requested
/-- A gate opened by one dialogue stays open under `SEVERAL_DIALOGUES`. -/
@[req "REQ-29514-B.3.1-009" "REQ-29514-B.3.1-010"]
def forkGate (current requested : Bool) : Bool := current || requested
/-- A `REMOVED` component is left as authorised. -/
@[req "REQ-29514-B.3.1-011"]
def forkUpdate (a : Authorized) (status : FStatus) (bw : Nat) : Authorized :=
  match status with
  | .removed => a
  | .disabled => ⟨forkBandwidth a.bandwidth bw, a.open_⟩
  | _ => ⟨forkBandwidth a.bandwidth bw, true⟩

theorem fork_never_closes (a : Authorized) (s : FStatus) (b : Nat) (h : a.open_ = true) :
    (forkUpdate a s b).open_ = true := by
  cases s <;> simp [forkUpdate, h]
theorem fork_never_lowers (a : Authorized) (s : FStatus) (b : Nat) :
    a.bandwidth ≤ (forkUpdate a s b).bandwidth := by
  cases s <;> simp [forkUpdate, forkBandwidth] <;> omega

/-- The SDP of each early dialogue is kept until the first final answer. -/
@[req "REQ-29514-B.3.2-001"]
def storedDialogues (dialogues : List String) (finalSeen : Bool) : List String :=
  if finalSeen then [] else dialogues
/-- The update on the final response resets `sipForkInd` and carries the full service
  information of that dialogue. -/
@[req "REQ-29514-B.3.2-002" "REQ-29514-B.3.2-003"]
def finalForkIndication : Option String := none
/-- With the single dialogue indication the authorisation matches the request exactly. -/
@[req "REQ-29514-B.3.2-004" "REQ-29514-B.3.2-005" "REQ-29514-B.3.2-006"]
def singleUpdate (status : FStatus) (bw : Nat) : Option Authorized :=
  match status with
  | .removed => none
  | .disabled => some ⟨bw, false⟩
  | _ => some ⟨bw, true⟩

theorem single_update_removes (b : Nat) : singleUpdate .removed b = none := rfl

@[req "REQ-29514-B.4-001"]
def subscribeSignalling : Duty := cMay (F "initialRegisterReceived")
  "subscribe to the status of the AF signalling path"
@[req "REQ-29514-B.4-002"]
def receiveSignalling : Duty :=
  cMay (F "signallingSubscribed") "receive notifications of the status"
@[req "REQ-29514-B.4-003"]
def cancelSignalling : Duty :=
  cShall (F "ueDeregistered") "cancel the signalling status subscription"
@[req "REQ-29514-B.4-004"]
def onLossOfSignalling : Duty :=
  cShall (F "signallingLossNotified") "apply the loss of signalling behaviour"

@[req "REQ-29514-B.5-001" "REQ-29514-B.5-002"]
def requestIdentities : Duty := cMay (Any [F "emergencyRegistration", F "noServiceInformation"])
  "ask the PCF for the 5GS level UE identities"
@[req "REQ-29514-B.5-003" "REQ-29514-B.5-004"]
def createForIdentities : Duty := cShall (F "identitiesRequested")
  "create a session context with the UE address and afReqData UE_IDENTITY"
@[req "REQ-29514-B.5-005"]
def emergencyUrn : Duty := cShall (F "identitiesForEmergency") "set servUrn to sos"
@[req "REQ-29514-B.5-006"]
def emergencyPriority : Duty := cShall (All [F "messagePrioritySupported", F "emergencySession"])
  "include 3gpp-Sbi-Message-Priority"
@[req "REQ-29514-B.5-007"]
def bindIdentityRequest : Duty := pShall (F "identityCreateReceived") "perform session binding"
@[req "REQ-29514-B.5-008"]
def emergencyPolicy : Duty := pMay (F "servUrnIsEmergency") "apply special policies"
@[req "REQ-29514-B.5-009"]
def answerIdentities : Duty := pShall (All [F "servUrnIsEmergency", F "ueIdentitiesRequired"])
  "return the available identities in ueIds with 201 Created"
@[req "REQ-29514-B.5-010"]
def dropContext : Duty := cMay T "delete the session context"
/-- The URN of an emergency service: the sub-service is carried in `servUrn`. -/
@[req "REQ-29514-B.5-011" "REQ-29514-B.5-012"]
def emergencyServiceUrn (sub : Option String) : String :=
  match sub with
  | none => "sos"
  | some s => "sos." ++ s

@[req "REQ-29514-B.6.1-001"]
def earlySession : Duty := cMay (All [F "feature:IMS_SBI", F "earlySessionSdp"])
  "apply the early session procedures"

@[req "REQ-29514-B.6.2-001" "REQ-29514-B.6.2-002"]
def earlyProvision : Duty := cShall (F "earlySessionSdp")
  "provision information from both dispositions with the Annex C mapping"
/-- Whether the early media line and the session media line share one media component. -/
@[req "REQ-29514-B.6.2-003"]
def shareComponent (sameType sameDirection singleLine specialPolicy : Bool) : Bool :=
  sameType && sameDirection && singleLine && !specialPolicy
@[req "REQ-29514-B.6.2-004" "REQ-29514-B.6.2-005"]
theorem different_types_split (d s p : Bool) : shareComponent false d s p = false := rfl
@[req "REQ-29514-B.6.2-006"]
def earlyFirst : Duty :=
  cShall (F "earlySdpBeforeSession") "use components dedicated to the early SDP"
@[req "REQ-29514-B.6.2-007" "REQ-29514-B.6.2-008"]
def separateUpdates : Duty := cShall (F "mixedComponent")
  "send the two derivations in separate acknowledged updates"
/-- `sipForkInd` of the n-th update in a mixed provisioning. -/
@[req "REQ-29514-B.6.2-009" "REQ-29514-B.6.2-010"]
def mixedForkIndication (update : Nat) : Option String :=
  if update = 0 then none else some "SEVERAL_DIALOGUES"

theorem first_has_no_fork : mixedForkIndication 0 = none := rfl

/-- The session disposition SDP is stored until the first final answer. -/
@[req "REQ-29514-B.6.3-001"]
def keptSessionSdp (finalSeen : Bool) (sdp : String) : Option String :=
  if finalSeen then none else some sdp
/-- After the final answer only the session SDP is provisioned, with no or a single dialogue
  indication. -/
@[req "REQ-29514-B.6.3-002" "REQ-29514-B.6.3-003" "REQ-29514-B.6.3-004"]
def finalIndicationOk (indication : Option String) : Bool :=
  indication == none || indication == some "SINGLE_DIALOGUE"
/-- Components that only relate to early media are removed. -/
@[req "REQ-29514-B.6.3-005"]
def finalStatus (onlyEarly : Bool) (status : FStatus) : FStatus :=
  if onlyEarly then .removed else status

@[req "REQ-29514-B.7-001"]
def provisionSignalling : Duty := cMay (F "registrationConcluded")
  "provision the SIP signalling flow information"
@[req "REQ-29514-B.7-002"]
def reuseContext : Duty := cShall (F "signallingContextExists") "reuse the open session context"
/-- The flow descriptions match the IP headers on the wire. -/
@[req "REQ-29514-B.7-003"]
def descriptionsMatch (declared wire : List String) : Bool := declared == wire
/-- `afSigProtocol` of SIP signalling flows. -/
@[req "REQ-29514-B.7-004"]
def signallingProtocolSip : String := "SIP"
@[req "REQ-29514-B.7-005"]
def deprovision : Duty := cShall (F "signallingTerminated") "de-provision the signalling flows"

/-- All duties of this block. -/
def duties : List Duty :=
  [subscribeSignalling, receiveSignalling, cancelSignalling, onLossOfSignalling,
    requestIdentities, createForIdentities, emergencyUrn, emergencyPriority, bindIdentityRequest,
    emergencyPolicy, answerIdentities, dropContext, earlySession, earlyProvision, earlyFirst,
    separateUpdates, provisionSignalling, reuseContext, deprovision]
end FiveGLean.TS29514.Ims.Session

