/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.State

/-!
# TS 24.501 clauses 5.3.24, 5.3.25 and 5.3.27: paging assistance information

WUS assistance information (5.3.24), PEIPS assistance information (5.3.25) and
LP-WUS, LP-WUS disabling and LP-WUSPS assistance information (5.3.27) follow the same
pattern, so one model with a `Kind` covers them.

* The UE side (`UeAssist`): the information received in the last registration
  procedure is used only if the Negotiated IE was received then (`usable`); otherwise it
  is deleted (`ueOnRegistration`). While an emergency PDU session exists over 3GPP
  access the information is suspended (`onEmergencyEstablished`, `onEvent`).
* The network side (`NetAssist`): it stores the support indication and the information,
  and deletes the information if it does not accept the request (`netOnRegistration`).
* The WUS request rules: when the UE may include its paging probability
  (`mayIncludeProbability`), and when it must register again after an emergency PDU
  session (`needsReRegistration`).

Theorems: `Gen2AssistProofs.lean`, tests: `Gen2AssistTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Gen2.Assist

open FiveGLean.Core FiveGLean.TS24501.MM

/-- The kind of assistance information. The UE and the network may support PEIPS
assistance information (clause 5.3.25). -/
inductive Kind where
  | wus
  | peips
  | lpWusps
  deriving DecidableEq, Repr

/-- The kind of registration procedure. -/
inductive RegType where
  | initial
  | mobility
  | periodic
  deriving DecidableEq, Repr

/-- The registration procedures whose Negotiated IE decides the use of the
information: any registration for WUS, initial or mobility registration update for
PEIPS and LP-WUSPS. -/
def counts : Kind → RegType → Bool
  | .wus, _ => true
  | _, .periodic => false
  | _, _ => true

/-- Support of LP-WUS and its options (clause 5.3.27): the UE and the network may
support LP-WUS, LP-WUS disabling (only with LP-WUS support) and LP-WUSPS assistance
information (only with LP-WUS support). -/
structure LpWusSupport where
  lpWus : Bool := false
  disabling : Bool := false
  lpWuspsAssist : Bool := false
  deriving DecidableEq, Repr

/-- The options only exist with LP-WUS support. -/
@[req "REQ-24501-5.3.27.2-001" "REQ-24501-5.3.27.2-002" "REQ-24501-5.3.27.3-001"]
def LpWusSupport.valid (s : LpWusSupport) : Bool := s.lpWus || (!s.disabling && !s.lpWuspsAssist)

/-- The UE's state for one kind of assistance information. -/
structure UeAssist where
  /-- The information received from the network, if any. -/
  info : Option Bytes := none
  /-- The Negotiated IE was received during the last (counting) registration. -/
  receivedLast : Bool := false
  /-- Suspended because of an emergency PDU session. -/
  suspended : Bool := false
  /-- The IE (or the capability indication) was missed during the last registration
  because of an active emergency PDU session over 3GPP access. -/
  missedDueToEmergency : Bool := false
  deriving DecidableEq, Repr

/-- The UE has completed a registration procedure. `negotiated` is the content of the
Negotiated IE; `emergencyPdu` says that an emergency PDU session over 3GPP access was
active; `capNotIndicated` says that the UE did not indicate its capability (WUS, PEIPS
or NR paging subgrouping) in that registration because of that session. Registrations that do not count (periodic, for PEIPS and LP-WUSPS) change
nothing. Without the IE the UE deletes the information. -/
@[req "REQ-24501-5.3.24-011" "REQ-24501-5.3.25-006" "REQ-24501-5.3.27.3-005"]
def ueOnRegistration (k : Kind) (t : RegType) (emergencyPdu capNotIndicated : Bool) (negotiated : Option Bytes) (u : UeAssist) : UeAssist :=
  if counts k t then
    { u with info := negotiated, receivedLast := negotiated.isSome, suspended := false, missedDueToEmergency := emergencyPdu && capNotIndicated }
  else u

/-- The UE uses the information only if the Negotiated IE was received during the
last registration procedure (and the information is not suspended). -/
@[req "REQ-24501-5.3.24-010" "REQ-24501-5.3.25-005" "REQ-24501-5.3.27.3-004"]
def UeAssist.usable (u : UeAssist) : Bool := u.receivedLast && !u.suspended

/-- A UE that missed the IE due to an emergency PDU session over 3GPP access initiates
a registration procedure for mobility and periodic registration update (to request WUS
assistance information, or to indicate NR paging subgrouping) when the emergency PDU
session is released over 3GPP access. -/
@[req "REQ-24501-5.3.24-008" "REQ-24501-5.3.25-002"]
def needsReRegistration (supported : Bool) (u : UeAssist) (emergencyReleased3gpp : Bool) : Bool :=
  supported && u.missedDueToEmergency && emergencyReleased3gpp

/-- The NAS layer indicates the assistance information to the lower layers. -/
@[req "REQ-24501-5.3.25-003" "REQ-24501-5.3.27.3-002"]
def indicateToLower (u : UeAssist) : Option Bytes := if u.usable then u.info else none

/-- The registration procedure in which the UE includes its UE paging probability. -/
structure RegFacts where
  initialForEmergency : Bool := false
  initialForEmergencyPdu : Bool := false
  /-- Mobility or periodic registration update to initiate an emergency PDU session
  while the UE is in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. -/
  updateForEmergencyPduAttempting : Bool := false
  /-- Mobility or periodic registration update while an emergency PDU session
  exists. -/
  updateWithEmergencyPdu : Bool := false
  deriving DecidableEq, Repr

/-- The registration is one of those in which the UE shall not include its paging
probability information. -/
@[req "REQ-24501-5.3.24-002" "REQ-24501-5.3.24-003" "REQ-24501-5.3.24-004"
  "REQ-24501-5.3.24-005" "REQ-24501-5.3.24-006"]
def RegFacts.forbidsProbability (r : RegFacts) : Bool :=
  r.initialForEmergency || r.initialForEmergencyPdu || r.updateForEmergencyPduAttempting || r.updateWithEmergencyPdu

/-- The UE supporting WUS assistance information may include its UE paging probability
information (`wants` is that choice) in the Requested WUS assistance information IE,
except in the registrations above. -/
@[req "REQ-24501-5.3.24-001"]
def mayIncludeProbability (supported wants : Bool) (r : RegFacts) : Bool :=
  supported && wants && !r.forbidsProbability

/-- The UE and the network may negotiate the UE paging probability information only
when the UE has no emergency PDU session. -/
@[req "REQ-24501-5.3.24-007"]
def mayNegotiate (hasEmergencyPdu : Bool) : Bool := !hasEmergencyPdu

/-- The network's state for one kind of assistance information. -/
structure NetAssist where
  /-- The UE's support indication. -/
  supportIndication : Bool := false
  info : Option Bytes := none
  suspended : Bool := false
  deriving DecidableEq, Repr

/-- The network completes a registration procedure: it stores the support indication
and, if it accepts the request, the negotiated information in the 5GMM context of the
UE; if it does not accept, it deletes the stored information. -/
@[req "REQ-24501-5.3.24-009" "REQ-24501-5.3.24-012" "REQ-24501-5.3.25-004"
  "REQ-24501-5.3.25-007" "REQ-24501-5.3.27.3-003" "REQ-24501-5.3.27.3-006"]
def netOnRegistration (k : Kind) (t : RegType) (support accepted : Bool) (negotiated : Option Bytes) (n : NetAssist) : NetAssist :=
  if counts k t then
    { n with supportIndication := support, info := (if accepted then negotiated else none), suspended := false }
  else n

/-- An event that concerns an emergency PDU session. -/
inductive Event where
  /-- The emergency PDU session is successfully established over 3GPP access. -/
  | established
  /-- Successful completion of the PDU session release procedure. -/
  | released
  /-- The emergency PDU session is released locally and the UE then receives the
  information in a registration procedure with PDU session status IE or a service
  request procedure. -/
  | locallyReleasedAndInfoReceived
  /-- Successful completion of the handover to non-3GPP access. -/
  | handoverNon3gpp
  /-- Successful transfer of the emergency PDU session to EPS or the ePDG (PEIPS
  only). -/
  | transferToEps
  deriving DecidableEq, Repr

/-- The event ends the suspension (WUS and PEIPS have different lists). -/
@[req "REQ-24501-5.3.24-014" "REQ-24501-5.3.24-015" "REQ-24501-5.3.24-016"
  "REQ-24501-5.3.25-009" "REQ-24501-5.3.25-010" "REQ-24501-5.3.25-011"
  "REQ-24501-5.3.25-012"]
def resumes (k : Kind) : Event → Bool
  | .established => false
  | .released => true
  | .locallyReleasedAndInfoReceived => true
  | .handoverNon3gpp => true
  | .transferToEps => k == .peips

/-- The UE's reaction to an event: after the establishment (when it had received the
IE) the information is not used until a resuming event. -/
@[req "REQ-24501-5.3.24-013" "REQ-24501-5.3.25-008"]
def UeAssist.onEvent (k : Kind) (e : Event) (u : UeAssist) : UeAssist :=
  match e with
  | .established => if u.receivedLast then { u with suspended := true } else u
  | _ => if resumes k e then { u with suspended := false } else u

/-- The network's reaction to an event (the same rule as the UE). -/
@[req "REQ-24501-5.3.24-013" "REQ-24501-5.3.25-008"]
def NetAssist.onEvent (k : Kind) (e : Event) (n : NetAssist) : NetAssist :=
  match e with
  | .established => if n.info.isSome then { n with suspended := true } else n
  | _ => if resumes k e then { n with suspended := false } else n

/-- Both the UE and the AMF react to an event: after the establishment neither uses
the information until a resuming event. -/
def onEventBoth (k : Kind) (e : Event) (p : UeAssist × NetAssist) : UeAssist × NetAssist :=
  (UeAssist.onEvent k e p.1, NetAssist.onEvent k e p.2)

/-- The network may use the information. -/
def NetAssist.usable (n : NetAssist) : Bool := n.info.isSome && !n.suspended

end FiveGLean.TS24501.MM.Gen2.Assist
