/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstAbnBackoff

/-!
# TS 24.501 clauses 6.4.1.5 and 6.4.1.5A: maximum number of PDU sessions

The UE determines a network's maximum number of PDU sessions when the 5GMM sublayer says the
request was not forwarded because the maximum was reached (the number of its active PDU sessions
then). The determination is cleared on switch off, USIM removal, update of the SNPN subscriber
data entry, and may be cleared on registration with a new network. At the maximum, the UE does not
send another establishment request until a session is released; it never releases the emergency
PDU session; releasing to make room for an emergency session is local or explicit, and a local
release is followed by a registration (and tracking area) update (clause 6.4.1.5), while a PDU
session used for exception data reporting is never released to make room for another request
(clause 6.4.1.5A).
-/

namespace FiveGLean.TS24501.SM.EstAbn

open FiveGLean.Spec

/-- The maximum number of PDU sessions given by the protocol (PDU session IDs 1 to 15). -/
def protocolMax : Nat := 15

/-- A PDU session of the UE. -/
structure Session where
  id : Nat
  emergency : Bool := false
  ma : Bool := false
  /-- The session has a PDN connection as user-plane resource (MA PDU session). -/
  pdnUp : Bool := false
  /-- Used for exception data reporting with an active user plane. -/
  exceptionData : Bool := false
  /-- Has active user-plane resources. -/
  upActive : Bool := true
  deriving DecidableEq, Repr

/-- The determinations of the maximum number of PDU sessions per network, and the sessions. -/
structure UeMax where
  /-- Determined maximum, per PLMN or SNPN (with the selected subscriber entry). -/
  determined : List (Net × Nat) := []
  sessions : List Session := []
  /-- The UE's implementation-specific maximum. -/
  implMax : Nat := protocolMax
  deriving Repr

/-- The number of active PDU sessions. -/
def UeMax.active (u : UeMax) : Nat := u.sessions.length

/-- The maximum applicable in a network: the lowest of the protocol maximum, the determined
maximum of the network (if any) and the UE's implementation maximum. -/
def UeMax.effective (u : UeMax) (n : Net) : Nat :=
  let net := match u.determined.find? (fun p => p.1 == n) with
    | some p => p.2
    | none => protocolMax
  min protocolMax (min net u.implMax)

/-- The 5GMM sublayer did not forward the request: the maximum of the network is the number of
active PDU sessions. -/
def UeMax.determine (u : UeMax) (n : Net) : UeMax :=
  { u with determined := (n, u.active) :: u.determined.filter (fun p => p.1 != n) }

/-- Switch off: all determinations are cleared (PLMN and SNPN). USIM removal clears them too. -/
@[req "REQ-24501-6.4.1.5-001" "REQ-24501-6.4.1.5-002"]
def UeMax.switchOff (u : UeMax) : UeMax := { u with determined := [] }

/-- Update of the SNPN subscriber entry (or removal of the USIM of the selected PLMN subscription):
the determinations of that SNPN with that subscription are cleared. -/
@[req "REQ-24501-6.4.1.5-003" "REQ-24501-6.4.1.5-004" "REQ-24501-6.4.1.5-005"]
def UeMax.snpnEntryUpdated (u : UeMax) (id sub : Nat) : UeMax :=
  { u with determined := u.determined.filter (fun p => p.1 != Net.snpn id sub) }

/-- Upon successful registration with a new PLMN or SNPN, the UE may clear all determinations if
the previous network is not registered over both accesses. `clear` is the UE's choice. -/
@[req "REQ-24501-6.4.1.5-006"]
def UeMax.newRegistration (u : UeMax) (bothAccesses clear : Bool) : UeMax :=
  if clear && !bothAccesses then { u with determined := [] } else u

/-- Not at the maximum: the UE may send a PDU SESSION ESTABLISHMENT REQUEST. At the maximum, it
shall not send one unless a session is released. -/
@[req "REQ-24501-6.4.1.5-007"]
def UeMax.maySend (u : UeMax) (n : Net) : Bool := decide (u.active < u.effective n)

/-- The sessions the UE may choose to release: never the emergency PDU session. The choice is
implementation specific: a policy picks one of them. -/
@[req "REQ-24501-6.4.1.5-008" "REQ-24501-6.4.1.5A-001"]
def UeMax.candidates (u : UeMax) : List Session :=
  u.sessions.filter (fun s => !s.emergency && !s.exceptionData)

/-- Removing a session. -/
def UeMax.remove (u : UeMax) (id : Nat) : UeMax :=
  { u with sessions := u.sessions.filter (fun s => s.id != id) }

/-- How a session is released to make room for an emergency session. -/
inductive ReleaseMode where
  | local | explicit
  deriving DecidableEq, Repr

/-- The signalling that follows the release of a session. -/
inductive Followup where
  /-- Explicit 5GSM signalling (PDU SESSION RELEASE REQUEST). -/
  | explicitRelease (id : Nat)
  /-- Registration for mobility and periodic registration update, to indicate the PDU session
  status over each access with user plane resources (MA PDU session) or over the access of
  the session. -/
  | registrationUpdate (eachAccess : Bool)
  /-- Tracking area updating to indicate the EPS bearer context status. -/
  | trackingAreaUpdate
  deriving DecidableEq, Repr

/-- Release a session to make room for an emergency PDU session, locally or by explicit
signalling; a local release is followed by the status updates. -/
@[req "REQ-24501-6.4.1.5-009" "REQ-24501-6.4.1.5-010" "REQ-24501-6.4.1.5-011"
  "REQ-24501-6.4.1.5-012"]
def releaseFor (s : Session) : ReleaseMode → List Followup
  | .explicit => [.explicitRelease s.id]
  | .local =>
    if s.ma then [.registrationUpdate true] ++ (if s.pdnUp then [.trackingAreaUpdate] else [])
    else [.registrationUpdate false]

/-- The maximum number of active user-plane resources is reached and the upper layers request
user-plane resources for exception data reporting: the UE releases a session with user-plane
resources other than the exception data one, by explicit 5GSM signalling. -/
@[req "REQ-24501-6.4.1.5A-002" "REQ-24501-6.4.1.5A-003"]
def exceptionDataRoom (u : UeMax) (pick : List Session → Option Session) : List Followup :=
  match pick (u.sessions.filter (fun s => s.upActive && !s.exceptionData)) with
  | some s => releaseFor s .explicit
  | none => []

end FiveGLean.TS24501.SM.EstAbn
