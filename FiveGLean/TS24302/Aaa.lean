/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Twan

/-!
# TS 24.302 clauses 6.4.3 and 6.5.2.3: the 3GPP AAA server and the ePDG authentication relay

What the AAA server puts in EAP-AKA' for trusted WLAN access (identity requests, connection
mode negotiation, notification of success or failure), how it maps the HSS result codes of
TS 29.273 to the causes of the UE, and unauthenticated emergency sessions.
-/

namespace FiveGLean.TS24302.Aaa

open FiveGLean.Spec FiveGLean.TS24302 FiveGLean.TS24302.Twan

/-! ## Fast and full authentication (6.4.3.3) -/

/-- The identity request attributes the server sends. -/
inductive Request where
  | permanent | fullauth | anyId
  deriving DecidableEq, Repr

/-- A full authentication asks for the permanent or a full authentication identity; a fast
re-authentication asks for any identity. -/
@[req "REQ-24302-6.4.3.3-001" "REQ-24302-6.4.3.3-003"]
def identityRequest (fast permanentNeeded : Bool) : Request :=
  if fast then .anyId else if permanentNeeded then .permanent else .fullauth

theorem identityRequest_full (p : Bool) : identityRequest false p ≠ .anyId := by
  cases p <;> simp [identityRequest]

/-- The server decides on fast re-authentication (by providing the identity to the UE), and may
still choose a full one when it receives it. -/
@[req "REQ-24302-6.4.3.3-002" "REQ-24302-6.4.3.3-004"]
def onFastIdentity (wantsFull : Bool) : Bool := !wantsFull

/-! ## Names for the network (6.4.3.4) -/

/-- The optional AT_FULL_NAME_FOR_NETWORK and AT_SHORT_NAME_FOR_NETWORK. -/
structure Names where
  full : Option String
  short : Option String
  deriving DecidableEq, Repr

/-- The UE may update its stored names from the challenge. -/
@[req "REQ-24302-6.4.2.5-001" "REQ-24302-6.4.3.4-001"]
def updateNames (stored received : Names) : Names :=
  ⟨received.full.or stored.full, received.short.or stored.short⟩

theorem updateNames_none (s : Names) : updateNames s ⟨none, none⟩ = s := by
  simp [updateNames]

/-! ## Connection mode negotiation (6.4.3.5.1) -/

/-- What the network supports. -/
structure NetworkModes where
  tscm : Bool
  scm : Bool
  mcm : Bool
  emergency : Bool
  wlcpTransports : List Nat
  deriving DecidableEq, Repr

/-- The AT_TWAN_CONN_MODE of CONNECTION_CAPABILITY in EAP-Request/AKA'-Challenge. -/
structure CapabilityMessage where
  tscm : Bool
  scm : Bool
  mcm : Bool
  emergency : Bool
  wlcpTransports : Option (List Nat)
  resultInd : Bool
  deriving DecidableEq, Repr

/-- Present when the network supports SCM or MCM; SUPPORTED_WLCP_TRANSPORTS with MCM. -/
@[req "REQ-24302-6.4.3.5.1-003" "REQ-24302-6.4.3.5.1-004" "REQ-24302-6.4.3.5.1-005"
  "REQ-24302-6.4.3.5.1-006"]
def capabilityMessage (n : NetworkModes) : Option CapabilityMessage :=
  if n.scm || n.mcm then
    some ⟨n.tscm, n.scm, n.mcm, n.emergency,
      if n.mcm then some n.wlcpTransports else none, true⟩
  else none

theorem capabilityMessage_some (n : NetworkModes) (m : CapabilityMessage)
    (h : capabilityMessage n = some m) :
    (m.scm || m.mcm) = true ∧ m.resultInd = true ∧ m.wlcpTransports.isSome = m.mcm := by
  unfold capabilityMessage at h
  split at h
  · injection h with h; subst h
    refine ⟨by assumption, rfl, ?_⟩
    cases n.mcm <;> rfl
  · cases h

/-- What the UE can make of the message: its connection mode capability. -/
def CapabilityMessage.toUe (m : CapabilityMessage) (ueTransports : List Nat) : Capability :=
  ⟨m.tscm, m.scm, m.mcm, m.emergency,
    Twan.limitedMcmPossible (m.wlcpTransports.getD []) ueTransports⟩

/-- A UE that asks for MCM against a server with MCM, a common transport and the services it
needs gets an MCM_REQUEST through: negotiation succeeds end to end. -/
theorem mcm_negotiation (n : NetworkModes) (u : UeRequest) (t : List Nat)
    (hm : n.mcm = true) (um : u.mcm = true) (w : u.wantsMcm = true) (ns : u.wantsScm = false)
    (em : u.emergency = true → n.emergency = true)
    (tr : Twan.limitedMcmPossible n.wlcpTransports t = true) :
    onChallenge u ((capabilityMessage n).map (·.toUe t)) = .mcmRequest := by
  have h1 : (capabilityMessage n).map (·.toUe t) =
      some ⟨n.tscm, n.scm, true, n.emergency, true⟩ := by
    simp [capabilityMessage, CapabilityMessage.toUe, hm, tr]
  rw [h1]
  unfold onChallenge scmUsable mcmUsable
  cases he : u.emergency
  · simp [um, w, ns]
  · simp [um, w, ns, em he]

/-- Under overload, high priority UEs are not rejected until doing so would destabilise the
network. -/
@[req "REQ-24302-6.4.3.5.1-007"]
def mayReject (highPriority instabilityRisk overloaded : Bool) : Bool :=
  overloaded && (!highPriority || instabilityRisk)

theorem high_priority_admitted (o : Bool) : mayReject true false o = false := by
  cases o <;> rfl

/-- The server may support SCM, MCM or neither. -/
@[req "REQ-24302-6.4.3.5.1-001" "REQ-24302-6.4.3.5.1-002"]
def supportsAnyMode (n : NetworkModes) : Bool := n.scm || n.mcm

theorem no_mode_no_message (n : NetworkModes) (h : supportsAnyMode n = false) :
    capabilityMessage n = none := by
  unfold supportsAnyMode at h
  simp [capabilityMessage, h]

/-! ## HSS result codes (TS 29.273) and UE causes -/

/-- The Diameter results the AAA server receives. -/
inductive Diameter where
  | noNon3gppSubscription
  | roamingNotAllowed
  | noApnSubscription
  | ratTypeNotAllowed
  | unableToComply
  | userUnknown
  | authorizationRejected
  | illegalEquipment
  deriving DecidableEq, Repr

/-- The cause the UE is told, `none` where the clause on SCM names none. -/
@[req "REQ-24302-6.4.3.5.2-016"]
def scmCause : Diameter → Option Cause
  | .noNon3gppSubscription => some .accessNotAllowed
  | .roamingNotAllowed => some .plmnNotAllowed
  | .noApnSubscription => some .unknownApn
  | .ratTypeNotAllowed => some .ratTypeNotAllowed
  | .unableToComply => some .networkFailure
  | _ => none

/-- #3, #2 and #11 go in the ACCESS_CAUSE item, #27 and #38 in the CAUSE item. -/
inductive Item where
  | accessCause | cause
  deriving DecidableEq, Repr

def itemOf : Cause → Item
  | .accessNotAllowed | .plmnNotAllowed | .ratTypeNotAllowed | .illegalMe => .accessCause
  | _ => .cause

/-- Each result code has its own cause, so the UE can tell them apart. -/
theorem scmCause_injective (a b : Diameter) (c : Cause) (ha : scmCause a = some c)
    (hb : scmCause b = some c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all [scmCause]

/-- The result of authorization and the request, as the server sees them. -/
structure Outcome where
  authorized : Bool
  /-- AT_RESULT_IND was in the response. -/
  resultInd : Bool
  attach : Attachment
  result : Option Diameter
  /-- The server is configured to accept unauthenticated emergency sessions. -/
  acceptUnauthenticated : Bool
  deriving DecidableEq, Repr

/-- The notification the server sends. -/
inductive Notification where
  | success
  | failure (cause : Option Cause)
  | none_
  deriving DecidableEq, Repr

/-- Success with AT_RESULT_IND, else failure with the cause; no notification for an emergency
attach the server accepts although not authorized (clause 6.4.3.5.2A). -/
@[req "REQ-24302-6.4.3.5.2-003" "REQ-24302-6.4.3.5.2-005" "REQ-24302-6.4.3.5.2-010"]
def notification (o : Outcome) : Notification :=
  if o.authorized then (if o.resultInd then .success else .none_)
  else if o.attach.isEmergency && o.acceptUnauthenticated then .none_
  else .failure (o.result.bind scmCause)

theorem failure_only_unauthorized (o : Outcome) (c : Option Cause)
    (h : notification o = .failure c) : o.authorized = false := by
  unfold notification at h
  cases ha : o.authorized
  · rfl
  · simp [ha] at h
    split at h <;> cases h

/-- An SCM_RESPONSE of success: one connectivity type, and for a PDN connection the APN,
PDN type, PCO, addresses and the TWAG MAC address. -/
structure Authorized where
  connectivity : Connectivity
  apn : String
  pdnType : Nat
  pco : Option (List UInt8)
  ipv4 : Option UInt32
  ipv6Iid : Option UInt64
  twagMac : List UInt8
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.3.5.2-018"]
def successResponse (a : Attachment) (x : Authorized) : ScmResponse :=
  match x.connectivity with
  | .nswo => ⟨.nswo, none, 0, none, none, none, none⟩
  | .pdn => ⟨.pdn, if a.isEmergency then none else some x.apn, x.pdnType, x.pco, x.ipv4,
      x.ipv6Iid, some x.twagMac⟩

@[req "REQ-24302-6.4.3.5.2-019" "REQ-24302-6.4.3.5.2-020" "REQ-24302-6.4.3.5.2-021"]
theorem successResponse_items (a : Attachment) (x : Authorized) (h : x.connectivity = .pdn) :
    (successResponse a x).connectivity = x.connectivity ∧
      (successResponse a x).pdnType = x.pdnType ∧
      (successResponse a x).twagMac = some x.twagMac := by
  simp [successResponse, h]

/-- The UE recovers from a success response what the server authorized. -/
theorem ue_reads_success (a : Attachment) (x : Authorized) (h : x.connectivity = .pdn) :
    onScmSuccess a (successResponse a x) =
      some ⟨if a.isEmergency then none else some x.apn, x.pdnType, x.pco, x.ipv4,
        x.ipv6Iid.map linkLocal, some x.twagMac⟩ := by
  cases ha : a.isEmergency <;> simp [successResponse, onScmSuccess, h, ha]

/-- The server identifies an emergency attach from the ATTACHMENT_TYPE and asks the TWAN to
set up the requested connectivity. -/
@[req "REQ-24302-6.4.3.5.2-001" "REQ-24302-6.4.3.5.3-001"]
def isForEmergency (a : Option Attachment) : Bool := a.any (·.isEmergency)

/-- No Tw1 for a high priority UE where policy allows. -/
@[req "REQ-24302-6.4.3.5.2-009" "REQ-24302-6.4.3.5.2-017"]
def mayIncludeTw1 (highPriority policyAllows : Bool) : Bool := !(highPriority && policyAllows)

theorem high_priority_no_tw1 : mayIncludeTw1 true true = false := rfl

/-- A high priority UE is not denied with #26 "Insufficient resources" unless otherwise the
system would be unstable. -/
def mayDeny26 (highPriority policyAllows instabilityRisk : Bool) : Bool :=
  !(highPriority && policyAllows) || instabilityRisk

theorem deny26_protected : mayDeny26 true true false = false := rfl

/-! ## MCM response (6.4.3.5.3) -/

structure McmResponse where
  success : Bool
  nswoAuthorized : Bool
  twagControl : List UInt32
  cause : Option Cause
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.3.5.3-002" "REQ-24302-6.4.3.5.3-007" "REQ-24302-6.4.3.5.3-015"
  "REQ-24302-6.4.3.5.3-016"]
def mcmResponse (authorized nswo : Bool) (twag : List UInt32) (result : Option Diameter) :
    McmResponse :=
  if authorized then ⟨true, nswo, twag, none⟩
  else ⟨false, false, [], result.bind scmCause⟩

@[req "REQ-24302-6.4.3.5.3-010" "REQ-24302-6.4.3.5.3-014"]
theorem mcmResponse_failure (n : Bool) (t : List UInt32) (r : Option Diameter) :
    (mcmResponse false n t r).success = false ∧
      (mcmResponse false n t r).cause = r.bind scmCause := ⟨rfl, rfl⟩

/-! ## Unauthenticated emergency sessions -/

/-- What the server has when an emergency UE cannot be authenticated. -/
structure Unauthenticated where
  configuredToAccept : Bool
  imeiReceived : Bool
  imsiReceivedUnauthenticatable : Bool
  scm : Bool
  mcm : Bool
  deriving DecidableEq, Repr

/-- The 3GPP-LimitedService negotiation: CONNECTION_CAPABILITY when the server accepts
unauthenticated emergency sessions and has an IMEI or an unauthenticatable IMSI, otherwise
EAP Failure. -/
inductive LimitedStart where
  | negotiate (scm mcm : Bool)
  | eapFailure
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.3.5.1A-001" "REQ-24302-6.4.3.5.1A-002" "REQ-24302-6.4.3.5.1A-004"
  "REQ-24302-6.4.3.5.1A-005"]
def limitedStart (u : Unauthenticated) : LimitedStart :=
  if u.configuredToAccept && (u.imeiReceived || u.imsiReceivedUnauthenticatable) &&
      (u.scm || u.mcm) then .negotiate u.scm u.mcm else .eapFailure

@[req "REQ-24302-6.4.3.5.2A-009" "REQ-24302-6.4.3.5.2A-017" "REQ-24302-6.4.3.5.3A-007"
  "REQ-24302-6.4.3.5.3A-013"]
theorem unconfigured_rejected (u : Unauthenticated) (h : u.configuredToAccept = false) :
    limitedStart u = .eapFailure := by simp [limitedStart, h]

/-- The exchange between the server and a UE: the negotiation message, the response of the
UE, the notification with its items and the final message. -/
inductive LimitedMsg where
  | initInfo | ueRequest (mcm : Bool) | notif | ueNotif | eapSuccess
  deriving DecidableEq, Repr

/-- The flow of an accepted unauthenticated emergency session, SCM or MCM. -/
@[req "REQ-24302-6.4.3.5.2A-002" "REQ-24302-6.4.3.5.2A-004" "REQ-24302-6.4.3.5.2A-008"
  "REQ-24302-6.4.3.5.3A-002"]
def limitedFlow (mcm : Bool) : List LimitedMsg :=
  [.initInfo, .ueRequest mcm, .notif, .ueNotif, .eapSuccess]

theorem limitedFlow_ends_success (m : Bool) :
    (limitedFlow m).getLast? = some .eapSuccess := rfl

/-- The items of the notification: for SCM the PDN type, PCO and user plane MAC address;
for MCM the TWAG control plane addresses. -/
structure LimitedNotif where
  mcm : Bool
  pdnType : Option Nat
  pco : Option (List UInt8)
  upMac : Option (List UInt8)
  controlPlane : List UInt32
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.3.5.2A-005" "REQ-24302-6.4.3.5.2A-006" "REQ-24302-6.4.3.5.2A-007"
  "REQ-24302-6.4.3.5.3A-005"]
def limitedNotif (mcm : Bool) (pdnType : Nat) (pco : Option (List UInt8)) (mac : List UInt8)
    (twagCp : List UInt32) : LimitedNotif :=
  if mcm then ⟨true, none, none, none, twagCp⟩
  else ⟨false, some pdnType, pco, some mac, []⟩

/-- The MSK of an unauthenticated session is derived from the IMEI (TS 33.402 clause 13.4)
and EAP Success sent once the notification response arrives. -/
inductive KeyInput where
  | imsiBased | imei
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.3.5.2A-016" "REQ-24302-6.4.3.5.3A-006" "REQ-24302-6.4.3.5.3A-012"]
def mskInput (authenticated : Bool) : KeyInput := if authenticated then .imsiBased else .imei

/-! ## Equipment identity (6.4.3.6) -/

/-- The server asks for the equipment identity in the challenge or the limited service
message, and forwards a received identity to the TWAN. -/
@[req "REQ-24302-6.4.3.6-001" "REQ-24302-6.4.3.6-002" "REQ-24302-6.4.3.6-003"
  "REQ-24302-6.4.3.6-004"]
def forwardedIdentity (received : Option DeviceIdentity) : Option DeviceIdentity := received

/-! ## ePDG access (6.5.2) -/

/-- The outcome of the EAP-AKA dialogue on the ePDG path. -/
structure EapOutcome where
  authenticated : Bool
  authorized : Bool
  deriving DecidableEq, Repr

/-- AT_NOTIFICATION value 1031 "User has not subscribed to the requested service". -/
def notSubscribed : Nat := 1031

/-- The server authorizes after successful authentication; a successfully authenticated but
unauthorized user is told with the notification 1031. -/
@[req "REQ-24302-6.5.2.1-002" "REQ-24302-6.5.2.3.1-002" "REQ-24302-6.4.3.2-003"]
def notify (o : EapOutcome) : Option Nat :=
  if o.authenticated && !o.authorized then some notSubscribed else none

theorem notify_only_unauthorized (o : EapOutcome) (h : notify o ≠ none) :
    o.authorized = false := by
  unfold notify at h
  split at h
  · simp_all
  · exact absurd rfl h

/-- After 1031 the UE does not initiate EPC access to the same ePDG (ePDG path) or WLAN
(trusted path) until switch off or USIM removal. -/
@[req "REQ-24302-6.5.2.2.1-002" "REQ-24302-6.4.2.2-004"]
def after1031 (id : String) (overEpdg : Bool) : Restriction :=
  ⟨if overEpdg then .epdg id else .wlan id, none⟩

theorem after1031_lifts (i : String) (e : Bool) :
    (after1031 i e).liftedBy .switchOff = true ∧ (after1031 i e).liftedBy .uiccRemoval = true ∧
      ∀ t, (after1031 i e).liftedBy (.time t) = false := ⟨rfl, rfl, fun _ => rfl⟩

/-- The protocols the server supports on the ePDG path: EAP-AKA, fast re-authentication (with
a pseudonym when RFC 4187 allows it) and, preferably, protected result indications. -/
structure ServerProfile where
  eapAka : Bool
  eapAkaPrime : Bool
  fastReauth : Bool
  protectedResults : Bool
  deriving DecidableEq, Repr

@[req "REQ-24302-6.5.2.3.2.2-001" "REQ-24302-6.5.2.3.2.3-001" "REQ-24302-6.5.2.3.2.3-002"
  "REQ-24302-6.5.2.3.2.4-001"]
def ServerProfile.conforming (s : ServerProfile) : Bool := s.eapAka && s.fastReauth

/-- On the trusted path EAP-AKA and EAP-AKA' are both mandatory. -/
@[req "REQ-24302-6.4.3.2-001"]
def ServerProfile.conformingTrusted (s : ServerProfile) : Bool := s.eapAka && s.eapAkaPrime

theorem trusted_implies_aka (s : ServerProfile) (h : s.conformingTrusted = true) :
    s.eapAka = true := by
  simp [ServerProfile.conformingTrusted] at h; exact h.1

/-- The temporary identities sent in a fast re-authentication: the re-authentication identity
and, when allowed, a pseudonym too. -/
@[req "REQ-24302-6.5.2.3.2.3-003"]
def fastIdentities (fast pseudonym : String) (pseudonymAllowed : Bool) : List String :=
  if pseudonymAllowed then [fast, pseudonym] else [fast]

/-! ## The ePDG relays EAP (6.5.2.4) -/

/-- An EAP payload travels in IKEv2 between UE and ePDG and in Diameter between ePDG and AAA
server; the ePDG copies it unchanged in both directions. -/
inductive Leg where
  | ikev2 (eap : List UInt8)
  | diameter (eap : List UInt8)
  deriving DecidableEq, Repr

@[req "REQ-24302-6.5.2.4-002" "REQ-24302-6.5.2.2.1-001"]
def relay : Leg → Leg
  | .ikev2 e => .diameter e
  | .diameter e => .ikev2 e

def Leg.payload : Leg → List UInt8
  | .ikev2 e | .diameter e => e

@[req "REQ-24302-6.5.2.1-001" "REQ-24302-6.5.2.1-003"]
theorem relay_preserves (l : Leg) : (relay l).payload = l.payload ∧ relay (relay l) = l := by
  cases l <;> exact ⟨rfl, rfl⟩

end FiveGLean.TS24302.Aaa
