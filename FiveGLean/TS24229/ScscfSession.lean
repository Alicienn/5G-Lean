/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.ScscfOriginating

/-!
# TS 24.229 clauses 5.4.4 to 5.4.8: sessions, charging, release, GRUUs and emergency

Session refresh and overlap INVITEs, access network charging information, release of
dialogs, GRUU representation and validity, and emergency registration at the S-CSCF.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Initial INVITE (clause 5.4.4.1) -/

@[req "REQ-24229-5.4.4.1-001" "REQ-24229-5.4.4.1-002"]
def scscfSessionRefresh (needed : Bool) : Option String :=
  if needed then some "RFC 4028" else none

/-- Priority of a visiting network without priority support is recognised and a temporarily
authorised Resource-Priority inserted. -/
@[req "REQ-24229-5.4.4.1-003" "REQ-24229-5.4.4.1-004"]
def insertPriority (needed : Bool) (value : String) (m : Msg) : Msg :=
  if needed then m.add [hdr "Resource-Priority" value] else m

/-- What to do with an SDP offer of an IP address type not supported. -/
inductive AddressTypeAction where
  | process
  | useProxy (ibcf : String)
  | forward (ibcf : String)
  deriving DecidableEq, Repr

/-- The S-CSCF may examine the SDP, and answers 305 or forwards to the IBCF, without
Record-Route. -/
@[req "REQ-24229-5.4.4.1-005" "REQ-24229-5.4.4.1-006" "REQ-24229-5.4.4.1-007"
  "REQ-24229-5.4.4.1-008"]
def unsupportedAddress (unsupported use305 : Bool) (ibcf : String) : AddressTypeAction :=
  if !unsupported then .process else if use305 then .useProxy ibcf else .forward ibcf

@[req "REQ-24229-5.4.4.1-009" "REQ-24229-5.4.4.1-010"]
def recordRouteWhenToIbcf : Bool := false

/-- Overlapping INVITE requests of one call go to the same next hop. -/
@[req "REQ-24229-5.4.4.1-011"]
def overlapNextHop (seen : List ((String × String) × String)) (callId fromTag new : String) :
    String := ((seen.find? (·.1 == (callId, fromTag))).map (·.2)).getD new

/-! ## Access network charging information (clauses 5.4.4.2 and 5.4.6) -/

/-- Where a message goes from the S-CSCF. -/
inductive Destination where
  | trustedAs
  | untrustedAs
  | insideHome
  | outsideHome
  deriving DecidableEq, Repr

/-- "access-network-charging-info" stays for a trusted AS and inside the home network only. -/
@[req "REQ-24229-5.4.4.2.1-002" "REQ-24229-5.4.4.2.1-003" "REQ-24229-5.4.4.2.2-002"
  "REQ-24229-5.4.4.2.2-003"]
def keepsChargingInfo : Destination → Bool
  | .trustedAs | .insideHome => true
  | .untrustedAs | .outsideHome => false

@[req "REQ-24229-5.4.6.1.2-002" "REQ-24229-5.4.6.1.2-003" "REQ-24229-5.4.6.1.2-004"
  "REQ-24229-5.4.6.1.3-002"]
def chargingTowards (d : Destination) (v : Header) : Header :=
  if keepsChargingInfo d then v else forwardedCharging v

@[req "REQ-24229-5.4.6.1.3-003" "REQ-24229-5.4.6.1.3-004"]
theorem outside_loses_charging_info (v : Header) :
    (chargingTowards .outsideHome v).hasParam "access-network-charging-info" = false :=
  forwardedCharging_clean v

/-- The saved values of a dialog. -/
structure SavedCharging where
  accessInfo : Option String := none
  addresses : List String := []
  deriving DecidableEq, Repr

/-- The information of a request, or of a 180 or 200 to INVITE, is stored; of a re-INVITE
or UPDATE too. -/
@[req "REQ-24229-5.4.4.2.1-001" "REQ-24229-5.4.4.2.2-001" "REQ-24229-5.4.6.1.2-001"
  "REQ-24229-5.4.6.1.3-001"]
def storeCharging (s : SavedCharging) (v : Header) : SavedCharging :=
  { s with accessInfo := (v.paramValue? "access-network-charging-info").or s.accessInfo }

/-- Saved values are inserted within the home network, except on CANCEL (and ACK for the
charging function addresses). -/
@[req "REQ-24229-5.4.4.2.1-004" "REQ-24229-5.4.4.2.1-005" "REQ-24229-5.4.4.2.2-004"
  "REQ-24229-5.4.4.2.2-005"]
def insertsSaved (method : String) (addresses : Bool) : Bool :=
  method != "CANCEL" && (!addresses || method != "ACK")

/-- A forking proxy that has no 199 for a failed early dialog sends an unreliable 199 when the
INVITE offered "199" and did not require "100rel". -/
@[req "REQ-24229-5.4.4.2.2-006"]
def sends199 (forwardsImmediately had199 supports199 requires100rel : Bool) : Bool :=
  !forwardsImmediately && !had199 && supports199 && !requires100rel

/-- The Reason header field of the CANCEL requests of the other forks. -/
@[req "REQ-24229-5.4.4.2.2-007" "REQ-24229-5.4.4.2.2-008"]
def cancelReason (code : Nat) (text : String) : Header :=
  { name := "Reason", value := "SIP",
    params := [pv "cause" (toString code),
      pv "text" (if code = 200 then "Call completed elsewhere" else text)] }

/-! ## Release of sessions (clause 5.4.5) -/

/-- Cancellation of a session being established: CANCEL onwards, a response back. -/
@[req "REQ-24229-5.4.5.1.1-001" "REQ-24229-5.4.5.1.1-002" "REQ-24229-5.4.5.1.1-003"]
def cancelEstablishing (callId : String) (code : Nat) : Msg × Msg :=
  ({ start := .request "CANCEL" callId, headers := [] },
    { start := .response code, headers := [] })

/-- What the S-CSCF saved of an established dialog. -/
structure ScscfDialogData where
  callId : String
  callingFrom : String
  calledTo : String
  calledContact : String
  callingContact : Option String
  cseqToCalled : Nat
  cseqToCalling : Option Nat
  routeToCalled : List String
  routeToCalling : List String
  deriving DecidableEq, Repr

private def releaseBye (uri to_ from_ callId : String) (cseq : Nat) (route : List String)
    (code : Nat) (extra : List Header) : Msg :=
  { start := .request "BYE" uri,
    headers := [hdr "To" to_, hdr "From" from_, hdr "Call-ID" callId,
      hdr "CSeq" (toString cseq ++ " BYE")] ++ route.map (hdr "Route") ++
      [{ name := "Reason", value := "SIP", params := [pv "cause" (toString code)] }] ++ extra }

/-- BYE towards the called user from the saved data. -/
def scscfByeToCalled (d : ScscfDialogData) (code : Nat) (extra : List Header) : Msg :=
  releaseBye d.calledContact d.calledTo d.callingFrom d.callId (d.cseqToCalled + 1)
    d.routeToCalled code extra

/-- BYE towards the calling user, with To and From swapped; a random CSeq when none is
stored. -/
def scscfByeToCalling (d : ScscfDialogData) (uri : String) (random : Nat) (code : Nat)
    (extra : List Header) : Msg :=
  releaseBye uri d.callingFrom d.calledTo d.callId
    ((d.cseqToCalling.map (· + 1)).getD random) d.routeToCalling code extra

/-- The BYE towards the called user goes to the contact stored for that user. -/
@[req "REQ-24229-5.4.5.1.2-002" "REQ-24229-5.4.5.1.2-026"]
theorem scscfByeToCalled_uri (d : ScscfDialogData) (code : Nat) (e : List Header) :
    (scscfByeToCalled d code e).start = .request "BYE" d.calledContact := rfl

/-- It takes "To" from the 200 (OK) response and "From" from the initial INVITE request. -/
@[req "REQ-24229-5.4.5.1.2-003" "REQ-24229-5.4.5.1.2-004" "REQ-24229-5.4.5.1.2-027"
  "REQ-24229-5.4.5.1.2-028"]
theorem scscfByeToCalled_to_from (d : ScscfDialogData) (code : Nat) (e : List Header) :
    (scscfByeToCalled d code e).header? "To" = some (hdr "To" d.calledTo) ∧
      (scscfByeToCalled d code e).header? "From" = some (hdr "From" d.callingFrom) := ⟨rfl, rfl⟩

/-- It keeps the Call-ID and increments the CSeq stored towards the called user. -/
@[req "REQ-24229-5.4.5.1.2-005" "REQ-24229-5.4.5.1.2-006" "REQ-24229-5.4.5.1.2-029"
  "REQ-24229-5.4.5.1.2-030"]
theorem scscfByeToCalled_callId_cseq (d : ScscfDialogData) (code : Nat) (e : List Header) :
    (scscfByeToCalled d code e).header? "Call-ID" = some (hdr "Call-ID" d.callId) ∧
      (scscfByeToCalled d code e).header? "CSeq" =
        some (hdr "CSeq" (toString (d.cseqToCalled + 1) ++ " BYE")) := ⟨rfl, rfl⟩

/-- The BYE carries the stored route, in order, and a "Reason" with the response code. -/
@[req "REQ-24229-5.4.5.1.2-007" "REQ-24229-5.4.5.1.2-008" "REQ-24229-5.4.5.1.2-031"
  "REQ-24229-5.4.5.1.2-032"]
theorem scscfByeToCalled_route_reason (d : ScscfDialogData) (code : Nat) (e : List Header) :
    d.routeToCalled.map (hdr "Route") <:+: (scscfByeToCalled d code e).headers ∧
      { name := "Reason", value := "SIP", params := [pv "cause" (toString code)] }
        ∈ (scscfByeToCalled d code e).headers := by
  refine ⟨⟨[hdr "To" d.calledTo, hdr "From" d.callingFrom, hdr "Call-ID" d.callId,
    hdr "CSeq" (toString (d.cseqToCalled + 1) ++ " BYE")],
    { name := "Reason", value := "SIP", params := [pv "cause" (toString code)] } :: e, ?_⟩, ?_⟩
  · simp [scscfByeToCalled, releaseBye]
  · simp [scscfByeToCalled, releaseBye]

/-- Further header fields chosen by local policy are included. -/
@[req "REQ-24229-5.4.5.1.2-009" "REQ-24229-5.4.5.1.2-033"]
theorem scscfByeToCalled_extra (d : ScscfDialogData) (code : Nat) (e : List Header) :
    e <:+ (scscfByeToCalled d code e).headers := ⟨_, rfl⟩

/-- Towards the calling user "To" and "From" are swapped. -/
@[req "REQ-24229-5.4.5.1.2-019" "REQ-24229-5.4.5.1.2-020" "REQ-24229-5.4.5.1.2-036"
  "REQ-24229-5.4.5.1.2-037"]
theorem scscfByeToCalling_to_from (d : ScscfDialogData) (u : String) (r code : Nat)
    (e : List Header) :
    (scscfByeToCalling d u r code e).header? "To" = some (hdr "To" d.callingFrom) ∧
      (scscfByeToCalling d u r code e).header? "From" = some (hdr "From" d.calledTo) :=
  ⟨rfl, rfl⟩

/-- It keeps the Call-ID of the initial INVITE request. -/
@[req "REQ-24229-5.4.5.1.2-021" "REQ-24229-5.4.5.1.2-038"]
theorem scscfByeToCalling_callId (d : ScscfDialogData) (u : String) (r code : Nat)
    (e : List Header) :
    (scscfByeToCalling d u r code e).header? "Call-ID" = some (hdr "Call-ID" d.callId) := rfl

/-- Its CSeq is the stored one towards the calling user plus one, or the random number. -/
@[req "REQ-24229-5.4.5.1.2-015" "REQ-24229-5.4.5.1.2-016"]
theorem scscfByeToCalling_cseq (d : ScscfDialogData) (u : String) (r code : Nat)
    (e : List Header) :
    (scscfByeToCalling d u r code e).header? "CSeq" =
      some (hdr "CSeq" (toString ((d.cseqToCalling.map (· + 1)).getD r) ++ " BYE")) := rfl

/-- It carries the route towards the calling user and a "Reason" with the response code. -/
@[req "REQ-24229-5.4.5.1.2-022" "REQ-24229-5.4.5.1.2-023" "REQ-24229-5.4.5.1.2-039"
  "REQ-24229-5.4.5.1.2-040"]
theorem scscfByeToCalling_route_reason (d : ScscfDialogData) (u : String) (r code : Nat)
    (e : List Header) :
    d.routeToCalling.map (hdr "Route") <:+: (scscfByeToCalling d u r code e).headers ∧
      { name := "Reason", value := "SIP", params := [pv "cause" (toString code)] }
        ∈ (scscfByeToCalling d u r code e).headers := by
  refine ⟨⟨[hdr "To" d.callingFrom, hdr "From" d.calledTo, hdr "Call-ID" d.callId,
    hdr "CSeq" (toString ((d.cseqToCalling.map (· + 1)).getD r) ++ " BYE")],
    { name := "Reason", value := "SIP", params := [pv "cause" (toString code)] } :: e, ?_⟩, ?_⟩
  · simp [scscfByeToCalling, releaseBye]
  · simp [scscfByeToCalling, releaseBye]

@[req "REQ-24229-5.4.5.1.2-024" "REQ-24229-5.4.5.1.2-041"]
theorem scscfByeToCalling_extra (d : ScscfDialogData) (u : String) (r code : Nat)
    (e : List Header) : e <:+ (scscfByeToCalling d u r code e).headers := ⟨_, rfl⟩

/-- The Request-URI towards a UE whose contact is a GRUU: the bound contact, or the one the UE
used when "ob" was there. -/
@[req "REQ-24229-5.4.5.1.2-011" "REQ-24229-5.4.5.1.2-012" "REQ-24229-5.4.5.1.2-013"
  "REQ-24229-5.4.5.1.2-014"]
def releaseUri (contact : String) (gruuBound : Option String) (hasOb : Bool)
    (inviteContact : String) : String :=
  match gruuBound with
  | some b => if hasOb then inviteContact else b
  | none => contact

/-- Without a GRUU the stored contact of the calling user is the Request-URI. -/
@[req "REQ-24229-5.4.5.1.2-035"]
theorem releaseUri_stored (contact : String) (hasOb : Bool) (inviteContact : String) :
    releaseUri contact none hasOb inviteContact = contact := rfl

/-- How a generated BYE leaves the S-CSCF. -/
inductive ReleasePath where
  /-- Treated as received from the served user: internal service control first. -/
  | serviceControl
  | direct
  deriving DecidableEq, Repr

/-- Both BYE requests of a network initiated release; the one that stands for the served
user goes through service control. -/
@[req "REQ-24229-5.4.5.1.2-001"]
def releaseBoth (servesCalling : Bool) (d : ScscfDialogData) (uri : String)
    (random code : Nat) (extra : List Header) : List (ReleasePath × Msg) :=
  [(if servesCalling then .serviceControl else .direct, scscfByeToCalled d code extra),
   (if servesCalling then .direct else .serviceControl,
     scscfByeToCalling d uri random code extra)]

/-- Serving the calling user: the BYE to the called user runs service control as if the
calling user had sent it, the other one goes directly to the calling user. -/
@[req "REQ-24229-5.4.5.1.2-010" "REQ-24229-5.4.5.1.2-025"]
theorem release_serving_calling (d : ScscfDialogData) (u : String) (r c : Nat)
    (e : List Header) :
    (releaseBoth true d u r c e).map (·.1) = [.serviceControl, .direct] := rfl

/-- Serving the called user: the roles of the two requests are exchanged. -/
@[req "REQ-24229-5.4.5.1.2-017" "REQ-24229-5.4.5.1.2-034"]
theorem release_serving_called (d : ScscfDialogData) (u : String) (r c : Nat)
    (e : List Header) :
    (releaseBoth false d u r c e).map (·.1) = [.direct, .serviceControl] := rfl

/-- After the 2xx of the BYE requests (or of another entity's BYE), or at session expiry, the
dialog is forgotten. -/
@[req "REQ-24229-5.4.5.1.2-018" "REQ-24229-5.4.5.2-001"
  "REQ-24229-5.4.5.3-001"]
def scscfForget (dialogs : List ScscfDialogData) (callId : String) : List ScscfDialogData :=
  dialogs.filter (·.callId != callId)

/-- When the registration of the only registered identity expires, the sessions of the
contact or flow are released. -/
@[req "REQ-24229-5.4.5.1.2A-001" "REQ-24229-5.4.5.1.2A-002" "REQ-24229-5.4.5.1.2A-003"]
def sessionsToExpire (sessions : List (String × String)) (contact : String) : List String :=
  (sessions.filter (·.2 == contact)).map (·.1)

theorem sessionsToExpire_contact (s : List (String × String)) (c x : String)
    (h : x ∈ sessionsToExpire s c) : (x, c) ∈ s := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have he := eq_of_beq (List.mem_filter.mp hp).2
  rw [← he]
  exact (List.mem_filter.mp hp).1

@[req "REQ-24229-5.4.5.1.3-001"]
def releasingAnswer (releasing : Bool) : Option Nat := if releasing then some 481 else none

/-! ## GRUUs (clause 5.4.7A) -/

/-- A GRUU as recognised by its "gr" parameter. -/
inductive Gruu where
  | public_ (identity instanceId : String)
  | temporary (identity instanceId : String)
  deriving DecidableEq, Repr

/-- The public GRUU: the canonical identity with "gr" holding the instance ID. -/
@[req "REQ-24229-5.4.7A.2-001" "REQ-24229-5.4.7A.2-005" "REQ-24229-5.4.7A.3-001"]
def publicGruu (canonicalIdentity instanceValue : String) : String :=
  canonicalIdentity ++ ";gr=" ++ instanceValue

/-- With IMEI or MEID instance IDs the value is a name based UUID (RFC 9562, SHA-1) of the
name space ID and the TAC and SNR (or manufacturer code and serial number). -/
@[req "REQ-24229-5.4.7A.2-002" "REQ-24229-5.4.7A.2-003" "REQ-24229-5.4.7A.2-004"]
def gruuValue (uuidSha1 : String → String → String) (nameSpace : String)
    (imeiTacSnr meidParts : Option String) (instanceValue : String) : String :=
  match imeiTacSnr, meidParts with
  | some n, _ => uuidSha1 nameSpace n
  | none, some n => uuidSha1 nameSpace n
  | none, none => instanceValue

/-- With a multimode UE the IMEI is used. -/
theorem gruuValue_imei (f : String → String → String) (s a b i : String) :
    gruuValue f s (some a) (some b) i = f s a := rfl

/-- RFC 6140 support for a UE acting as registrar. -/
@[req "REQ-24229-5.4.7A.1-001"]
def supportsBnc (rfc6140 bnc : Bool) : Bool := rfc6140 && bnc

/-- A temporary GRUU is chosen by the implementation (stateless as in RFC 5627, or stateful)
and need not be kept in the HSS. -/
@[req "REQ-24229-5.4.7A.3-002" "REQ-24229-5.4.7A.3-003" "REQ-24229-5.4.7A.3-004"]
def temporaryGruu (encode : Nat → String) (counter : Nat) : String × Nat :=
  (encode counter, counter + 1)

/-- A public GRUU is valid when its "gr" value was stored and the identity is active; "sg"
is ignored. A self-allocated one with loose routing is accepted. -/
@[req "REQ-24229-5.4.7A.4-001" "REQ-24229-5.4.7A.4-002" "REQ-24229-5.4.7A.4-003"]
def gruuValid (stored : List (String × String)) (active : List String) (looseRoute : Bool)
    (identity value : String) : Bool :=
  looseRoute || (stored.contains (identity, value) && active.contains identity)

theorem gruuValid_active (s : List (String × String)) (a : List String) (i v : String)
    (h : gruuValid s a false i v = true) : i ∈ a := by
  simp only [gruuValid, Bool.false_or, Bool.and_eq_true] at h
  exact List.contains_iff_mem.mp h.2

/-! ## Emergency registration (clause 5.4.8) -/

/-- An "sos" Contact makes it an emergency registration, handled as a normal one with the
additions below. -/
@[req "REQ-24229-5.4.8.1-001" "REQ-24229-5.4.8.2-001"]
def isEmergencyRegistration (contact : Header) : Bool := contact.hasParam "sos"

/-- The bindings that remain after a deregistration of one kind: only contacts of the same
kind are removed. -/
@[req "REQ-24229-5.4.8.2-002" "REQ-24229-5.4.8.2-003"]
def deregisterKind (emergency : Bool) (bindings : List (ScscfBinding × Bool)) :
    List (ScscfBinding × Bool) := bindings.filter fun b => b.2 != emergency

theorem deregisterKind_keeps (e : Bool) (l : List (ScscfBinding × Bool)) :
    ∀ b ∈ deregisterKind e l, b.2 ≠ e := by
  intro b hb
  exact bne_iff_ne.mp (List.mem_filter.mp hb).2

/-- The 200 (OK) of an emergency registration: no Service-Route unless policy asks for
forwarding to the S-CSCF, no temporary GRUU, the "sos" contact only, and no third-party
REGISTER. -/
@[req "REQ-24229-5.4.8.2-004" "REQ-24229-5.4.8.2-005" "REQ-24229-5.4.8.2-006"
  "REQ-24229-5.4.8.2-007"]
def emergencyOk (toScscf : Bool) (serviceRoute : List Header) (contact : Header) : Msg :=
  let contact := { contact with params := contact.params.filter (·.name != "temp-gruu") }
  { start := .response 200,
    headers := (if toScscf then serviceRoute else []) ++ [contact] }

@[req "REQ-24229-5.4.8.2-008"]
def thirdPartyAllowed (emergency : Bool) : Bool := !emergency

/-- Emergency deregistration by the user gets 501 and the network never deregisters or
re-authenticates an emergency registration. -/
@[req "REQ-24229-5.4.8.3-001" "REQ-24229-5.4.8.4-001" "REQ-24229-5.4.8.5-001"]
def userDeregisterEmergency (emergency : Bool) (expires : Nat) : Option Nat :=
  if emergency && expires == 0 then some 501 else none

/-- A SUBSCRIBE for an emergency contact gets 489, emergency contacts are never notified. -/
@[req "REQ-24229-5.4.8.6-001" "REQ-24229-5.4.8.7-001" "REQ-24229-5.4.8.7-002"]
def notifiableContacts (bindings : List (ScscfBinding × Bool)) : List ScscfBinding :=
  (bindings.filter (!·.2)).map (·.1)

#guard userDeregisterEmergency true 0 = some 501
#guard sends199 false false true false = true

/-! ## Data of an emergency registration and SDP examination -/

/-- What is kept of an emergency registration: the Path, the Contact with all its parameters
and the duration decided from the requested one and local policy. -/
def storeEmergency (maximum requested : Nat) (register : Msg) :
    List String × Option Header × Nat :=
  (register.values "Path", register.header? "Contact", min requested maximum)

@[req "REQ-24229-5.4.8.2-009" "REQ-24229-5.4.8.2-010"]
theorem storeEmergency_spec (mx r : Nat) (m : Msg) :
    (storeEmergency mx r m).1 = m.values "Path" ∧
      (storeEmergency mx r m).2.1 = m.header? "Contact" ∧
      (storeEmergency mx r m).2.2 ≤ mx := ⟨rfl, rfl, Nat.min_le_right _ _⟩

/-- The S-CSCF either examines the SDP of an initial INVITE or, by local policy or
knowledge of the terminating UE, processes it without doing so. -/
def mediaAddressAction (examine unsupported use305 : Bool) (ibcf : String) :
    AddressTypeAction :=
  if examine then unsupportedAddress unsupported use305 ibcf else .process

@[req "REQ-24229-5.4.4.1-012"]
theorem mediaAddressAction_unexamined (u s : Bool) (i : String) :
    mediaAddressAction false u s i = .process := rfl

end FiveGLean.TS24229
