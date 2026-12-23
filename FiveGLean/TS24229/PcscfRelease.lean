/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfOriginating

/-!
# TS 24.229 clauses 5.2.7 to 5.2.9: INVITE handling and session release at the P-CSCF

Refusal of sessions when resources cannot be granted, charging and traffic feature
capabilities, cancellation and release of dialogs (the BYE requests the P-CSCF builds in
both directions), and the handling of subsequent re-INVITE requests.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Initial INVITE (clause 5.2.7) -/

/-- Resources cannot be granted and no acceptable bandwidth is indicated: 503 when
overloaded, else 500; either may carry Retry-After. -/
@[req "REQ-24229-5.2.7.2-001" "REQ-24229-5.2.7.2-002" "REQ-24229-5.2.7.2-003"
  "REQ-24229-5.2.7.2-004"]
def refusal (overloaded : Bool) (retryAfter : Option Nat) : Msg :=
  { start := .response (if overloaded then 503 else 500),
    headers := (retryAfter.map fun n => hdr "Retry-After" (toString n)).toList }

/-- The 500 may carry a FAILURE_CAUSE Reason with cause 1 and a Response-Source. -/
def resourceReason (policy : Bool) (resp : Msg) : Msg :=
  if policy then
    resp.add [{ name := "Reason", value := "FAILURE_CAUSE", params := [pv "cause" "1"] },
      { name := "Response-Source", value := "urn:3gpp:fe", params := [pv "fe" "p-cscf"] }]
  else resp

/-- Every INVITE gets a 100 (Trying); session refresh, if required, follows RFC 4028. -/
@[req "REQ-24229-5.2.7.2-007" "REQ-24229-5.2.7.3-003" "REQ-24229-5.2.9.1-001"
  "REQ-24229-5.2.9.2-001"]
def provisionalFor (method : String) : Option Nat :=
  if method = "INVITE" then some 100 else none

def sessionRefresh (pcscfRequires : Bool) : Option String :=
  if pcscfRequires then some "RFC 4028" else none

/-- The access network charging information goes into P-Charging-Vector as soon as it is
available. -/
@[req "REQ-24229-5.2.7.2-008" "REQ-24229-5.2.7.3-004" "REQ-24229-5.2.7.4-001"
  "REQ-24229-5.2.9.1-002"]
def addAccessCharging (info : Option String) (vector : Header) : Header :=
  match info with
  | some i => { vector with params := vector.params ++ [pv "access-network-charging-info" i] }
  | none => vector

/-- A response carries the icid of the request. -/
@[req "REQ-24229-5.2.7.3-005"]
def responseIcid (requestIcid : String) : Param := pv "icid-value" requestIcid

/-- The ACK of a re-INVITE answered by 200 carries updated charging information if there is
some; so does the 200 (OK) towards the S-CSCF. -/
@[req "REQ-24229-5.2.9.1-003" "REQ-24229-5.2.9.2-002"]
def updatedCharging (updated : Option String) (vector : Header) : Header :=
  addAccessCharging updated vector

/-- A roaming UE under an agreement may get the TRF (loop back) or MRB capability, with
"iotl=homeA-visitedA" on the TRF URI when the traffic leg is indicated. -/
@[req "REQ-24229-5.2.7.2-009" "REQ-24229-5.2.7.2-010" "REQ-24229-5.2.7.2-011"
  "REQ-24229-5.2.7.2-012"]
def roamingFeatureCaps (agreed roamingVisited : Bool) (trf mrb : Option String)
    (trafficLeg : Bool) : List Header :=
  if !(agreed && roamingVisited) then []
  else
    (trf.map fun u =>
      ({ name := "Feature-Caps", value := "*", params :=
          [pv "+g.3gpp.trf" (if trafficLeg then u ++ ";iotl=homeA-visitedA" else u)] }
        : Header)).toList ++
    (mrb.map fun u =>
      ({ name := "Feature-Caps", value := "*", params := [pv "+g.3gpp.mrb" u] } : Header)).toList

theorem mrb_value (u : String) :
    (roamingFeatureCaps true true none (some u) false).head?.bind
      (·.paramValue? "+g.3gpp.mrb") = some u := rfl

/-- A Contact with a GRUU or a media feature tag is forwarded unchanged by the IMS-ALG. -/
@[req "REQ-24229-5.2.7.2-014" "REQ-24229-5.2.7.3-006"]
def transparentContact (gruu featureTag : Bool) : Bool := gruu || featureTag

/-- The Resource-Priority the P-CSCF inserts: the temporarily authorised one, or for a
messaging session of an MPS for Messaging subscriber the stored one. -/
@[req "REQ-24229-5.2.7.2-015"]
def inviteResourcePriority (temporary : Option String) (mpsMessaging msrp : Bool)
    (stored : Option String) : Option String :=
  temporary.or (if mpsMessaging && msrp then stored else none)

/-- The in-call access update capability indicator of a peer is remembered. -/
@[req "REQ-24229-5.2.7.2-018" "REQ-24229-5.2.7.3-007"]
def inCallAccessUpdate (supported : Bool) (m : Msg) : Option String :=
  if supported then
    (m.all "Feature-Caps").findSome? (·.paramValue? "+g.3gpp.in-call-access-update")
  else none

/-! ## Release (clause 5.2.8) -/

/-- Why the P-CSCF releases or cancels a dialog. -/
inductive ReleaseCause where
  /-- A cause received from the entity controlling radio/bearer resources. -/
  | received (protocol cause : String)
  | resourcesLost
  | signallingLost
  | disallowedSdp
  | psToCsHandover
  deriving DecidableEq, Repr

/-- The Reason header field of a BYE or CANCEL. -/
@[req "REQ-24229-5.2.8.1.1-002" "REQ-24229-5.2.8.1.2-044" "REQ-24229-5.2.8.1.2-021"]
def releaseReasonHeader : ReleaseCause → Header
  | .received p c => { name := "Reason", value := p, params := [pv "cause" c] }
  | .disallowedSdp => { name := "Reason", value := "SIP", params := [pv "cause" "488"] }
  | .resourcesLost | .signallingLost | .psToCsHandover =>
    { name := "Reason", value := "SIP", params := [pv "cause" "503"] }

/-- What is sent when a session being established is cancelled. -/
structure Cancellation where
  cancelTowardsCalled : Option Msg
  responseToCalling : Option Msg
  deriving DecidableEq, Repr

private def failureCause (n : String) : Header :=
  { name := "Reason", value := "FAILURE_CAUSE", params := [pv "cause" n] }

/-- Signalling bearer lost while establishing: the calling side P-CSCF cancels, the called side
one answers 500 (with cause 2 when a cause was received). -/
@[req "REQ-24229-5.2.8.1.1-001" "REQ-24229-5.2.8.1.1-003"]
def cancelSignalling (servesCalling : Bool) (cause : ReleaseCause) : Cancellation :=
  if servesCalling then
    ⟨some { start := .request "CANCEL" "", headers := [releaseReasonHeader cause] }, none⟩
  else
    ⟨none, some { start := .response 500, headers :=
      match cause with
      | .received .. => [failureCause "2"]
      | _ => [] }⟩

/-- Media resources lost while establishing, and no SIP message removed the media in time:
500 to the INVITE (cause 1) and CANCEL towards the terminating UE with 503. -/
@[req "REQ-24229-5.2.8.1.1-004" "REQ-24229-5.2.8.1.1-005" "REQ-24229-5.2.8.1.1-006"
  "REQ-24229-5.2.8.1.1-007"]
def cancelMedia (mediaRemovedInTime received : Bool) : Cancellation :=
  if mediaRemovedInTime then ⟨none, none⟩
  else
    let cancel : Msg :=
      { start := .request "CANCEL" "", headers := [releaseReasonHeader .resourcesLost] }
    let answer : Msg :=
      { start := .response 500, headers := if received then [failureCause "1"] else [] }
    ⟨some cancel, some answer⟩

/-- What the P-CSCF saved of an established dialog. -/
structure SessionData where
  callId : String
  callingFrom : String
  calledTo : String
  callingContact : Option String
  calledContact : String
  cseqToCalled : Nat
  cseqToCalling : Nat
  routeToCalled : List String
  routeToCalling : List String
  deriving DecidableEq, Repr

private def bye (uri to_ from_ callId : String) (cseq : Nat) (route : List String)
    (reason : Header) (extra : List Header) : Msg :=
  { start := .request "BYE" uri,
    headers := [hdr "To" to_, hdr "From" from_, hdr "Call-ID" callId,
      hdr "CSeq" (toString cseq ++ " BYE")] ++ route.map (hdr "Route") ++ [reason] ++ extra }

/-- BYE towards the called user, on behalf of the calling one. -/
@[req "REQ-24229-5.2.8.1.2-002" "REQ-24229-5.2.8.1.2-003" "REQ-24229-5.2.8.1.2-039"
  "REQ-24229-5.2.8.1.2-040"]
def byeToCalled (s : SessionData) (cause : ReleaseCause) (extra : List Header) : Msg :=
  bye s.calledContact s.calledTo s.callingFrom s.callId (s.cseqToCalled + 1) s.routeToCalled
    (releaseReasonHeader cause) extra

/-- BYE towards the calling user, on behalf of the called one. -/
@[req "REQ-24229-5.2.8.1.2-025" "REQ-24229-5.2.8.1.2-027" "REQ-24229-5.2.8.1.2-028"
  "REQ-24229-5.2.8.1.2-031"]
def byeToCalling (s : SessionData) (uri : String) (cause : ReleaseCause) (extra : List Header) :
    Msg :=
  bye uri s.callingFrom s.calledTo s.callId (s.cseqToCalling + 1) s.routeToCalling
    (releaseReasonHeader cause) extra

/-- The Request-URI of a BYE to a UE: with a GRUU the stored address and port, else those of
the bidirectional flow. -/
@[req "REQ-24229-5.2.8.1.2-036" "REQ-24229-5.2.8.1.2-037" "REQ-24229-5.2.8.1.2-038"
  "REQ-24229-5.2.8.1.2-015"]
def requestUriForUe (contact : String) (gruuAddress flowAddress : Option String) : String :=
  match flowAddress with
  | some f => f
  | none => gruuAddress.getD contact

/-- How the BYE is sent: over the flow when the dialog used one, else to the Request-URI. -/
@[req "REQ-24229-5.2.8.1.2-023" "REQ-24229-5.2.8.1.2-024" "REQ-24229-5.2.8.1.2-046"
  "REQ-24229-5.2.8.1.2-047"]
def byeDestination (flow : Option String) (uri : String) : String := flow.getD uri

/-- The dialogs released and the requests sent: the BYE towards the other side, plus, for SDP
contrary to local policy, a second one towards the served side. -/
@[req "REQ-24229-5.2.8.1.2-001" "REQ-24229-5.2.8.1.2-010" "REQ-24229-5.2.8.1.2-011"
  "REQ-24229-5.2.8.1.2-012"]
def releaseDialog (servesCalling : Bool) (s : SessionData) (cause : ReleaseCause)
    (extra : List Header) : List Msg :=
  let other := s.callingContact.getD s.callingFrom
  if servesCalling then
    byeToCalled s cause extra ::
      (if cause = .disallowedSdp then [byeToCalling s other cause extra] else [])
  else
    byeToCalling s other cause extra ::
      (if cause = .disallowedSdp then [byeToCalled s cause extra] else [])

/-- One BYE, or two exactly when the SDP was not allowed. -/
theorem releaseDialog_length (b : Bool) (s : SessionData) (c : ReleaseCause)
    (e : List Header) :
    (releaseDialog b s c e).length = if c = .disallowedSdp then 2 else 1 := by
  cases b <;> by_cases h : c = .disallowedSdp <;> simp [releaseDialog, h]

/-- The CSeq of a BYE is the stored one plus one. -/
@[req "REQ-24229-5.2.8.1.2-042"]
theorem byeToCalled_cseq (s : SessionData) (e : List Header) :
    hdr "CSeq" (toString (s.cseqToCalled + 1) ++ " BYE") ∈
      (byeToCalled s .disallowedSdp e).headers := by
  simp [byeToCalled, bye]

@[req "REQ-24229-5.2.8.1.2-030" "REQ-24229-5.2.8.1.2-019"]
theorem byeToCalling_cseq (s : SessionData) (u : String) (c : ReleaseCause)
    (e : List Header) :
    hdr "CSeq" (toString (s.cseqToCalling + 1) ++ " BYE") ∈ (byeToCalling s u c e).headers := by
  simp [byeToCalling, bye]

/-- The To, From and Call-ID of a BYE towards the called user are those of the dialog. -/
@[req "REQ-24229-5.2.8.1.2-004" "REQ-24229-5.2.8.1.2-005" "REQ-24229-5.2.8.1.2-006"]
theorem byeToCalled_identity (s : SessionData) (c : ReleaseCause) (e : List Header) :
    (byeToCalled s c e).headers.take 3 =
      [hdr "To" s.calledTo, hdr "From" s.callingFrom, hdr "Call-ID" s.callId] := rfl

/-- The stored route and the local policy header fields are in the BYE. -/
@[req "REQ-24229-5.2.8.1.2-008" "REQ-24229-5.2.8.1.2-009" "REQ-24229-5.2.8.1.2-043"
  "REQ-24229-5.2.8.1.2-045"]
theorem byeToCalled_route (s : SessionData) (c : ReleaseCause) (e : List Header) :
    (∀ r ∈ s.routeToCalled, hdr "Route" r ∈ (byeToCalled s c e).headers) ∧
      ∀ h ∈ e, h ∈ (byeToCalled s c e).headers := by
  simp only [byeToCalled, bye]
  refine ⟨fun x hx => ?_, fun x hx => List.mem_append_right _ hx⟩
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem hx)))

/-- In the BYE towards the calling user the To and From are swapped. -/
@[req "REQ-24229-5.2.8.1.2-016" "REQ-24229-5.2.8.1.2-017" "REQ-24229-5.2.8.1.2-018"
  "REQ-24229-5.2.8.1.2-029"]
theorem byeToCalling_identity (s : SessionData) (u : String) (c : ReleaseCause)
    (e : List Header) :
    (byeToCalling s u c e).headers.take 3 =
      [hdr "To" s.callingFrom, hdr "From" s.calledTo, hdr "Call-ID" s.callId] := rfl

@[req "REQ-24229-5.2.8.1.2-020"]
theorem byeToCalling_route (s : SessionData) (u : String) (c : ReleaseCause)
    (e : List Header) :
    (∀ r ∈ s.routeToCalling, hdr "Route" r ∈ (byeToCalling s u c e).headers) ∧
      releaseReasonHeader c ∈ (byeToCalling s u c e).headers := by
  simp only [byeToCalling, bye]
  refine ⟨fun x hx => ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem hx)))
  · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

/-- With a GRUU and no bidirectional flow the stored address is used. -/
@[req "REQ-24229-5.2.8.1.2-014"]
theorem requestUriForUe_gruu (c a : String) : requestUriForUe c (some a) none = a := rfl

/-- All information of a dialog goes after the 2xx of the BYE requests, on a 2xx for another
entity's BYE, when the session timer expires, or when the associations are gone. -/
@[req "REQ-24229-5.2.8.1.2-048" "REQ-24229-5.2.8.2-001" "REQ-24229-5.2.8.3-001"
  "REQ-24229-5.2.8.1.4-001"]
def forget (ds : List PcscfDialog) (dialogId : String) : List PcscfDialog :=
  ds.filter (·.dialogId != dialogId)

theorem forget_gone (ds : List PcscfDialog) (i : String) :
    ∀ d ∈ forget ds i, d.dialogId ≠ i := by
  intro d hd
  exact bne_iff_ne.mp (List.mem_filter.mp hd).2

/-- A request on a dialog being released gets 481. -/
@[req "REQ-24229-5.2.8.1.3-001"]
def onReleasingDialog (releasing : Bool) : Option Nat := if releasing then some 481 else none

#guard (refusal true none).code? = some 503
#guard (cancelSignalling false (.received "Q.850" "16")).cancelTowardsCalled = none
#guard (cancelMedia true false).responseToCalling = none

/-- Roaming with an agreement, the MRB URI is inserted. -/
@[req "REQ-24229-5.2.7.2-013"]
theorem roamingFeatureCaps_mrb (trf : Option String) (u : String) (leg : Bool) :
    ({ name := "Feature-Caps", value := "*", params := [pv "+g.3gpp.mrb" u] } : Header) ∈
      roamingFeatureCaps true true trf (some u) leg := by
  simp [roamingFeatureCaps]

/-- BYE towards the called user: stored contact, Call-ID of the INVITE and the next CSeq. -/
@[req "REQ-24229-5.2.8.1.2-007" "REQ-24229-5.2.8.1.2-035" "REQ-24229-5.2.8.1.2-041"]
theorem byeToCalled_dialog (s : SessionData) (c : ReleaseCause) (e : List Header) :
    (byeToCalled s c e).start = .request "BYE" s.calledContact ∧
    hdr "Call-ID" s.callId ∈ (byeToCalled s c e).headers ∧
    hdr "CSeq" (toString (s.cseqToCalled + 1) ++ " BYE") ∈ (byeToCalled s c e).headers := by
  simp [byeToCalled, bye]

/-- BYE towards the calling user carries the header fields of the local policy. -/
@[req "REQ-24229-5.2.8.1.2-022" "REQ-24229-5.2.8.1.2-032"]
theorem byeToCalling_extra (s : SessionData) (uri : String) (c : ReleaseCause)
    (e : List Header) : ∀ h ∈ e, h ∈ (byeToCalling s uri c e).headers := by
  intro h hh
  simp [byeToCalling, bye, hh]

/-- Serving the called user, the BYE goes to the calling user. -/
@[req "REQ-24229-5.2.8.1.2-033"]
theorem releaseDialog_to_calling (s : SessionData) (c : ReleaseCause) (e : List Header) :
    byeToCalling s (s.callingContact.getD s.callingFrom) c e ∈ releaseDialog false s c e := by
  simp [releaseDialog]

/-- With a GRUU in the stored Contact the Request-URI is the flow address if there is one,
otherwise the address of the GRUU. -/
@[req "REQ-24229-5.2.8.1.2-013"]
theorem requestUriForUe_gruu_either (c g : String) (f : Option String) :
    requestUriForUe c (some g) f = f.getD g := by
  cases f <;> rfl

end FiveGLean.TS24229
