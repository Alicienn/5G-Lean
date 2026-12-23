/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.CallFlows

/-!
# TS 23.228 clauses 5.9 to 5.11.4: mid-session signalling, release, hold, media change, identity

Session routing after set-up, release (terminal, PSTN and network initiated, including loss of
the signalling bearer), media hold, codec negotiation and rejection, and the presentation and
blocking of the originator's identity.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 5.9 and 5.10: mid-session signalling and release -/

/-- The path of subsequent signalling: the UE always sends to its P-CSCF, and nodes such as
I-CSCFs may ask to stay on the path for mid-session and clearing operations. -/
@[req "REQ-23228-5.9-001" "REQ-23228-5.9-002"]
def midSessionPath (pcscf : String) (recordRouted : List String) : List String :=
  pcscf :: recordRouted

theorem every_ue_message_via_pcscf (p : String) (r : List String) :
    (midSessionPath p r).head? = some p := rfl

/-- The release steps, the same in every situation; only the initiator differs. -/
inductive ReleaseInitiator where
  | terminal | pstn | pcscf | scscf
  deriving DecidableEq, Repr

@[req "REQ-23228-5.10.0-001"]
def releaseFlow (_who : ReleaseInitiator) : List String := ["BYE", "release resources", "200 OK"]

theorem release_common (a b : ReleaseInitiator) : releaseFlow a = releaseFlow b := rfl

/-- The resources of a released session are freed by the UE or by the IP-CAN, by the bearer
mode. -/
@[req "REQ-23228-5.10.1-001" "REQ-23228-5.10.1-002"]
def releaser : BearerMode → String
  | .ueInitiated => "UE"
  | .networkInitiated => "IP-CAN"

/-- The numbered steps of a release flow that may be done in parallel, and waits that the PSTN
type imposes. -/
structure Ordering where
  parallel : List (Nat × Nat)
  waitAfter : List (Nat × Nat) := []
  deriving Repr

/-- PSTN initiated release: step 3 may run with step 2, may have to wait for step 14 on some
GSTN networks, and steps 11 and 12 may run with step 10. -/
@[req "REQ-23228-5.10.2-001" "REQ-23228-5.10.2-002" "REQ-23228-5.10.2-003"]
def pstnReleaseOrdering (gstnWaits : Bool) : Ordering :=
  { parallel := [(2, 3), (10, 11), (10, 12)],
    waitAfter := if gstnWaits then [(3, 14)] else [] }

theorem parallel_steps_kept (b : Bool) : (10, 12) ∈ (pstnReleaseOrdering b).parallel := by
  simp [pstnReleaseOrdering]

/-! ### 5.10.3.0: loss of the bearer of the signalling -/

/-- The state at the P-CSCF about reaching a UE. -/
structure Reachability where
  signallingLost : Bool := false
  registrationExpired : Bool := false
  deriving DecidableEq, Repr

/-- Events the P-CSCF learns about. -/
inductive PcscfEvent where
  | signallingLost | mediaBearerLost | inviteUndeliverable | registerReceived | timerExpired
  deriving DecidableEq, Repr

/-- The P-CSCF considers the signalling transport lost only on that notification from PCRF/PCF,
and recovers on a new Register or on registration expiry; loss of a media bearer or a failed
INVITE delivery changes nothing. -/
@[req "REQ-23228-5.10.3.0-007" "REQ-23228-5.10.3.0-008" "REQ-23228-5.10.3.0-009"
  "REQ-23228-5.10.3.0-010"]
def onPcscfEvent (r : Reachability) : PcscfEvent → Reachability
  | .signallingLost => { r with signallingLost := true }
  | .registerReceived => { signallingLost := false, registrationExpired := false }
  | .timerExpired => { r with registrationExpired := true }
  | _ => r

/-- While the transport is lost the P-CSCF rejects new sessions towards the UE as unreachable. -/
@[req "REQ-23228-5.10.3.0-006"]
def rejectsIncoming (r : Reachability) : Bool := r.signallingLost && !r.registrationExpired

theorem media_loss_keeps_reachable (r : Reachability) :
    onPcscfEvent r .mediaBearerLost = r ∧ onPcscfEvent r .inviteUndeliverable = r := ⟨rfl, rfl⟩

theorem register_restores (r : Reachability) :
    rejectsIncoming (onPcscfEvent r .registerReceived) = false := rfl

/-- After loss of the signalling bearer the UE or network re-establishes it; on success the UE
re-registers, on failure all other IMS bearers are deactivated, which informs the P-CSCF. -/
inductive Recovery where
  | reregister | deactivateOthers
  deriving DecidableEq, Repr

@[req "REQ-23228-5.10.3.0-001" "REQ-23228-5.10.3.0-002" "REQ-23228-5.10.3.0-003"]
def recover (restored : Bool) : Recovery := if restored then .reregister else .deactivateOthers

theorem failed_restore_deactivates : recover false = .deactivateOthers := rfl

/-- On the deactivation the P-CSCF is told and may, by policy, release the session; with no way to
signal to the UE it releases any ongoing session. -/
@[req "REQ-23228-5.10.3.0-004" "REQ-23228-5.10.3.0-005"
  "REQ-23228-5.10.3.1.1-002"]
def pcscfRelease (policyReleases signallingLost : Bool) (ongoing : List Nat) : List Nat :=
  if signallingLost || policyReleases then ongoing else []

theorem lost_signalling_releases_all (p : Bool) (l : List Nat) : pcscfRelease p true l = l := by
  simp [pcscfRelease]

/-- The P-CSCF may end a session once every bearer of it is deleted, and may run the last two
steps of that flow with step 11. -/
@[req "REQ-23228-5.10.3.1.1-001" "REQ-23228-5.10.3.1.1-003"]
def releaseWhenBearersGone (bearers : List (Nat × String)) (session : Nat) : Bool × Ordering :=
  (pcscfOnBearerRelease bearers session, { parallel := [(11, 12), (11, 13)] })

/-- The S-CSCF may release a session for administrative reasons or service expiry. -/
@[req "REQ-23228-5.10.3.2-001"]
inductive ScscfReleaseCause where
  | administrative | serviceExpiry
  deriving DecidableEq, Repr

/-! ## 5.11.1: hold -/

/-- A media stream: whether it is on hold, and who put it there. -/
structure MediaStream where
  name : String
  heldBy : Option String := none
  deriving DecidableEq, Repr

/-- A subset of the streams is placed on hold while the others stay. -/
@[req "REQ-23228-5.11.1.0-001"]
def hold (which : String → Bool) (by_ : String) (streams : List MediaStream) : List MediaStream :=
  streams.map fun s => if which s.name then { s with heldBy := some by_ } else s

theorem other_streams_stay (w : String → Bool) (b : String) (s : MediaStream)
    (l : List MediaStream) (h : s ∈ l) (hw : w s.name = false) : s ∈ hold w b l :=
  List.mem_map.2 ⟨s, h, by simp [hw]⟩

/-- Only the end point that put a stream on hold resumes it. -/
@[req "REQ-23228-5.11.1.1-001"]
def resume (who : String) (s : MediaStream) : MediaStream :=
  if s.heldBy == some who then { s with heldBy := none } else s

theorem others_cannot_resume (a b : String) (s : MediaStream) (h : s.heldBy = some a)
    (hab : b ≠ a) : resume b s = s := by
  have : s.heldBy ≠ some b := by
    rw [h]
    exact fun e => hab (Option.some.inj e).symm
  simp [resume, this]

theorem holder_resumes (a : String) (s : MediaStream) (h : s.heldBy = some a) :
    (resume a s).heldBy = none := by
  simp [resume, h]

/-! ## 5.11.2: privacy -/

/-- The privacy mechanism adds no CSCF state besides the SIP state, and each node decides whether
its neighbour is in the Trust Domain for Asserted Identity (RFC 3325). -/
structure PrivacyContext where
  trustDomain : List String
  dialogState : Nat := 0
  deriving DecidableEq, Repr

@[req "REQ-23228-5.11.2.0-001" "REQ-23228-5.11.2.0-002"]
def applyPrivacy (c : PrivacyContext) (_peer : String) : PrivacyContext := c

def trusted (c : PrivacyContext) (peer : String) : Bool := c.trustDomain.contains peer

theorem privacy_adds_no_state (c : PrivacyContext) (p : String) : applyPrivacy c p = c := rfl

/-- What the terminating side knows about an anonymous originator. -/
inductive Anonymity where
  | requestedByOriginator | removedByTransit | identified (id : String)
  deriving DecidableEq, Repr

/-- The user can ask that her identity not be shown; the terminating network tells that case from
one where a transit network removed it. -/
@[req "REQ-23228-5.11.2.1-001" "REQ-23228-5.11.2.1-002"]
def presented (restrictedByUser : Bool) (received : Option String) : Anonymity :=
  if restrictedByUser then .requestedByOriginator
  else match received with
    | some i => .identified i
    | none => .removedByTransit

theorem intended_anonymity_distinct (r : Option String) :
    presented true r = .requestedByOriginator ∧ presented false none = .removedByTransit :=
  ⟨rfl, rfl⟩

/-! ## 5.11.3: codec and media negotiation -/

/-- A media line of an SDP offer: several codec choices. -/
structure OfferedMedia where
  media : String
  codecs : List String
  deriving DecidableEq, Repr

/-- The inserted codecs are those of the terminal and the user's preference; several media lines,
each with several choices, may be offered. -/
@[req "REQ-23228-5.11.3.1-004" "REQ-23228-5.11.3.1-005"]
def buildOffer (capable : List (String × List String)) (preferred : String → Bool) :
    List OfferedMedia :=
  capable.map fun m => { media := m.1, codecs := m.2.filter preferred }

theorem offered_codecs_preferred (c : List (String × List String)) (p : String → Bool)
    (m : OfferedMedia) (hm : m ∈ buildOffer c p) : ∀ x ∈ m.codecs, p x = true := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm
  intro x hx
  exact (List.mem_filter.1 hx).2

/-- A node's policy or the subscription may forbid offered codecs. -/
structure CodecPolicy where
  allowed : String → Bool

/-- The rejection carries enough for the originator to try again: the codecs that would have been
accepted, per media. -/
structure Rejection where
  allowedCodecs : List OfferedMedia
  deriving DecidableEq, Repr

/-- P-CSCF, S-CSCF (subscriber profile and local policy) and terminating network each refuse with
the parameters they allow. -/
@[req "REQ-23228-5.11.3.1-006" "REQ-23228-5.11.3.1-007" "REQ-23228-5.11.3.1-008"
  "REQ-23228-5.11.3.1-009"]
def screen (p : CodecPolicy) (offer : List OfferedMedia) : Except Rejection (List OfferedMedia) :=
  if offer.all (fun m => m.codecs.all p.allowed) then .ok offer
  else .error { allowedCodecs := offer.map fun m => { m with codecs := m.codecs.filter p.allowed } }

/-- The retry with what the rejection allows is accepted. -/
theorem retry_accepted (p : CodecPolicy) (offer : List OfferedMedia) (r : Rejection)
    (h : screen p offer = .error r) : screen p r.allowedCodecs = .ok r.allowedCodecs := by
  unfold screen at h
  split at h
  · exact absurd h (by simp)
  · obtain rfl := Except.error.inj h
    unfold screen
    rw [ite_eq_left]
    refine List.all_eq_true.2 fun m hm => ?_
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hm
    exact List.all_eq_true.2 fun x hx => (List.mem_filter.1 hx).2

/-- The same procedures for a modification of an established session. -/
@[req "REQ-23228-5.11.3.3-003" "REQ-23228-5.11.3.3-004" "REQ-23228-5.11.3.3-005"
  "REQ-23228-5.11.3.3-006"]
def screenModification := screen

/-- A modification offers codecs by the capability and preference of UE#1, several media and
codecs each. -/
@[req "REQ-23228-5.11.3.3-001" "REQ-23228-5.11.3.3-002"]
def buildModification := buildOffer

/-- The end points negotiate over several offers until agreement, and UE#1 chooses the media flows
and codecs in use; a different codec already in the description needing no further resources
may be switched by either end. -/
@[req "REQ-23228-5.11.3.1-001" "REQ-23228-5.11.3.1-002" "REQ-23228-5.11.3.1-003"
  "REQ-23228-5.11.3.1-010"]
def chooseCodecs (offer : List OfferedMedia) (select : String → List String → Option String) :
    List (String × String) :=
  offer.filterMap fun m => (select m.media m.codecs).map fun c => (m.media, c)

/-- A change needing no additional resources keeps within the initially described codecs. -/
def switchCodec (described : List String) (next : String) (current : String) : String :=
  if described.contains next then next else current

theorem switch_stays_described (d : List String) (n c : String) (h : c ∈ d) :
    switchCodec d n c ∈ d := by
  unfold switchCodec
  split
  · rename_i hc
    exact List.contains_iff_mem.1 hc
  · exact h

/-- The modification may offer more codecs than at first, which then are negotiated again; UE#1
decides the final media. -/
@[req "REQ-23228-5.11.3.3-007" "REQ-23228-5.11.3.3-008"]
def renegotiate (original more : List String) (accept : String → Bool) : List String :=
  (original ++ more).filter accept

/-- Adding a medium reserves resources by the UE or the IP-CAN; UE#2 may delay completion to alert
its user, and may start the new flows after the 200 OK. -/
@[req "REQ-23228-5.11.3.4-001" "REQ-23228-5.11.3.4-002" "REQ-23228-5.11.3.4-003"
  "REQ-23228-5.11.3.4-004"]
def addMedium (mode : BearerMode) (delayToAlert : Bool) : List String :=
  [releaser mode ++ ": reserve"] ++ (if delayToAlert then ["alert"] else []) ++
    ["200 OK", "start new media"]

theorem new_media_after_ok (m : BearerMode) (d : Bool) :
    (addMedium m d).getLast? = some "start new media" := by
  cases m <;> cases d <;> rfl

/-! ## 5.11.4: identity presentation -/

/-- A display name identifies the subscriber, user or terminal. -/
@[req "REQ-23228-5.11.4.0-001"]
structure AssertedIdentity where
  uri : String
  displayName : Option String := none
  deriving DecidableEq, Repr

/-- The INVITE carries a Public User Identity received at registration; if it is missing or wrong
the P-CSCF rejects it or overwrites it with the correct one and its display name. -/
@[req "REQ-23228-5.11.4.1-001" "REQ-23228-5.11.4.1-002" "REQ-23228-5.11.4.1-003"]
def pcscfIdentity (registered : List AssertedIdentity) (overwrite : Bool)
    (supplied : Option String) : Option AssertedIdentity :=
  match registered.find? (fun i => supplied == some i.uri) with
  | some i => some i
  | none => if overwrite then registered.head? else none

theorem asserted_identity_registered (r : List AssertedIdentity) (o : Bool) (s : Option String)
    (i : AssertedIdentity) (h : pcscfIdentity r o s = some i) : i ∈ r := by
  unfold pcscfIdentity at h
  split at h
  · rename_i j hj
    obtain rfl := Option.some.inj h
    exact List.mem_of_find?_eq_some hj
  · split at h
    · exact List.mem_of_head? h
    · exact absurd h (by simp)

/-- The originator may block display of its identity permanently or per session; the INVITE says
so while still carrying the identity and possibly a display name. -/
structure RestrictedInvite where
  identity : AssertedIdentity
  restricted : Bool
  deriving DecidableEq, Repr

@[req "REQ-23228-5.11.4.2-001" "REQ-23228-5.11.4.2-002" "REQ-23228-5.11.4.2-003"]
def blockIdentity (permanent perSession : Bool) (i : AssertedIdentity) : RestrictedInvite :=
  { identity := i, restricted := permanent || perSession }

/-- The S-CSCF may add the restriction from the profile, block the IP address too and remove other
identifying information. -/
@[req "REQ-23228-5.11.4.2-004" "REQ-23228-5.11.4.2-005"]
def scscfRestrict (profileRestricts hideAddress : Bool) (v : RestrictedInvite) :
    RestrictedInvite × Bool :=
  ({ v with restricted := v.restricted || profileRestricts }, hideAddress)

theorem restriction_only_grows (p h : Bool) (v : RestrictedInvite) (hv : v.restricted = true) :
    (scscfRestrict p h v).1.restricted = true := by
  simp [scscfRestrict, hv]

/-- From the PSTN the MGCF may put the calling name, if available, into the display name. -/
@[req "REQ-23228-5.11.4.3-001"]
def mgcfIdentity (number : String) (callingName : Option String) : AssertedIdentity :=
  { uri := "tel:" ++ number, displayName := callingName }

/-- Towards the PSTN the information must include the privacy setting and may include the
display name. -/
@[req "REQ-23228-5.11.4.4-001"]
def toPstnIdentity (v : RestrictedInvite) : Bool × Option String :=
  (v.restricted, v.identity.displayName)

end FiveGLean.TS23228
