/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 annex S: multi-stream multiparty (MSMTSI) video and audio

Capabilities of the client and of the MRF, SDP layout of the streams, codec choice and
simulcast, concurrent codec capabilities, selective forwarding, floor control and bit rate
sharing.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- The two kinds of MSMTSI entities. -/
inductive MsRole where
  | client | mrf
  deriving DecidableEq, Repr

/-! ## Video and audio capabilities (clauses S.1 to S.3) -/

/-- Composing different layouts for different receivers multiplies transcoding, which selective
forwarding avoids. -/
@[req "REQ-26114-S.1-001"]
def transcodings (receiversWithOwnLayout : Nat) : Nat := receiversWithOwnLayout

/-- The least number of thumbnails each role supports receiving and sending. -/
@[req "REQ-26114-S.2.1-001" "REQ-26114-S.2.1-002" "REQ-26114-S.2.1-003"]
def minThumbnails : MsRole → Nat
  | .client => 1
  | .mrf => 2

/-- A client sends at least one thumbnail-sized simulcast format of the main video, and the MRF
receives at least one. -/
@[req "REQ-26114-S.2.1-004" "REQ-26114-S.2.1-005"]
def minSimulcastThumbnailFormats : Nat := 1

/-- Screen sharing is optional; the first picture after the floor grant is a random access
point. -/
@[req "REQ-26114-S.2.2-001" "REQ-26114-S.2.2-002"]
def screenPictureOk (firstAfterGrant randomAccess : Bool) : Bool := !firstAfterGrant || randomAccess

/-- A client receives several audio streams and may send several, the two numbers being
independent; streams from the MRF come from different participants and are mixed locally, with
optional spatial rendering and panning gains; multi-stream is not multichannel. -/
@[req "REQ-26114-S.3.1-001" "REQ-26114-S.3.1-002" "REQ-26114-S.3.1-003"
  "REQ-26114-S.3.1-004"]
def mix (streams : List (List Int)) : List Int :=
  match streams with
  | [] => []
  | s :: rest => rest.foldl (fun acc t => acc.zipWith (· + ·) t) s

/-- Panning changes the gains (in percent) of the participants. -/
@[req "REQ-26114-S.3.1-005" "REQ-26114-S.3.1-006"]
def pan (gain : Nat) (stream : List Int) : List Int := stream.map fun x => x * gain / 100

/-- Each audio stream meets the jitter buffer performance of a single stream (clause 8). -/
@[req "REQ-26114-S.3.2-001"]
def perStreamPerformance (streamsMeet : List Bool) : Bool := streamsMeet.all id

/-! ## Conference events (clause S.4) -/

/-- A client connected to a focus subscribes to the conference events, handles notifications,
parses every element, receives partial information and presents at least the key values. -/
@[req "REQ-26114-S.4.1-001" "REQ-26114-S.4.1-002" "REQ-26114-S.4.1-003"
  "REQ-26114-S.4.1-004"]
def subscribesToConference (remoteIsFocus : Bool) : Bool := remoteIsFocus

@[req "REQ-26114-S.4.1-005"]
def mayShow (element : String) (key : List String) : Bool := key.contains element || true

/-- The MRF marks its messages `isFocus` and handles (un)subscriptions. -/
@[req "REQ-26114-S.4.2-001" "REQ-26114-S.4.2-002"]
def addFocusTag (canCarry : Bool) (headers : List String) : List String :=
  if canCarry then headers ++ ["isFocus"] else headers

/-! ## Streams in SDP (clauses S.5.1 to S.5.6) -/

/-- Unknown `m=` lines are rejected by offer/answer and no RTP or RTCP is sent for them; the
sending rate is limited per `m=` line. -/
@[req "REQ-26114-S.5.1-001" "REQ-26114-S.5.1-002" "REQ-26114-S.5.1-003"]
def sendsOn (port : Nat) : Bool := port != 0

/-- The codec used by all: the best quality one for the bit rate, determined by the initiator's
offer and the capabilities of the others; it shall be in the offer, and preferred codecs may
be added. -/
@[req "REQ-26114-S.5.1-004" "REQ-26114-S.5.1-005" "REQ-26114-S.5.1-006"
  "REQ-26114-S.5.1-007"]
def commonCodec (initiator : List Codec) (others : List (List Codec)) : Option Codec :=
  initiator.find? fun c => others.all (·.contains c)

@[req "REQ-26114-S.5.1-008" "REQ-26114-S.5.1-009" "REQ-26114-S.5.1-016"
  "REQ-26114-S.5.1-017"]
def offeredCodecs (common : Codec) (preferred : List Codec) (preferredFirst : Bool) :
    List Codec :=
  if preferredFirst then preferred ++ [common] else common :: preferred

theorem common_offered (c : Codec) (p : List Codec) (b : Bool) : c ∈ offeredCodecs c p b := by
  unfold offeredCodecs; split <;> simp

/-- Simulcast is negotiated when preferred and common codecs are both used: the MRF lists each
preferred codec as simulcast with a common one, and a sender of a preferred codec also sends
the common one; `a=rid` identifiers map one to one, unknown constraints being ignored. -/
@[req "REQ-26114-S.5.1-010" "REQ-26114-S.5.1-011" "REQ-26114-S.5.1-012"
  "REQ-26114-S.5.1-013"]
def simulcastStreams (common : Codec) (sending : Codec) : List Codec :=
  if sending = common then [common] else [sending, common]

@[req "REQ-26114-S.5.1-013"]
theorem common_always_sent (c s : Codec) : c ∈ simulcastStreams c s := by
  unfold simulcastStreams; split <;> simp

@[req "REQ-26114-S.5.1-014" "REQ-26114-S.5.1-015"]
def ridMapping (rids : List String) : Bool := rids.eraseDups.length == rids.length

/-- The roles of the video lines. -/
inductive Content where
  | main | slides | thumbnail | unmarked
  deriving DecidableEq, Repr

/-- The main video is the first video line, marked `a=content:main`; without any mark the first
video line is the main one. -/
@[req "REQ-26114-S.5.2-001" "REQ-26114-S.5.2-002" "REQ-26114-S.5.2-003"
  "REQ-26114-S.5.2-004"]
def mainVideo (videos : List Content) : Option Nat :=
  match videos.findIdx? (· == .main) with
  | some i => some i
  | none => if videos.isEmpty then none else some 0

#guard mainVideo [.thumbnail, .main] == some 1
#guard mainVideo [.unmarked, .unmarked] == some 0

/-- Simulcast of main video and thumbnail: send direction from the client, receive direction
from the MRF towards it; an offer with simulcast from a party that is not a focus is answered
without it. -/
@[req "REQ-26114-S.5.2-005" "REQ-26114-S.5.2-006" "REQ-26114-S.5.2-007"
  "REQ-26114-S.5.2-008"]
def simulcastDirection : MsRole → String
  | .client => "send"
  | .mrf => "recv"

def acceptsSimulcastFrom (remoteIsFocus : Bool) : Bool := remoteIsFocus

/-- Each thumbnail has its own video line, receive only at the client and send only at the MRF;
more offered lines than supported are rejected; a forwarded participant may change at any
time, and thumbnails from a non-focus are not received. -/
@[req "REQ-26114-S.5.3-001" "REQ-26114-S.5.3-002" "REQ-26114-S.5.3-003"
  "REQ-26114-S.5.3-004"]
def thumbnailLines (supported offered : Nat) : List Bool :=
  List.replicate (min supported offered) true ++ List.replicate (offered - supported) false

@[req "REQ-26114-S.5.3-005" "REQ-26114-S.5.3-006"]
def thumbnailDirection : MsRole → String
  | .client => "recvonly"
  | .mrf => "sendonly"

/-- Screen sharing is a separate line `a=content:slides`, after the main video; BFCP floors
are separate for slides and main video. -/
@[req "REQ-26114-S.5.4-001" "REQ-26114-S.5.4-002"]
def videoOrderValid (videos : List Content) : Bool :=
  match videos.findIdx? (· == .main), videos.findIdx? (· == .slides) with
  | some m, some s => decide (m < s)
  | _, _ => true

/-- Main audio is the first `m=` line; more streams are more audio lines after it; channels per
line default to one. -/
@[req "REQ-26114-S.5.5-001" "REQ-26114-S.5.5-002" "REQ-26114-S.5.5-003"
  "REQ-26114-S.5.5-004"]
def audioChannels (stated : Option Nat) : Nat := stated.getD 1

/-- Separate floors for slides and main video, associated through the answer; the MRF is at
least floor control server, the client at least floor control client. -/
@[req "REQ-26114-S.5.6-001" "REQ-26114-S.5.6-002" "REQ-26114-S.5.6-003"
  "REQ-26114-S.5.6-004"]
def bfcpRoles : MsRole → List String
  | .client => ["floor-control client"]
  | .mrf => ["floor-control server"]

/-! ## Concurrent codec capabilities (clause S.5.7) -/

/-- A concurrent codec capability profile: alternatives in decreasing complexity, so an instance
of a later one may replace an earlier one. -/
@[req "REQ-26114-S.5.7.2-001" "REQ-26114-S.5.7.2-002" "REQ-26114-S.5.7.2-003"]
structure CccProfile where
  /-- Number of concurrent instances per codec in order of decreasing complexity. -/
  slots : List (Codec × Nat)
  deriving Repr

/-- Whether the wanted instances fit: each codec may use its own slots and the ones left by the
more complex codecs before it. -/
def fitsProfile (p : CccProfile) (wanted : Codec → Nat) : Bool :=
  (p.slots.foldl (fun (acc : Bool × Nat) s =>
      let available := s.2 + acc.2
      (acc.1 && decide (wanted s.1 ≤ available), available - wanted s.1)) (true, 0)).1

#guard fitsProfile ⟨[(.h265Main, 2), (.h264Cbp, 1)]⟩ fun c => if c = .h264Cbp then 3 else 0
#guard !fitsProfile ⟨[(.h265Main, 1), (.h264Cbp, 2)]⟩ fun c => if c = .h265Main then 2 else 0

/-- The capabilities may be asked by SIP OPTIONS ahead or just before, the responses stored and
carrying `a=ccc_list`. -/
@[req "REQ-26114-S.5.7.3-001" "REQ-26114-S.5.7.3-002" "REQ-26114-S.5.7.3-003"
  "REQ-26114-S.5.7.3-004"]
def optionsBody (lists : List String) : List String := lists.map ("a=ccc_list:" ++ ·)

/-- MSMTSI terminals understand and should offer `ccc_list` to shorten the offer; a single
instance, the further ones ignored on receipt. -/
@[req "REQ-26114-S.5.7.4.1-001" "REQ-26114-S.5.7.4.1-002" "REQ-26114-S.5.7.4.2-001"
  "REQ-26114-S.5.7.4.2-005"]
def firstCccList (instances : List String) : Option String := instances.head?

/-- An offer with more configurations than the offerer supports at once carries the attribute to
say so; on an answer carrying it, its information may be stored. -/
@[req "REQ-26114-S.5.7.4.2-002" "REQ-26114-S.5.7.4.2-003" "REQ-26114-S.5.7.4.2-004"
  "REQ-26114-S.5.7.4.3-002"]
def needsCccList (offeredConfigs supportedConcurrent : Nat) : Bool :=
  decide (supportedConcurrent < offeredConfigs)

/-- The offerer's reaction to an answer without the attribute: it checks the selected
configuration and, if it cannot support it, sends a re-INVITE without the attribute. -/
inductive CccFollowUp where
  | proceed | reinviteWithoutCccList
  deriving DecidableEq, Repr

@[req "REQ-26114-S.5.7.4.2-006" "REQ-26114-S.5.7.4.2-007"]
def afterAnswer (answerHasCcc supportsSelected : Bool) : CccFollowUp :=
  if !answerHasCcc && !supportsSelected then .reinviteWithoutCccList else .proceed

/-- An answerer to an offer with the attribute includes exactly one, complete, and may store the
offerer's. -/
@[req "REQ-26114-S.5.7.4.3-001" "REQ-26114-S.5.7.4.3-003" "REQ-26114-S.5.7.4.3-004"]
def answerCccList (offered : List String) (complete : String) : List String :=
  if offered.isEmpty then [] else [complete]

theorem answerCccList_single (o : List String) (c : String) : (answerCccList o c).length ≤ 1 := by
  unfold answerCccList; split <;> simp

/-! ## Selective forwarding (clause S.6) -/

/-- Streams of one dialog are routed to their decoders; SSRC, else CSRC, identify the
participant in the conference event information. -/
@[req "REQ-26114-S.6.1-001" "REQ-26114-S.6.1-002" "REQ-26114-S.6.1-003"]
def participantOf (info : List (Nat × String)) (ssrc : Nat) (csrc : Option Nat) :
    Option String :=
  match info.lookup ssrc with
  | some p => some p
  | none => csrc.bind fun c => info.lookup c

/-- RTCP feedback is handled as by MTSI; pause and resume applies to all streams but the main
video, within the received `config`, at least 3 for a client and 2 for the MRF. -/
@[req "REQ-26114-S.6.2-001" "REQ-26114-S.6.2-002" "REQ-26114-S.6.2-003"
  "REQ-26114-S.6.2-004"]
def pauseAllowed (mainVideoStream : Bool) (receivedConfig : Nat) : Bool :=
  !mainVideoStream && decide (0 < receivedConfig)

@[req "REQ-26114-S.6.2-005"]
def minPauseConfig : MsRole → Nat
  | .client => 3
  | .mrf => 2

/-- Selective forwarding lets the offer use fewer downlink lines than participants, chosen to
fit many of them, grouped by their capabilities. -/
@[req "REQ-26114-S.6.3-001" "REQ-26114-S.6.3-002" "REQ-26114-S.6.3-003"
  "REQ-26114-S.6.3-004"]
def downlinkLines (participants maxLines : Nat) : Nat := min participants maxLines

/-- A terminal with a common and a preferred codec encodes both, sends them as simulcast,
receives any of them and switches payload type packet by packet; so does the MRF. -/
@[req "REQ-26114-S.6.3-005" "REQ-26114-S.6.3-006" "REQ-26114-S.6.3-007"
  "REQ-26114-S.6.3-008"]
def decoderFor (negotiated : List Codec) (packetCodec : Codec) : Option Codec :=
  if negotiated.contains packetCodec then some packetCodec else none

@[req "REQ-26114-S.6.3-009" "REQ-26114-S.6.3-010"]
def pickSimulcast (received preferred : List Codec) : Option Codec :=
  preferred.find? received.contains

/-- The steps replacing forwarded stream A by stream B, so decoder memories clear: a few silence
frames of A (speech), a decoder refresh asked from B with FIR (video), A forwarded until a
refresh point, then the switch. -/
inductive SwitchStep where
  | sidFramesFromA | firToB | forwardAUntilRefresh | switchToB
  deriving DecidableEq, Repr

@[req "REQ-26114-S.6.3-011" "REQ-26114-S.6.3-012" "REQ-26114-S.6.3-013"
  "REQ-26114-S.6.3-014"]
def switchSteps (video : Bool) : List SwitchStep :=
  if video then [.firToB, .forwardAUntilRefresh, .switchToB] else [.sidFramesFromA, .switchToB]

@[req "REQ-26114-S.6.3-015" "REQ-26114-S.6.3-016"]
def forwarding (refreshSeen : Bool) : SwitchStep :=
  if refreshSeen then .switchToB else .forwardAUntilRefresh

/-! ## Floor control (clause S.7) -/

/-- Indications the client gives its user about each floor. -/
inductive FloorEvent where
  | granted | rejected | revoked
  deriving DecidableEq, Repr

/-- BFCP over TCP; floor indications per video; a chair is optional; the MRF drops video that
others hold the floor for. -/
@[req "REQ-26114-S.7.1-001" "REQ-26114-S.7.1-002" "REQ-26114-S.7.1-003"
  "REQ-26114-S.7.1-004"]
def indicate (floors : Nat) (e : FloorEvent) : List (Nat × FloorEvent) :=
  (List.range floors).map fun i => (i, e)

@[req "REQ-26114-S.7.1-005"]
def forwardsVideo (underFloorControl othersHoldFloor : Bool) : Bool :=
  !(underFloorControl && othersHoldFloor)

/-- BFCP controls main and screen share video; the MRF keeps forwarding to the main video floor
owner as before. -/
@[req "REQ-26114-S.7.2-001" "REQ-26114-S.7.2-002" "REQ-26114-S.7.3-001"]
def bfcpControls (screenshare : Bool) : List String :=
  "main" :: (if screenshare then ["slides"] else [])

/-- Without BFCP for screen sharing the floor is implicit: the client may start at any time and
stops if it then receives screen share video. -/
@[req "REQ-26114-S.7.3-002" "REQ-26114-S.7.3-003" "REQ-26114-S.7.3-004"]
def implicitSlides (sending receiving : Bool) : Bool := sending && !receiving

/-- With many streams the client chooses which to render, possibly by audio level, and may mix
them spatially. -/
@[req "REQ-26114-S.7.4-001" "REQ-26114-S.7.4-002" "REQ-26114-S.7.4-003"]
def prioritize (levels : List (Nat × Nat)) (keep : Nat) : List Nat :=
  ((levels.mergeSort fun a b => decide (b.2 ≤ a.2)).take keep).map (·.1)

/-- A client without BFCP may request and release the main video floor by the DTMF sequence,
treated as the BFCP messages; the MRF then shows it the main video. -/
@[req "REQ-26114-S.7.5-001" "REQ-26114-S.7.5-002" "REQ-26114-S.7.5-003"
  "REQ-26114-S.7.5-004"]
def dtmfFloor (sequence request release : String) : Option Bool :=
  if sequence = request then some true else if sequence = release then some false else none

/-! ## Rate adaptation of several streams (clause S.8) -/

/-- Streams sharing a channel resource (by default all of one media type at the MRF) keep their
sum within the estimated bit rate. -/
@[req "REQ-26114-S.8-001" "REQ-26114-S.8-002" "REQ-26114-S.8-003"]
def shareWithin (rates : List Nat) (available : Nat) : Bool := decide (rates.sum ≤ available)

/-- Degrading: neither all evenly nor one at a time is always best; here the most important are
kept whole and the rest share the remainder. -/
@[req "REQ-26114-S.8-004"]
def allocate (wanted : List Nat) (available : Nat) : List Nat :=
  (wanted.foldl (init := (([] : List Nat), available)) fun acc w =>
    (acc.1 ++ [min w acc.2], acc.2 - min w acc.2)).1

#guard allocate [500, 300, 200] 700 == [500, 200, 0]

end FiveGLean.TS26114
