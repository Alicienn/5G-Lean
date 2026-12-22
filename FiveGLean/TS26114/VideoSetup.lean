/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Profile
import FiveGLean.TS26114.VideoText

/-!
# TS 26.114 clauses 6.2.3 and 6.2.4: video and text session setup

Offers and answers are reduced to the features they list. CVO extension URNs are modelled by
their precision (2 or 6 bits).
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Video (clause 6.2.3.2) -/

/-- The AVPF and CCM feedback messages a video offer lists. -/
inductive Feedback where
  | trrInt | nack | pli | fir | tmmbr | tmmbn
  deriving DecidableEq, Repr

def requiredFeedback : List Feedback := [.trrInt, .nack, .pli, .fir, .tmmbr, .tmmbn]

/-- The video description of an offer or answer. -/
structure VideoSdp where
  profile : ProfileOffer
  bandwidth : Option Nat
  formats : List VideoFormat
  feedback : List Feedback
  /-- `a=imageattr` resolutions (width, height). -/
  imageattr : List (Nat × Nat) := []
  framesize : Bool := false
  framerate : Option Nat := none
  deriving DecidableEq, Repr

/-- The session setup determines bandwidth, profile, codec and level; `imageattr` should be
supported and `framesize` is not used. -/
@[req "REQ-26114-6.2.3.2-001" "REQ-26114-6.2.3.2-002" "REQ-26114-6.2.3.2-003"]
def videoSetupValid (s : VideoSdp) : Bool :=
  s.bandwidth.isSome && !s.formats.isEmpty && !s.framesize

/-- A video offer uses AVPF (with or without AVP alongside) and lists the feedback messages. -/
@[req "REQ-26114-6.2.3.2-004" "REQ-26114-6.2.3.2-005" "REQ-26114-6.2.3.2-006"
  "REQ-26114-6.2.3.2-007"]
def videoOfferProfileValid (s : VideoSdp) : Bool :=
  s.profile.all.contains .avpf && requiredFeedback.all s.feedback.contains

/-- The answer keeps every offered feedback message; they only exist with AVPF. -/
@[req "REQ-26114-6.2.3.2-008"]
def answerFeedback (p : RtpProfile) (offered : List Feedback) : List Feedback :=
  if p = .avpf then offered else []

theorem answerFeedback_keeps_required (offered : List Feedback)
    (h : requiredFeedback.all offered.contains = true) :
    requiredFeedback.all (answerFeedback .avpf offered).contains = true := by
  simpa [answerFeedback] using h

/-- The frame rate in an answer may differ from the offered one only if one was offered. -/
@[req "REQ-26114-6.2.3.2-025"]
def answerFramerate (offered wanted : Option Nat) : Option Nat :=
  offered.map fun r => wanted.getD r

/-! ### Resolutions -/

/-- Preferred resolutions are listed in offer and answer; no new negotiation follows a
mismatch. -/
@[req "REQ-26114-6.2.3.2-029" "REQ-26114-6.2.3.2-030"]
def renegotiateResolution (_offered _answered : List (Nat × Nat)) : Bool := false

/-- While adapting the bit rate, smaller images than negotiated may be sent. -/
@[req "REQ-26114-6.2.3.2-028"]
def sentSizeAllowed (negotiated sent : Nat × Nat) (adapting : Bool) : Bool :=
  sent == negotiated || (adapting && sent.1 ≤ negotiated.1 && sent.2 ≤ negotiated.2)

/-! ### Asymmetric streams -/

/-- The level offered for reception (`max-recv-level`, `max-recv-level-id`) must be above the
default level; asymmetric H.264 uses `level-asymmetry-allowed` with it. -/
@[req "REQ-26114-6.2.3.2-026" "REQ-26114-6.2.3.2-027"]
def asymmetricLevelsValid (codec : Codec) (level : Nat) (maxRecv : Option Nat)
    (asymmetryAllowed : Bool) : Bool :=
  maxRecv.all (fun m => decide (level < m)) &&
    (codec != .h264Cbp && codec != .h264Chp || maxRecv.isNone || asymmetryAllowed)

/-! ### ECN for video -/

@[req "REQ-26114-6.2.3.2-009" "REQ-26114-6.2.3.2-011" "REQ-26114-6.2.3.2-012"
  "REQ-26114-6.2.3.2-013"]
def videoEcnOffer (feedbackEcn xrSum : Bool) : EcnAttr := ecnOfferAttr feedbackEcn xrSum

/-- What an ECN offer for video states. -/
structure VideoEcnIndications where
  tmmbr : Bool
  nackEcn : Bool
  xrEcnSum : Bool
  deriving DecidableEq, Repr

/-- An ECN video offer indicates TMMBR; the ECN feedback message and XR summaries are
optional. -/
@[req "REQ-26114-6.2.3.2-014" "REQ-26114-6.2.3.2-015" "REQ-26114-6.2.3.2-016"]
def videoEcnOfferValid (o : VideoEcnIndications) : Bool := o.tmmbr

/-- The answer to an ECN offer: the answerer takes the feedback it can use, TMMBR first, then
the RTCP ECN feedback message, then XR summaries; without any it declines. -/
@[req "REQ-26114-6.2.3.2-010" "REQ-26114-6.2.3.2-017" "REQ-26114-6.2.3.2-018"
  "REQ-26114-6.2.3.2-019"]
def answerVideoEcn (supportsEcn : Bool) (offer supports : VideoEcnIndications) :
    Option VideoEcnIndications :=
  if !supportsEcn then none
  else if offer.tmmbr then some ⟨true, false, false⟩
  else if offer.nackEcn && supports.nackEcn then some ⟨false, true, false⟩
  else if offer.xrEcnSum && supports.xrEcnSum then some ⟨false, false, true⟩
  else none

@[req "REQ-26114-6.2.3.2-020" "REQ-26114-6.2.3.2-021" "REQ-26114-6.2.3.2-022"]
theorem answerVideoEcn_without_tmmbr (o s a : VideoEcnIndications) (ht : o.tmmbr = false)
    (h : answerVideoEcn true o s = some a) :
    (a.nackEcn = true ∧ o.nackEcn = true ∧ s.nackEcn = true) ∨
      (a.xrEcnSum = true ∧ o.xrEcnSum = true ∧ s.xrEcnSum = true) := by
  obtain ⟨_, on, ox⟩ := o
  obtain ⟨_, sn, sx⟩ := s
  subst ht
  cases on <;> cases sn <;> cases ox <;> cases sx <;> simp [answerVideoEcn] at h <;>
    subst h <;> simp

/-- Video ECN renegotiation for errors is permitted. -/
@[req "REQ-26114-6.2.3.2-023" "REQ-26114-6.2.3.2-024"]
def videoEcnRenegotiation (e : EcnSymptom) : Strength :=
  match e with
  | .unsupportedCodecAccepted => .should
  | _ => .may

/-! ## Coordination of video orientation (clause 6.2.3.3) -/

/-- CVO rotation precision. -/
inductive Cvo where
  | twoBit | sixBit
  deriving DecidableEq, Repr

/-- One `extmap` attribute for CVO: the local identifier, precision and directions. -/
structure CvoExt where
  id : Nat
  precision : Cvo
  send : Bool := true
  recv : Bool := true
  deriving DecidableEq, Repr

/-- Identifiers are in the range 1 to 14; an offer contains the 2-bit attribute. -/
@[req "REQ-26114-6.2.3.3-002" "REQ-26114-6.2.3.3-003" "REQ-26114-6.2.3.3-004"
  "REQ-26114-6.2.3.3-005"]
def cvoOfferValid (o : List CvoExt) : Bool :=
  o.all (fun e => 1 ≤ e.id && e.id ≤ 14) && o.any (·.precision == .twoBit)

/-- The offer of a CVO capable client: 2 bits, optionally 6 bits, in the directions it has. -/
@[req "REQ-26114-6.2.3.3-001" "REQ-26114-6.2.3.3-006" "REQ-26114-6.2.3.3-007"]
def cvoOffer (id : Nat) (sixBit canSend canRecv : Bool) : List CvoExt :=
  ⟨id, .twoBit, canSend, canRecv⟩ ::
    (if sixBit then [⟨id % 14 + 1, .sixBit, canSend, canRecv⟩] else [])

theorem cvoOffer_valid (id : Nat) (s a b : Bool) (h : 1 ≤ id ∧ id ≤ 14) :
    cvoOfferValid (cvoOffer id s a b) = true := by
  have h2 : 1 ≤ id % 14 + 1 ∧ id % 14 + 1 ≤ 14 := by omega
  cases s <;> simp [cvoOffer, cvoOfferValid, h.1, h.2, h2.2]

/-- The answer picks exactly one offered attribute per direction: `answerSends` selects among
those that the offerer is willing to receive. A direction that was not offered stays empty. -/
@[req "REQ-26114-6.2.3.3-008" "REQ-26114-6.2.3.3-009" "REQ-26114-6.2.3.3-010"]
def answerCvo (offer : List CvoExt) (answerSends : Bool) (prefer : Cvo) : Option CvoExt :=
  let usable := offer.filter fun e => if answerSends then e.recv else e.send
  (usable.find? (·.precision == prefer)).orElse fun _ => usable.head?

theorem answerCvo_offered (o : List CvoExt) (s : Bool) (p : Cvo) (e : CvoExt)
    (h : answerCvo o s p = some e) : e ∈ o ∧ (if s then e.recv else e.send) = true := by
  have key : e ∈ o.filter fun e => if s then e.recv else e.send := by
    unfold answerCvo at h
    cases hf : (o.filter fun e => if s then e.recv else e.send).find? (·.precision == p) with
    | some x =>
      simp only [hf, Option.orElse_some, Option.some.injEq] at h
      exact h ▸ List.mem_of_find?_eq_some hf
    | none =>
      simp only [hf, Option.orElse_none] at h
      exact List.mem_of_head? h
  exact List.mem_filter.mp key

/-! ## Region of interest (clause 6.2.3.4) -/

inductive RoiMode where
  | fecc | arbitrary | predefined
  deriving DecidableEq, Repr

/-- A supporting client implements at least one mode. -/
@[req "REQ-26114-6.2.3.4-001" "REQ-26114-6.2.3.4-002" "REQ-26114-6.2.3.4-003"
  "REQ-26114-6.2.3.4-004"]
def roiSupportValid (modes : List RoiMode) : Bool := !modes.isEmpty

/-- The attributes of one ROI offer for a video media line. -/
structure RoiOffer where
  /-- FECC as `application/h224` payload (RFC 4573). -/
  feccH224 : Bool := false
  /-- `rtcp-fb` payload selectors of `3gpp-roi-arbitrary` (`none` is the wildcard). -/
  arbitrary : List (Option Nat) := []
  /-- `rtcp-fb` payload selectors of `3gpp-roi-predefined`. -/
  predefinedFb : List (Option Nat) := []
  predefined : List (Nat × Nat × Nat × Nat × Nat × String) := []
  /-- The `Sent ROI` `extmap` attribute. -/
  sentRoi : Option Nat := none
  deriving Repr

/-- Each desired mode (from those supported) is offered on the video line: FECC with H.224,
arbitrary and pre-defined ROI through `rtcp-fb`, possibly on several lines. -/
@[req "REQ-26114-6.2.3.4-005" "REQ-26114-6.2.3.4-006" "REQ-26114-6.2.3.4-007"
  "REQ-26114-6.2.3.4-008"]
def roiOfferCovers (desired : List RoiMode) (o : RoiOffer) : Bool :=
  desired.all fun
    | .fecc => o.feccH224
    | .arbitrary => !o.arbitrary.isEmpty
    | .predefined => !o.predefinedFb.isEmpty

/-- The `rtcp-fb` parameter of each mode. -/
@[req "REQ-26114-6.2.3.4-009" "REQ-26114-6.2.3.4-010" "REQ-26114-6.2.3.4-014"
  "REQ-26114-6.2.3.4-013"]
def roiFeedbackParam : RoiMode → Option String
  | .arbitrary => some "3gpp-roi-arbitrary"
  | .predefined => some "3gpp-roi-predefined"
  | .fecc => none

/-- A selector applies to a payload type: the wildcard to all of them. -/
@[req "REQ-26114-6.2.3.4-011" "REQ-26114-6.2.3.4-012" "REQ-26114-6.2.3.4-015"
  "REQ-26114-6.2.3.4-016"]
def fbApplies (lines : List (Option Nat)) (pt : Nat) : Bool :=
  lines.any fun s => s.all (· == pt)

theorem wildcard_applies (pt : Nat) (l : List (Option Nat)) (h : none ∈ l) :
    fbApplies l pt = true := by
  simp only [fbApplies, List.any_eq_true]
  exact ⟨none, h, rfl⟩

/-- A pre-defined ROI: identifier, position and size in pixels of the captured content, name. -/
structure Roi where
  id : Nat
  x : Nat
  y : Nat
  width : Nat
  height : Nat
  name : String
  deriving DecidableEq, Repr

/-- The pre-defined ROIs are offered in the SDP, with the full view as `ROI_ID=0`; position
may be 0. -/
@[req "REQ-26114-6.2.3.4-017" "REQ-26114-6.2.3.4-018" "REQ-26114-6.2.3.4-027"
  "REQ-26114-6.2.3.4-028"]
def predefinedOfferValid (rois : List Roi) : Bool := rois.any (·.id == 0)

/-- Each ROI carries an identifier, position, size and name (the attribute's parameters). -/
@[req "REQ-26114-6.2.3.4-019" "REQ-26114-6.2.3.4-020" "REQ-26114-6.2.3.4-021"
  "REQ-26114-6.2.3.4-025"]
def Roi.parameters (r : Roi) : Nat × Nat × Nat × String := (r.id, r.x, r.y, r.name)

@[req "REQ-26114-6.2.3.4-022" "REQ-26114-6.2.3.4-023" "REQ-26114-6.2.3.4-024"
  "REQ-26114-6.2.3.4-026"]
def Roi.area (r : Roi) : (Nat × Nat) × (Nat × Nat) := ((r.x, r.y), (r.width, r.height))

/-- The answer: the accepted subset, with `rtcp-fb:3gpp-roi-predefined`. Without that line in
the offer, the ROI lines are ignored. -/
@[req "REQ-26114-6.2.3.4-029" "REQ-26114-6.2.3.4-030" "REQ-26114-6.2.3.4-031"
  "REQ-26114-6.2.3.4-032"]
def answerPredefined (offeredFb : Bool) (offered : List Roi) (accept : Roi → Bool) :
    Option (List Roi) :=
  if offeredFb then some (offered.filter accept) else none

theorem answerPredefined_subset (fb : Bool) (o : List Roi) (acc : Roi → Bool) (a : List Roi)
    (h : answerPredefined fb o acc = some a) : a.Sublist o := by
  unfold answerPredefined at h
  split at h
  · cases h; exact List.filter_sublist
  · cases h

/-- The sender may replace the whole set of pre-defined ROIs later. -/
@[req "REQ-26114-6.2.3.4-033"]
def updateRois (_old new : List Roi) : List Roi := new

/-- `Sent ROI` should be offered with arbitrary or pre-defined ROI. -/
@[req "REQ-26114-6.2.3.4-034" "REQ-26114-6.2.3.4-037"]
def sentRoiAdvice (modes : List RoiMode) (sent : Option Nat) : Bool :=
  if modes.contains .arbitrary || modes.contains .predefined then
    sent.any fun i => 1 ≤ i && i ≤ 14
  else true

/-- A sender accepting a mode accepts an accompanying `Sent ROI` offer (for FECC only
recommended). -/
@[req "REQ-26114-6.2.3.4-035" "REQ-26114-6.2.3.4-036"]
def acceptSentRoi (accepted : RoiMode) (offeredSentRoi : Option Nat) : Strength × Option Nat :=
  (if accepted = .fecc then .may else .should, offeredSentRoi)

theorem acceptSentRoi_keeps (m : RoiMode) (o : Option Nat) : (acceptSentRoi m o).2 = o := rfl

/-! ## Retransmission and FEC (clauses 6.2.3.5 and 6.2.3.6) -/

structure Retransmission where
  payloadType : Nat
  /-- `apt`: the original payload type. -/
  apt : Nat
  rtxTimeMs : Option Nat
  deriving DecidableEq, Repr

/-- A retransmission offer: an `rtx` payload type for every video payload type, mapped by
`apt`, with `rtx-time`. -/
@[req "REQ-26114-6.2.3.5-002" "REQ-26114-6.2.3.5-003" "REQ-26114-6.2.3.5-004"
  "REQ-26114-6.2.3.5-001"]
def rtxOfferValid (video : List Nat) (r : List Retransmission) : Bool :=
  r.all (fun x => video.contains x.apt && x.rtxTimeMs.isSome) &&
    video.all (fun pt => r.any (·.apt == pt))

/-- A FEC supporting client offers FEC on every video line. -/
@[req "REQ-26114-6.2.3.6-001" "REQ-26114-6.2.3.6-002"]
def fecOfferValid (supportsFec : Bool) (videoLinesWithFec : List Bool) : Bool :=
  !supportsFec || videoLinesWithFec.all id

/-! ## Text (clause 6.2.4) -/

/-- AVP is offered; AVPF only for an explicit need of its timing or feedback messages. -/
@[req "REQ-26114-6.2.4-001" "REQ-26114-6.2.4-002" "REQ-26114-6.2.4-003"]
def textProfileOffer (needsAvpf : Bool) : ProfileOffer :=
  if needsAvpf then capNegOffer else { mLine := .avp }

theorem textProfileOffer_avp (b : Bool) : (textProfileOffer b).mLine = .avp := by
  cases b <;> rfl

/-- A multiparty real-time text client says so with `a=rtt-mixer`. -/
@[req "REQ-26114-6.2.4-004"]
def textAttributes (multiparty : Bool) : List (String × String) :=
  if multiparty then [("rtt-mixer", "")] else []

/-- A client with automatic global text telephony accepts an INVITE without text and then
offers text in a new SDP offer. -/
@[req "REQ-26114-6.2.4-005" "REQ-26114-6.2.4-006"]
def gttResponse (autoGtt offerHasText : Bool) : Bool × Bool :=
  (true, autoGtt && !offerHasText)

end FiveGLean.TS26114
