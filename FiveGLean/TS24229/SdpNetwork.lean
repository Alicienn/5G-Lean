/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.SdpUe

/-!
# TS 24.229 clauses 6.2 to 6.6: SDP at the P-CSCF, S-CSCF, MGCF and AS

Policy examination of offers and answers, the MGCF exceptions to the UE rules, and AS
transcoding and WebRTC transparent media.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec
open FiveGLean.TS26114 (MediaKind)

/-! ## P-CSCF and S-CSCF (clauses 6.2 and 6.3) -/

/-- The reasons for the P-CSCF to act as IMS-ALG. -/
structure AlgReasons where
  natTraversal : Bool := false
  mediaSecurity : Bool := false
  userPolicy : Bool := false
  ecn : Bool := false
  omr : Bool := false
  natPt : Bool := false
  ice : Bool := false
  transcoding : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24229-6.2-001"]
def performsAlg (r : AlgReasons) : Bool :=
  r.natTraversal || r.mediaSecurity || r.userPolicy || r.ecn || r.omr || r.natPt || r.ice ||
    r.transcoding

/-- An IPv6-only offer towards an IPv4 only UE without interworking may get 488/301. -/
@[req "REQ-24229-6.2-002"]
def refusesAddress (onlyIpv6 terminatingOnlyIpv4 interworking policy : Bool) :
    Option (Nat × Nat) :=
  if onlyIpv6 && terminatingOnlyIpv4 && !interworking && policy then some (488, 301) else none

/-- The result of examining an SDP offer against local (and subscription) policy. -/
inductive SdpVerdict where
  | accept
  | notAcceptable (allowed : List Nat)
  | busy (warning : Nat)
  | reject
  deriving DecidableEq, Repr

/-- Disallowed media get 488 with an SDP of the allowed codecs, most preferred first; with
no allowed codec possible 486 with warning 370; an encrypted offer may be rejected. -/
def examineOffer (encrypted rejectEncrypted : Bool) (preferred : List Nat)
    (allowed : Nat → Bool) (offered : List Nat) : SdpVerdict :=
  if encrypted then (if rejectEncrypted then .reject else .accept)
  else if offered.all allowed then .accept
  else match preferred.filter allowed with
    | [] => .busy 370
    | c => .notAcceptable c

@[req "REQ-24229-6.2-003" "REQ-24229-6.2-004" "REQ-24229-6.2-005" "REQ-24229-6.2-006"]
theorem examineOffer_allowed (p : List Nat) (a : Nat → Bool) (o c : List Nat)
    (h : examineOffer false false p a o = .notAcceptable c) : ∀ x ∈ c, a x = true ∧ x ∈ p := by
  unfold examineOffer at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · injection h with h
      subst h
      intro x hx
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      exact ⟨h2, h1⟩

@[req "REQ-24229-6.2-007" "REQ-24229-6.2-008" "REQ-24229-6.2-009"]
theorem examineOffer_busy (o : List Nat) (h : o.all (fun _ => false) = false) :
    examineOffer false false [] (fun _ => false) o = .busy 370 ∧
    examineOffer true true [] (fun _ => false) o = .reject := by
  refine ⟨?_, rfl⟩
  simp [examineOffer, h]

/-- An offer in a non 200 response is not examined, the answer is; one in a 200 (OK) is, and
disallowed media are released after the ACK. -/
inductive OfferHandling where
  | checkAnswerLater
  | examine
  | forwardThenTerminate
  deriving DecidableEq, Repr

@[req "REQ-24229-6.2-010" "REQ-24229-6.2-011" "REQ-24229-6.2-012" "REQ-24229-6.2-013"]
def onResponseOffer (is200 allowed : Bool) : OfferHandling :=
  if !is200 then .checkAnswerLater
  else if allowed then .examine
  else .forwardThenTerminate

@[req "REQ-24229-6.2-014"]
theorem encrypted_200_forwarded : onResponseOffer true false = .forwardThenTerminate := rfl

/-- With NA(P)T the connection data may be rewritten; the same policy applies for the whole
session and "b=RS"/"b=RR" may be read. -/
@[req "REQ-24229-6.2-015" "REQ-24229-6.2-016" "REQ-24229-6.2-017"]
def rewriteConnection (translated : Option String) (address : String) : String :=
  translated.getD address

/-- ECN is not negotiated for multimedia priority service. -/
@[req "REQ-24229-6.2-018"]
def stripEcn (priorityService : Bool) (attrs : List (String × String)) :
    List (String × String) :=
  if priorityService then attrs.filter (·.1 != "ecn-capable-rtp") else attrs

/-- The S-CSCF examines offers against policy and the service profile as the P-CSCF does. -/
@[req "REQ-24229-6.3-001" "REQ-24229-6.3-002" "REQ-24229-6.3-003" "REQ-24229-6.3-004"]
def scscfExamine (encrypted rejectEncrypted : Bool) (preferred : List Nat)
    (local_ subscription : Nat → Bool) (offered : List Nat) : SdpVerdict :=
  examineOffer encrypted rejectEncrypted preferred (fun c => local_ c && subscription c) offered

@[req "REQ-24229-6.3-005" "REQ-24229-6.3-006" "REQ-24229-6.3-007" "REQ-24229-6.3-008"]
def scscfResponseOffer (is200 allowed : Bool) : OfferHandling := onResponseOffer is200 allowed

@[req "REQ-24229-6.3-009" "REQ-24229-6.3-010"]
theorem scscf_terminates_disallowed : scscfResponseOffer true false = .forwardThenTerminate := rfl

/-! ## MGCF (clause 6.4) -/

/-- Descriptors the MGCF neither sends nor reads. -/
def mgcfIgnoredDescriptors : List Char := ['i', 'u', 'e', 'p', 'r', 'z']

@[req "REQ-24229-6.4.1-002" "REQ-24229-6.4.2-007"]
def mgcfSdpLines (lines : List (Char × String)) : List (Char × String) :=
  lines.filter fun l => !mgcfIgnoredDescriptors.contains l.1

theorem mgcfSdpLines_clean (l : List (Char × String)) :
    ∀ x ∈ mgcfSdpLines l, x.1 ∉ mgcfIgnoredDescriptors := by
  intro x hx
  have := (List.mem_filter.mp hx).2
  simpa using this

/-- The initial offer states its local precondition and uses the codecs of the MGW. -/
@[req "REQ-24229-6.4.1-001" "REQ-24229-6.4.1-003"]
def mgcfOffer (mgwCodecs : List Nat) (reserved : Bool) : ImsMedia :=
  offerPrecondition true reserved
    { base := { kind := .audio, port := 9, profile := .avp }, codecs := mgwCodecs }

/-- Confirmation is requested only with unmet originating preconditions, supported by the
INVITE and by configuration. -/
@[req "REQ-24229-6.4.2-001" "REQ-24229-6.4.2-002" "REQ-24229-6.4.2-003"
  "REQ-24229-6.4.2-004"]
def mgcfRequestsConfirmation (unmet inviteSupports configured : Bool) : Bool :=
  unmet && inviteSupports && configured

/-- No end-to-access-edge security and no bearer handling at the MGCF; data channel media get
port zero; OMR per TS 29.079. -/
@[req "REQ-24229-6.4.2-005" "REQ-24229-6.4.2-006" "REQ-24229-6.4.2-008"
  "REQ-24229-6.4.3-001"]
def mgcfDataChannels (ms : List (Bool × ImsMedia)) : List ImsMedia :=
  ms.map fun (dc, m) => if dc then { m with base := { m.base with port := 0 } } else m

/-- ECN is answered or offered when the MGW handles ECN marked packets. -/
@[req "REQ-24229-6.4.4-001" "REQ-24229-6.4.4-002"]
def mgcfEcn (mgwHandlesEcn offered initiate : Bool) : Bool :=
  mgwHandlesEcn && (offered || initiate)

/-! ## AS (clause 6.6) -/

/-- The AS uses SDP according to its service; with an MRF as B2BUA it may support OMR. -/
@[req "REQ-24229-6.6.1-001" "REQ-24229-6.6.1-002" "REQ-24229-6.6.1-003"]
def asPerformsOmr (b2bua mrf omr : Bool) : Bool := b2bua && mrf && omr

/-- Transcoding: the offer to the MRFC lists caller codecs and codecs towards the callee in
separate media lines. -/
@[req "REQ-24229-6.6.2-001" "REQ-24229-6.6.2-005"]
def transcodingOffer (caller callee policyAllowed : List Nat) : List Nat × List Nat :=
  (caller.filter policyAllowed.contains, callee.filter policyAllowed.contains)

/-- The exchange: the MRFC answer goes to the callee, its answer back to the MRFC, and the
final address to the caller. -/
inductive TranscodingStep where
  | offerToMrfc
  | offerToCallee
  | answerToMrfc
  | answerToCaller
  deriving DecidableEq, Repr

@[req "REQ-24229-6.6.2-002" "REQ-24229-6.6.2-003" "REQ-24229-6.6.2-004"]
def nextStep : TranscodingStep → Option TranscodingStep
  | .offerToMrfc => some .offerToCallee
  | .offerToCallee => some .answerToMrfc
  | .answerToMrfc => some .answerToCaller
  | .answerToCaller => none

/-- Attributes of a WebRTC transparent media description. -/
def isTransparentAttribute (name : String) : Bool :=
  ["tra-m-line", "tra-att", "tra-SCTP-association", "tra-media-line-number", "tra-bw",
    "tra-contact"].contains name

/-- With an MRF in the path, "tra-contact" gets the MRF address and the other transparent
attributes pass unchanged. -/
@[req "REQ-24229-6.6.3-001" "REQ-24229-6.6.3-002" "REQ-24229-6.6.3-003"
  "REQ-24229-6.6.3-004"]
def mrfAttributes (address : String) (attrs : List (String × String)) : List (String × String) :=
  attrs.map fun a => if a.1 == "tra-contact" then (a.1, address) else a

@[req "REQ-24229-6.6.3-005" "REQ-24229-6.6.3-008"]
theorem mrfAttributes_keeps (addr : String) (attrs : List (String × String))
    (a : String × String) (h : a ∈ attrs) (hn : a.1 ≠ "tra-contact") :
    a ∈ mrfAttributes addr attrs := by
  refine List.mem_map.mpr ⟨a, h, ?_⟩
  simp [hn]

/-- An answer with "tra-m-line" configures the MRF to pass that media transparently. -/
@[req "REQ-24229-6.6.3-006" "REQ-24229-6.6.3-007"]
def mrfTransparent (attrs : List (String × String)) : Bool := attrs.any (·.1 == "tra-m-line")

#guard nextStep .answerToCaller = none

end FiveGLean.TS24229
