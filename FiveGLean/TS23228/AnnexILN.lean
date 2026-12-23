/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexG

/-!
# TS 23.228 Annexes I, L and N: border control, 3GPP2 access and fixed broadband access

IP version interworking, topology hiding and transcoding at the IBCF/TrGW; QoS, IP versions and
identities for 3GPP2 access; and the fixed xDSL origination and termination flows.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## I.3.1 and I.3.2: interworking and topology hiding -/

/-- IP version interworking only touches the sessions that need it, the network supports it for
earlier release UEs, and IP-CAN specifics are handled by the IP-CAN. -/
@[req "REQ-23228-I.3.1-001" "REQ-23228-I.3.1-002" "REQ-23228-I.3.1-003"]
def interworkVersion (a b : Nat) (media : List String) : List String :=
  if a == b then media else media.map (· ++ " (translated)")

theorem same_version_unaffected (v : Nat) (m : List String) : interworkVersion v v m = m := by
  simp [interworkVersion]

/-- Topology hiding (THIG): addresses of operator nodes are not passed outside, by operator
choice; some partners may receive them. -/
structure TopologyPolicy where
  hide : Bool
  partners : List String := []
  deriving DecidableEq, Repr

@[req "REQ-23228-I.3.2-001" "REQ-23228-I.3.2-002" "REQ-23228-I.3.2-004"]
def leavingNetwork (p : TopologyPolicy) (peer : String) (internal external : List String) :
    List String :=
  if p.hide && !p.partners.contains peer then external else internal ++ external

theorem hidden_from_non_partner (p : TopologyPolicy) (n : String) (i e : List String)
    (hh : p.hide = true) (hp : n ∉ p.partners) : leavingNetwork p n i e = e := by
  simp [leavingNetwork, hh, hp]

/-- Security associations do not depend on the number of network elements, and hiding elements
reduces the exposure to attacks. -/
@[req "REQ-23228-I.3.2-003" "REQ-23228-I.3.2-005"]
def exposedSurface (hidden : Bool) (elements : Nat) : Nat := if hidden then 1 else elements

theorem hiding_reduces_surface (n : Nat) (h : 1 ≤ n) : exposedSurface true n ≤ exposedSurface false n :=
  h

/-! ## I.3.3: transcoding at the IBCF -/

/-- Transcoding is done only when the two ends have no common codec. -/
@[req "REQ-23228-I.3.3.1-001"]
def mustTranscode (caller called : List String) : Bool := needsTranscoding caller called

theorem common_codec_no_transcode (a b : List String) (c : String) (h : c ∈ a) (h' : c ∈ b) :
    mustTranscode a b = false :=
  no_transcoding_with_common_codec a b c h h'

/-- When the TrGW is allocated: before the offer to the called UE or on its answer. -/
inductive TrGwAllocation where
  | beforeOffer | onAnswer
  deriving DecidableEq, Repr

/-- The called party is not alerted before the transcoding resources are seized and the user
plane towards the caller is up. -/
@[req "REQ-23228-I.3.3.1-002" "REQ-23228-I.3.3.1-003"]
def mayAlert (resourcesSeized callerPlaneUp : Bool) : Bool := resourcesSeized && callerPlaneUp

theorem no_ghost_ringing (b : Bool) : mayAlert false b = false := rfl

/-- Proactive transcoding: the IBCF adds codecs to the offer, indicating a preference order. -/
@[req "REQ-23228-I.3.3.1-004" "REQ-23228-I.3.3.1-005" "REQ-23228-I.3.3.2.1-003"]
def proactiveOffer (offer extra : List String) : List String :=
  offer ++ extra.filter fun c => !offer.contains c

theorem original_codecs_preferred (o e : List String) : (proactiveOffer o e).take o.length = o := by
  simp [proactiveOffer]

/-- Reactive transcoding first learns the codecs of both UEs and inserts the TrGW when needed,
triggering a new offer to the called UE with the TrGW's codecs added. -/
@[req "REQ-23228-I.3.3.1-006" "REQ-23228-I.3.3.1-007"]
def reactiveOffer (offer called trgw : List String) : Option (List String) :=
  if mustTranscode offer called then some (proactiveOffer offer trgw) else none

theorem reactive_only_when_needed (o c t : List String) (x : String) (h : x ∈ o) (h' : x ∈ c) :
    reactiveOffer o c t = none := by
  simp [reactiveOffer, common_codec_no_transcode o c x h h']

/-- By interworking agreement entry (terminating) or exit (originating) IBCFs insert codecs. -/
@[req "REQ-23228-I.3.3.2.1-001" "REQ-23228-I.3.3.2.1-002"]
def ibcfMayInsert (agreement entryPoint exitPoint : Bool) : Bool :=
  agreement && (entryPoint || exitPoint)

/-- The terminating IBCF may also react: the error response may list supported codecs; without
that the IBCF may offer all the codecs of the transcoding device. -/
@[req "REQ-23228-I.3.3.2.2-001" "REQ-23228-I.3.3.2.2-002" "REQ-23228-I.3.3.2.2-003"]
def retryOffer (offer : List String) (errorCodecs : Option (List String)) (device : List String) :
    List String :=
  proactiveOffer offer (errorCodecs.getD device)

theorem all_device_codecs_without_list (o d : List String) (x : String) (h : x ∈ d) :
    x ∈ retryOffer o none d := by
  unfold retryOffer proactiveOffer
  by_cases hx : x ∈ o
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, by simpa using hx⟩)

/-! ## Annex L: 3GPP2 Packet Data Subsystem -/

/-- QoS negotiation may start before or after the session set-up request is delivered. -/
@[req "REQ-23228-L.4-001"]
inductive QosStart where
  | beforeSetup | afterSetup
  deriving DecidableEq, Repr

/-- The UE supports IPv4 only, or IPv4 and IPv6. -/
@[req "REQ-23228-L.5-001"]
def ipSupport (dualStack : Bool) : List Nat := if dualStack then [4, 6] else [4]

theorem ipv4_always (b : Bool) : 4 ∈ ipSupport b := by
  cases b <;> simp [ipSupport]

/-- The IMS credentials of a 3GPP2 UE: from ISIM, else from the IMC, else temporary ones derived
from the Mobile Station ID. -/
inductive ImsCredentials where
  | isim | imc | temporary (priv : PrivateId) (pub : PublicId)
  deriving DecidableEq, Repr

@[req "REQ-23228-L.6.1-001" "REQ-23228-L.6.1-002" "REQ-23228-L.6.1-003"
  "REQ-23228-L.6.1-004"]
def credentials3gpp2 (isim imcStored : Bool) (msid realm : String) : ImsCredentials :=
  if isim then .isim
  else if imcStored then .imc
  else .temporary { user := msid, realm } { scheme := .sip, value := msid ++ "@" ++ realm }

theorem temporary_from_msid (m r : String) :
    credentials3gpp2 false false m r = .temporary { user := m, realm := r }
      { scheme := .sip, value := m ++ "@" ++ r } := rfl

/-- The temporary identity is a SIP URI, never displayed or used publicly, only used in
registration procedures. -/
@[req "REQ-23228-L.6.1-005" "REQ-23228-L.6.1-006" "REQ-23228-L.6.1-007"
  "REQ-23228-L.6.1-009"]
def temporary3gpp2Use (use : String) : Bool := temporaryUsable use

/-- Implicitly registered identities carry sessions and may be used at later registrations. -/
@[req "REQ-23228-L.6.1-008"]
def sessionIdentity (implicit : List PublicId) : Option PublicId := implicit.head?

/-! ## Annex N: fixed broadband -/

/-- The fixed xDSL flows: the offer may have several media, the S-CSCF may add by operator policy
the reference location when the network provided none, from the user profile or the HSS; the
confirmation may carry the answer or a subset, new media need a new connection configuration,
and alerting is optional. -/
@[req "REQ-23228-N.1.1-001" "REQ-23228-N.1.1-004" "REQ-23228-N.1.1-005"
  "REQ-23228-N.1.1-007"]
def fixedOrigination (media : Sdp) (accept : String → Bool) (narrow : Option (String → Bool))
    (alerts : Bool) : Establishment :=
  { mo1 media .networkInitiated accept narrow with alerts }

theorem fixed_wellFormed (m : Sdp) (a : String → Bool) (n : Option (String → Bool)) (al : Bool) :
    (fixedOrigination m a n al).wellFormed = true := by
  simpa [fixedOrigination, Establishment.wellFormed] using mo1_wellFormed m .networkInitiated a n

@[req "REQ-23228-N.1.1-002" "REQ-23228-N.1.1-003"]
def referenceLocation (operatorPolicy : Bool) (networkProvided profile : Option String) :
    Option String :=
  networkProvided.or (if operatorPolicy then profile else none)

theorem network_location_kept (p : Bool) (l : String) (r : Option String) :
    referenceLocation p (some l) r = some l := rfl

@[req "REQ-23228-N.1.1-006"]
def newConfiguration (configured new : Sdp) : Sdp := new.filter fun m => !configured.contains m

theorem only_new_media_configured (c n : Sdp) : ∀ m ∈ newConfiguration c n, m ∉ c := by
  intro m hm
  simpa using (List.mem_filter.1 hm).2

/-- Fixed xDSL termination: one or several media, the confirmation may carry SDP equal to the offer
response or a subset, the UE may alert and wait, and the P-CSCF indicates that the reserved
resources are committed. -/
@[req "REQ-23228-N.2.1-001" "REQ-23228-N.2.1-002" "REQ-23228-N.2.1-003"
  "REQ-23228-N.2.1-004"]
def fixedTermination := fixedOrigination

@[req "REQ-23228-N.2.1-005" "REQ-23228-N.3-001"]
def commitResources (userAccepted : Bool) (location : Option GeographicalId) :
    List String × Option GeographicalId :=
  (if userAccepted then ["commit"] else [], location)

end FiveGLean.TS23228
