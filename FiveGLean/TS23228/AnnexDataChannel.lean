/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexSba
import FiveGLean.TS24229.Sip
import FiveGLean.TS26114.DataChannel

/-!
# TS 23.228: IMS Data Channel

The requirements grouped under clause Z.4 about the data channel: media instructions and media
function descriptions, DC capability negotiation and subscription, bootstrap and application data
channels, multiplexing and standalone DC sessions.

The stage 2 rules are tied to the SIP message model of TS 24.229 and to the data channel media
model of TS 26.114.
-/

namespace FiveGLean.TS23228.Dc

open FiveGLean.Spec
open FiveGLean.TS24229 (Msg hdr)
open FiveGLean.TS26114 (DcMedia featureTags muxRefused answerDc)

/-! ## Media instructions -/

/-- The kind of a media stream. -/
inductive MediaType where
  | audio | video | dataChannel
  deriving DecidableEq, Repr

/-- The media function description: how the MF handles and processes a stream. -/
structure MfDescription where
  remoteMdc2 : List String := []
  codecs : List String := []
  processing : String := ""
  deriving DecidableEq, Repr

/-- The data channel specification of an entry. -/
structure DcSpec where
  allocatedMdc2 : Option String := none
  remoteMdc2 : Option String := none
  deriving DecidableEq, Repr

/-- One entry of a media instruction set. -/
structure MediaEntry where
  mediaType : MediaType
  mediaId : Option String
  processing : String
  dc : Option DcSpec := none
  avatar : Option String := none
  augmentedReality : Option String := none
  mfInfo : Option String := none
  description : Option MfDescription := none
  deriving DecidableEq, Repr

/-- The media ID of an instruction is empty for new originating media, and for data channel
components demultiplexed from a multiplex that do not reuse its media ID. -/
@[req "REQ-23228-Z.4-019"]
def instructionMediaId (originatingNew demultiplexedNewId : Bool) (reused : String) :
    Option String :=
  if originatingNew || demultiplexedNewId then none else some reused

/-- The instruction for all media flows the consumer controls, triggered by a session event:
each flow has its processing, optionally an avatar, DC and AR specification, and media that needs
resources at the MF. -/
@[req "REQ-23228-Z.4-018" "REQ-23228-Z.4-020" "REQ-23228-Z.4-021"
  "REQ-23228-Z.4-022"]
def instructionSet (flows : List (String × String)) : List MediaEntry :=
  flows.map fun f => MediaEntry.mk .audio (some f.1) f.2 none none none none none

theorem one_entry_per_flow (l : List (String × String)) :
    (instructionSet l).length = l.length := List.length_map _

/-- The DC specification exists only for media type DC and carries the allocated MDC2 address
(for an offer to a DC AS) or the remote one. -/
@[req "REQ-23228-Z.4-023" "REQ-23228-Z.4-024" "REQ-23228-Z.4-025"]
def validEntry (e : MediaEntry) : Bool := e.dc.isNone || e.mediaType == .dataChannel

theorem audio_entry_has_no_dc (e : MediaEntry) (h : e.mediaType = .audio)
    (v : validEntry e = true) : e.dc = none := by
  unfold validEntry at v
  rw [h] at v
  cases hd : e.dc with
  | none => rfl
  | some d => simp [hd] at v

/-- For audio or video the MF description may carry remote MDC2 addresses, codecs and formats and
the processing specification. -/
@[req "REQ-23228-Z.4-026" "REQ-23228-Z.4-027" "REQ-23228-Z.4-028"
  "REQ-23228-Z.4-029"]
def avDescription (m : MediaType) (d : MfDescription) : Option MfDescription :=
  if m = .dataChannel then none else some d

@[req "REQ-23228-Z.4-030" "REQ-23228-Z.4-031"]
def describeStream (e : MediaEntry) (d : MfDescription) : MediaEntry :=
  { e with description := avDescription e.mediaType d, processing := d.processing }

theorem description_sets_processing (e : MediaEntry) (d : MfDescription) :
    (describeStream e d).processing = d.processing := rfl

/-- Created media resources get an identity used to update or delete them and their termination,
and the MF outputs (MDC points) are relayed to the DCSF by the consumer. -/
structure MediaResource where
  id : Nat
  mdcPoint : String
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-032" "REQ-23228-Z.4-033"]
def deleteResource (rs : List MediaResource) (id : Nat) : List MediaResource :=
  rs.filter (·.id != id)

theorem deleted_resource_gone (rs : List MediaResource) (i : Nat) :
    ∀ r ∈ deleteResource rs i, r.id ≠ i := by
  intro r h
  simpa using (List.mem_filter.1 h).2

@[req "REQ-23228-Z.4-034" "REQ-23228-Z.4-035"]
def relayToDcsf (rs : List MediaResource) : List String := rs.map (·.mdcPoint)

theorem every_point_relayed (rs : List MediaResource) (r : MediaResource) (h : r ∈ rs) :
    r.mdcPoint ∈ relayToDcsf rs := List.mem_map_of_mem h

/-- The MDC2 transports the MF supports. -/
@[req "REQ-23228-Z.4-088"]
def mdc2Transports : List String := ["UDP", "TCP", "SCTP"]

/-- The changes of a status, starting from the last one reported. -/
def statusChanges (last : Bool) : List Bool → List Bool
  | [] => []
  | b :: t => if b = last then statusChanges last t else b :: statusChanges b t

/-- The IMS AS may tell the DCSF the 3GPP PS Data Off status at session establishment, and then,
by implicit subscription, every change during the session. -/
@[req "REQ-23228-Z.4-017"]
def psDataOffNotifications (atEstablishment : Bool) (later : List Bool) : List Bool :=
  atEstablishment :: statusChanges atEstablishment later

theorem status_at_establishment_first (a : Bool) (l : List Bool) :
    (psDataOffNotifications a l).head? = some a := rfl

theorem unchanged_status_not_repeated (a : Bool) (n : Nat) :
    psDataOffNotifications a (List.replicate n a) = [a] := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [psDataOffNotifications, statusChanges, List.replicate_succ] using ih

/-- The MF may anchor the application data channel of a peer to peer scenario and forward its
traffic between the UEs. -/
@[req "REQ-23228-Z.4-077"]
def anchorAtMf (required : Bool) (traffic : List String) : List (String × String) :=
  if required then traffic.map fun t => ("MF", t) else traffic.map fun t => ("direct", t)

theorem forwards_all_traffic (r : Bool) (t : List String) :
    (anchorAtMf r t).map (·.2) = t := by
  cases r <;> simp [anchorAtMf, Function.comp_def]

/-! ## Subscription and capability -/

/-- Data channel subscription data: an extension of the MMTEL service profile in the HSS, with an
optional standalone part, and DCSF service data kept as repository data. -/
structure DcSubscription where
  dataChannel : Bool
  standalone : Option Bool := none
  dcsfData : List (String × String) := []
  deriving DecidableEq, Repr

/-- The IMS AS and S-CSCF authorize the DC service from the subscription at registration,
initiation and update. -/
@[req "REQ-23228-Z.4-079" "REQ-23228-Z.4-080" "REQ-23228-Z.4-081"]
def authorizedForDc (s : DcSubscription) : Bool := s.dataChannel

/-- The network's indications the UE received in the 200 OK to REGISTER, and its configuration. -/
structure UeDcState where
  configured : Bool
  networkSupportsDc : Bool
  networkSupportsMux : Bool
  supportsDc : Bool := true
  supportsMux : Bool := false
  deriving DecidableEq, Repr

/-- A later 200 OK to REGISTER may announce support once the network starts it. -/
@[req "REQ-23228-Z.4-090"]
def onFeatureCaps (u : UeDcState) (dc mux : Bool) : UeDcState :=
  { u with networkSupportsDc := u.networkSupportsDc || dc,
           networkSupportsMux := u.networkSupportsMux || mux }

theorem support_never_withdrawn (u : UeDcState) (a b : Bool)
    (h : u.networkSupportsDc = true) : (onFeatureCaps u a b).networkSupportsDc = true := by
  simp [onFeatureCaps, h]

/-- The UE may be configured when to set up a data channel, and does not try without network
support or against its configuration. -/
@[req "REQ-23228-Z.4-082" "REQ-23228-Z.4-083"]
def mayInitiateDc (u : UeDcState) : Bool := u.configured && u.networkSupportsDc && u.supportsDc

theorem no_dc_without_network (u : UeDcState) (h : u.networkSupportsDc = false) :
    mayInitiateDc u = false := by
  simp [mayInitiateDc, h]

/-- Without the S-CSCF indication the UE puts neither the DC feature tag nor DC media in an
INVITE or re-INVITE. -/
structure UeInvite where
  dcTag : Bool
  dcMedia : Bool
  muxTag : Bool
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-091" "REQ-23228-Z.4-130" "REQ-23228-Z.4-131"
  "REQ-23228-Z.4-132"]
def inviteFor (u : UeDcState) (wantDc : Bool) : UeInvite :=
  { dcTag := wantDc && mayInitiateDc u,
    dcMedia := wantDc && mayInitiateDc u,
    muxTag := u.supportsMux && u.networkSupportsMux && mayInitiateDc u }

/-- The media feature tags of TS 26.114 that the UE puts in the Contact of its REGISTER; it does
not announce multiplexing when the S-CSCF did not. -/
@[req "REQ-23228-Z.4-133"]
def contactTags (u : UeDcState) : List String :=
  if u.supportsDc then featureTags (u.supportsMux && u.networkSupportsMux) else []

theorem no_mux_tag_without_network (u : UeDcState) (h : u.networkSupportsMux = false) :
    "g.3gpp.dc-mux" ∉ contactTags u := by
  unfold contactTags
  split <;> simp [featureTags, h]

theorem unsupported_network_gets_no_dc (u : UeDcState) (h : u.networkSupportsDc = false)
    (w : Bool) : inviteFor u w = UeInvite.mk false false false := by
  cases w <;> simp [inviteFor, mayInitiateDc, h]

/-- A UE without DC subscription that asks for DC with an audio or video session gets the session
without it. -/
@[req "REQ-23228-Z.4-084" "REQ-23228-Z.4-092" "REQ-23228-Z.4-099"
  "REQ-23228-Z.4-124"]
def asHandleOffer (s : DcSubscription) (media : List MediaType) : List MediaType × Bool :=
  if authorizedForDc s then (media, media.contains .dataChannel)
  else (media.filter (· != .dataChannel), false)

theorem unsubscribed_dc_discarded (s : DcSubscription) (m : List MediaType)
    (h : s.dataChannel = false) :
    .dataChannel ∉ (asHandleOffer s m).1 ∧ (asHandleOffer s m).2 = false := by
  refine ⟨fun hm => ?_, by simp [asHandleOffer, authorizedForDc, h]⟩
  simp only [asHandleOffer, authorizedForDc, h, Bool.false_eq_true, ite_false] at hm
  exact absurd (List.mem_filter.1 hm).2 (by decide)

/-- The UE keeps the HTTP session state with the MF, and the DCSF has an application profile bound
to the binding information saying how application DCs are set up. -/
inductive DcPolicy where
  | peerToPeer | peerToApplication | peerToApplicationToPeer
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-085" "REQ-23228-Z.4-086" "REQ-23228-Z.4-087"]
def appDcPolicy (profiles : List (String × DcPolicy)) (binding : String) : Option DcPolicy :=
  profiles.lookup binding

/-- The IMS-AGW or TrGW anchoring DC media may act as DC Application Proxy. -/
@[req "REQ-23228-Z.4-089"]
def mayActAsDcProxy (anchorsDc operatorAllows : Bool) : Bool := anchorsDc && operatorAllows

/-! ## Session setup and notifications -/

/-- The responses carry the result of the operation and the negotiated MDC1 information; the DCSF
is notified, and the MF updated for the peer. -/
structure DcResponse where
  success : Bool
  mdc1 : Option String
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-093" "REQ-23228-Z.4-125" "REQ-23228-Z.4-094"]
def mediaResponse (ok : Bool) (mdc1 : String) : DcResponse :=
  if ok then DcResponse.mk true (some mdc1) else DcResponse.mk false none

theorem no_resources_on_failure (m : String) : (mediaResponse false m).mdc1 = none := rfl

/-- Bootstrap channels may exist with both the originating and the terminating MF, and are
established early when the SDP answer in the 200 OK to PRACK and UPDATE has what is needed. -/
@[req "REQ-23228-Z.4-098" "REQ-23228-Z.4-105" "REQ-23228-Z.4-097"
  "REQ-23228-Z.4-119"]
def bootstrapWith (originatingMf terminatingMf : Option String) : List String :=
  originatingMf.toList ++ terminatingMf.toList

theorem both_functions_used (a b : String) : bootstrapWith (some a) (some b) = [a, b] := rfl

/-- Either UE may select an application; the DCSF may decline a remote selection unless the peer
UE selected it first, and by local policy rejects the offered media. -/
structure AppRequest where
  initiatedRemotely : Bool
  app : String
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-095" "REQ-23228-Z.4-096" "REQ-23228-Z.4-101"
  "REQ-23228-Z.4-109"]
def dcsfAccepts (remoteAllowed : Bool) (selectedByPeer : String → Bool) (r : AppRequest) : Bool :=
  !r.initiatedRemotely || remoteAllowed || selectedByPeer r.app

theorem local_selection_accepted (p : String → Bool) (a : String) :
    dcsfAccepts false p (AppRequest.mk false a) = true := rfl

/-- The UE may need to download the application signalled in the offer before using its DC; the
instruction tells the MF to relay over MDC2. -/
@[req "REQ-23228-Z.4-100" "REQ-23228-Z.4-102" "REQ-23228-Z.4-108"]
def mustDownload (installed : List String) (offered : String) : Bool := !installed.contains offered

/-- The IMS AS may pick a new MF for an application DC, by configuration or the NRF. -/
@[req "REQ-23228-Z.4-103" "REQ-23228-Z.4-104" "REQ-23228-Z.4-106"
  "REQ-23228-Z.4-107"]
def mfForAdc (current : String) (configured nrf : Option String) : String :=
  (configured.or nrf).getD current

theorem current_mf_without_choice (c : String) : mfForAdc c none none = c := rfl

/-! ## Registration, profiles and release -/

/-- DCSF and MF register their profiles with the NRF before serving; the DCSF profile may list
IMPU ranges, the MF profile location and media capabilities. -/
inductive NfKind where
  | dcsf | mf
  deriving DecidableEq, Repr

structure DcProfile where
  kind : NfKind
  impuRanges : List String := []
  location : Option Nat := none
  capabilities : List String := []
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-110" "REQ-23228-Z.4-111" "REQ-23228-Z.4-112"
  "REQ-23228-Z.4-113"]
def mayServe (useNrf registered : Bool) : Bool := !useNrf || registered

theorem unregistered_not_served_with_nrf : mayServe true false = false := rfl

/-- The application list shows only subscribed and authorized applications. -/
@[req "REQ-23228-Z.4-114"]
def visibleApps (all subscribed authorized : List String) : List String :=
  all.filter fun a => subscribed.contains a && authorized.contains a

theorem only_authorized_visible (a s z : List String) (x : String)
    (h : x ∈ visibleApps a s z) : x ∈ s ∧ x ∈ z := by
  have := (List.mem_filter.1 h).2
  simpa using this

/-- The data channels of a session: bootstrap and application channels, some linked to audio or
video. -/
structure DcChannel where
  isBootstrap : Bool
  linkedToMedia : Bool := false
  deriving DecidableEq, Repr

/-- A bootstrap DC is ended with the session; an application DC with the call or by closing its
application, without effect on audio or video unless linked. -/
@[req "REQ-23228-Z.4-115" "REQ-23228-Z.4-116"]
def release (chs : List DcChannel) (closing : DcChannel) (callReleased : Bool) :
    List DcChannel :=
  if callReleased then [] else chs.filter (· != closing)

@[req "REQ-23228-Z.4-117"]
def affectsAudioVideo (c : DcChannel) : Bool := c.linkedToMedia

theorem call_release_ends_all (l : List DcChannel) (c : DcChannel) : release l c true = [] := rfl

/-- The QoS of data channel media is that of TS 26.114. -/
@[req "REQ-23228-Z.4-118"]
def dcQosSource : String := "TS 26.114"

/-- Initiation towards a terminating UE: bootstrap with the originating network, the other media
with the far side; an application DC may follow, also for MTSI interworking. -/
inductive DcInitiation where
  | bootstrap | application | interworkByUe | interworkByDcAs
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-120" "REQ-23228-Z.4-121" "REQ-23228-Z.4-122"
  "REQ-23228-Z.4-123"]
def nextInitiation (bootstrapUp appWanted peerHasDc initiatedByPeerWithoutDc : Bool) :
    Option DcInitiation :=
  if !bootstrapUp then some .bootstrap
  else if appWanted then
    if peerHasDc then some .application else some .interworkByUe
  else if initiatedByPeerWithoutDc then some .interworkByDcAs
  else none

theorem bootstrap_comes_first (a b c : Bool) :
    nextInitiation false a b c = some .bootstrap := rfl

/-- The identities of the two UEs may be SIP or tel URIs. -/
@[req "REQ-23228-Z.4-126" "REQ-23228-Z.4-127"]
def validUeInfo (uri : String) : Bool := uri.startsWith "sip:" || uri.startsWith "tel:"

/-! ## Multiplexing -/

/-- Data channel streams may share one SDP m line and SCTP association when both sides
support it. -/
@[req "REQ-23228-Z.4-128" "REQ-23228-Z.4-129"]
def mLines (multiplex : Bool) (streams : List String) : Nat :=
  if multiplex && !streams.isEmpty then 1 else streams.length

theorem multiplexing_saves_lines (s : List String) : mLines true s ≤ mLines false s := by
  cases s <;> simp [mLines]

/-- The originating DCSF learns whether the far network multiplexes from configuration or a zero
port in the answer. -/
@[req "REQ-23228-Z.4-134"]
def farSupportsMux (configured : Option Bool) (answerPort : Nat) : Bool :=
  configured.getD (answerPort != 0)

/-- Stage 2 and TS 26.114 agree: the answer of an answerer that refuses the multiplexing of an
offer is read by the originating side as no multiplexing support. -/
theorem refused_mux_detected (app boot : Bool) (accept : Nat → Bool) (m : DcMedia)
    (h : muxRefused app boot m = true) :
    farSupportsMux none (answerDc app boot accept m).port = false := by
  simp [farSupportsMux, answerDc, h]

/-- On a 488 to a standalone DC session the DCSF may demultiplex everything and retry. -/
inductive MuxFailure where
  | rejectedMedia | rejectedSession
  deriving DecidableEq, Repr

inductive MuxAction where
  | reportMediaFailure | reportSessionFailure | retryDemultiplexed
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-135" "REQ-23228-Z.4-136" "REQ-23228-Z.4-137"
  "REQ-23228-Z.4-138"]
def onMuxRejection (operatorAllowsRetry : Bool) : MuxFailure → List MuxAction
  | .rejectedMedia => [.reportMediaFailure]
  | .rejectedSession =>
    .reportSessionFailure :: (if operatorAllowsRetry then [.retryDemultiplexed] else [])

theorem failure_reported_first (b : Bool) (f : MuxFailure) :
    (onMuxRejection b f).head? = some
      (match f with
        | .rejectedMedia => .reportMediaFailure
        | .rejectedSession => .reportSessionFailure) := by
  cases f <;> rfl

/-! ## Standalone data channel sessions -/

/-- The media of a session with data channels. -/
structure DcSession where
  mmtel : List MediaType
  appChannelAnchoredByMf : Bool
  bootstrap : Bool
  deriving DecidableEq, Repr

/-- A standalone DC session has no MMTel media; adding or removing audio or video turns it into an
IMS DC session or back, and application DCs may be anchored in the MF. -/
def isStandalone (s : DcSession) : Bool := s.mmtel.isEmpty

@[req "REQ-23228-Z.4-139" "REQ-23228-Z.4-141" "REQ-23228-Z.4-158"
  "REQ-23228-Z.4-140"]
def addMmtel (s : DcSession) (m : MediaType) : DcSession := { s with mmtel := s.mmtel ++ [m] }

theorem adding_media_ends_standalone (s : DcSession) (m : MediaType) :
    isStandalone (addMmtel s m) = false := by
  simp [isStandalone, addMmtel]

@[req "REQ-23228-Z.4-159"]
def removeAllMmtel (s : DcSession) : DcSession := { s with mmtel := [] }

theorem removal_makes_standalone (s : DcSession) : isStandalone (removeAllMmtel s) = true := rfl

/-- Standalone subscription information is extra transparent data; without it the AS rejects a
standalone establishment, by the originating or the other UE. -/
@[req "REQ-23228-Z.4-142" "REQ-23228-Z.4-143" "REQ-23228-Z.4-149"
  "REQ-23228-Z.4-160"]
def standaloneAllowed (s : DcSubscription) (s' : DcSession) : Bool :=
  !isStandalone s' || s.standalone.getD true

theorem unprovisioned_standalone_rejected (s : DcSubscription) (d : DcSession)
    (h : s.standalone = some false) (hd : isStandalone d = true) :
    standaloneAllowed s d = false := by
  simp [standaloneAllowed, h, hd]

/-- The session ends by session timer expiry or a BYE. -/
inductive ReleaseTrigger where
  | sessionTimer | bye
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-144"]
def releases : ReleaseTrigger → Bool := fun _ => true

/-- Without the application, the originator sets up standalone bootstrap DCs towards the peer and
adds application DCs after download; the terminating UE alerts the user and accepts only once
it has it. -/
@[req "REQ-23228-Z.4-145" "REQ-23228-Z.4-146" "REQ-23228-Z.4-147"
  "REQ-23228-Z.4-150"]
def terminatingAccepts (downloaded : Bool) : Bool := downloaded

@[req "REQ-23228-Z.4-151" "REQ-23228-Z.4-152" "REQ-23228-Z.4-156"
  "REQ-23228-Z.4-154"]
def originatingSetup (hasApp : Bool) : List DcInitiation :=
  if hasApp then [.bootstrap, .application] else [.bootstrap]

theorem combined_setup_needs_app : originatingSetup false = [.bootstrap] := rfl

/-- P-Early-Media: the P-CSCF indicates support in the initial INVITE if not there, and the AS may
allow early media in the response to the UPDATE. -/
@[req "REQ-23228-Z.4-148" "REQ-23228-Z.4-153" "REQ-23228-Z.4-155"
  "REQ-23228-Z.4-157"]
def addEarlyMedia (m : Msg) : Msg :=
  if m.has "P-Early-Media" then m else m.add [hdr "P-Early-Media" "supported"]

theorem early_media_present (m : Msg) : (addEarlyMedia m).has "P-Early-Media" = true := by
  unfold addEarlyMedia
  split
  · assumption
  · simp [Msg.has, Msg.add, hdr]

theorem early_media_added_once (m : Msg) : addEarlyMedia (addEarlyMedia m) = addEarlyMedia m := by
  have h := early_media_present m
  generalize addEarlyMedia m = x at h ⊢
  simp [addEarlyMedia, h]

/-! ## Initiator indication and normal fallback -/

/-- DC media negotiation may complete through provisional responses, PRACK, 200 OK and ACK. -/
@[req "REQ-23228-Z.4-271"]
def negotiationMessages : List String :=
  ["18X", "PRACK", "200 OK (PRACK)", "200 OK (INVITE)", "ACK"]

/-- Without notification of the DCSF, or when DC is not allowed, the AS removes the DC media and
continues with a normal MMTel session. -/
@[req "REQ-23228-Z.4-272"]
def proceedWithoutDc (notify allowed : Bool) (media : List MediaType) : List MediaType :=
  if notify && allowed then media else media.filter (· != .dataChannel)

theorem dc_removed_when_not_allowed (n : Bool) (m : List MediaType) :
    .dataChannel ∉ proceedWithoutDc n false m := by
  intro h
  simp only [proceedWithoutDc, Bool.and_false, Bool.false_eq_true, ite_false] at h
  exact absurd (List.mem_filter.1 h).2 (by decide)

/-- An authorized IMS session management request may tell the UEs who initiated the data
channel. -/
@[req "REQ-23228-Z.4-223"]
def initiatorIndication (authorized include_ : Bool) (initiator : String) : Option String :=
  if authorized && include_ then some initiator else none

theorem unauthorized_has_no_indication (i : Bool) (x : String) :
    initiatorIndication false i x = none := rfl

end FiveGLean.TS23228.Dc
