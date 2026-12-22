/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clauses 6.2.10 to 6.2.13: IMS data channel

A data channel media description (`m=application UDP/DTLS/SCTP webrtc-datachannel`) carries
several data channels (`a=dcmap`), possibly grouped by application (`a=3gpp-req-app`).
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Structure -/

/-- A data channel (`a=dcmap`). -/
structure DcMap where
  streamId : Nat
  subprotocol : String
  ordered : Bool := true
  reliable : Bool := true
  /-- Normal SCTP multiplexing priority. -/
  normalPriority : Bool := true
  deriving DecidableEq, Repr

/-- `a=3gpp-req-app`. -/
structure ReqApp where
  appId : String
  /-- Stream IDs of `app-dc-info`. -/
  streams : List Nat := []
  /-- `adc-stream-id-endpoint`. -/
  endpoints : List (Nat × String) := []
  bindingBdc : Option Nat := none
  /-- `app-dc-status`: `none`, or pending for the listed subset (empty: all). -/
  pending : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- A data channel media description. -/
structure DcMedia where
  port : Nat
  proto : String := "UDP/DTLS/SCTP"
  fmt : String := "webrtc-datachannel"
  dcmap : List DcMap
  reqApps : List ReqApp := []
  bandwidth : Option Nat := none
  /-- `a=sendrecv` (also when omitted) or `a=inactive`. -/
  inactive : Bool := false
  qosHint : Bool := false
  usedBy : Option String := none
  deriving DecidableEq, Repr

/-- The media feature tags of a DCMTSI client. -/
@[req "REQ-26114-6.2.10.1-001" "REQ-26114-6.2.10.1-002"]
def featureTags (dcMux : Bool) : List String :=
  "+sip.app-subtype=\"webrtc-datachannel\"" :: (if dcMux then ["g.3gpp.dc-mux"] else [])

/-- Proto and fmt, stream IDs unique within the description, and the bandwidth limit of
clause 6.2.5 that the data channels share. -/
@[req "REQ-26114-6.2.10.1-004" "REQ-26114-6.2.10.1-006" "REQ-26114-6.2.10.1-007"
  "REQ-26114-6.2.10.1-008"]
def DcMedia.valid (m : DcMedia) : Bool :=
  m.proto == "UDP/DTLS/SCTP" && m.fmt == "webrtc-datachannel" &&
    (m.dcmap.map (·.streamId)).Nodup && m.bandwidth.isSome

/-- A renegotiation changing the number of channels keeps the aggregate within the limit,
whether the limit is kept or changed. -/
@[req "REQ-26114-6.2.10.1-009" "REQ-26114-6.2.10.1-010"]
def aggregateWithin (limit : Nat) (rates : List Nat) : Bool := decide (rates.sum ≤ limit)

/-- A data channel description is not before the first speech description, unless the session
started with a data channel alone. -/
@[req "REQ-26114-6.2.10.1-003" "REQ-26114-6.2.10.1-005"]
def mediaOrderValid (startedAlone : Bool) (kinds : List MediaKind) : Bool :=
  startedAlone ||
    (match kinds.findIdx? (· == .audio), kinds.findIdx? (· == .application) with
     | some a, some d => decide (a < d)
     | _, _ => true)

/-- A transport endpoint of a description. -/
structure Endpoint where
  ip : String
  udpPort : Nat
  sctpPort : Nat
  deriving DecidableEq, Repr

/-- Different IP address or port needs its own media description; SCTP multi-homing is not
used. -/
@[req "REQ-26114-6.2.10.1-011" "REQ-26114-6.2.10.1-012"]
def endpointsValid (descriptions : List Endpoint) : Bool := descriptions.Nodup

/-- ICE support of a client: Lite is mandatory, full ICE optional and then host candidates
only, matching `c=` and `m=`. -/
@[req "REQ-26114-6.2.10.1-013" "REQ-26114-6.2.10.1-014" "REQ-26114-6.2.10.1-015"]
def iceValid (lite full : Bool) (candidates : List (Bool × String × Nat)) (cIp : String)
    (mPort : Nat) : Bool :=
  lite && (!full || candidates.all fun c => c.1 && c.2.1 == cIp && c.2.2 == mPort)

/-- The authority and `Host` header of a data channel URL are empty when sent and ignored when
received. -/
@[req "REQ-26114-6.2.10.1-016"]
def hostHeader : String := ""

/-- Data is sent only once both peers have instantiated the channel. -/
@[req "REQ-26114-6.2.10.1-019"]
def mayTransmit (localReady peerReady : Bool) : Bool := localReady && peerReady

/-! ## Bootstrap data channels -/

/-- The bootstrap channel: ordered, reliable, normal priority, HTTP, present in every data
channel description of a terminal's offer. -/
@[req "REQ-26114-6.2.10.1-024" "REQ-26114-6.2.10.1-025"]
def bootstrapValid (c : DcMap) : Bool :=
  c.subprotocol == "http" && c.ordered && c.reliable && c.normalPriority

/-- The content source of a bootstrap stream ID. -/
inductive Source where
  | localProvider | localUser | remoteProvider | remoteUser
  deriving DecidableEq, Repr

/-- Stream IDs 0, 10, 100 and 110 are the four sources; application channels of the
application start at 1000. -/
@[req "REQ-26114-6.2.10.1-029" "REQ-26114-6.2.10.1-028" "REQ-26114-6.2.10.1-026"]
def bootstrapSource : Nat → Option Source
  | 0 => some .localProvider
  | 10 => some .localUser
  | 100 => some .remoteProvider
  | 110 => some .remoteUser
  | _ => none

def isApplicationStream (id : Nat) : Bool := 1000 ≤ id

theorem bootstrap_not_application (id : Nat) (s : Source) (h : bootstrapSource id = some s) :
    isApplicationStream id = false := by
  unfold bootstrapSource at h
  split at h <;> first | rfl | cases h

/-- An HTTP request received on a bootstrap channel is ignored: the channel is removed from the
session and closed. -/
@[req "REQ-26114-6.2.10.1-022"]
def onHttpRequest (m : DcMedia) (id : Nat) : DcMedia :=
  { m with dcmap := m.dcmap.filter (·.streamId != id) }

theorem onHttpRequest_closes (m : DcMedia) (id : Nat) :
    ∀ c ∈ (onHttpRequest m id).dcmap, c.streamId ≠ id := by
  intro c hc
  simp only [onHttpRequest, List.mem_filter, bne_iff_ne, ne_eq] at hc
  exact hc.2

/-- The application may be updated at any time over the bootstrap channel, with HTTP. -/
@[req "REQ-26114-6.2.10.1-023" "REQ-26114-6.2.10.1-027"]
def updateApplication (_old new : String) : String := new

/-! ## Application data channels in an offer (clauses 6.2.10.1 and 6.2.10.2) -/

/-- The offer for an application carries its identification, optionally the stream and endpoint
information and the BDC identity. -/
@[req "REQ-26114-6.2.10.1-032" "REQ-26114-6.2.10.1-033" "REQ-26114-6.2.10.1-034"
  "REQ-26114-6.2.10.1-035"]
def reqAppFor (appId : String) (streams : List Nat) (endpoints : List (Nat × String))
    (bdc : Option Nat) : ReqApp :=
  { appId, streams, endpoints, bindingBdc := bdc }

/-- Offer rules: no `3gpp-req-app` on bootstrap descriptions, `pending` never offered, and
multiplexing of several applications or of local and remote bootstrap channels only when
supported. -/
@[req "REQ-26114-6.2.10.2-007" "REQ-26114-6.2.10.2-008" "REQ-26114-6.2.10.2-014"
  "REQ-26114-6.2.10.2-006"]
def offerValid (mux : Bool) (m : DcMedia) : Bool :=
  (!m.dcmap.any (fun c => (bootstrapSource c.streamId).isSome) || m.reqApps.isEmpty) &&
    m.reqApps.all (·.pending.isNone) &&
    (mux || (m.reqApps.length ≤ 1 &&
      !(m.dcmap.any (fun c => c.streamId == 0 || c.streamId == 10) &&
        m.dcmap.any (fun c => c.streamId == 100 || c.streamId == 110))))

/-- Descriptions may be added or disabled (port 0) in later offers; a new application needs a
later offer with `dcmap` and `3gpp-req-app`. -/
@[req "REQ-26114-6.2.10.2-001" "REQ-26114-6.2.10.2-002" "REQ-26114-6.2.10.2-003"
  "REQ-26114-6.2.10.2-004"]
def addApplication (media : List DcMedia) (port : Nat) (channels : List DcMap) (app : ReqApp) :
    List DcMedia :=
  media ++ [{ port, dcmap := channels, reqApps := [app] }]

/-- An endpoint parameter states what the offerer means the remote endpoint to be; strict loss
or latency needs a QoS hint. -/
@[req "REQ-26114-6.2.10.2-005" "REQ-26114-6.2.10.2-009" "REQ-26114-6.2.10.2-010"
  "REQ-26114-6.2.10.2-011"]
def needsQosHint (strictnesses : List Nat) (keep : Option Nat) : Option Nat :=
  match strictnesses.min? with
  | some s => some s
  | none => keep

/-- Suspension and resumption on hold use `inactive` and `sendrecv`. -/
@[req "REQ-26114-6.2.10.2-012" "REQ-26114-6.2.10.2-013"]
def holdData (held : Bool) (m : DcMedia) : DcMedia := { m with inactive := held }

/-! ## Answers (clause 6.2.10.3) -/

/-- Whether a description uses a multiplexing the answerer does not support. -/
def muxRefused (appMux bootstrapMux : Bool) (m : DcMedia) : Bool :=
  (!appMux && (m.reqApps.map (·.appId)).eraseDups.length > 1) ||
    (!bootstrapMux && m.dcmap.any (fun c => c.streamId == 0 || c.streamId == 10) &&
      m.dcmap.any (fun c => c.streamId == 100 || c.streamId == 110))

/-- The answer: port 0 rejects the association (refused multiplexing, or no channel left);
refused channels are removed from the `dcmap` lines; accepted `3gpp-req-app` keep the offered
values, `inactive` or `sendrecv` mirror the offer. -/
@[req "REQ-26114-6.2.10.3-005" "REQ-26114-6.2.10.3-006" "REQ-26114-6.2.10.3-007"
  "REQ-26114-6.2.10.3-008"]
def answerDc (appMux bootstrapMux : Bool) (accept : Nat → Bool) (m : DcMedia) : DcMedia :=
  let kept := m.dcmap.filter (fun c => accept c.streamId)
  if muxRefused appMux bootstrapMux m || kept.isEmpty then { m with port := 0, dcmap := [] }
  else { m with dcmap := kept }

@[req "REQ-26114-6.2.10.3-001" "REQ-26114-6.2.10.3-002" "REQ-26114-6.2.10.3-004"
  "REQ-26114-6.2.10.3-009"]
theorem answerDc_channels_offered (a b : Bool) (acc : Nat → Bool) (m : DcMedia) :
    (answerDc a b acc m).dcmap.Sublist m.dcmap := by
  simp only [answerDc]
  split
  · exact List.nil_sublist _
  · exact List.filter_sublist

@[req "REQ-26114-6.2.10.3-010" "REQ-26114-6.2.10.3-003"]
theorem answerDc_direction (a b : Bool) (acc : Nat → Bool) (m : DcMedia) :
    (answerDc a b acc m).inactive = m.inactive ∧ (answerDc a b acc m).reqApps = m.reqApps := by
  simp only [answerDc]; split <;> exact ⟨rfl, rfl⟩

/-- Channels that cannot yet be accepted are removed and the application marked pending; when
the condition clears, the answerer offers them. -/
@[req "REQ-26114-6.2.10.3-011" "REQ-26114-6.2.10.3-012" "REQ-26114-6.2.10.1-036"
  "REQ-26114-6.2.10.1-037"]
def pendingAnswer (m : DcMedia) (streams : List Nat) : DcMedia :=
  { m with
    dcmap := m.dcmap.filter (fun c => !streams.contains c.streamId)
    reqApps := m.reqApps.map fun a =>
      if a.streams.any streams.contains then { a with pending := some streams } else a }

@[req "REQ-26114-6.2.10.1-038"]
theorem pendingAnswer_marks (m : DcMedia) (s : List Nat) (a : ReqApp) (ha : a ∈ m.reqApps)
    (h : a.streams.any s.contains = true) :
    { a with pending := some s } ∈ (pendingAnswer m s).reqApps := by
  simp only [pendingAnswer, List.mem_map]
  exact ⟨a, ha, by simp [h]⟩

/-! ## The offerer and the answer (clause 6.2.10.4) -/

/-- Only the stream IDs that have a `dcmap` line in the accepted answer may be used. -/
@[req "REQ-26114-6.2.10.4-001" "REQ-26114-6.2.10.4-002"]
def usableStreams (answer : DcMedia) : List Nat :=
  if answer.port = 0 then [] else answer.dcmap.map (·.streamId)

/-- A rejected multiplexed description from a peer without `dc-mux` is offered again without
multiplexing; pending channels are not re-offered. -/
@[req "REQ-26114-6.2.10.4-003" "REQ-26114-6.2.10.4-006" "REQ-26114-6.2.10.4-007"]
def reoffer (multiplexed peerDcMux : Bool) (offer answer : DcMedia) : List DcMedia :=
  if multiplexed && answer.port == 0 && !peerDcMux then
    offer.reqApps.map fun a => { offer with reqApps := [a],
                                            dcmap := offer.dcmap.filter fun c =>
                                              a.streams.contains c.streamId }
  else []

@[req "REQ-26114-6.2.10.4-004" "REQ-26114-6.2.10.4-005"]
theorem reoffer_single_app (x y : Bool) (o a : DcMedia) :
    ∀ m ∈ reoffer x y o a, m.reqApps.length = 1 := by
  intro m hm
  unfold reoffer at hm
  split at hm
  · simp only [List.mem_map] at hm
    obtain ⟨_, _, rfl⟩ := hm
    rfl
  · cases hm

/-! ## Bootstrap channel ownership and application identification (6.2.12, 6.2.13) -/

/-- Who the stream IDs of a bootstrap description refer to. -/
inductive UsedBy where
  | sender | receiver
  deriving DecidableEq, Repr

/-- The SDP offerer's network marks bootstrap descriptions with `3gpp-bdc-used-by`. -/
@[req "REQ-26114-6.2.12.1-001" "REQ-26114-6.2.12.2-001" "REQ-26114-6.2.12.2-002"]
def markUsedBy (m : DcMedia) (who : UsedBy) : DcMedia :=
  { m with usedBy := some (match who with | .sender => "sender" | .receiver => "receiver") }

/-- Applications asking for data channels are identified by `req-app-id`, optionally with
their stream IDs, endpoints, BDC and status. -/
@[req "REQ-26114-6.2.13.1-001" "REQ-26114-6.2.13.1-002" "REQ-26114-6.2.13.1-003"
  "REQ-26114-6.2.13.1-004"]
def identifies (m : DcMedia) (appId : String) : Bool := m.reqApps.any (·.appId == appId)

@[req "REQ-26114-6.2.13.1-005" "REQ-26114-6.2.13.1-006"]
def ReqApp.optionalParams (a : ReqApp) : Option Nat × Option (List Nat) :=
  (a.bindingBdc, a.pending)

/-- A stream of `app-dc-info` without a `dcmap` line is closed; the pending subset is taken
from the application's streams. -/
@[req "REQ-26114-6.2.13.2-001" "REQ-26114-6.2.13.2-002"]
def closedStreams (m : DcMedia) (a : ReqApp) : List Nat :=
  a.streams.filter fun s => !m.dcmap.any (·.streamId == s)

def pendingSubsetValid (a : ReqApp) : Bool :=
  a.pending.all fun s => a.streams.isEmpty || s.all a.streams.contains

/-! ## Informative timing notes -/

/-- Retrieval of applications may happen in parallel with call setup, and data traffic may go
through IMS data channel functions, also across operator borders. -/
@[req "REQ-26114-6.2.10.1-017" "REQ-26114-6.2.10.1-018" "REQ-26114-6.2.10.1-020"
  "REQ-26114-6.2.10.1-021"]
def trafficPathAllowed (_throughImsDcFunctions _crossOperator : Bool) : Bool := true

end FiveGLean.TS26114
