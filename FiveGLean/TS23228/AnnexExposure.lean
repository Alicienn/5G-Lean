/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexDataChannel

/-!
# TS 23.228: avatar communication, IMS event exposure, satellite media, caller data and NEF
data channel management

The remaining requirements grouped under clause Z.4.
-/

namespace FiveGLean.TS23228.Exposure

open FiveGLean.Spec

/-! ## Avatar communication -/

/-- Where the avatar media is rendered: by the sending UE, the receiving UE or the network. -/
inductive RenderingMode where
  | sendingUe | receivingUe | networkMf | networkDcAs
  deriving DecidableEq, Repr

/-- The BAR and the DC AS, inside or outside the operator trust domain, and the URLs of DC AS per
application type, configured or stored in the HSS. -/
structure AvatarDeployment where
  barTrusted : Bool
  dcAsUrls : List (String × String)
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-161" "REQ-23228-Z.4-162" "REQ-23228-Z.4-163"
  "REQ-23228-Z.4-164"]
def dcAsUrl (d : AvatarDeployment) (app : String) : Option String := d.dcAsUrls.lookup app

/-- The representation goes to the local or remote UE by mode over an application DC; who renders
and who makes the animation data follows the rendering mode. -/
@[req "REQ-23228-Z.4-165" "REQ-23228-Z.4-166" "REQ-23228-Z.4-167"]
def renderedBy : RenderingMode → String
  | .sendingUe => "sending UE"
  | .receivingUe => "receiving UE"
  | .networkMf => "MF"
  | .networkDcAs => "DC AS"

theorem network_modes_render_in_network (m : RenderingMode)
    (h : m = .networkMf ∨ m = .networkDcAs) : renderedBy m = "MF" ∨ renderedBy m = "DC AS" := by
  rcases h with h | h <;> simp [h, renderedBy]

/-- The BAR provides avatar ID lists and representations to the DC AS, which may pass the list on
to the DCSF, and may answer directly to the MF after URL redirection. -/
inductive AvatarSource where
  | barDirect | viaDcAs
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-168" "REQ-23228-Z.4-169" "REQ-23228-Z.4-170"
  "REQ-23228-Z.4-171"]
def mfFetchSource (redirected : Bool) : AvatarSource :=
  if redirected then .barDirect else .viaDcAs

theorem redirection_goes_to_bar : mfFetchSource true = .barDirect := rfl

/-- The MF may get the representation indirectly, process and transcode it (ASR, TTS), and the DC
AS gives the download URL to the DCSF or fetches the representation itself. -/
@[req "REQ-23228-Z.4-172" "REQ-23228-Z.4-173" "REQ-23228-Z.4-174"
  "REQ-23228-Z.4-175"]
def dcAsDelivers (redirect : Bool) (url : String) : String × AvatarSource :=
  (url, mfFetchSource redirect)

/-- Sending centric: the owner downloads its representation if it lacks it; receiving centric: it
sends the avatar ID to the peer; the ID list carries the URL, and the DC AS may authorize the
download. -/
structure AvatarId where
  id : String
  url : Option String
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-176" "REQ-23228-Z.4-177" "REQ-23228-Z.4-178"
  "REQ-23228-Z.4-180"]
def ownerAction (mode : RenderingMode) (local_ : Bool) (a : AvatarId) : Option (String × String) :=
  match mode with
  | .sendingUe => if local_ then none else a.url.map fun u => ("download", u)
  | .receivingUe => some ("send id", a.id)
  | _ => none

theorem local_avatar_not_downloaded (a : AvatarId) : ownerAction .sendingUe true a = none := rfl

@[req "REQ-23228-Z.4-179" "REQ-23228-Z.4-181"]
def mayDownload (indirect : Bool) (negotiated : List String) (ue avatar : String) : Bool :=
  !indirect || negotiated.contains (ue ++ "/" ++ avatar)

/-- Metadata such as facial expression may travel over the application DC or the RTP channel; the
MF renders 3D avatars and not 2D ones; the original video may stop once avatars flow. -/
inductive AvatarDimension where
  | twoD | threeD
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-182" "REQ-23228-Z.4-184" "REQ-23228-Z.4-185"
  "REQ-23228-Z.4-186"]
def mfProcessing : AvatarDimension → List String
  | .twoD => ["animation"]
  | .threeD => ["animation", "rendering"]

theorem two_d_not_rendered : "rendering" ∉ mfProcessing .twoD := by decide

@[req "REQ-23228-Z.4-183"]
def dcsfInstruction (m : RenderingMode) : Option (RenderingMode × String) :=
  if m = .networkMf ∨ m = .networkDcAs then some (m, "application data channel") else none

/-! ## IMS event exposure and AS registration -/

/-- An IMS AS instance registered in the HSS for a set of public identities. -/
structure AsRegistry where
  entries : List (String × String)
  deriving DecidableEq, Repr

/-- On registration the AS registers itself in HSS, which allocates it to the identity and all
identities of its Implicit Registration Set. -/
@[req "REQ-23228-Z.4-190" "REQ-23228-Z.4-191" "REQ-23228-Z.4-197"]
def allocateAs (r : AsRegistry) (instanceId : String) (identity : String)
    (implicitSet : List String) : AsRegistry :=
  { entries := r.entries ++ (identity :: implicitSet).map fun i => (i, instanceId) }

theorem whole_set_allocated (r : AsRegistry) (a i : String) (s : List String) (x : String)
    (h : x ∈ i :: s) : (x, a) ∈ (allocateAs r a i s).entries :=
  List.mem_append_right _ (List.mem_map.2 ⟨x, h, rfl⟩)

/-- The NEF knows the AS instances by configuration or NRF, and the serving HSS by configuration
or discovery. -/
@[req "REQ-23228-Z.4-187" "REQ-23228-Z.4-188" "REQ-23228-Z.4-217"]
def nefResolve (configured discovered : Option String) : Option String := configured.or discovered

/-- A subscription to IMS events: one subscriber or a list, event reporting information and an
optional filter. -/
structure EventRequest where
  subscribers : List String
  reporting : Option String
  filter : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-189" "REQ-23228-Z.4-194" "REQ-23228-Z.4-195"
  "REQ-23228-Z.4-198"]
def acceptEvent (r : EventRequest) : Bool := !r.subscribers.isEmpty && r.reporting.isSome

theorem needs_reporting (r : EventRequest) (h : r.reporting = none) : acceptEvent r = false := by
  simp [acceptEvent, h]

/-- A DC media notification carries the application binding information and the endpoint of the
application DC. -/
structure AdcInfo where
  binding : String
  remote : Bool
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-196"]
def adcInfo (mediaIsAdc : Bool) (binding : String) (remote : Bool) : Option AdcInfo :=
  if mediaIsAdc then some (AdcInfo.mk binding remote) else none

/-! ## Satellite access -/

/-- An IMS-AGW may sit on the satellite that hosts the gNB and UPF; P-CSCF selects it for the UE
served there, with the satellite learnt from the PCF. -/
structure Agw where
  name : String
  satellite : Option String
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-199" "REQ-23228-Z.4-200" "REQ-23228-Z.4-201"]
def selectSatelliteAgw (servingSatellite : Option String) (agws : List Agw) : Option Agw :=
  match servingSatellite with
  | none => agws.find? fun a => a.satellite.isNone
  | some s => agws.find? fun a => a.satellite == some s

theorem agw_on_serving_satellite (s : String) (l : List Agw) (a : Agw)
    (h : selectSatelliteAgw (some s) l = some a) : a.satellite = some s := by
  unfold selectSatelliteAgw at h
  simpa using List.find?_some (p := fun x : Agw => x.satellite == some s) h

/-- To make the SMF insert a UL CL and local PSA, the P-CSCF sends the PCF the flow with the
AGW address, the DNAI and optional N6 routing. -/
structure TrafficInfluence where
  flowAddress : String
  dnai : String
  n6Routing : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-202" "REQ-23228-Z.4-203" "REQ-23228-Z.4-204"]
def trafficInfluence (agwAddress dnai : String) (n6 : Option String) : TrafficInfluence :=
  TrafficInfluence.mk agwAddress dnai n6

/-- The P-CSCF acknowledges an early notification to say whether the user plane change should be
performed; the notification may name the DNAI of the target satellite. -/
structure PathNotification where
  targetDnai : Option String
  early : Bool
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-205" "REQ-23228-Z.4-206" "REQ-23228-Z.4-207"]
def acknowledgePathChange (keepOptimized : Bool) (n : PathNotification) : Option Bool :=
  if n.early then some (keepOptimized && n.targetDnai.isSome) else none

/-- Relocation needs subscription to user plane path events, with early and late notifications and
acknowledgement of the early ones; the answer gets the new AGW addresses and is confirmed by
the UE. -/
@[req "REQ-23228-Z.4-273" "REQ-23228-Z.4-274"]
def pathSubscriptions : List String :=
  ["early notification", "late notification", "acknowledgement of early notification"]

@[req "REQ-23228-Z.4-275" "REQ-23228-Z.4-276"]
def relocatedAnswer (agwAddress : String) (answer : String × String) : String × String :=
  (agwAddress, answer.2)

/-- Early media may be played by the MRF at the instruction of the AS, and UE A may then play a
local ring tone once it stops. -/
@[req "REQ-23228-Z.4-208" "REQ-23228-Z.4-209"]
def ringTone (earlyMediaStopped allowsLocal : Bool) : Bool := earlyMediaStopped && allowsLocal

/-! ## Rich call data -/

/-- What the HSS stores for a public or wildcarded identity: one server address or URL, or a few
RCD properties in the format of RFC 9796, in its repository data. -/
inductive RcdEntry where
  | serverAddress (address : String)
  | url (u : String)
  | properties (name company title email : String)
  deriving DecidableEq, Repr

structure RcdStore where
  entries : List (String × RcdEntry)
  deriving DecidableEq, Repr

/-- The RCD server, operated by the IMS operator or a third party, or the HSS keeps third party
identity information; one address or URL per identity. -/
@[req "REQ-23228-Z.4-210" "REQ-23228-Z.4-211" "REQ-23228-Z.4-212"
  "REQ-23228-Z.4-213"]
def provision (s : RcdStore) (impu : String) (e : RcdEntry) : RcdStore :=
  { entries := (impu, e) :: s.entries.filter (·.1 != impu) }

/-- A provisioning request of an AF carries RCD properties for one identity. -/
@[req "REQ-23228-Z.4-216" "REQ-23228-Z.4-218" "REQ-23228-Z.4-219"]
def retrieve (s : RcdStore) (impu : String) : Option RcdEntry := s.entries.lookup impu

theorem provisioned_is_retrieved (s : RcdStore) (i : String) (e : RcdEntry) :
    retrieve (provision s i e) i = some e := by
  simp [retrieve, provision]

/-- With a URL the AS may fetch the information from the server; the network may sign it. -/
@[req "REQ-23228-Z.4-214" "REQ-23228-Z.4-220"]
def resolveRcd (fetch : String → Option String) (signed : Bool) : RcdEntry → Option (String × Bool)
  | .url u => (fetch u).map fun i => (i, signed)
  | .serverAddress a => some (a, signed)
  | .properties n _ _ _ => some (n, signed)

/-- The terminating side rejects a call whose signature fails; the UE shows the information from
the INVITE or fetched by URL. -/
@[req "REQ-23228-Z.4-221"]
def terminatingAccepts (signatureValid : Option Bool) (rejectOnFailure : Bool) : Bool :=
  signatureValid != some false || !rejectOnFailure

@[req "REQ-23228-Z.4-215" "REQ-23228-Z.4-222"]
def displayed (inInvite : Option String) (url : Option String) (fetch : String → Option String) :
    Option String :=
  inInvite.or (url.bind fetch)

theorem invite_information_first (i : String) (u : Option String) (f : String → Option String) :
    displayed (some i) u f = some i := rfl

/-! ## Data channel management through the NEF -/

/-- The kind of data channel a DC AS or AF asks to add. -/
inductive ChannelKind where
  | bootstrap | peerToPeer | appToPeer | peerToAppToPeer
  deriving DecidableEq, Repr

/-- A request to add a data channel to a session. -/
structure DcRequest where
  sessionId : String
  operation : String := "Adding"
  kind : ChannelKind
  targets : List String
  binding : Option String := none
  mdc2 : Option String := none
  mdc1 : Option String := none
  notifyAddress : Option (String × String) := none
  deriving DecidableEq, Repr

/-- Requests for the A2P channel carry session ID, operation, media type, target UE B, binding and
MDC2 address, and may carry a notification address and correlation ID. -/
@[req "REQ-23228-Z.4-224" "REQ-23228-Z.4-225" "REQ-23228-Z.4-226"]
def a2pRequest (session binding mdc2 ueB : String) (n : Option (String × String)) : DcRequest :=
  { sessionId := session, kind := .appToPeer, targets := [ueB], binding := some binding,
    mdc2 := some mdc2, notifyAddress := n }

/-- The AS may add P2P channels on an event of a session it subscribed to, targeting UE B and UE A
with a notification address. -/
@[req "REQ-23228-Z.4-233" "REQ-23228-Z.4-234" "REQ-23228-Z.4-235"
  "REQ-23228-Z.4-236"]
def p2pRequest (session binding ueA ueB : String) (n : Option (String × String)) : DcRequest :=
  { sessionId := session, kind := .peerToPeer, targets := [ueB, ueA], binding := some binding,
    notifyAddress := n }

@[req "REQ-23228-Z.4-246" "REQ-23228-Z.4-247" "REQ-23228-Z.4-248"
  "REQ-23228-Z.4-249"]
def p2a2pRequest (session binding mdc2 ueA ueB : String) (n : Option (String × String)) :
    DcRequest :=
  { sessionId := session, kind := .peerToAppToPeer, targets := [ueB, ueA],
    binding := some binding, mdc2 := some mdc2, notifyAddress := n }

theorem p2p_has_no_mdc2 (s b a c : String) (n : Option (String × String)) :
    (p2pRequest s b a c n).mdc2 = none := rfl

theorem third_party_channel_has_mdc2 (s b m a c : String) (n : Option (String × String)) :
    (p2a2pRequest s b m a c n).mdc2 = some m := rfl

@[req "REQ-23228-Z.4-257" "REQ-23228-Z.4-258" "REQ-23228-Z.4-259"]
def bootstrapRequest (session mdc1 ueB : String) (n : Option (String × String)) : DcRequest :=
  { sessionId := session, kind := .bootstrap, targets := [ueB], mdc1 := some mdc1,
    notifyAddress := n }

/-- The state of the target UE as the IMS AS-2 sees it. -/
structure TargetState where
  subscribed : Bool
  capable : Bool
  channels : List ChannelKind
  hasOtherOperations : Bool := false
  deriving DecidableEq, Repr

/-- IMS AS-2 checks the subscription and capability, and rejects a request for a channel that
already exists with no other operation. -/
inductive NefDecision where
  | notifyDcsf | rejected (cause : String)
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-227" "REQ-23228-Z.4-228" "REQ-23228-Z.4-229"
  "REQ-23228-Z.4-237"]
def as2Decide (t : TargetState) (r : DcRequest) : NefDecision :=
  if !t.subscribed || !t.capable then .rejected "no data channel subscription or capability"
  else if t.channels.contains r.kind && !t.hasOtherOperations then
    .rejected "already established"
  else .notifyDcsf

theorem unsubscribed_rejected (t : TargetState) (r : DcRequest) (h : t.subscribed = false) :
    as2Decide t r = .rejected "no data channel subscription or capability" := by
  simp [as2Decide, h]

theorem established_twice_rejected (t : TargetState) (r : DcRequest) (hs : t.subscribed = true)
    (hc : t.capable = true) (hk : r.kind ∈ t.channels) (ho : t.hasOtherOperations = false) :
    as2Decide t r = .rejected "already established" := by
  simp [as2Decide, hs, hc, hk, ho]

@[req "REQ-23228-Z.4-238" "REQ-23228-Z.4-239" "REQ-23228-Z.4-250"
  "REQ-23228-Z.4-251"]
def steps (t : TargetState) (r : DcRequest) : List String :=
  match as2Decide t r with
  | .notifyDcsf => ["notify DCSF-2", "media instruction", "respond"]
  | .rejected c => [c]

theorem rejection_skips_the_rest (t : TargetState) (r : DcRequest) (c : String)
    (h : as2Decide t r = .rejected c) : steps t r = [c] := by
  simp [steps, h]

@[req "REQ-23228-Z.4-252" "REQ-23228-Z.4-261" "REQ-23228-Z.4-262"
  "REQ-23228-Z.4-260"]
def as2Bootstrap (t : TargetState) : NefDecision :=
  if !t.subscribed || !t.capable then .rejected "no data channel subscription or capability"
  else if t.channels.contains .bootstrap then .rejected "bootstrap already established"
  else .notifyDcsf

/-- The responses of AS and DCSF, and the notifications back through the NEF. -/
@[req "REQ-23228-Z.4-230" "REQ-23228-Z.4-231" "REQ-23228-Z.4-240"
  "REQ-23228-Z.4-241"]
def acknowledgements (d : NefDecision) : List String :=
  if d = .notifyDcsf then ["Nimsas_MediaControl response", "Nimsas_SessionEvent response"]
  else []

@[req "REQ-23228-Z.4-244" "REQ-23228-Z.4-245" "REQ-23228-Z.4-253"
  "REQ-23228-Z.4-254"]
def responses (d : NefDecision) : List String :=
  if d = .notifyDcsf then ["Nnef_ImsSessionManagement_Notify", "Nimsas response"] else []

/-- Both UEs may have to download the signalled application before using its channel. -/
@[req "REQ-23228-Z.4-232" "REQ-23228-Z.4-242" "REQ-23228-Z.4-243"
  "REQ-23228-Z.4-255"]
def downloadsNeeded (installedA installedB : List String) (app : String) : Bool × Bool :=
  (Dc.mustDownload installedA app, Dc.mustDownload installedB app)

@[req "REQ-23228-Z.4-256"]
def uaMustDownload (installedA : List String) (app : String) : Bool :=
  (downloadsNeeded installedA [] app).1

/-! ## Creating sessions through the NEF -/

/-- A request to create a DC session: the originating and target user, and a notification
address. -/
structure DcCreate where
  originator : String
  target : String
  notifyAddress : Option (String × String)
  deriving DecidableEq, Repr

/-- The NEF rejects the request when the HSS returns no AS for the target, which is then
unregistered. -/
@[req "REQ-23228-Z.4-263" "REQ-23228-Z.4-264" "REQ-23228-Z.4-267"
  "REQ-23228-Z.4-268"]
def nefCreate (hssAs : String → Option String) (r : DcCreate) : Option (String × DcCreate) :=
  (hssAs r.target).map fun a => (a, r)

theorem unregistered_target_rejected (f : String → Option String) (r : DcCreate)
    (h : f r.target = none) : nefCreate f r = none := by
  simp [nefCreate, h]

/-- The IMS AS of each user validates subscription and capability before notifying the DCSF. -/
@[req "REQ-23228-Z.4-265" "REQ-23228-Z.4-266" "REQ-23228-Z.4-269"
  "REQ-23228-Z.4-270"]
def asValidate (t : TargetState) : NefDecision :=
  if !t.subscribed || !t.capable then .rejected "no data channel subscription or capability"
  else .notifyDcsf

theorem incapable_user_rejected (t : TargetState) (h : t.capable = false) :
    asValidate t = .rejected "no data channel subscription or capability" := by
  simp [asValidate, h]

end FiveGLean.TS23228.Exposure
