/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.SdpNetwork

/-!
# TS 24.229 clauses 6.7.1 to 6.7.3: IMS-ALG SDP handling (ICE, ECN, NAT, transcoding)

The IBCF, the P-CSCF and the application gateway function act as back to back user agents on
the SDP body. ICE, ECN, address conversion, transcoding and WebRTC transparent media are
common to them; the media plane security procedures of the P-CSCF are in `SdpAlgSecurity`.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- A media line as seen by an IMS-ALG: transport protocol, port and attributes. -/
structure AlgMedia where
  transport : String
  port : Nat := 49152
  attrs : List (String × String) := []
  deriving DecidableEq, Repr

/-- Whether the media line carries an attribute. -/
def AlgMedia.has (m : AlgMedia) (name : String) : Bool := m.attrs.any (·.1 == name)

/-- Remove every attribute with one of the given names. -/
def AlgMedia.strip (m : AlgMedia) (names : List String) : AlgMedia :=
  { m with attrs := m.attrs.filter fun a => !names.contains a.1 }

/-- Add an attribute. -/
def AlgMedia.add (m : AlgMedia) (name value : String) : AlgMedia :=
  { m with attrs := m.attrs ++ [(name, value)] }

theorem AlgMedia.strip_has (m : AlgMedia) (names : List String) (n : String)
    (h : n ∈ names) : (m.strip names).has n = false := by
  simp only [AlgMedia.has, AlgMedia.strip, List.any_eq_false, List.mem_filter]
  intro a ⟨_, ha⟩ hn
  have : a.1 = n := by simpa using hn
  simp [this, h] at ha

/-! ## ECN (clauses 6.7.1.1 and 6.7.2.3) -/

/-- Multimedia priority service never negotiates ECN. -/
@[req "REQ-24229-6.7.1.1-001" "REQ-24229-6.7.2.3.1-001" "REQ-24229-6.7.2.3.1-002"]
def priorityEcn (priority : Bool) (m : AlgMedia) : AlgMedia :=
  if priority then m.strip ["ecn-capable-rtp"] else m

/-- What the IMS-ALG knows by configuration. -/
structure EcnConfig where
  agwForwards : Bool := false
  networkHandles : Bool := false
  agwEndpoint : Bool := false
  transcodes : Bool := false
  deriving DecidableEq, Repr

/-- Drop the "ice" initialisation method; nothing remains if it was the only one. -/
@[req "REQ-24229-6.7.2.3.2-001"]
def forwardedEcnMethods (methods : List String) : Option (List String) :=
  let rest := methods.filter (· != "ice")
  if rest.isEmpty then none else some rest

theorem forwardedEcnMethods_noIce (m r : List String) (h : forwardedEcnMethods m = some r) :
    "ice" ∉ r := by
  simp only [forwardedEcnMethods] at h
  split at h
  · simp at h
  · injection h with h
    subst h
    simp

/-- The handling of an offer carrying ECN attributes. -/
inductive EcnAction where
  | forward (methods : Option (List String))
  | terminate (method : String)
  | drop
  deriving DecidableEq, Repr

/-- Forward when the AGW and the network carry ECN and no transcoding happens; otherwise
remove the attributes and, when the AGW can be an endpoint, answer with one of its methods. -/
@[req "REQ-24229-6.7.2.3.2-002" "REQ-24229-6.7.2.3.2-003" "REQ-24229-6.7.2.3.2-004"]
def ecnOnOffer (c : EcnConfig) (supported methods : List String) : EcnAction :=
  if c.agwForwards && c.networkHandles && !c.transcodes then
    .forward (forwardedEcnMethods methods)
  else match methods.find? (supported.contains ·) with
    | some m => if c.agwEndpoint then .terminate m else .drop
    | none => .drop

/-- Without ECN in the offer the IMS-ALG may insert it; the answer then does not reach the
offerer with the attribute and the AGW is the ECN endpoint. -/
@[req "REQ-24229-6.7.2.3.3-001" "REQ-24229-6.7.2.3.3-002"]
def insertsEcn (agwEndpoint succeedingSupports policy : Bool) : Bool :=
  agwEndpoint && succeedingSupports && policy

@[req "REQ-24229-6.7.2.3.3-002"]
def relayedAnswer (inserted : Bool) (answer : AlgMedia) : AlgMedia :=
  if inserted then answer.strip ["ecn-capable-rtp"] else answer

/-! ## ICE (clauses 6.7.1.2 and 6.7.2.7) -/

/-- Candidate information is never relayed from one side to the other. -/
@[req "REQ-24229-6.7.1.2.1-001" "REQ-24229-6.7.1.2.1-002" "REQ-24229-6.7.1.2.1-003"]
def relayed (mediaGatewayInserted : Bool) (m : AlgMedia) : AlgMedia :=
  if mediaGatewayInserted then m.strip ["candidate", "ice-ufrag", "ice-pwd"] else m

@[req "REQ-24229-6.7.2.7.1-001" "REQ-24229-6.7.2.7.1-002"]
theorem relayed_noCandidate (m : AlgMedia) : (relayed true m).has "candidate" = false :=
  AlgMedia.strip_has m _ _ (by simp)

/-- ICE is negotiated independently on each side, possibly only towards one of them. -/
structure IceSides where
  towardsOfferer : Bool := false
  towardsAnswerer : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24229-6.7.1.2.1-004" "REQ-24229-6.7.1.2.1-005" "REQ-24229-6.7.2.7.1-003"
  "REQ-24229-6.7.2.7.1-004"]
def iceSides (configured offererSupports answererSupports : IceSides → Bool)
    (s : IceSides) : Bool := configured s && offererSupports s && answererSupports s

/-- Only host candidates are generated: the ALG is not behind a NAT. -/
inductive CandidateType where
  | host
  | serverReflexive
  | relay
  deriving DecidableEq, Repr

@[req "REQ-24229-6.7.1.2.1-006" "REQ-24229-6.7.2.7.1-005"]
def generatedCandidateType : CandidateType := .host

inductive IceRole where
  | controlling
  | controlled
  deriving DecidableEq, Repr

/-- Towards the offerer the ALG takes the opposite role; towards the answerer it is always
controlling. -/
@[req "REQ-24229-6.7.1.2.2.2-002" "REQ-24229-6.7.1.2.2.2-003" "REQ-24229-6.7.2.7.2.2-004"
  "REQ-24229-6.7.2.7.2.2-005"]
def roleTowardsOfferer : IceRole → IceRole
  | .controlling => .controlled
  | .controlled => .controlling

@[req "REQ-24229-6.7.1.2.2.3-002" "REQ-24229-6.7.2.7.2.3-004"]
def roleTowardsAnswerer : IceRole := .controlling

theorem roles_differ (r : IceRole) : roleTowardsOfferer r ≠ r := by
  cases r <;> simp [roleTowardsOfferer]

/-- The requests made to the media gateway while processing SDP. -/
inductive AgwRequest where
  | sendCandidates (stream : Nat) (tcp : Bool)
  | reserve (stream : Nat)
  | selectCandidates (stream : Nat)
  | reportSelectedPair (stream : Nat)
  deriving DecidableEq, Repr

/-- A stream of a session description: identifier and whether it runs over TCP. -/
abbrev Stream := Nat × Bool

/-- On a received offer the candidates of each UDP stream go to the gateway, which reserves
media and STUN resources; TCP candidate attributes are ignored. -/
@[req "REQ-24229-6.7.1.2.2.2-001" "REQ-24229-6.7.2.7.2.2-001" "REQ-24229-6.7.2.7.2.2-002"
  "REQ-24229-6.7.2.7.2.2-003"]
def onOfferCandidates (streams : List Stream) : List AgwRequest :=
  (streams.filter (!·.2)).flatMap fun s => [.sendCandidates s.1 false, .reserve s.1]

/-- Before sending an offer the ALG may reserve a host candidate for every UDP stream (and
TCP host candidates for them). -/
@[req "REQ-24229-6.7.1.2.2.3-001" "REQ-24229-6.7.2.7.2.3-001" "REQ-24229-6.7.2.7.2.3-002"
  "REQ-24229-6.7.2.7.2.3-003"]
def onOfferSent (iceUsed : Bool) (streams : List Stream) : List AgwRequest :=
  if iceUsed then (streams.filter (!·.2)).map (.reserve ·.1) else []

/-- On a received answer the gateway performs the candidate selection and reports the pair. -/
@[req "REQ-24229-6.7.2.7.2.4-001" "REQ-24229-6.7.2.7.2.4-002" "REQ-24229-6.7.2.7.2.4-003"]
def onAnswerCandidates (streams : List Stream) : List AgwRequest :=
  (streams.filter (!·.2)).flatMap fun s =>
    [.sendCandidates s.1 false, .selectCandidates s.1, .reportSelectedPair s.1]

/-- On a sent answer the candidate matches the c and m lines, and selection runs towards the
offerer. -/
@[req "REQ-24229-6.7.1.2.2.5-001" "REQ-24229-6.7.2.7.2.5-001" "REQ-24229-6.7.2.7.2.5-002"
  "REQ-24229-6.7.2.7.2.5-003"]
def onAnswerSent (streams : List Stream) : List AgwRequest :=
  (streams.filter (!·.2)).flatMap fun s =>
    [.reserve s.1, .selectCandidates s.1, .reportSelectedPair s.1]

theorem tcp_never_sent (streams : List Stream) (s : Nat) :
    AgwRequest.sendCandidates s true ∉ onOfferCandidates streams ∧
    AgwRequest.sendCandidates s true ∉ onAnswerCandidates streams := by
  simp [onOfferCandidates, onAnswerCandidates, List.mem_flatMap]

/-- A selected pair differing from the c and m lines, with the ALG controlling, needs a new
offer. -/
@[req "REQ-24229-6.7.1.2.2.4-001" "REQ-24229-6.7.1.2.2.5-002" "REQ-24229-6.7.2.7.2.4-004"
  "REQ-24229-6.7.2.7.2.5-005"]
def needsNewOffer (role : IceRole) (selected signalled : String × Nat) : Bool :=
  role == .controlling && selected != signalled

@[req "REQ-24229-6.7.2.7.2.5-004"]
theorem no_new_offer_same_pair (r : IceRole) (p : String × Nat) : needsNewOffer r p p = false := by
  simp [needsNewOffer]

/-- TCP streams do not use ICE: candidates are ignored or omitted and a fixed setup role
makes the other end open the connection towards the gateway. -/
inductive SetupContext where
  | offer
  | answer
  deriving DecidableEq, Repr

@[req "REQ-24229-6.7.1.2.4.1-001" "REQ-24229-6.7.1.2.4.2-001" "REQ-24229-6.7.1.2.4.2-002"
  "REQ-24229-6.7.2.7.4.1-001"]
def stripTcpIce (m : AlgMedia) : AlgMedia := m.strip ["candidate"]

@[req "REQ-24229-6.7.1.2.4.3-001" "REQ-24229-6.7.1.2.4.3-002" "REQ-24229-6.7.1.2.4.5-001"
  "REQ-24229-6.7.1.2.4.5-002"]
def tcpMedia (c : SetupContext) (m : AlgMedia) : AlgMedia :=
  ((stripTcpIce m).strip ["setup"]).add "setup" (if c = .offer then "actpass" else "passive")

@[req "REQ-24229-6.7.2.7.4.2-001" "REQ-24229-6.7.2.7.4.2-002" "REQ-24229-6.7.2.7.4.3-001"
  "REQ-24229-6.7.2.7.4.3-002"]
theorem tcpMedia_offer (m : AlgMedia) :
    ("setup", "actpass") ∈ (tcpMedia .offer m).attrs := by
  simp [tcpMedia, AlgMedia.add]

@[req "REQ-24229-6.7.2.7.4.5-001" "REQ-24229-6.7.2.7.4.5-002"]
theorem tcpMedia_answer (m : AlgMedia) :
    ("setup", "passive") ∈ (tcpMedia .answer m).attrs ∧
    (stripTcpIce m).has "candidate" = false := by
  refine ⟨by simp [tcpMedia, AlgMedia.add], ?_⟩
  exact AlgMedia.strip_has m _ _ (by simp)

/-- The application gateway function handles ICE as the IBCF does. -/
@[req "REQ-24229-6.7.3.2-001"]
def agfRelayed : Bool → AlgMedia → AlgMedia := relayed

/-! ## General IMS-ALG behaviour, OMR and address conversion (clauses 6.7.2.1, 6.7.2.4-6) -/

/-- The new description carries the gateway address and port and the modified media; the
answer is modified by the same policy as the offer. -/
@[req "REQ-24229-6.7.2.1-001" "REQ-24229-6.7.2.1-002"]
def algDescription (policy : AlgMedia → AlgMedia) (gatewayPort : Nat) (m : AlgMedia) :
    AlgMedia :=
  { policy m with port := if m.port == 0 then 0 else gatewayPort }

/-- A rejected media stream stays rejected. -/
theorem algDescription_rejected (p : AlgMedia → AlgMedia) (g : Nat) (m : AlgMedia)
    (h : m.port = 0) : (algDescription p g m).port = 0 := by
  simp [algDescription, h]

/-- Every SDP answer of every provisional response of a forked request is processed. -/
@[req "REQ-24229-6.7.2.1-003" "REQ-24229-6.7.2.1-004"]
def processAnswers (f : AlgMedia → AlgMedia) (answers : List AlgMedia) : List AlgMedia :=
  answers.map f

theorem processAnswers_length (f : AlgMedia → AlgMedia) (a : List AlgMedia) :
    (processAnswers f a).length = a.length := by simp [processAnswers]

/-- The OMR attributes are not shown to the UE. -/
@[req "REQ-24229-6.7.2.4-001"]
def removeOmr (operatorPolicy : Bool) (m : AlgMedia) : AlgMedia :=
  if operatorPolicy then
    m.strip ["visited-realm", "secondary-realm", "omr-codecs", "omr-m-att", "omr-s-att",
      "omr-m-bw", "omr-s-bw"]
  else m

/-- NAT and NA(P)T-PT rewrite the address and port with those of the gateway. -/
@[req "REQ-24229-6.7.1.4.1-001" "REQ-24229-6.7.2.5.1-001" "REQ-24229-6.7.2.6.1-001"]
def convertEndpoint (gateway : Option (String × Nat)) (endpoint : String × Nat) :
    String × Nat := gateway.getD endpoint

/-- Terminating sessions towards an external attached network may offer both address
families with "altc", in the order given by local policy. -/
@[req "REQ-24229-6.7.1.4.1-002" "REQ-24229-6.7.1.4.1-003" "REQ-24229-6.7.2.5.1-002"
  "REQ-24229-6.7.2.5.1-003"]
def altcAttributes (ipv6First : Bool) (v4 v6 : String) : List (String × String) :=
  let a := ("altc", "1 IP4 " ++ v4)
  let b := ("altc", "2 IP6 " ++ v6)
  if ipv6First then [b, a] else [a, b]

/-- An IPv6 only offer refused with 488 and warning 301 is acknowledged, and the IBCF may
retry with an IPv4 address only. -/
@[req "REQ-24229-6.7.1.4.1-004" "REQ-24229-6.7.1.4.1-005"]
def retryIpv4 (status warning : Nat) (offerIpv6Only interworking : Bool) : Bool :=
  status == 488 && warning == 301 && offerIpv6Only && interworking

/-! ## Transcoding (clauses 6.7.1.3 and 6.7.2.8) -/

/-- Codecs added to a forwarded offer: chosen by local policy and supported by the gateway. -/
@[req "REQ-24229-6.7.1.3-001" "REQ-24229-6.7.1.3-002" "REQ-24229-6.7.2.8-004"
  "REQ-24229-6.7.2.8-005"]
def addedCodecs (policy : Nat → Bool) (offered candidates : List Nat) : List Nat :=
  offered ++ candidates.filter fun c => policy c && !offered.contains c

/-- What the ALG does with the answer to an offer with added codecs. -/
structure TranscodingResult where
  transcode : Bool
  answer : List Nat
  port : Nat
  deriving DecidableEq, Repr

/-- If an originally offered codec is answered there is no transcoding; otherwise the answer
towards the offerer carries an original codec on a non-zero port. Added codecs are removed
in both cases. -/
@[req "REQ-24229-6.7.1.3-003" "REQ-24229-6.7.1.3-004" "REQ-24229-6.7.1.3-005"
  "REQ-24229-6.7.1.3-006"]
def onTranscodingAnswer (original answered : List Nat) (port : Nat) : TranscodingResult :=
  match answered.filter original.contains with
  | [] => { transcode := true, answer := original.take 1, port := if port == 0 then 1 else port }
  | kept => { transcode := false, answer := kept, port := port }

@[req "REQ-24229-6.7.1.3-007" "REQ-24229-6.7.2.8-006" "REQ-24229-6.7.2.8-007"
  "REQ-24229-6.7.2.8-008"]
theorem transcoding_only_original (o a : List Nat) (p : Nat) :
    ∀ c ∈ (onTranscodingAnswer o a p).answer, c ∈ o := by
  intro c hc
  unfold onTranscodingAnswer at hc
  cases hf : a.filter o.contains with
  | nil =>
    rw [hf] at hc
    exact List.mem_of_mem_take hc
  | cons x xs =>
    rw [hf] at hc
    have hm : c ∈ a.filter o.contains := by rw [hf]; exact hc
    simpa using (List.mem_filter.mp hm).2

/-- Transcoding is offered only when the ALG and its gateway support it. -/
@[req "REQ-24229-6.7.2.8-001" "REQ-24229-6.7.2.8-002" "REQ-24229-6.7.2.8-003"]
def offersTranscoding (algSupports gatewaySupports policy : Bool) : Bool :=
  algSupports && gatewaySupports && policy

/-- An ATCF avoids transcoding before the access transfer and keeps the codec of the remote
leg during it. -/
@[req "REQ-24229-6.7.2.8-009" "REQ-24229-6.7.2.8-010"]
def atcfCodec (configured : Option Nat) (mscOffer : List Nat) : Option Nat :=
  match configured.filter mscOffer.contains with
  | some c => some c
  | none => mscOffer.head?

/-! ## WebRTC transparent media (clause 6.7.1.5) -/

/-- Attributes transparently passed by a WebRTC media optimising ALG. -/
def webRtcPassthrough : List String :=
  ["tra-m-line", "tra-att", "tra-SCTP-association", "tra-media-line-number", "tra-bw"]

/-- The contact address is replaced by the gateway one, inside "tra-contact" too; the other
"tra-" attributes pass unchanged. -/
@[req "REQ-24229-6.7.1.5-001" "REQ-24229-6.7.1.5-002" "REQ-24229-6.7.1.5-003"
  "REQ-24229-6.7.1.5-004"]
def webRtcRewrite (gateway : String) (attrs : List (String × String)) :
    List (String × String) :=
  attrs.map fun a => if a.1 == "tra-contact" then (a.1, gateway) else a

@[req "REQ-24229-6.7.1.5-005" "REQ-24229-6.7.1.5-006" "REQ-24229-6.7.1.5-007"
  "REQ-24229-6.7.1.5-008"]
theorem webRtcRewrite_passes (g : String) (attrs : List (String × String))
    (a : String × String) (ha : a ∈ attrs) (h : a.1 ≠ "tra-contact") :
    a ∈ webRtcRewrite g attrs := by
  simp only [webRtcRewrite, List.mem_map]
  exact ⟨a, ha, by simp [h]⟩

#guard forwardedEcnMethods ["ice", "rtp"] == some ["rtp"]
#guard forwardedEcnMethods ["ice"] == none
#guard onTranscodingAnswer [8, 0] [96] 5000 == { transcode := true, answer := [8], port := 5000 }
#guard onOfferCandidates [(1, false), (2, true)] == [.sendCandidates 1 false, .reserve 1]

end FiveGLean.TS24229
