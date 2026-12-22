/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.513 clauses 7.1 and 7.2: from SDP to service information

The P-CSCF derives a media component entry of "medComponents" from each SDP media component
(tables 7.2.3-1 and 7.2.3-2). Bit rates are in bit/s; `b=AS` and `a=bw-info` values are in
kbit/s, `b=RR` and `b=RS` in bit/s, as in SDP. The Rx mapping of clause 7.2.2 is defined in
TS 29.213.
-/

namespace FiveGLean.TS29513.Sdp

open FiveGLean.Spec

/-- The direction of the SDP: uplink SDP is sent by the UE. -/
inductive SdpSide where
  | ueOriginated | ueTerminated
  deriving DecidableEq, Repr

/-- The SDP direction attribute; `sendrecv` also stands for "no direction attribute". -/
inductive Direction where
  | sendrecv | sendonly | recvonly | inactive
  deriving DecidableEq, Repr

inductive Transport where
  | rtpAvp | udp | udpDtlsSctp | tcp | tcpMsrp
  deriving DecidableEq, Repr

def Transport.isStream : Transport → Bool
  | .tcp | .tcpMsrp | .udpDtlsSctp => true
  | .rtpAvp | .udp => false

/-- The IP protocol number derived from the transport of the "m=" line. -/
@[req "REQ-29513-7.2.3-037"]
def Transport.proto : Transport → Nat
  | .tcp | .tcpMsrp => 6
  | .rtpAvp | .udp | .udpDtlsSctp => 17

/-- The parameters of one SDP media component. -/
structure Media where
  mediaType : String
  port : Nat
  transport : Transport
  direction : Direction := .sendrecv
  rtcpMux : Bool := false
  /-- `b=AS`, kbit/s. -/
  as_ : Option Nat := none
  /-- The transport dependent bandwidth computed from `b=TIAS` (RFC 3890), bit/s, when
  `b=TIAS` is present and supported. -/
  tias : Option Nat := none
  rr : Option Nat := none
  rs : Option Nat := none
  /-- `a=bw-info` MaxSupBw and MinDesBw in kbit/s, with their direction. -/
  bwInfo : Option (Direction × Option Nat × Option Nat) := none
  /-- "c=" and "m=" lines set to PSTN: a circuit-switched bearer. -/
  circuitSwitched : Bool := false
  deriving Repr

inductive FlowStatus where
  | enabled | enabledUplink | enabledDownlink | disabled | removed
  deriving DecidableEq, Repr

/-- "fStatus" (table 7.2.3-1). -/
def flowStatus (side : SdpSide) (m : Media) : FlowStatus :=
  if m.port == 0 then .removed
  else if m.transport.isStream || m.rtcpMux then .enabled
  else match m.direction, side with
    | .recvonly, .ueOriginated => .enabledDownlink
    | .recvonly, .ueTerminated => .enabledUplink
    | .sendonly, .ueOriginated => .enabledUplink
    | .sendonly, .ueTerminated => .enabledDownlink
    | .inactive, _ => .disabled
    | .sendrecv, _ => .enabled

/-- Multiplexed RTP and RTCP keep the flow enabled, whatever the direction attribute. -/
theorem flowStatus_rtcpMux (s : SdpSide) (m : Media) (h : m.rtcpMux = true) (hp : m.port ≠ 0) :
    flowStatus s m = .enabled := by
  simp [flowStatus, hp, h]

/-- The "m=" line with port 0 removes the component. -/
theorem flowStatus_port_zero (s : SdpSide) (m : Media) (h : m.port = 0) :
    flowStatus s m = .removed := by
  simp [flowStatus, h]

/-- The mapping excludes circuit-switched bearer media from the service information. -/
@[req "REQ-29513-7.2.3-003" "REQ-29513-7.2.3-004"]
def inServiceInformation (m : Media) : Bool := !m.circuitSwitched

/-- The media components of the service information: each keeps the ordinal number of its "m="
line. -/
@[req "REQ-29513-7.2.3-001" "REQ-29513-7.2.3-002"]
def mediaComponents (sdp : List Media) : List (Nat × Media) :=
  ((List.range' 1 sdp.length).zip sdp).filter fun p => inServiceInformation p.2

/-- "medType" has the value of the media type of the "m=" line. -/
@[req "REQ-29513-7.2.3-007"]
def medType (m : Media) : String := m.mediaType

/-- The maximum requested bandwidth of one direction, computed from the SDP of the opposite
side (a UE terminated SDP gives the uplink bandwidth). `operator` is the operator specific
setting, which may also leave the attribute absent. -/
def maxRequested (operator : Option Nat) (m : Media) : Option Nat :=
  if m.transport.isStream then
    match m.direction with
    | .recvonly | .sendrecv =>
      match m.tias, m.as_ with
      | none, some kb => some (kb * 1000)
      | some t, _ => some t
      | none, none => operator
    | _ => operator
  else
    match m.tias with
    | some t =>
      if m.rtcpMux then
        if m.rr.isSome || m.rs.isSome then some (t + m.rr.getD 0 + m.rs.getD 0)
        else some (t * 105 / 100)
      else some t
    | none =>
      match m.as_ with
      | none => operator
      | some kb =>
        if m.rtcpMux then
          if m.rr.isSome || m.rs.isSome then some (kb * 1000 + m.rr.getD 0 + m.rs.getD 0)
          else some (kb * 1050)
        else some (kb * 1000)

/-- "marBwUl" comes from the UE terminated SDP, "marBwDl" from the UE originated one. -/
def marBwUl (operator : Option Nat) (terminated : Media) : Option Nat :=
  maxRequested operator terminated
def marBwDl (operator : Option Nat) (originated : Media) : Option Nat :=
  maxRequested operator originated

private def audio : Media :=
  { mediaType := "audio", port := 1, transport := .rtpAvp, as_ := some 40 }

#guard marBwUl none audio == some 40000
#guard marBwUl none { audio with rtcpMux := true } == some 42000
#guard marBwUl none { audio with rtcpMux := true, rr := some 500, rs := some 600 } == some 41100

/-- Whether the `a=bw-info` direction applies to the uplink bandwidth of this SDP side. -/
def bwInfoForUplink (side : SdpSide) : Direction → Bool
  | .sendrecv => true
  | .recvonly => side == .ueTerminated
  | .sendonly => side == .ueOriginated
  | .inactive => false

def bwInfoForDownlink (side : SdpSide) : Direction → Bool
  | .sendrecv => true
  | .sendonly => side == .ueTerminated
  | .recvonly => side == .ueOriginated
  | .inactive => false

/-- "maxSuppBwUl"/"minDesBwUl" (and the downlink ones with `uplink := false`). -/
def bwInfoRate (uplink minimum : Bool) (side : SdpSide) (m : Media) : Option Nat :=
  m.bwInfo.bind fun (d, maxSup, minDes) =>
    if (if uplink then bwInfoForUplink side d else bwInfoForDownlink side d) then
      (if minimum then minDes else maxSup).map (· * 1000)
    else none

/-- "rrBw" and "rsBw" are the values of the `b=RR` and `b=RS` lines, if present. -/
def rrBw (m : Media) : Option Nat := m.rr
def rsBw (m : Media) : Option Nat := m.rs

/-! ### "afAppId" and priority -/

/-- "afAppId" and "resPrio" are optional; with IMS an application identifier should demand
specific handling only when the application can handle a QoS downgrade. -/
@[req "REQ-29513-7.2.3-005" "REQ-29513-7.2.3-006" "REQ-29513-7.2.3-009"]
def afAppIdAllowed (demandsSpecificQos handlesDowngrade : Bool) : Bool :=
  !demandsSpecificQos || handlesDowngrade

/-- Operator policy: before the SIP dialogue is confirmed, the maximum bandwidth of a TCP
media may be downgraded. -/
@[req "REQ-29513-7.2.3-012"]
def earlyMediaRate (downgrade : Option Nat) (confirmed : Bool) (rate : Nat) : Nat :=
  if confirmed then rate else (downgrade.map (min rate ·)).getD rate

theorem earlyMediaRate_le (d : Option Nat) (c : Bool) (r : Nat) : earlyMediaRate d c r ≤ r := by
  unfold earlyMediaRate
  split
  · exact Nat.le_refl _
  · cases d <;> simp [Nat.min_le_left]

/-! ### Maximum packet loss rate (CHEM) -/

/-- Packet loss parameters of one RTP payload type, in hundredths of percent. -/
structure Plr where
  /-- "maxe2e-PLR" of the offer and of the answer. -/
  offerE2e : Option Nat := none
  answerE2e : Option Nat := none
  maxUlInAnswer : Option Nat := none
  maxDlInAnswer : Option Nat := none
  /-- The recommended end-to-end value of TS 26.114 for the decoder. -/
  decoderE2e : Nat
  deriving Repr

/-- Which UE the P-CSCF serves. -/
inductive Served where
  | offerer | answerer
  deriving DecidableEq, Repr

def plrDl : Served → Plr → Nat
  | .offerer, p => match p.offerE2e, p.maxUlInAnswer with
    | some e, some ul => e - ul
    | some e, none => e / 2
    | none, some ul => p.decoderE2e - ul
    | none, none => p.decoderE2e / 2
  | .answerer, p => match p.answerE2e, p.maxDlInAnswer with
    | some _, some dl => dl
    | some e, none => e / 2
    | none, _ => p.decoderE2e / 2

def plrUl : Served → Plr → Nat
  | .offerer, p => match p.answerE2e, p.maxDlInAnswer with
    | some e, some dl => e - dl
    | some e, none => e / 2
    | none, _ => p.decoderE2e / 2
  | .answerer, p => match p.offerE2e, p.maxUlInAnswer with
    | some _, some ul => ul
    | some e, none => e / 2
    | none, _ => p.decoderE2e / 2

/-- Without `a=PLR_adapt` in both offer and answer no packet loss rate is supplied; else the
value of the media line is the maximum over its payload types. -/
@[req "REQ-29513-7.2.3-010" "REQ-29513-7.2.3-011"]
def maxPacketLossRate (plrAdapt : Bool) (f : Plr → Nat) (payloads : List Plr) : Option Nat :=
  if plrAdapt then (payloads.map f).max? else none

theorem maxPacketLossRate_no_chem (f : Plr → Nat) (l : List Plr) :
    maxPacketLossRate false f l = none := rfl

/-- With the CHEM feature the P-CSCF may provide the maximum packet loss rates. -/
@[req "REQ-29513-7.2.1-003"]
def packetLossSupplied (chem : Bool) (ul dl : Option Nat) : Option Nat × Option Nat :=
  if chem then (ul, dl) else (none, none)

/-! ### Desired latency and loss from `a=3gpp-qos-hint` -/

/-- The end-to-end value of a QoS hint and its "local" split value, if present. -/
structure QosHint where
  endToEnd : Nat
  localSplit : Option Nat := none
  deriving Repr

/-- "desMaxLatency" and "desMaxLoss": half of the end-to-end value without a split, else the
local share (originating) or the remainder (terminating). -/
def desiredMax (side : SdpSide) (h : QosHint) : Nat :=
  match h.localSplit with
  | none => h.endToEnd / 2
  | some l => match side with
    | .ueOriginated => l
    | .ueTerminated => h.endToEnd - l

/-- The two sides of a split hint share the end-to-end budget exactly. -/
theorem desiredMax_split (h : QosHint) (l : Nat) (hl : h.localSplit = some l)
    (hle : l ≤ h.endToEnd) :
    desiredMax .ueOriginated h + desiredMax .ueTerminated h = h.endToEnd := by
  simp [desiredMax, hl]
  omega

/-! ### Media subcomponents, table 7.2.3-2 -/

/-- Which "fDescs" entries (uplink, downlink) a subcomponent carries. `previouslyBoth` is set
when the previously negotiated direction was `sendrecv` or absent (NOTE 3 of the table). -/
@[req "REQ-29513-7.2.3-016" "REQ-29513-7.2.3-017" "REQ-29513-7.2.3-018"]
def descriptions (side : SdpSide) (m : Media) (rtcp previouslyBoth : Bool) : Bool × Bool :=
  if rtcp || m.transport.isStream || previouslyBoth then (true, true)
  else match m.direction, side with
    | .recvonly, .ueOriginated => (false, true)
    | .recvonly, .ueTerminated => (true, false)
    | .sendonly, .ueOriginated => (true, false)
    | .sendonly, .ueTerminated => (false, true)
    | _, _ => (true, true)

theorem descriptions_rtcp (s : SdpSide) (m : Media) (p : Bool) :
    descriptions s m true p = (true, true) := by
  simp [descriptions]

/-- Every subcomponent describes at least one direction. -/
theorem descriptions_nonempty (s : SdpSide) (m : Media) (r p : Bool) :
    (descriptions s m r p).1 = true ∨ (descriptions s m r p).2 = true := by
  unfold descriptions
  split
  · simp
  · split <;> simp

/-- RTP and RTCP of one media share a subcomponent when `a=rtcp-mux` is negotiated. -/
@[req "REQ-29513-7.2.3-008"]
def subComponentCount (rtp : Nat) (rtcpMux : Bool) : Nat :=
  if rtcpMux then rtp else 2 * rtp

/-- One downlink (and uplink) destination port pair of an IP flow. -/
structure Ports where
  downlink : Option Nat
  uplink : Option Nat
  deriving DecidableEq, Repr

/-- The order of flow numbers: increasing downlink destination ports, else uplink ones. -/
@[req "REQ-29513-7.2.3-014" "REQ-29513-7.2.3-015"]
def flowOrder (flows : List Ports) : List Ports :=
  let key : Ports → Nat :=
    if flows.all (·.downlink.isSome) then fun p => p.downlink.getD 0
    else fun p => p.uplink.getD 0
  flows.mergeSort fun a b => key a ≤ key b

theorem flowOrder_perm (flows : List Ports) : (flowOrder flows).Perm flows := by
  unfold flowOrder
  exact List.mergeSort_perm _ _

/-- Flow numbers of a new media: unique among all numbers used in the AF session so far. -/
@[req "REQ-29513-7.2.3-013"]
def assignNumbers (used : List Nat) (n : Nat) : List Nat :=
  List.range' (used.foldr Nat.max 0 + 1) n

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr Nat.max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem assignNumbers_fresh (used : List Nat) (n : Nat) :
    ∀ x ∈ assignNumbers used n, x ∉ used := by
  intro x hx hu
  have := le_foldr_max hu
  obtain ⟨i, _, rfl⟩ := List.mem_range'.1 hx
  omega

theorem assignNumbers_nodup (used : List Nat) (n : Nat) : (assignNumbers used n).Nodup :=
  List.nodup_range'

/-! ### Addresses and ports of the flow descriptions -/

/-- An address or port of a flow description; `any` is the wildcard. -/
inductive Field where
  | value (s : String)
  | any
  deriving DecidableEq, Repr

/-- The values of the "c=" and "m=" lines of one SDP, when the SDP is available. -/
structure Endpoint where
  address : Option String := none
  port : Option Nat := none
  deriving Repr

def ofOption : Option String → Field
  | some s => .value s
  | none => .any

/-- Who is the passive TCP endpoint (from `a=setup` or RFC 4975). -/
structure TcpRole where
  localPassive : Bool
  deriving Repr

structure FlowDesc where
  uplinkDstAddr : Field
  uplinkDstPort : Field
  downlinkDstAddr : Field
  downlinkDstPort : Field
  uplinkSrcAddr : Field
  downlinkSrcAddr : Field
  uplinkSrcPort : Field
  downlinkSrcPort : Field
  proto : Nat
  deriving Repr

/-- Derivation of the flow description from the uplink SDP and the downlink SDP, without NAT
traversal (Annexes B and C). `ipv6Prefix` is the prefix of a destination address, when the AF
uses it as the source address; `wildcardSources` is its choice for IPv4 and IPv6 sources. -/
@[req "REQ-29513-7.2.3-019" "REQ-29513-7.2.3-020" "REQ-29513-7.2.3-022"
  "REQ-29513-7.2.3-024"]
def flowDescription (up down : Endpoint) (t : Transport) (role : TcpRole) (ipv6 : Bool)
    (ipv6Prefix : String → String) (wildcardSources : Bool) : FlowDesc :=
  let passive := t.isStream && role.localPassive
  let active := t.isStream && !role.localPassive
  let port : Option Nat → Field := fun p => ofOption (p.map toString)
  let upDst := ofOption down.address
  let dnDst := ofOption up.address
  let source (own : Option String) (dst : Option String) (mustBe : Bool) : Field :=
    if mustBe then ofOption own
    else if wildcardSources then .any
    else if ipv6 then ofOption (dst.map ipv6Prefix)
    else ofOption own
  { uplinkDstAddr := upDst
    uplinkDstPort := if passive then .any else port down.port
    downlinkDstAddr := dnDst
    downlinkDstPort := if active then .any else port up.port
    uplinkSrcAddr := source up.address down.address passive
    downlinkSrcAddr := source down.address up.address active
    uplinkSrcPort := if passive then port up.port else .any
    downlinkSrcPort := if active then port down.port else .any
    proto := t.proto }

/-- UDP flows: source ports are never supplied. -/
@[req "REQ-29513-7.2.3-033"]
theorem udp_no_source_ports (up down : Endpoint) (role : TcpRole) (v6 : Bool) (p) (w) :
    (flowDescription up down .udp role v6 p w).uplinkSrcPort = .any ∧
    (flowDescription up down .udp role v6 p w).downlinkSrcPort = .any := by
  simp [flowDescription, Transport.isStream]

/-- A passive TCP UE wildcards the uplink destination port and supplies the uplink source. -/
@[req "REQ-29513-7.2.3-021" "REQ-29513-7.2.3-030" "REQ-29513-7.2.3-034"]
theorem tcp_passive (up down : Endpoint) (v6 : Bool) (p) (w) :
    (flowDescription up down .tcp ⟨true⟩ v6 p w).uplinkDstPort = .any ∧
    (flowDescription up down .tcp ⟨true⟩ v6 p w).uplinkSrcAddr = ofOption up.address ∧
    (flowDescription up down .tcp ⟨true⟩ v6 p w).uplinkSrcPort =
      ofOption (up.port.map toString) := by
  simp [flowDescription, Transport.isStream]

/-- An active TCP UE wildcards the downlink destination port and supplies the downlink
source. -/
@[req "REQ-29513-7.2.3-025" "REQ-29513-7.2.3-031" "REQ-29513-7.2.3-035"]
theorem tcp_active (up down : Endpoint) (v6 : Bool) (p) (w) :
    (flowDescription up down .tcp ⟨false⟩ v6 p w).downlinkDstPort = .any ∧
    (flowDescription up down .tcp ⟨false⟩ v6 p w).downlinkSrcAddr = ofOption down.address ∧
    (flowDescription up down .tcp ⟨false⟩ v6 p w).downlinkSrcPort =
      ofOption (down.port.map toString) := by
  simp [flowDescription, Transport.isStream]

/-- Unavailable SDP fields are wildcarded. -/
theorem missing_sdp_wildcards (t : Transport) (role : TcpRole) (v6 : Bool) (p) (w) :
    let f := flowDescription {} {} t role v6 p w
    f.uplinkDstAddr = .any ∧ f.downlinkDstAddr = .any := by
  simp [flowDescription, ofOption]

/-- IPv4 and IPv6 source addresses: the address or prefix, or the wildcard. -/
@[req "REQ-29513-7.2.3-027" "REQ-29513-7.2.3-029"]
theorem sources_wildcard (up down : Endpoint) (t : Transport) (role : TcpRole) (v6 : Bool) (p)
    (h : t.isStream = false) :
    (flowDescription up down t role v6 p true).uplinkSrcAddr = .any ∧
    (flowDescription up down t role v6 p true).downlinkSrcAddr = .any := by
  simp [flowDescription, h]

/-- A P-CSCF doing NAT traversal derives the listed fields with the procedures of Annex B or C
instead: the address translation is a parameter. -/
@[req "REQ-29513-7.2.3-023" "REQ-29513-7.2.3-026" "REQ-29513-7.2.3-028"
  "REQ-29513-7.2.3-032"]
def natTraversal (translate : FlowDesc → FlowDesc) (applies : Bool) (f : FlowDesc) : FlowDesc :=
  if applies then translate f else f

/-- The downlink source ports with NAT traversal come from the Annex B procedures. -/
@[req "REQ-29513-7.2.3-036"]
def natSourcePort (translate : Field → Field) (applies : Bool) (f : Field) : Field :=
  if applies then translate f else f

inductive FlowUsage where
  | rtcp | afSignalling
  deriving DecidableEq, Repr

/-- "flowUsage" is supplied for RTCP only subcomponents and for signalling. -/
@[req "REQ-29513-7.2.3-038" "REQ-29513-7.2.3-039" "REQ-29513-7.2.3-040"]
def flowUsage (rtcpOnly signalling : Bool) : Option FlowUsage :=
  if rtcpOnly then some .rtcp else if signalling then some .afSignalling else none

/-! ### Who performs which mapping, clause 7.1 -/

inductive Node where
  | af | pcf | smf | ue
  deriving DecidableEq, Repr

/-- The forms of QoS information. -/
inductive Format where
  | sdi | serviceInformation | authorizedQos | accessSpecific
  deriving DecidableEq, Repr

/-- The standardized mapping functions of clause 7.1. -/
@[req "REQ-29513-7.1-001" "REQ-29513-7.1-009" "REQ-29513-7.1-010" "REQ-29513-7.1-011"]
def mapping : Node → Option (Format × Format)
  | .af => some (.sdi, .serviceInformation)
  | .pcf => some (.serviceInformation, .authorizedQos)
  | .smf => some (.authorizedQos, .accessSpecific)
  | .ue => none

/-- QoS information takes one of these forms. -/
@[req "REQ-29513-7.1-002" "REQ-29513-7.1-003" "REQ-29513-7.1-004"]
def forms : List Format := [.sdi, .authorizedQos, .accessSpecific]

inductive Sdi where
  | sdp | mpd
  deriving DecidableEq, Repr

/-- The rules used for each session description: clause 7.2 for SDP (mandatory for IMS at the
P-CSCF), Annex I of TS 26.247 for MPD. -/
@[req "REQ-29513-7.1-006" "REQ-29513-7.1-007" "REQ-29513-7.1-008" "REQ-29513-7.2.3-001"]
def rulesFor : Sdi → String
  | .sdp => "TS 29.513 clause 7.2"
  | .mpd => "TS 26.247 Annex I"

/-- Over which reference point an IMS AF passes service information. -/
inductive Reference where
  | rx | n5
  deriving DecidableEq, Repr

@[req "REQ-29513-7.1-005" "REQ-29513-7.2.1-001" "REQ-29513-7.2.1-002" "REQ-29513-7.2.2-001"]
def imsReference (pcfImsSbi pcscfImsSbi : Bool) (preferN5 : Bool) : Reference :=
  if pcfImsSbi && pcscfImsSbi && preferN5 then .n5 else .rx

end FiveGLean.TS29513.Sdp
