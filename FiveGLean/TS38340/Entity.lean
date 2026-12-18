/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38340.Routing
import FiveGLean.Core.LTS

/-!
# TS 38.340 clauses 5.1 to 5.5: the BAP entity

One BAP entity (at an IAB-MT, an IAB-DU or an IAB-donor-DU, `Config.isMt`) as a `Machine`.
The entity has a transmitting and a receiving part (clause 4.2.2). A node has two
collocated entities (MT and DU) that pass BAP Data Packets to each other: the receiving part
of one entity outputs `toCollocated`, which is the `fromCollocated` input of the other
(clause 4.2.2: "the following specification refers to the passing of BAP Data Packets").

Implementation choices are parameters: the `Choice` of an entry or channel, and the
content of the flow control feedback (`FcSource`, NOTE 1 of clause 5.3.1.1: "up to IAB node
implementation").
-/

namespace FiveGLean.TS38340

open FiveGLean.Core

/-- The content of the flow control feedback for a link: the BH RLC channels and the BAP
routing IDs to report (NOTE 1 of clause 5.3.1.1, implementation dependent). -/
abbrev FcSource := LinkId → List FcChannelEntry × List FcRouteEntry

/-- State of the entity. -/
structure State where
  /-- Established (clause 5.1.1) and not released (5.1.2). -/
  established : Bool
  /-- The configuration (clause 4.5). -/
  cfg : Config
  /-- The status of the BH links. -/
  links : Links

/-- Inputs of the entity. -/
inductive Input where
  /-- Upper layers request establishment with a configuration (clause 5.1.1). -/
  | establish (cfg : Config)
  /-- Upper layers request release (clause 5.1.2). -/
  | release
  /-- Upper layers reconfigure the entity. -/
  | reconfigure (cfg : Config)
  /-- A BAP SDU from upper layers (clause 5.2.1.1). -/
  | sdu (kind : SduKind) (sdu : Bytes)
  /-- A BAP PDU from lower layers on an ingress BH RLC channel of an ingress link. -/
  | rxPdu (link : LinkId) (chan : ChanId) (pdu : Bytes)
  /-- A BAP Data Packet from the collocated BAP entity, with the ingress link and channel
  it was received on there (clause 5.2.1.1). -/
  | fromCollocated (link : LinkId) (chan : ChanId) (hdr : DataHeader) (sdu : Bytes)
  /-- A flow control feedback is triggered by the buffer load exceeding a level
  (clause 5.3.1.1), for a link. -/
  | bufferTrigger (link : LinkId)
  /-- A flow control polling is to be transmitted over an egress link (clause 5.3.2). -/
  | sendPolling (link : LinkId)
  /-- BH RLF recovery failure detected at the collocated IAB-MT (clause 5.4.1). -/
  | mtRlfRecoveryFailure
  /-- BH RLF(s) on all the links providing F1 over BAP (clause 5.4.1). -/
  | mtRlfAll
  /-- BH RLF recovery successful at the IAB-MT (clause 5.4.1). -/
  | mtRlfRecovered
  /-- Lower layers report that an egress link enters (true) or leaves (false) BH RLF. -/
  | linkRlf (link : LinkId) (inRlf : Bool)

/-- Why a PDU is discarded. -/
inductive Discard where
  /-- The BAP address is not in the applied routing entries (clause 5.5, first condition). -/
  | noRoute
  /-- A control PDU with reserved or invalid values (clause 5.5, second condition). -/
  | invalid
  /-- Undecodable data PDU. -/
  | malformed
  deriving DecidableEq, Repr

/-- Outputs of the entity. -/
inductive Output where
  /-- A BAP PDU submitted to an egress BH RLC channel of an egress link. -/
  | toLower (link : LinkId) (chan : ChanId) (pdu : Bytes)
  /-- A BAP SDU delivered to the upper layers (clause 5.2.2). -/
  | deliverUp (sdu : Bytes)
  /-- A BAP Data Packet delivered to the transmitting part of the collocated entity. -/
  | toCollocated (link : LinkId) (chan : ChanId) (hdr : DataHeader) (sdu : Bytes)
  /-- A BAP PDU was discarded. -/
  | discard (why : Discard)
  /-- Upper layers are told that a BH RLF indication was received for the ingress link
  (clause 5.4.2). -/
  | rlfIndicationUp (link : LinkId)
  /-- No routing ID or no BH RLC channel could be selected for an SDU or a control PDU: the
  TS does not define the behaviour. -/
  | noMapping
  /-- The BAP address is in an entry of the BH Routing Configuration but no egress link is
  available (BH RLF, reported down or congested) and there is no re-routing: the TS defines
  neither a discard (clause 5.5 only covers an address in no entry) nor a transmission. -/
  | noEgressLink
  deriving DecidableEq, Repr

/-- Clause 5.5: no egress link was selected; the PDU is discarded only when the BAP address is
in no applied routing entry. -/
@[req "REQ-38340-5.5-001" "REQ-38340-5.5-002"]
def unrouted (cfg : Config) (hdr : DataHeader) : List Output :=
  if addrKnown cfg hdr.dest then [.noEgressLink] else [.discard .noRoute]

/-- A PDU is discarded as unrouted only when its BAP address is in no applied entry. -/
theorem unrouted_discard (cfg : Config) (hdr : DataHeader)
    (h : Output.discard .noRoute ∈ unrouted cfg hdr) : addrKnown cfg hdr.dest = false := by
  unfold unrouted at h
  cases hk : addrKnown cfg hdr.dest <;> simp_all

namespace State

/-- Add or remove an element of a list. -/
def setIn {α : Type} [DecidableEq α] (l : List α) (x : α) (b : Bool) : List α :=
  if b then (if x ∈ l then l else x :: l) else l.filter (· ≠ x)

theorem setIn_true_mem {α : Type} [DecidableEq α] (l : List α) (x : α) : x ∈ setIn l x true := by
  unfold setIn; simp; split <;> simp_all

theorem setIn_false_not_mem {α : Type} [DecidableEq α] (l : List α) (x : α) : x ∉ setIn l x false := by
  simp [setIn]

end State

/-- Submit PDU bytes on the configured egress channel for control PDUs of a link, else on
any egress channel of the link (clauses 5.3.1.1, 5.3.2, 5.4.1). -/
@[req "REQ-38340-5.3.1.1-005" "REQ-38340-5.3.1.1-006"
  "REQ-38340-5.4.1-008" "REQ-38340-5.4.1-009"]
def submitControl (ch : Choice) (cfg : Config) (link : LinkId) (c : ControlPdu) : List Output :=
  match (cfg.ctrlCh link).orElse (fun _ => anyChannel ch cfg link) with
  | some chan => [.toLower link chan c.encode]
  | none => [.noMapping]

/-- Clause 5.3.1.1: the flow control feedback PDUs of a link, as configured by RRC. -/
@[req "REQ-38340-5.3.1.1-003" "REQ-38340-5.3.1.1-004"]
def feedbackPdus (cfg : Config) (src : FcSource) (link : LinkId) : List ControlPdu :=
  (if cfg.fcPerChannel then [ControlPdu.fcPerChannel (src link).1] else []) ++
  (if cfg.fcPerRoutingId then [ControlPdu.fcPerRoutingId (src link).2] else [])

/-- Transmit a BAP SDU (clauses 5.2.1.1 to 5.2.1.4). -/
@[req "REQ-38340-5.2.1.1-001" "REQ-38340-5.2.1.1-002" "REQ-38340-5.2.1.1-003"
  "REQ-38340-5.2.1.1-004" "REQ-38340-5.2.1.1-005" "REQ-38340-5.2.1.1-006"
  "REQ-38340-5.2.1.1-007"]
def txSdu (ch : Choice) (cfg : Config) (lk : Links) (k : SduKind) (sdu : Bytes) : List Output :=
  match sduRid ch cfg k with
  | none => [.noMapping]
  | some (rid, nonF1) =>
    let hdr := DataHeader.ofRid rid
    match route ch cfg lk true nonF1 hdr with
    | none => unrouted cfg hdr
    | some d =>
      match sduChan ch cfg k d.link with
      | none => [.noMapping]
      | some chan =>
        let hdr' := match d.newRid with | some r => DataHeader.ofRid r | none => hdr
        [.toLower d.link chan (hdr'.encode ++ sdu)]

/-- Transmit a BAP Data Packet received from the collocated entity: header rewriting at a
boundary node, routing, channel mapping. -/
@[req "REQ-38340-5.2.1.1-004" "REQ-38340-5.2.1.1-005" "REQ-38340-5.2.1.1-006"
  "REQ-38340-5.2.1.1-007" "REQ-38340-5.5-001"]
def txPacket (ch : Choice) (cfg : Config) (lk : Links) (ingLink : LinkId) (ingCh : ChanId)
    (hdr : DataHeader) (sdu : Bytes) : List Output :=
  let r := rewriteHeader cfg ingLink hdr
  match route ch cfg lk false r.2 r.1 with
  | none => unrouted cfg r.1
  | some d =>
    match chanFromCollocated ch cfg ingLink ingCh d.link with
    | none => [.noMapping]
    | some chan =>
      let hdr' := match d.newRid with | some x => DataHeader.ofRid x | none => r.1
      [.toLower d.link chan (hdr'.encode ++ sdu)]

/-- Receive a BAP PDU (clauses 5.2.2, 5.3.1.2, 5.4.2, 5.5). -/
-- see AMB-9414
@[req "REQ-38340-5.2.2-001" "REQ-38340-5.2.2-002" "REQ-38340-5.2.2-003" "REQ-38340-4.2.2-003"
  "REQ-38340-5.3.1.1-002" "REQ-38340-5.3.1.2-001" "REQ-38340-5.3.1.2-002"
  "REQ-38340-5.4.2-001" "REQ-38340-5.4.2-002" "REQ-38340-5.4.2-003" "REQ-38340-5.4.2-004"
  "REQ-38340-5.4.2-005" "REQ-38340-5.4.2-006" "REQ-38340-5.5-001" "REQ-38340-5.5-002"]
def rx (ch : Choice) (src : FcSource) (s : State) (link : LinkId) (chan : ChanId) (pdu : Bytes) :
    State × List Output :=
  match BapPdu.decode pdu with
  | .error _ =>
    match pdu with
    | b :: _ => (s, [.discard (if Bytes.field b 8 1 = 1 then .malformed else .invalid)])
    | [] => (s, [.discard .malformed])
  | .ok (.data h sdu) =>
    if s.cfg.own link h.dest then (s, [.deliverUp sdu]) else (s, [.toCollocated link chan h sdu])
  | .ok (.control .fcPolling) =>
    -- the polling triggers the feedback of an IAB-MT (clause 5.3.1.1)
    if s.cfg.isMt then
      (s, (feedbackPdus s.cfg src link).flatMap (submitControl ch s.cfg link))
    else (s, [])
  | .ok (.control (.fcPerRoutingId es)) =>
    if s.cfg.actOnFeedback && !s.cfg.isMt then
      let cong := es.foldl (fun acc e =>
        State.setIn acc (link, e.rid) (decide (e.buf.val < s.cfg.bufThreshold))) s.links.congested
      ({ s with links := { s.links with congested := cong } }, [])
    else (s, [])
  | .ok (.control (.fcPerChannel _)) => (s, [])
  | .ok (.control .bhRlfIndication) => (s, [.rlfIndicationUp link])
  | .ok (.control .bhRlfDetection) =>
    ({ s with links := { s.links with peerDown := State.setIn s.links.peerDown link true } }, [])
  | .ok (.control .bhRlfRecovery) =>
    ({ s with links := { s.links with peerDown := State.setIn s.links.peerDown link false } }, [])

/-- One step of the entity. -/
@[req "REQ-38340-5.1.1-001" "REQ-38340-5.1.1-002" "REQ-38340-5.1.1-003"
  "REQ-38340-5.1.2-001" "REQ-38340-5.1.2-002"
  "REQ-38340-5.3.1.1-001" "REQ-38340-5.4.1-001" "REQ-38340-5.4.1-002" "REQ-38340-5.4.1-003"
  "REQ-38340-5.4.1-004" "REQ-38340-5.4.1-005" "REQ-38340-5.4.1-006" "REQ-38340-5.4.1-007"]
def step (ch : Choice) (src : FcSource) (init : Config) (s : State) : Input → State × List Output
  | .establish cfg => ({ established := true, cfg, links := {} }, [])
  | .release => ({ established := false, cfg := init, links := {} }, [])
  | .reconfigure cfg => if s.established then ({ s with cfg }, []) else (s, [])
  | .sdu k sdu => if s.established then (s, txSdu ch s.cfg s.links k sdu) else (s, [])
  | .rxPdu l c pdu => if s.established then rx ch src s l c pdu else (s, [])
  | .fromCollocated l c h sdu =>
    if s.established then (s, txPacket ch s.cfg s.links l c h sdu) else (s, [])
  | .bufferTrigger l =>
    if s.established && s.cfg.isMt then
      (s, (feedbackPdus s.cfg src l).flatMap (submitControl ch s.cfg l))
    else (s, [])
  | .sendPolling l =>
    if s.established && !s.cfg.isMt then (s, submitControl ch s.cfg l .fcPolling) else (s, [])
  | .mtRlfRecoveryFailure =>
    if s.established && !s.cfg.isMt && s.cfg.sendRlfIndication then
      (s, s.cfg.duLinks.flatMap fun l => submitControl ch s.cfg l .bhRlfIndication)
    else (s, [])
  | .mtRlfAll =>
    if s.established && !s.cfg.isMt && s.cfg.sendRlfDetection then
      ({ s with links := { s.links with detSent := s.cfg.duLinks } },
        s.cfg.duLinks.flatMap fun l => submitControl ch s.cfg l .bhRlfDetection)
    else (s, [])
  | .mtRlfRecovered =>
    if s.established && !s.cfg.isMt then
      ({ s with links := { s.links with detSent := [] } },
        s.links.detSent.flatMap fun l => submitControl ch s.cfg l .bhRlfRecovery)
    else (s, [])
  | .linkRlf l b =>
    if s.established then ({ s with links := { s.links with rlf := State.setIn s.links.rlf l b } }, [])
    else (s, [])

/-- The BAP entity. `init` is the configuration of a not established entity. -/
def machine (ch : Choice) (src : FcSource) (init : Config) : Machine State Input Output :=
  ⟨⟨false, init, {}⟩, step ch src init⟩

/-! ## Theorems -/

section Theorems

variable {ch : Choice} {src : FcSource} {init : Config} {s : State}

/-- Clause 5.2.2: a BAP Data PDU whose DESTINATION is an own BAP address (for the ingress
link) is delivered to the upper layers, header removed. -/
theorem rx_own_delivered (hs : s.established = true) (link : LinkId) (chan : ChanId)
    (h : DataHeader) (sdu : Bytes) (hown : s.cfg.own link h.dest = true) :
    step ch src init s (.rxPdu link chan (h.encode ++ sdu)) = (s, [.deliverUp sdu]) := by
  have hd := BapPdu.decode_encode (.data h sdu)
  simp only [BapPdu.encode] at hd
  simp [step, hs, rx, hd, hown]

/-- Clause 5.2.2: any other BAP Data PDU is passed, header included, to the transmitting part
of the collocated BAP entity. -/
theorem rx_foreign_forwarded (hs : s.established = true) (link : LinkId) (chan : ChanId)
    (h : DataHeader) (sdu : Bytes) (hown : s.cfg.own link h.dest = false) :
    step ch src init s (.rxPdu link chan (h.encode ++ sdu)) =
      (s, [.toCollocated link chan h sdu]) := by
  have hd := BapPdu.decode_encode (.data h sdu)
  simp only [BapPdu.encode] at hd
  simp [step, hs, rx, hd, hown]

/-- Delivery and forwarding are exclusive and exhaustive: a data PDU produces exactly one of
the two outputs, and the entity state is unchanged. -/
theorem rx_data_one_output (hs : s.established = true) (link : LinkId) (chan : ChanId)
    (h : DataHeader) (sdu : Bytes) :
    (step ch src init s (.rxPdu link chan (h.encode ++ sdu))).1 = s ∧
    ((step ch src init s (.rxPdu link chan (h.encode ++ sdu))).2 = [.deliverUp sdu] ∨
     (step ch src init s (.rxPdu link chan (h.encode ++ sdu))).2 = [.toCollocated link chan h sdu]) := by
  cases hown : s.cfg.own link h.dest
  · rw [rx_foreign_forwarded hs link chan h sdu hown]; exact ⟨rfl, Or.inr rfl⟩
  · rw [rx_own_delivered hs link chan h sdu hown]; exact ⟨rfl, Or.inl rfl⟩

/-- Clause 5.5: a control PDU with a reserved PDU type is discarded and changes nothing. -/
theorem rx_reserved_discarded (hs : s.established = true) (link : LinkId) (chan : ChanId)
    (b : UInt8) (body : Bytes) (hd : Bytes.field b 8 1 = 0) (hr : 6 ≤ Bytes.field b 4 4) :
    step ch src init s (.rxPdu link chan (b :: body)) = (s, [.discard .invalid]) := by
  obtain ⟨e, he⟩ := ControlPdu.decode_reserved b body hd hr
  have hb : BapPdu.decode (b :: body) = .error e := by
    simp only [BapPdu.decode, hd, show (0:Nat) ≠ 1 by decide, ite_false, he]; rfl
  simp [step, hs, rx, hb, hd]

/-- Clause 5.4.2: a BH RLF detection indication makes the ingress link unavailable for
routing (clause 5.2.1.3), and a BH RLF recovery indication makes it available again (when
the link is not itself in BH RLF). -/
theorem rx_detection_unavailable (hs : s.established = true) (link : LinkId) (chan : ChanId) :
    ((step ch src init s (.rxPdu link chan ControlPdu.bhRlfDetection.encode)).1).links.up link = false := by
  have hd := ControlPdu.decode_encode .bhRlfDetection
  have hb : BapPdu.decode ControlPdu.bhRlfDetection.encode = .ok (.control .bhRlfDetection) := by
    exact BapPdu.decode_encode (.control .bhRlfDetection)
  simp only [step, hs, rx, hb, ite_true, Links.up]
  have := State.setIn_true_mem s.links.peerDown link
  simp [this]

theorem rx_recovery_available (hs : s.established = true) (link : LinkId) (chan : ChanId)
    (hr : link ∉ s.links.rlf) :
    ((step ch src init s (.rxPdu link chan ControlPdu.bhRlfRecovery.encode)).1).links.up link = true := by
  have hb : BapPdu.decode ControlPdu.bhRlfRecovery.encode = .ok (.control .bhRlfRecovery) := by
    exact BapPdu.decode_encode (.control .bhRlfRecovery)
  simp only [step, hs, rx, hb, ite_true, Links.up]
  have := State.setIn_false_not_mem s.links.peerDown link
  simp [this, hr]

/-- A BH RLF indication is passed to the upper layers with the ingress link. -/
theorem rx_rlf_indication_up (hs : s.established = true) (link : LinkId) (chan : ChanId) :
    step ch src init s (.rxPdu link chan ControlPdu.bhRlfIndication.encode) =
      (s, [.rlfIndicationUp link]) := by
  have hb : BapPdu.decode ControlPdu.bhRlfIndication.encode = .ok (.control .bhRlfIndication) := by
    exact BapPdu.decode_encode (.control .bhRlfIndication)
  simp [step, hs, rx, hb]

/-- Routing never selects a link that is down (BH RLF or reported by the peer), except for the
default UL channel of clause 5.2.1.3, first bullet. -/
theorem route_avoids_down (cfg : Config) (lk : Links) (fromUpper toNonF1 : Bool) (hdr : DataHeader)
    (d : RouteDecision) (h : route ch cfg lk fromUpper toNonF1 hdr = some d)
    (hu : useDefaultLink cfg fromUpper = false) : lk.up d.link = true := by
  rcases route_cases ch cfg lk fromUpper toNonF1 hdr d h with
    ⟨h1, _⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, _, _, hx⟩
  · rw [hu] at h1; cases h1
  · exact (routeExact_mem hx).elim fun _ ⟨_, _, _, h3, _⟩ => h3
  · exact (routeDest_mem hx).elim fun _ ⟨_, _, _, h3, _⟩ => h3
  · unfold routeReroute at hx
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨e, he, hd⟩ := hx
    have hm := List.mem_filter.mp (ch.mem _ _ he)
    simp only [Bool.and_eq_true] at hm
    rw [← hd]; exact hm.2.1

/-- Clause 5.2.1.1: the BAP PDU submitted for an SDU is the BAP header followed by the SDU,
and decodes back to them. -/
theorem txSdu_decodes (cfg : Config) (lk : Links) (k : SduKind) (sdu : Bytes) (l : LinkId)
    (c : ChanId) (pdu : Bytes) (h : Output.toLower l c pdu ∈ txSdu ch cfg lk k sdu) :
    ∃ hdr, BapPdu.decode pdu = .ok (.data hdr sdu) := by
  unfold txSdu at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · unfold unrouted at h; split at h <;> simp at h
    · split at h
      · simp at h
      · simp only [List.mem_singleton, Output.toLower.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        exact ⟨_, BapPdu.decode_encode (.data _ sdu)⟩

/-- The same for a forwarded data packet. -/
theorem txPacket_decodes (cfg : Config) (lk : Links) (i : LinkId) (ic : ChanId) (hdr : DataHeader)
    (sdu : Bytes) (l : LinkId) (c : ChanId) (pdu : Bytes)
    (h : Output.toLower l c pdu ∈ txPacket ch cfg lk i ic hdr sdu) :
    ∃ hdr', BapPdu.decode pdu = .ok (.data hdr' sdu) := by
  unfold txPacket at h
  dsimp only at h
  split at h
  · unfold unrouted at h; split at h <;> simp at h
  · split at h
    · simp at h
    · simp only [List.mem_singleton, Output.toLower.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨_, BapPdu.decode_encode (.data _ sdu)⟩

/-- Without a boundary node and without re-routing, forwarding does not change the header. -/
theorem txPacket_header_unchanged (cfg : Config) (lk : Links) (i : LinkId) (ic : ChanId)
    (hdr : DataHeader) (sdu : Bytes) (l : LinkId) (c : ChanId) (pdu : Bytes)
    (hb : cfg.boundary = false) (hr : (cfg.isMt && cfg.reroutingEnable) = false)
    (h : Output.toLower l c pdu ∈ txPacket ch cfg lk i ic hdr sdu) :
    pdu = hdr.encode ++ sdu := by
  unfold txPacket at h
  dsimp only at h
  rw [rewriteHeader_nonBoundary cfg i hdr hb] at h
  dsimp only at h
  split at h
  · unfold unrouted at h; split at h <;> simp at h
  · rename_i d hd
    split at h
    · simp at h
    · simp only [List.mem_singleton, Output.toLower.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      rcases route_cases ch cfg lk false false hdr d hd with
        ⟨_, _, _, _, hn⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, h1, h2, _⟩
      · simp [hn]
      · simp [(routeExact_mem hx).elim fun _ ⟨_, _, _, _, hn⟩ => hn]
      · simp [(routeDest_mem hx).elim fun _ ⟨_, _, _, _, hn⟩ => hn]
      · rw [h1, h2] at hr; cases hr

/-- Control PDUs submitted by the entity decode to the control PDU asked for. -/
theorem submitControl_decodes (cfg : Config) (l : LinkId) (c : ControlPdu) (l' : LinkId)
    (chan : ChanId) (pdu : Bytes) (h : Output.toLower l' chan pdu ∈ submitControl ch cfg l c) :
    BapPdu.decode pdu = .ok (.control c) := by
  unfold submitControl at h
  split at h
  · simp only [List.mem_singleton, Output.toLower.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact BapPdu.decode_encode (.control c)
  · simp at h

end Theorems

end FiveGLean.TS38340
