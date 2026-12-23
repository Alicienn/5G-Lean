/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.ServerDiscovery

/-!
# TS 24.587 clauses 6.2.2 to 6.2.5 and 6.2.7: V2X communication over Uu

The UE sends and receives V2X messages with the V2X application server over a PDU session,
with UDP, TCP or MBS. Sockets and IP stacks are not modelled: a sent unit records its
transport, destination and data.
-/

namespace FiveGLean.TS24587.Uu

open FiveGLean.TS24587.IE (Family)

inductive PduSessionType where
  | ipv4
  | ipv6
  | ipv4v6
  | unstructured
  deriving Repr, DecidableEq

def PduSessionType.isIp : PduSessionType → Bool
  | .unstructured => false
  | _ => true

/-- A V2X service identifier to PDU session parameters mapping rule. -/
structure PduSessionRule where
  service : ServiceId
  sessionType : PduSessionType
  sscMode : Option Nat := none
  snssai : Option Nat := none
  dnn : Option Nat := none
  transport : Option Transport := none
  deriving Repr, DecidableEq

structure UuConfig where
  /-- PLMNs in which the UE is configured to use V2X over Uu. -/
  plmns : List Plmn
  sessionRules : List PduSessionRule
  /-- Services with a server address mapping rule. -/
  addressMapped : List ServiceId
  servers : List Entry
  deriving Repr, DecidableEq

/-- The request to the PDU session selection: the local configuration of TS 24.526. -/
def sessionRule (c : UuConfig) (s : ServiceId) : Option PduSessionRule :=
  c.sessionRules.find? (·.service == s)

@[req "REQ-24587-6.2.2-002" "REQ-24587-6.2.2-003" "REQ-24587-6.2.5-002"
  "REQ-24587-6.2.5-003"]
theorem sessionRule_of_service (c : UuConfig) (s : ServiceId) (r : PduSessionRule)
    (h : sessionRule c s = some r) : r ∈ c.sessionRules ∧ r.service = s := by
  unfold sessionRule at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A message from the upper layers. -/
structure UpperMessage where
  service : ServiceId
  data : List UInt8
  dataType : DataType
  deriving Repr, DecidableEq

structure Unit where
  transport : Transport
  address : Nat
  port : Nat
  data : List UInt8
  deriving Repr, DecidableEq

inductive Uplink where
  /-- Not configured in the registered PLMN. -/
  | notConfigured
  /-- The server address cannot be discovered. -/
  | notPossible
  /-- No rule of the specification applies. -/
  | unspecified
  | send (rule : PduSessionRule) (connectFirst : Bool) (u : Unit)
  deriving Repr, DecidableEq

/-- The server entry and resolved address of a message for the uplink. -/
def uplinkAddress (c : UuConfig) (dns : Nat → Option Nat) (q : Query) : Option (Nat × Port) :=
  (discoverUplink c.servers q).bind fun e =>
    match resolve dns e.host, e.uplink with
    | some a, some p => some (a, p)
    | _, _ => none

/-- Uplink transmission. For an IP session the service needs an address mapping rule; an
unstructured session carries non-IP data in UDP. TCP connections are established first. -/
@[req "REQ-24587-6.2.2-001" "REQ-24587-6.2.2-004" "REQ-24587-6.2.2-005"
  "REQ-24587-6.2.2-006"]
def transmitUplink (c : UuConfig) (dns : Nat → Option Nat) (plmn : Plmn) (area : Area)
    (connected : List (Nat × Nat)) (m : UpperMessage) : Uplink :=
  if !c.plmns.contains plmn then .notConfigured
  else match sessionRule c m.service with
    | none => .unspecified
    | some r =>
      if r.sessionType.isIp && !c.addressMapped.contains m.service then .unspecified
      else if !r.sessionType.isIp && m.dataType == .ip then .unspecified
      else match uplinkAddress c dns ⟨plmn, area, some m.service, m.dataType⟩ with
        | none => .notPossible
        | some (a, p) =>
          let t := if r.sessionType.isIp then p.transport else .udp
          .send r (t == .tcp && !connected.contains (a, p.number)) ⟨t, a, p.number, m.data⟩

/-- In a PLMN where the UE is not configured nothing is sent. -/
theorem uplink_not_configured (c : UuConfig) (dns : Nat → Option Nat) (p : Plmn) (a : Area)
    (k : List (Nat × Nat)) (m : UpperMessage) (h : c.plmns.contains p = false) :
    transmitUplink c dns p a k m = .notConfigured := by
  unfold transmitUplink
  rw [ite_eq_left (by rw [h]; rfl)]

/-- What is sent carries the message of the upper layers unchanged, to the discovered address
and port, and a TCP connection is set up first when there is none. -/
@[req "REQ-24587-6.2.2-008" "REQ-24587-6.2.2-009" "REQ-24587-6.2.2-012"
  "REQ-24587-6.2.2-013"]
theorem uplink_carries_message (c : UuConfig) (dns : Nat → Option Nat) (p : Plmn) (a : Area)
    (k : List (Nat × Nat)) (m : UpperMessage) (r : PduSessionRule) (conn : Bool) (u : Unit)
    (h : transmitUplink c dns p a k m = .send r conn u) :
    u.data = m.data ∧ (conn = true ↔ u.transport = .tcp ∧ (u.address, u.port) ∉ k) := by
  unfold transmitUplink at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  simp only [Uplink.send.injEq] at h
  obtain ⟨_, rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  simp

@[req "REQ-24587-6.2.2-007" "REQ-24587-6.2.2-010" "REQ-24587-6.2.2-011"]
theorem uplink_transport (c : UuConfig) (dns : Nat → Option Nat) (p : Plmn) (a : Area)
    (k : List (Nat × Nat)) (m : UpperMessage) (r : PduSessionRule) (conn : Bool) (u : Unit)
    (h : transmitUplink c dns p a k m = .send r conn u) (hi : r.sessionType.isIp = true) :
    ∃ addr port, uplinkAddress c dns ⟨p, a, some m.service, m.dataType⟩ = some (addr, port) ∧
      u.transport = port.transport ∧ u.address = addr := by
  unfold transmitUplink at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  rename_i addr port hq
  simp only [Uplink.send.injEq] at h
  obtain ⟨rfl, _, rfl⟩ := h
  exact ⟨addr, port, hq, by simp [hi], rfl⟩

@[req "REQ-24587-6.2.2-014" "REQ-24587-6.2.2-015" "REQ-24587-6.2.2-016"]
theorem uplink_unstructured (c : UuConfig) (dns : Nat → Option Nat) (p : Plmn) (a : Area)
    (k : List (Nat × Nat)) (m : UpperMessage) (r : PduSessionRule) (conn : Bool) (u : Unit)
    (h : transmitUplink c dns p a k m = .send r conn u) (hi : r.sessionType = .unstructured) :
    u.transport = .udp ∧ u.data = m.data ∧ m.dataType ≠ .ip := by
  unfold transmitUplink at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  rename_i hu
  split at h; · simp at h
  simp only [Uplink.send.injEq] at h
  obtain ⟨rfl, _, rfl⟩ := h
  refine ⟨by simp [hi, PduSessionType.isIp], rfl, ?_⟩
  simpa [hi, PduSessionType.isIp] using hu

/-! ## The V2X application server (clauses 6.2.3, 6.2.4 and 6.2.7) -/

/-- A configured port of the server for messages of a type of data. -/
structure PortBinding where
  port : Port
  dataType : DataType
  deriving Repr, DecidableEq

structure ServerConfig where
  uplink : List PortBinding := []
  downlink : List PortBinding := []
  /-- Unstructured PDU session data are handled over N6. -/
  unstructured : Bool := false
  multicast : List (Nat × Port × DataType) := []
  deriving Repr, DecidableEq

/-- Different types of data, and different message families, have different ports. -/
def distinctPorts (bs : List PortBinding) : Bool :=
  bs.all fun a => bs.all fun b => a.port != b.port || a.dataType == b.dataType

/-- At least one kind of transport is configured, with distinct ports per type of data. -/
@[req "REQ-24587-6.2.7-001" "REQ-24587-6.2.7-002" "REQ-24587-6.2.7-003"
  "REQ-24587-6.2.7-004"]
def ServerConfig.valid (c : ServerConfig) : Bool :=
  (!c.uplink.isEmpty || !c.downlink.isEmpty || c.unstructured) &&
    distinctPorts c.uplink && distinctPorts c.downlink

@[req "REQ-24587-6.2.7-005" "REQ-24587-6.2.7-006" "REQ-24587-6.2.4-001"]
theorem unstructured_only_valid : ServerConfig.valid { unstructured := true } = true := by decide

/-- With distinct ports the port of a received message tells its type of data and family. -/
@[req "REQ-24587-6.2.7-007" "REQ-24587-6.2.7-008" "REQ-24587-6.2.4-002"
  "REQ-24587-6.2.4-003"]
theorem port_determines_type (bs : List PortBinding) (h : distinctPorts bs = true)
    (a b : PortBinding) (ha : a ∈ bs) (hb : b ∈ bs) (hp : a.port = b.port) :
    a.dataType = b.dataType := by
  simp only [distinctPorts, List.all_eq_true] at h
  have := h a ha b hb
  simpa [hp] using this

/-- The server extracts the V2X message of a unit received on a configured uplink port; TCP
connections are accepted. -/
@[req "REQ-24587-6.2.3-001" "REQ-24587-6.2.3-002"]
def serverReceive (c : ServerConfig) (u : Unit) : Option (List UInt8 × DataType) :=
  (c.uplink.find? fun b => b.port == ⟨u.transport, u.port⟩).map fun b => (u.data, b.dataType)

/-- Data of an unstructured session arrives in UDP over the N6 tunnel with its family. -/
@[req "REQ-24587-6.2.3-003"]
def serverReceiveUnstructured (c : ServerConfig) (data : List UInt8) (family : Option Family) :
    Option (List UInt8 × Option Family) :=
  if c.unstructured then some (data, family) else none

structure Downlink where
  transport : Transport
  destination : Nat
  port : Nat
  data : List UInt8
  /-- Unstructured data is encapsulated in IP type data. -/
  encapsulated : Bool := false
  connectFirst : Bool := false
  deriving Repr, DecidableEq

def downlinkPort (c : ServerConfig) (t : Transport) (d : DataType) : Option Nat :=
  (c.downlink.find? fun b => b.port.transport == t && b.dataType == d).map (·.port.number)

/-- Unicast transmission to the UE: UDP or TCP on the configured port for the type and family,
unstructured data encapsulated in IP, a TCP connection set up when there is none. -/
@[req "REQ-24587-6.2.4-004" "REQ-24587-6.2.4-005" "REQ-24587-6.2.4-006"
  "REQ-24587-6.2.4-007"]
def serverSend (c : ServerConfig) (t : Transport) (ueIp : Nat) (connected : Bool)
    (unstructured : Bool) (d : DataType) (data : List UInt8) : Option Downlink :=
  (downlinkPort c t d).map fun p =>
    { transport := t, destination := ueIp, port := p, data := data,
      encapsulated := unstructured && t == .udp,
      connectFirst := t == .tcp && !connected }

@[req "REQ-24587-6.2.4-008" "REQ-24587-6.2.4-011" "REQ-24587-6.2.4-012"
  "REQ-24587-6.2.4-013"]
theorem serverSend_addresses (c : ServerConfig) (t : Transport) (ip : Nat) (k u : Bool)
    (d : DataType) (data : List UInt8) (m : Downlink) (h : serverSend c t ip k u d data = some m) :
    m.destination = ip ∧ m.data = data ∧ downlinkPort c t d = some m.port ∧
      (m.connectFirst = true ↔ t = .tcp ∧ k = false) := by
  unfold serverSend at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, rfl, hp, by simp⟩

/-- Over MBS the message goes to the multicast address and port of the type and family. -/
@[req "REQ-24587-6.2.4-009" "REQ-24587-6.2.4-010"]
def serverSendMbs (c : ServerConfig) (d : DataType) (data : List UInt8) : Option Downlink :=
  (c.multicast.find? (·.2.2 == d)).map fun e =>
    { transport := e.2.1.transport, destination := e.1, port := e.2.1.number, data := data }

/-! ## Reception by the UE (clause 6.2.5) -/

structure UeReceiveRequest where
  service : ServiceId
  dataType : DataType
  deriving Repr, DecidableEq

inductive Receive where
  | notConfigured
  | notPossible
  /-- The UE listens for UDP on the port, or for TCP on the connection it sets up. -/
  | listen (transport : Transport) (address : Option Nat) (port : Nat) (connectFirst : Bool)
  deriving Repr, DecidableEq

/-- Unicast reception: the server address for the downlink is discovered when the service has a
mapping rule, else the steps go on with the configured port. -/
@[req "REQ-24587-6.2.5-001" "REQ-24587-6.2.5-004" "REQ-24587-6.2.5-005"
  "REQ-24587-6.2.5-006"]
def receiveUnicast (c : UuConfig) (dns : Nat → Option Nat) (plmn : Plmn) (area : Area)
    (connected : List (Nat × Nat)) (downlinkDefault : Port) (r : UeReceiveRequest) : Receive :=
  if !c.plmns.contains plmn then .notConfigured
  else if c.addressMapped.contains r.service then
    match (discoverDownlink c.servers ⟨plmn, area, some r.service, r.dataType⟩).bind
        fun e => (resolve dns e.host).bind fun a => e.downlink.map fun p => (a, p) with
    | none => .notPossible
    | some (a, p) =>
      .listen p.transport (some a) p.number (p.transport == .tcp && !connected.contains (a, p.number))
  else .listen downlinkDefault.transport none downlinkDefault.number false

/-- Without a mapping rule the UE listens on the configured port. -/
@[req "REQ-24587-6.2.5-007" "REQ-24587-6.2.5-008" "REQ-24587-6.2.5-009"]
theorem receive_without_mapping (c : UuConfig) (dns : Nat → Option Nat) (p : Plmn) (a : Area)
    (k : List (Nat × Nat)) (d : Port) (r : UeReceiveRequest) (hp : c.plmns.contains p = true)
    (hm : c.addressMapped.contains r.service = false) :
    receiveUnicast c dns p a k d r = .listen d.transport none d.number false := by
  unfold receiveUnicast
  rw [ite_eq_right (by rw [hp]; simp), ite_eq_right (by rw [hm]; simp)]

/-- A TCP server not yet connected is connected to before listening. -/
@[req "REQ-24587-6.2.5-010" "REQ-24587-6.2.5-011"]
theorem receive_tcp_connects (c : UuConfig) (dns : Nat → Option Nat) (p : Plmn) (a : Area)
    (k : List (Nat × Nat)) (d : Port) (r : UeReceiveRequest) (ad n : Nat) (conn : Bool)
    (h : receiveUnicast c dns p a k d r = .listen .tcp (some ad) n conn) :
    conn = true ↔ (ad, n) ∉ k := by
  unfold receiveUnicast at h
  split at h; · simp at h
  split at h
  · split at h
    · simp at h
    · simp only [Receive.listen.injEq, Option.some.injEq] at h
      obtain ⟨ht, rfl, rfl, rfl⟩ := h
      simp [ht]
  · simp at h

/-- An unstructured session with non-IP data is handled as UDP with IP encapsulation. -/
@[req "REQ-24587-6.2.5-012"]
def receiveTransport (s : PduSessionType) (d : DataType) (t : Transport) : Transport :=
  if s == .unstructured && d != .ip then .udp else t

/-! ### Reception over MBS -/

/-- With a PLMN outside the configured list nothing is received. -/
@[req "REQ-24587-6.2.5-013"]
def mbsConfigured (c : UuConfig) (plmn : Plmn) : Bool := c.plmns.contains plmn

/-- The V2X MBS configurations to use, found by clause 6.2.8. -/
@[req "REQ-24587-6.2.5-014"]
def mbsFor (cfg : List MbsConfig) (plmn : Plmn) (area : Area) (r : UeReceiveRequest) :
    List MbsConfig :=
  mbsConfigs cfg ⟨plmn, area, some r.service, r.dataType⟩

/-- The addresses and ports the UE listens to for UDP packets: the "c=" and "m=" lines of the
type of data, and for non-IP data of the message family, on the TMGI of each configuration. -/
@[req "REQ-24587-6.2.5-015" "REQ-24587-6.2.5-016" "REQ-24587-6.2.5-017"
  "REQ-24587-6.2.5-018"]
def mbsListen (configs : List MbsConfig) (d : DataType) : List (Nat × Nat × Nat) :=
  configs.flatMap fun c =>
    (c.media.filter (·.dataType == d)).map fun m => (c.tmgi, m.address, m.port)

/-- Each listened triple is a media line of that type of data in a configuration. -/
@[req "REQ-24587-6.2.5-019" "REQ-24587-6.2.5-020" "REQ-24587-6.2.5-021"
  "REQ-24587-6.2.5-022"]
theorem mbsListen_sound (configs : List MbsConfig) (d : DataType) (t a p : Nat)
    (h : (t, a, p) ∈ mbsListen configs d) :
    ∃ c ∈ configs, c.tmgi = t ∧ ∃ m ∈ c.media, m.dataType = d ∧ m.address = a ∧ m.port = p := by
  simp only [mbsListen, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq,
    Prod.mk.injEq] at h
  obtain ⟨c, hc, m, ⟨hm, hd⟩, ht, ha, hp⟩ := h
  exact ⟨c, hc, ht, m, hm, hd, ha, hp⟩

/-- A UDP packet on a listened address and port gives its data octets to the upper layers. -/
@[req "REQ-24587-6.2.5-023"]
def extractMbs (listening : List (Nat × Nat × Nat)) (tmgi ip port : Nat) (data : List UInt8) :
    Option (List UInt8) :=
  if listening.contains (tmgi, ip, port) then some data else none

/-- Without an MBS configuration the server address for the downlink is discovered, and if it
cannot be, nothing is received. -/
@[req "REQ-24587-6.2.5-024" "REQ-24587-6.2.5-025"]
def fallbackUnicast (c : UuConfig) (dns : Nat → Option Nat) (plmn : Plmn) (area : Area)
    (connected : List (Nat × Nat)) (downlinkDefault : Port) (configs : List MbsConfig)
    (r : UeReceiveRequest) : Option Receive :=
  if configs.isEmpty then
    some (receiveUnicast c dns plmn area connected downlinkDefault r)
  else none

end FiveGLean.TS24587.Uu
