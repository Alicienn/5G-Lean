/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.Broadcast

/-!
# TS 24.587 clauses 6.2.6 and 6.2.8: discovering the V2X application server and MBS parameters

The configuration of clause 5.2.4 is a list of entries. Discovery walks a list of priority
levels, each a predicate on the entries, and takes the first entry of the first level that has
one. FQDN resolution (DNS) is uninterpreted.
-/

namespace FiveGLean.TS24587.Uu

open FiveGLean.TS24587.IE (Family)

abbrev Plmn := Nat

inductive Host where
  | ip (address : Nat)
  | fqdn (name : Nat)
  deriving Repr, DecidableEq

inductive Transport where
  | udp
  | tcp
  deriving Repr, DecidableEq

/-- The type of a V2X message: IP data, or non-IP data of a message family. -/
inductive DataType where
  | ip
  | nonIp (family : Family)
  deriving Repr, DecidableEq

structure Port where
  transport : Transport
  number : Nat
  deriving Repr, DecidableEq

/-- A configuration entry: a mapping rule of a service (`service` set), a default server
address (`service` empty, `dataType` set) or a server for messages without a service
identifier (both empty). -/
structure Entry where
  plmn : Plmn
  area : Option Area := none
  service : Option ServiceId := none
  dataType : Option DataType := none
  host : Host
  /-- UDP or TCP for uplink transport. -/
  uplink : Option Port := none
  /-- UDP or TCP for downlink transport. -/
  downlink : Option Port := none
  deriving Repr, DecidableEq

structure Query where
  plmn : Plmn
  area : Area
  /-- The service identifier of the message, if any. -/
  service : Option ServiceId
  dataType : DataType
  deriving Repr, DecidableEq

abbrev Level := Entry → Bool

def Host.isIp : Host → Bool
  | .ip _ => true
  | .fqdn _ => false

/-- The area of a level: the UE's one, or none at all. -/
def atArea (e : Entry) (q : Query) (local_ : Bool) : Bool :=
  e.plmn == q.plmn && (if local_ then e.area == some q.area else e.area == none)

/-- The entry of the message's service with a port for the direction. -/
def mappingLevel (q : Query) (port : Entry → Option Port) (local_ ip : Bool) : Level := fun e =>
  atArea e q local_ && q.service.isSome && e.service == q.service && e.host.isIp == ip &&
    (port e).isSome

/-- The default entry of the message's type of data. -/
def defaultLevel (q : Query) (port : Entry → Option Port) (local_ ip : Bool) : Level := fun e =>
  atArea e q local_ && q.service.isSome && e.service == none && e.dataType == some q.dataType &&
    e.host.isIp == ip && (port e).isSome

/-- An entry for messages without a service identifier. -/
def unidentifiedLevel (q : Query) (local_ ip : Bool) : Level := fun e =>
  atArea e q local_ && q.service.isNone && e.service == none && e.dataType == none &&
    e.host.isIp == ip

/-- Local area first, then PLMN wide; an IP address before an FQDN. -/
def fourSteps (level : Bool → Bool → Level) : List Level :=
  [level true true, level true false, level false true, level false false]

/-- The service mapping rules for the uplink, in priority order. -/
@[req "REQ-24587-6.2.6.1-005" "REQ-24587-6.2.6.1-006" "REQ-24587-6.2.6.1-007"
  "REQ-24587-6.2.6.1-008"]
def uplinkMappingLevels (q : Query) : List Level := fourSteps (mappingLevel q (·.uplink))

/-- The default addresses for IP data, for the uplink. -/
@[req "REQ-24587-6.2.6.1-009" "REQ-24587-6.2.6.1-010" "REQ-24587-6.2.6.1-011"
  "REQ-24587-6.2.6.1-012"]
def uplinkDefaultIpLevels (q : Query) : List Level :=
  fourSteps (defaultLevel { q with dataType := .ip } (·.uplink))

/-- The default addresses for non-IP data of the message family, for the uplink. -/
@[req "REQ-24587-6.2.6.1-013" "REQ-24587-6.2.6.1-014" "REQ-24587-6.2.6.1-015"
  "REQ-24587-6.2.6.1-016"]
def uplinkDefaultNonIpLevels (q : Query) : List Level :=
  match q.dataType with
  | .ip => []
  | .nonIp _ => fourSteps (defaultLevel q (·.uplink))

/-- Messages without a service identifier. -/
@[req "REQ-24587-6.2.6.1-017" "REQ-24587-6.2.6.1-018" "REQ-24587-6.2.6.1-019"
  "REQ-24587-6.2.6.1-020"]
def uplinkUnidentifiedLevels (q : Query) : List Level := fourSteps (unidentifiedLevel q)

@[req "REQ-24587-6.2.6.1-022" "REQ-24587-6.2.6.1-023" "REQ-24587-6.2.6.1-024"
  "REQ-24587-6.2.6.1-025"]
def downlinkMappingLevels (q : Query) : List Level := fourSteps (mappingLevel q (·.downlink))

@[req "REQ-24587-6.2.6.1-026" "REQ-24587-6.2.6.1-027" "REQ-24587-6.2.6.1-028"
  "REQ-24587-6.2.6.1-029"]
def downlinkDefaultIpLevels (q : Query) : List Level :=
  fourSteps (defaultLevel { q with dataType := .ip } (·.downlink))

@[req "REQ-24587-6.2.6.1-030" "REQ-24587-6.2.6.1-031" "REQ-24587-6.2.6.1-032"
  "REQ-24587-6.2.6.1-033"]
def downlinkDefaultNonIpLevels (q : Query) : List Level :=
  match q.dataType with
  | .ip => []
  | .nonIp _ => fourSteps (defaultLevel q (·.downlink))

/-- The first entry of the first level that has one. -/
def firstMatch (levels : List Level) (cfg : List Entry) : Option Entry :=
  levels.findSome? fun l => cfg.find? l

/-- Whether the message carries IP data selects which defaults are tried. -/
def defaultLevels (q : Query) (ip nonIp : Query → List Level) : List Level :=
  match q.dataType with
  | .ip => ip q
  | .nonIp _ => nonIp q

@[req "REQ-24587-6.2.6.1-004"]
def discoverUplink (cfg : List Entry) (q : Query) : Option Entry :=
  firstMatch (uplinkMappingLevels q ++
    defaultLevels q uplinkDefaultIpLevels uplinkDefaultNonIpLevels ++
    uplinkUnidentifiedLevels q) cfg

@[req "REQ-24587-6.2.6.1-021"]
def discoverDownlink (cfg : List Entry) (q : Query) : Option Entry :=
  firstMatch (downlinkMappingLevels q ++
    defaultLevels q downlinkDefaultIpLevels downlinkDefaultNonIpLevels) cfg

theorem firstMatch_mem (levels : List Level) (cfg : List Entry) (e : Entry)
    (h : firstMatch levels cfg = some e) : e ∈ cfg ∧ ∃ l ∈ levels, l e = true := by
  unfold firstMatch at h
  obtain ⟨l, hl, he⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨List.mem_of_find?_eq_some he, l, hl, List.find?_some he⟩

/-- A rule of the service for the UE's area with an IP address wins over everything else. -/
theorem local_rule_wins (cfg : List Entry) (q : Query) (e : Entry)
    (h : cfg.find? (mappingLevel q (·.uplink) true true) = some e) :
    discoverUplink cfg q = some e := by
  simp [discoverUplink, firstMatch, uplinkMappingLevels, fourSteps, h]

/-- The address to use: the IP address of the entry, or the one DNS gives for its FQDN. -/
def resolve (dns : Nat → Option Nat) : Host → Option Nat
  | .ip a => some a
  | .fqdn n => dns n

/-- Discovery is done again after a change of registered PLMN, or on leaving the area the
server in use is associated with. -/
@[req "REQ-24587-6.2.6.1-034" "REQ-24587-6.2.6.1-035"]
def mustRediscover (e : Entry) (plmn : Plmn) (location : Area) : Bool :=
  e.plmn != plmn || e.area.any (· != location)

theorem rediscover_after_plmn_change (e : Entry) (p : Plmn) (a : Area) (h : e.plmn ≠ p) :
    mustRediscover e p a = true := by
  simp [mustRediscover, h]

/-! ## The discovery procedure (clause 6.2.6.2) -/

/-- How the server is discovered in the registered PLMN. -/
inductive Method where
  | viaMbs
  | configured
  deriving Repr, DecidableEq

/-- A PLMN with a V2X AS MBS configuration uses the MBS procedure. -/
@[req "REQ-24587-6.2.6.1-001" "REQ-24587-6.2.6.1-002" "REQ-24587-6.2.6.1-003"]
def discoveryMethod (hasAsMbsConfig : Bool) : Method :=
  if hasAsMbsConfig then .viaMbs else .configured

/-- The MBS procedure is initiated only when the UE is configured for V2X over Uu in the
serving PLMN and that PLMN has a V2X AS MBS configuration. -/
@[req "REQ-24587-6.2.6.2.1-001" "REQ-24587-6.2.6.2.1-002" "REQ-24587-6.2.6.2.1-003"]
def mayUseMbsDiscovery (uuPlmns : List Plmn) (asMbsPlmns : List Plmn) (serving : Plmn) : Bool :=
  uuPlmns.contains serving && asMbsPlmns.contains serving

/-- Server information received over MBS should be used only while registered in the PLMN it
came from. -/
@[req "REQ-24587-6.2.6.2.1-004"]
def usableServerInfo (receivedIn registered : Plmn) : Bool := receivedIn == registered

structure AsMbsConfig where
  tmgi : Nat
  multicastIp : Nat
  port : Nat
  deriving Repr, DecidableEq

structure ListenSpec where
  tmgi : Nat
  ip : Nat
  port : Nat
  deriving Repr, DecidableEq

/-- The UE listens to the MBS radio bearer of the TMGI on the configured multicast address and
port. -/
@[req "REQ-24587-6.2.6.2.2-001" "REQ-24587-6.2.6.2.2-002" "REQ-24587-6.2.6.2.2-003"]
def listenFor (c : AsMbsConfig) : ListenSpec := ⟨c.tmgi, c.multicastIp, c.port⟩

/-- A server given as an FQDN is resolved by DNS. -/
@[req "REQ-24587-6.2.6.2.2-004"]
def serverFromMbs (dns : Nat → Option Nat) (info : List (ServiceId × Host)) (s : ServiceId) :
    Option Nat :=
  (info.find? (·.1 == s)).bind fun p => resolve dns p.2

/-! ## V2X MBS parameters (clause 6.2.8) -/

/-- An "m=" line of the application/vnd.3gpp.5gsv2x media type: its type of data, port and
the address of the "c=" line that applies to it. -/
structure MediaLine where
  dataType : DataType
  address : Nat
  port : Nat
  deriving Repr, DecidableEq

structure MbsConfig where
  /-- The service of an entry of the authorised list; empty for the default configuration. -/
  service : Option ServiceId := none
  /-- Configuration for messages without a service identifier. -/
  unidentified : Bool := false
  plmn : Plmn
  tmgi : Nat
  media : List MediaLine
  deriving Repr, DecidableEq

def MbsConfig.offers (c : MbsConfig) (t : DataType) : Bool := c.media.any (·.dataType == t)

/-- All configurations of the service that offer the type of data. -/
@[req "REQ-24587-6.2.8-002" "REQ-24587-6.2.8-004" "REQ-24587-6.2.8-005"
  "REQ-24587-6.2.8-006"]
def serviceConfigs (cfg : List MbsConfig) (q : Query) : List MbsConfig :=
  cfg.filter fun c => c.plmn == q.plmn && q.service.isSome && c.service == q.service &&
    c.offers q.dataType

/-- All default configurations that offer the type of data. -/
@[req "REQ-24587-6.2.8-008" "REQ-24587-6.2.8-010"]
def defaultConfigs (cfg : List MbsConfig) (q : Query) : List MbsConfig :=
  cfg.filter fun c => c.plmn == q.plmn && q.service.isSome && c.service == none &&
    !c.unidentified && c.offers q.dataType

@[req "REQ-24587-6.2.8-012"]
def unidentifiedConfigs (cfg : List MbsConfig) (q : Query) : List MbsConfig :=
  cfg.filter fun c => c.plmn == q.plmn && q.service.isNone && c.unidentified

/-- In priority order: the service's configurations, else the default ones, and for a message
without identifier its own; every matching one is used. -/
@[req "REQ-24587-6.2.8-001" "REQ-24587-6.2.8-003" "REQ-24587-6.2.8-007"
  "REQ-24587-6.2.8-009"]
def mbsConfigs (cfg : List MbsConfig) (q : Query) : List MbsConfig :=
  if q.service.isNone then unidentifiedConfigs cfg q
  else if (serviceConfigs cfg q).isEmpty then defaultConfigs cfg q
  else serviceConfigs cfg q

@[req "REQ-24587-6.2.8-011" "REQ-24587-6.2.8-013"]
theorem mbsConfigs_default (cfg : List MbsConfig) (q : Query) (h : q.service.isSome = true)
    (hn : serviceConfigs cfg q = []) : mbsConfigs cfg q = defaultConfigs cfg q := by
  have hf : q.service.isNone = false := by
    cases hq : q.service <;> simp_all
  simp [mbsConfigs, hf, hn]

theorem mbsConfigs_service (cfg : List MbsConfig) (q : Query) (h : q.service.isSome = true)
    (hn : serviceConfigs cfg q ≠ []) : mbsConfigs cfg q = serviceConfigs cfg q := by
  have hf : q.service.isNone = false := by
    cases hq : q.service <;> simp_all
  simp [mbsConfigs, hf, hn]

end FiveGLean.TS24587.Uu
