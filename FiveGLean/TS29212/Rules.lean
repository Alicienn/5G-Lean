/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.212 clause 4.3: PCC rules and routing rules on the Gx reference point

The vocabulary shared by the other modules: service data flow filters, PCC rules, IP flow
mobility routing rules and NBIFOM routing rules.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- Traffic direction. -/
inductive Dir where
  | ul | dl
  deriving DecidableEq, Repr

/-- The part of an IP packet that the filters look at. -/
structure Packet where
  dir : Dir
  localAddr : Nat
  remoteAddr : Nat
  protocol : Nat
  localPort : Nat
  remotePort : Nat
  /-- ToS / traffic class octet, used for the DSCP marking of a TDF tunnel. -/
  tos : Nat := 0
  deriving DecidableEq, Repr

/-- A service data flow filter. A field left to `none` is a wildcard. -/
@[req "REQ-29212-4.3.1-010"]
structure Filter where
  direction : Option Dir := none
  localAddr : Option Nat := none
  remoteAddr : Option Nat := none
  protocol : Option Nat := none
  localPort : Option Nat := none
  remotePort : Option Nat := none
  tos : Option Nat := none
  deriving DecidableEq, Repr

/-- A filter field accepts a value when it is wildcarded or equal. -/
def fieldOk (f : Option Nat) (v : Nat) : Bool := f.all (· == v)

/-- The packet matches the filter. -/
def Filter.matches (f : Filter) (p : Packet) : Bool :=
  f.direction.all (· == p.dir) && fieldOk f.localAddr p.localAddr &&
  fieldOk f.remoteAddr p.remoteAddr && fieldOk f.protocol p.protocol &&
  fieldOk f.localPort p.localPort && fieldOk f.remotePort p.remotePort && fieldOk f.tos p.tos

/-- The completely wildcarded filter, used as default packet filter. -/
def Filter.wildcard : Filter := {}

/-- The wildcarded filter matches every packet. -/
@[req "REQ-29212-4.3.1-010"]
theorem Filter.wildcard_matches (p : Packet) : Filter.wildcard.matches p = true := by
  rfl

/-- Flow status of a PCC rule: which gates are open. -/
inductive FlowStatus where
  | enabledUplink | enabledDownlink | enabled | disabled | removed
  deriving DecidableEq, Repr

/-- The gate of a direction is open. -/
@[req "REQ-29212-4.3.1-013" "REQ-29212-4.5.2.3-004"]
def FlowStatus.open (s : FlowStatus) : Dir → Bool
  | .ul => s == .enabledUplink || s == .enabled
  | .dl => s == .enabledDownlink || s == .enabled

/-- Authorized QoS of a PCC rule: QCI, ARP priority level and bitrates. -/
structure Qos where
  qci : Option Nat := none
  arp : Option Nat := none
  mbrUl : Option Nat := none
  mbrDl : Option Nat := none
  gbrUl : Option Nat := none
  gbrDl : Option Nat := none
  deriving DecidableEq, Repr

/-- Charging method flags (online and offline charging). -/
structure ChargingMethod where
  online : Bool
  offline : Bool
  deriving DecidableEq, Repr

/-- The redirect instruction of a PCC rule. -/
structure Redirect where
  /-- `false` encodes `Redirect-Support` = `REDIRECTION_DISABLED`. -/
  enabled : Bool := true
  /-- `Redirect-Address-Type`. -/
  addressType : Option Nat := none
  /-- `Redirect-Server-Address`. -/
  server : Option String := none
  deriving DecidableEq, Repr

/-- The origin of an active rule: provided by the PCRF or predefined in the PCEF. -/
inductive RuleKind where
  | dynamic | predefined
  deriving DecidableEq, Repr

/-- A PCC rule. Every attribute but the name is optional, so that the same record describes a
`Charging-Rule-Definition` which only carries the attributes to change. The rule name is what
references the rule between the PCRF and the PCEF. -/
@[req "REQ-29212-4.3.1-006" "REQ-29212-4.3.1-007" "REQ-29212-4.3.1-014" "REQ-29212-4.3.1-015"]
structure Rule where
  name : String
  serviceId : Option Nat := none
  filters : Option (List Filter) := none
  appId : Option String := none
  precedence : Option Nat := none
  flowStatus : Option FlowStatus := none
  qos : Option Qos := none
  /-- Indication for PS to CS session continuity. -/
  psToCs : Option Bool := none
  ratingGroup : Option Nat := none
  charging : Option ChargingMethod := none
  meteringMethod : Option Nat := none
  reportingLevel : Option Nat := none
  monitoringKey : Option String := none
  sponsor : Option String := none
  asp : Option String := none
  redirect : Option Redirect := none
  steeringUl : Option String := none
  steeringDl : Option String := none
  maxPlrUl : Option Nat := none
  maxPlrDl : Option Nat := none
  resourceSharing : Bool := false
  deriving DecidableEq, Repr

/-- A rule selects its traffic with service data flow filters or with an application
detection filter; at least one of the two has to be there. -/
@[req "REQ-29212-4.3.1-008" "REQ-29212-4.3.1-009"]
def Rule.wellFormed (r : Rule) : Bool :=
  (r.filters.any (fun l => !l.isEmpty)) || r.appId.isSome

/-- The application detection filters predefined in the PCEF. -/
abbrev AppFilters := String → List Filter

/-- The rule selects the packet, through its filters or its application identifier. -/
@[req "REQ-29212-4.3.1-008" "REQ-29212-4.3.1-011"]
def Rule.selects (apps : AppFilters) (r : Rule) (p : Packet) : Bool :=
  (r.filters.any (fun l => l.any (·.matches p))) ||
  (r.appId.any (fun a => (apps a).any (·.matches p)))

/-- The PCRF keeps at most one active rule per application identifier in a session. -/
@[req "REQ-29212-4.3.1-012"]
def appIdUnique (active : List Rule) : Bool :=
  decide (active.filterMap (·.appId)).Nodup

/-- A dynamic rule with an application identifier gets its precedence from the PCRF or, if the
PCRF provides none, from the preconfiguration of the PCEF. -/
@[req "REQ-29212-4.3.1-016"]
def effectivePrecedence (preconfigured : String → Nat) (r : Rule) : Nat :=
  match r.precedence, r.appId with
  | some n, _ => n
  | none, some a => preconfigured a
  | none, none => 0

/-- The monitoring key of a rule selects the usage monitoring instance of its flows. -/
@[req "REQ-29212-4.3.1-017"]
def monitoringInstance (rules : List Rule) (key : String) : List String :=
  (rules.filter (·.monitoringKey == some key)).map (·.name)

/-- The redirect of a rule with an application identifier applies to its uplink traffic, to the
given target address if there is one. -/
@[req "REQ-29212-4.3.1-018" "REQ-29212-4.3.1-019"]
def redirectTarget (r : Rule) (d : Dir) : Option (Option String) :=
  match r.redirect with
  | some red => if d == .ul && red.enabled && r.appId.isSome then some red.server else none
  | none => none

theorem redirectTarget_downlink (r : Rule) : redirectTarget r .dl = none := by
  unfold redirectTarget
  split <;> rfl

/-! ## IP flow mobility routing rules (clause 4.3a, extracted under 4.3.2) -/

/-- An IP flow mobility routing rule, derived by the PCEF from the binding information of the
UE. It carries one or more routing filters; the routing address selects the BBF. -/
@[req "REQ-29212-4.3.2-006" "REQ-29212-4.3.2-009"]
structure RoutingRule where
  id : Nat
  filters : List Filter
  precedence : Nat
  address : Nat
  deriving DecidableEq, Repr

/-- Well formed routing rule: at least one filter, and the default (wildcard) filter is alone. -/
@[req "REQ-29212-4.3.2-006" "REQ-29212-4.3.2-007"]
def RoutingRule.wellFormed (r : RoutingRule) : Bool :=
  !r.filters.isEmpty && (!r.filters.contains .wildcard || r.filters.length == 1)

/-- The rules of one session use distinct identifiers. -/
@[req "REQ-29212-4.3.2-005" "REQ-29212-4.3.2-021"]
def idsUnique (ids : List Nat) : Bool := decide ids.Nodup

/-- The rule containing the default packet filter gets the lowest evaluation precedence: a
numeric precedence above that of every other rule. -/
@[req "REQ-29212-4.3.2-008"]
def defaultRoute (others : List RoutingRule) (id address : Nat) : RoutingRule :=
  { id, address, filters := [.wildcard],
    precedence := others.foldl (fun m r => max m (r.precedence + 1)) 0 }

/-- A routing filter covers a service data flow filter: every constraint of the routing
filter is met by the flow. -/
def Filter.covers (routing flow : Filter) : Bool :=
  (routing.direction.all (fun d => flow.direction == some d)) &&
  (routing.localAddr.all (fun d => flow.localAddr == some d)) &&
  (routing.remoteAddr.all (fun d => flow.remoteAddr == some d)) &&
  (routing.protocol.all (fun d => flow.protocol == some d)) &&
  (routing.localPort.all (fun d => flow.localPort == some d)) &&
  (routing.remotePort.all (fun d => flow.remotePort == some d)) &&
  (routing.tos.all (fun d => flow.tos == some d))

/-- The routing rules in order of precedence (lower value first). -/
def sortRouting (rules : List RoutingRule) : List RoutingRule :=
  rules.mergeSort (fun a b => decide (a.precedence ≤ b.precedence))

/-- The routing address of a service data flow: that of the first rule, in order of
precedence, with a routing filter matching the flow filter. -/
@[req "REQ-29212-4.3.2-003" "REQ-29212-4.3.2-004"]
def routeFlow (rules : List RoutingRule) (flow : Filter) : Option Nat :=
  ((sortRouting rules).find? (fun r => r.filters.any (·.covers flow))).map (·.address)

/-- The bearer binding function chosen for a flow. -/
inductive Bbf where
  | pcef
  | bberf (address : Nat)
  deriving DecidableEq, Repr

/-- The PCRF selects the BBERF with the routing address of the flow, if there is one, and the
PCEF otherwise. -/
@[req "REQ-29212-4.3.2-002" "REQ-29212-4.4.1-002"]
def selectBbf (bberfs : List Nat) (rules : List RoutingRule) (flow : Filter) : Bbf :=
  match routeFlow rules flow with
  | some a => if bberfs.contains a then .bberf a else .pcef
  | none => .pcef

/-- The PCEF reports routing rule events to the PCRF over Gx: installation, modification and
removal. -/
@[req "REQ-29212-4.3.2-001"]
inductive RoutingEvent where
  | installed (rule : RoutingRule)
  | modified (rule : RoutingRule)
  | removed (id : Nat)
  deriving DecidableEq, Repr

/-- The access that an NBIFOM routing rule selects. -/
@[req "REQ-29212-4.3.2-024"]
inductive RoutingAccess where
  | threeGppEps | non3GppEps
  deriving DecidableEq, Repr

/-- An NBIFOM routing rule has exactly one routing filter. -/
@[req "REQ-29212-4.3.2-023"]
structure NbifomRule where
  id : Nat
  filter : Filter
  precedence : Nat
  access : RoutingAccess
  deriving DecidableEq, Repr

/-- The PCEF keeps the pairs (identifier over Gx, identifier in GTP) of the NBIFOM rules. The
new pair replaces any earlier pair with the same Gx or GTP identifier. -/
@[req "REQ-29212-4.3.2-022"]
def mapNbifomId (table : List (Nat × Nat)) (gx gtp : Nat) : List (Nat × Nat) :=
  (gx, gtp) :: table.filter (fun e => e.1 != gx && e.2 != gtp)

/-- The PCEF derives an NBIFOM rule from the routing rule (or IP flow mapping) of the UE. -/
@[req "REQ-29212-4.3.2-025"]
def deriveNbifom (gxId : Nat) (filter : Filter) (priority : Nat) (access : RoutingAccess) :
    NbifomRule :=
  { id := gxId, filter, precedence := priority, access }

end FiveGLean.TS29212
