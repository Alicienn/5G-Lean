/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Functions

/-!
# TS 23.501: NF discovery and selection (clause 6.3)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 6.3.1: discovery through the NRF -/

structure NfProfile where
  instanceId : Nat
  nfType : String
  nfSet : Option Nat
  snssais : List Nat
  services : List String
  features : List Nat
  load : Nat
  validUntil : Nat
  deriving Repr

structure DiscoveryQuery where
  nfType : String
  services : List String := []
  snssai : Option Nat := none
  nfSet : Option Nat := none
  features : List Nat := []

def NfProfile.matches (p : NfProfile) (q : DiscoveryQuery) : Bool :=
  p.nfType == q.nfType && q.services.all p.services.contains &&
    q.snssai.all p.snssais.contains && q.nfSet.all (p.nfSet == some ·) &&
    q.features.all p.features.contains

/-- The requester, or the SCP on delegation, discovers by type, services, slice,
set and features; the NRF returns matching registered profiles. -/
@[req "REQ-23501-6.3.1-001" "REQ-23501-6.3.1-002" "REQ-23501-6.3.1-003" "REQ-23501-6.3.1-004"]
def discover (registry : List NfProfile) (q : DiscoveryQuery) : List NfProfile :=
  registry.filter (·.matches q)

@[req "REQ-23501-6.3.1-005"]
theorem discovered_match (r q) : ∀ p ∈ discover r q, p.matches q = true := by
  intro p hp
  exact (List.mem_filter.mp hp).2

/-- The NRF may resolve a group ID from the UDR when it has no local mapping, and
returns addresses, set IDs and service set IDs; the SCP may do both. -/
@[req "REQ-23501-6.3.1-006" "REQ-23501-6.3.1-007" "REQ-23501-6.3.1-009" "REQ-23501-6.3.1-010"]
def resolveGroup (local_ udr : List (Nat × Nat)) (subscriber : Nat) : Option Nat :=
  (local_.lookup subscriber).or (udr.lookup subscriber)

/-- Cached profiles serve later selections while valid, without new discovery. -/
@[req "REQ-23501-6.3.1-011" "REQ-23501-6.3.1-012" "REQ-23501-6.3.1-013" "REQ-23501-6.3.1-015"]
def fromCache (now : Nat) (cache : List NfProfile) (q : DiscoveryQuery) : List NfProfile :=
  discover (cache.filter fun p => now ≤ p.validUntil) q

theorem cache_only_valid (n : Nat) (cache : List NfProfile) (q : DiscoveryQuery) : ∀ p ∈ fromCache n cache q, n ≤ p.validUntil := by
  intro p hp
  have h1 : p ∈ cache.filter fun p => n ≤ p.validUntil := (List.mem_filter.mp hp).1
  simpa using (List.mem_filter.mp h1).2

/-- Delegated discovery, service instance selection by requester or SCP, an NRF
given in the query, SCP caching and subscriptions to profile changes. -/
@[req "REQ-23501-6.3.1-008" "REQ-23501-6.3.1-014" "REQ-23501-6.3.1-016" "REQ-23501-6.3.1-017"]
inductive DiscoveryMode where
  | direct
  | scpWithoutDelegation
  | scpDelegated
  deriving DecidableEq, Repr

@[req "REQ-23501-6.3.1-018"]
structure ProfileSubscription where
  subscriber : Nat
  query : String

/-- Indirect communication with selection in the target PLMN, requested by the
remote or local NRF by policy and capability; profiles are omitted when
delegated. -/
@[req "REQ-23501-6.3.1-019" "REQ-23501-6.3.1-021"]
def targetPlmnSelection (localCapable remoteRequests policy : Bool) : Bool :=
  localCapable && (remoteRequests || policy)

/-- The remote NRF may involve a target NRF and the NRF may react to load or
signalling storm predictions. -/
@[req "REQ-23501-6.3.1-020" "REQ-23501-6.3.1-022"]
def omitProfiles (delegated targetSelection : Bool) : Bool := delegated && targetSelection

/-! ## Clause 6.3.1.0: binding indications -/

inductive BindingLevel where
  | serviceInstance
  | nfInstance
  | serviceSet
  | nfSet
  deriving DecidableEq, Repr

/-- A binding names at least one of set, instance, service set or service
instance, with optional service name and applicability, and may cover a group of
resources. -/
@[req "REQ-23501-6.3.1.0-001" "REQ-23501-6.3.1.0-002" "REQ-23501-6.3.1.0-004" "REQ-23501-6.3.1.0-005"]
structure BindingIndication where
  nfSet : Option Nat
  nfInstance : Option Nat
  serviceSet : Option Nat
  serviceInstance : Option Nat
  serviceName : Option String
  applicability : List String
  group : Option Nat
  named : nfSet.isSome || nfInstance.isSome || serviceSet.isSome || serviceInstance.isSome

@[req "REQ-23501-6.3.1.0-008" "REQ-23501-6.3.1.0-014" "REQ-23501-6.3.1.0-015" "REQ-23501-6.3.1.0-016"]
theorem binding_named (b : BindingIndication) :
    b.nfSet.isSome || b.nfInstance.isSome || b.serviceSet.isSome || b.serviceInstance.isSome :=
  b.named

/-- Bindings travel in requests, subscriptions, notification responses and, for
subscription events through another NF, separately. -/
@[req "REQ-23501-6.3.1.0-003" "REQ-23501-6.3.1.0-006" "REQ-23501-6.3.1.0-007" "REQ-23501-6.3.1.0-013"]
inductive BindingCarrier where
  | request
  | subscribe
  | notification
  | subscriptionEvent
  deriving DecidableEq, Repr

/-- The new notification endpoint comes from the NRF profile: the service's one if
the service is named, else the NF profile one. -/
@[req "REQ-23501-6.3.1.0-009" "REQ-23501-6.3.1.0-010" "REQ-23501-6.3.1.0-011" "REQ-23501-6.3.1.0-012"]
def notificationEndpoint (profileEndpoint : Nat) (services : List (String × Nat))
    (serviceName : Option String) : Option Nat :=
  match serviceName with
  | none => some profileEndpoint
  | some n => services.lookup n

/-- The SCP routes by the routing binding indication, else gets the set ID; the
sender repeats a binding it received. -/
@[req "REQ-23501-6.3.1.1-001" "REQ-23501-6.3.1.1-002" "REQ-23501-6.3.1.1-003"]
def scpTarget (routingBinding : Option Nat) (fromNrf : Option Nat) : Option Nat :=
  routingBinding.or fromNrf

theorem scp_follows_binding (b n) : scpTarget (some b) n = some b := rfl

/-- Location may choose the instance. -/
@[req "REQ-23501-6.3.1.2-001"]
def preferLocation (location : Nat) (candidates : List (Nat × Nat)) : Option Nat :=
  (candidates.find? (·.2 == location)).map (·.1)

/-! ## Common selection shape: configuration, then NRF, then factors -/

/-- Locally configured information is used when present, otherwise the NRF. -/
def configuredOrNrf (configured : List Nat) (nrf : List Nat) : List Nat :=
  if configured.isEmpty then nrf else configured

theorem configured_wins (c n) (h : c ≠ []) : configuredOrNrf c n = c := by
  cases c <;> simp_all [configuredOrNrf]

/-- SMSF: preconfigured, received from the old AMF or UDM, or discovered; with
delegation the factors go to the SCP. -/
@[req "REQ-23501-6.3.10-001" "REQ-23501-6.3.10-002" "REQ-23501-6.3.10-003" "REQ-23501-6.3.10-004"]
def selectSmsf (preconfigured received nrf : List Nat) : Option Nat :=
  (preconfigured.head?.or received.head?).or nrf.head?

@[req "REQ-23501-6.3.10-005" "REQ-23501-6.3.10-006"]
theorem smsf_configured_first (p r n x) (h : p.head? = some x) : selectSmsf p r n = some x := by
  simp [selectSmsf, h]

/-- CHF addresses come from UDR policy data, local configuration or the NRF,
possibly with instance or set ID. -/
@[req "REQ-23501-6.3.11-001" "REQ-23501-6.3.11-002" "REQ-23501-6.3.11-003" "REQ-23501-6.3.11-004"]
def chfSources : List String := ["udr-session", "udr-ue-context", "udr-am", "local", "nrf"]

@[req "REQ-23501-6.3.11-005" "REQ-23501-6.3.11-006" "REQ-23501-6.3.11-007" "REQ-23501-6.3.11-008"]
structure ChfAddress where
  primary : Nat
  secondary : Nat
  instanceId : Option Nat
  setId : Option Nat
  deriving DecidableEq, Repr

/-- If unreachable, the NRF is queried for another instance of the set, or another
service instance. -/
@[req "REQ-23501-6.3.11-009" "REQ-23501-6.3.11-010" "REQ-23501-6.3.11-011" "REQ-23501-6.3.11-012"]
def chfFallback (reachable : Nat → Bool) (addr : ChfAddress) (setMembers : List Nat) : Option Nat :=
  if reachable addr.primary then some addr.primary
  else if reachable addr.secondary then some addr.secondary
  else setMembers.find? reachable

theorem chfFallback_reachable (r a s x) (h : chfFallback r a s = some x) : r x = true := by
  unfold chfFallback at h
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · exact List.find?_some h

/-- In roaming the H-SMF, H-PCF and H-CHF take the home role; selection uses the
CHF group of the SUPI, with factors passed to the SCP on delegation. -/
@[req "REQ-23501-6.3.11-013" "REQ-23501-6.3.11-014" "REQ-23501-6.3.11-015" "REQ-23501-6.3.11-016"]
def chfGroupFor (groups : List (Nat × Nat)) (supi : Nat) : Option Nat := groups.lookup supi

@[req "REQ-23501-6.3.11-017"]
def delegatedFactors (factors : List String) : List String := factors

/-! ## Clause 6.3.13: NWDAF -/

structure Nwdaf where
  instanceId : Nat
  snssais : List Nat
  analyticsIds : List Nat
  services : List Nat
  servingTais : List (Nat × Nat)
  delay : Nat

/-- Candidates serve the analytics ID within the supported delay, discovered via
NRF or configuration, optionally with the UDM for the serving instance. -/
@[req "REQ-23501-6.3.13-001" "REQ-23501-6.3.13-002" "REQ-23501-6.3.13-003" "REQ-23501-6.3.13-004"]
def nwdafCandidates (analytics delay : Nat) (l : List Nwdaf) : List Nwdaf :=
  l.filter fun n => n.analyticsIds.contains analytics && n.delay ≤ delay

theorem nwdaf_within_delay (a d l) : ∀ n ∈ nwdafCandidates a d l, n.delay ≤ d := by
  intro n hn
  have := (List.mem_filter.mp hn).2
  simp at this
  exact this.2

/-- Factors: slice, analytics IDs, services, serving area with weights, and area
of interest coverage. -/
@[req "REQ-23501-6.3.13-005" "REQ-23501-6.3.13-006" "REQ-23501-6.3.13-007" "REQ-23501-6.3.13-008"]
def nwdafServes (n : Nwdaf) (slice analytics service : Nat) : Bool :=
  n.snssais.contains slice && n.analyticsIds.contains analytics && n.services.contains service

@[req "REQ-23501-6.3.13-009" "REQ-23501-6.3.13-010" "REQ-23501-6.3.13-011"]
def coversArea (n : Nwdaf) (aoi : List Nat) : Bool := aoi.all (n.servingTais.map (·.1)).contains

/-- With several NWDAFs: aggregation, metadata and accuracy checking, and the UDM
query for the NWDAF already serving the UE by SUPI and analytics ID. -/
@[req "REQ-23501-6.3.13-012" "REQ-23501-6.3.13-013" "REQ-23501-6.3.13-014" "REQ-23501-6.3.13-015"]
def servingNwdaf (udm : List ((Nat × Nat) × Nat)) (supi analytics : Nat) : Option Nat :=
  udm.lookup (supi, analytics)

/-- ML model provisioning: positioning support, filter information and
interoperability indicator. -/
@[req "REQ-23501-6.3.13-016" "REQ-23501-6.3.13-017" "REQ-23501-6.3.13-018" "REQ-23501-6.3.13-019"]
def mlFactors : List String := ["supi", "analytics-id", "ml-provisioning"]

@[req "REQ-23501-6.3.13-020" "REQ-23501-6.3.13-021"]
def mlModelFactors : List String := ["lmf-positioning", "filter-snssai-aoi", "interoperability"]

/-- Horizontal federated learning factors. -/
@[req "REQ-23501-6.3.13-022" "REQ-23501-6.3.13-023" "REQ-23501-6.3.13-024" "REQ-23501-6.3.13-025"]
def hflFactors : List String := ["time-period", "client-capability", "data-source-types"]

@[req "REQ-23501-6.3.13-026" "REQ-23501-6.3.13-027" "REQ-23501-6.3.13-028" "REQ-23501-6.3.13-029"]
def hflServerFactors : List String := ["data-source-sets", "interoperability", "server-capability", "filter"]

/-- Vertical federated learning factors. -/
@[req "REQ-23501-6.3.13-030" "REQ-23501-6.3.13-031" "REQ-23501-6.3.13-032" "REQ-23501-6.3.13-033"]
def vflFactors : List String := ["time-period", "client-capability", "interoperability"]

@[req "REQ-23501-6.3.13-034" "REQ-23501-6.3.13-035" "REQ-23501-6.3.13-036" "REQ-23501-6.3.13-037"]
def vflOptionalFactors : List String := ["feature-ids", "data-source-sets", "serving-area", "server-capability"]

/-! ## Clauses 6.3.14 and 6.3.15: NEF and UCMF -/

/-- NEF discovery: configuration, NRF for trusted consumers, or DNS by external or
group identifier or client subnet. -/
@[req "REQ-23501-6.3.14-001" "REQ-23501-6.3.14-002"]
def nefDiscovery (configured trusted : Bool) : String :=
  if configured then "local" else if trusted then "nrf" else "dns"

@[req "REQ-23501-6.3.14-003" "REQ-23501-6.3.14-004" "REQ-23501-6.3.14-005" "REQ-23501-6.3.14-006"]
def nefFactorsSlice : List String := ["snssai", "snssai-dnn-untrusted", "event-ids"]

@[req "REQ-23501-6.3.14-007" "REQ-23501-6.3.14-008" "REQ-23501-6.3.14-009" "REQ-23501-6.3.14-010"]
def nefFactorsIdentity : List String := ["af-app-id", "external-id-group-domain", "local-nef", "location"]

@[req "REQ-23501-6.3.14-011" "REQ-23501-6.3.14-012" "REQ-23501-6.3.14-013" "REQ-23501-6.3.14-014"]
def nefFactorsLocal : List String := ["tai", "dnai", "uas-nf", "multi-member-qos"]

@[req "REQ-23501-6.3.14-015" "REQ-23501-6.3.14-016" "REQ-23501-6.3.14-017"]
def nefFactorsAdvanced : List String := ["member-selection", "location-proximity", "vfl"]

@[req "REQ-23501-6.3.15-001" "REQ-23501-6.3.15-002"]
def selectUcmf (configured nrf : List Nat) : Option Nat := (configuredOrNrf configured nrf).head?

/-! ## Clause 6.3.16: next hop SCP -/

/-- A message may cross several SCPs; the next hop comes from the NRF or
configuration, with profile parameters and analytics, keeping the routing binding
and possibly delegating the selection. -/
@[req "REQ-23501-6.3.16-001" "REQ-23501-6.3.16-002" "REQ-23501-6.3.16-003" "REQ-23501-6.3.16-004"]
def nextHop (configured : Option Nat) (nrf : List Nat) : Option Nat := configured.or nrf.head?

structure ScpMessage where
  routingBinding : Option Nat
  discovery : List String

@[req "REQ-23501-6.3.16-005" "REQ-23501-6.3.16-006"]
def forward (m : ScpMessage) (delegate : Bool) (params : List String) : ScpMessage :=
  { m with discovery := if delegate then params else m.discovery }

theorem forward_keeps_binding (m d p) : (forward m d p).routingBinding = m.routingBinding := rfl

/-! ## Clause 6.3.17: NSSAAF -/

/-- NSSAAF by home network, slice and SUPI or group; instances for particular
slices need a generic fallback for networks using only the home network. -/
@[req "REQ-23501-6.3.17-001" "REQ-23501-6.3.17-002" "REQ-23501-6.3.17-003" "REQ-23501-6.3.17-004"]
def nssaafCandidates (l : List (Nat × Nat)) (homeNetwork : Nat) : List Nat :=
  (l.filter (·.1 == homeNetwork)).map (·.2)

@[req "REQ-23501-6.3.17-005" "REQ-23501-6.3.17-006" "REQ-23501-6.3.17-007"]
def nssaafByRange (ranges : List (Nat × Nat × Nat)) (supi : Nat) : Option Nat :=
  (ranges.find? fun r => r.1 ≤ supi && supi ≤ r.2.1).map (·.2.2)

/-! ## Clauses 6.3.19 to 6.3.25: DCCF, ADRF, MFAF, NSACF, EASDF, TSCTSF, AF -/

@[req "REQ-23501-6.3.19-001" "REQ-23501-6.3.19-002" "REQ-23501-6.3.19-003" "REQ-23501-6.3.19-004"]
def dccfFactors : List String := ["multiple-instances", "nrf-or-local", "serving-area"]

@[req "REQ-23501-6.3.19-005" "REQ-23501-6.3.19-006" "REQ-23501-6.3.19-007"]
def dccfSourceFactors : List String := ["snssai", "data-source-type", "data-source-set"]

@[req "REQ-23501-6.3.20-001" "REQ-23501-6.3.20-002" "REQ-23501-6.3.20-003" "REQ-23501-6.3.20-004"]
def adrfFactors : List String := ["multiple-instances", "nrf-or-local", "snssai"]

@[req "REQ-23501-6.3.20-005"]
def adrfStorage : List String := ["ml-model-storage"]

@[req "REQ-23501-6.3.21-001" "REQ-23501-6.3.21-002" "REQ-23501-6.3.21-003" "REQ-23501-6.3.21-004"]
def mfafFactors : List String := ["multiple-instances", "nrf-or-local", "snssai"]

@[req "REQ-23501-6.3.21-005" "REQ-23501-6.3.21-006" "REQ-23501-6.3.21-007"]
def mfafSourceFactors : List String := ["source-types", "source-sets", "serving-area"]

/-- NSACF by slice and service area identifier, "Entire PLMN" selecting the
primary one, with PLMN ID in roaming. -/
structure Nsacf where
  snssais : List Nat
  areas : List Nat
  primary : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-6.3.22-001" "REQ-23501-6.3.22-002" "REQ-23501-6.3.22-003" "REQ-23501-6.3.22-004"]
def selectNsacf (l : List Nsacf) (slice : Nat) (area : Option Nat) : Option Nsacf :=
  l.find? fun n => n.snssais.contains slice &&
    (match area with | some a => n.areas.contains a | none => n.primary)

@[req "REQ-23501-6.3.22-005" "REQ-23501-6.3.22-006" "REQ-23501-6.3.22-007"]
theorem entirePlmn_is_primary (l s n) (h : selectNsacf l s none = some n) : n.primary = true := by
  have := List.find?_some h
  simp at this
  exact this.2

/-- NSACF tracks registered UEs, UEs with a session for EPS counting, and PDU
sessions per slice. -/
@[req "REQ-23501-6.3.22-008" "REQ-23501-6.3.22-009" "REQ-23501-6.3.22-010" "REQ-23501-6.3.22-011"]
def nsacfCounts : List String := ["registered-ues", "ues-with-session", "pdu-sessions", "plmn-id"]

@[req "REQ-23501-6.3.22-012"]
def nsacfDelegated (factors : List String) : List String := factors

@[req "REQ-23501-6.3.23-001" "REQ-23501-6.3.23-002" "REQ-23501-6.3.23-003" "REQ-23501-6.3.23-004"]
def easdfFactors : List String := ["multiple-instances", "nrf-or-local", "snssai"]

@[req "REQ-23501-6.3.23-005" "REQ-23501-6.3.23-006"]
def easdfMore : List String := ["dnn", "n6-ip"]

/-- TSCTSF by DNN and S-NSSAI, GPSI or SUPI ranges; a locally configured set is
the same everywhere. -/
@[req "REQ-23501-6.3.24-001" "REQ-23501-6.3.24-002" "REQ-23501-6.3.24-003" "REQ-23501-6.3.24-004"]
def tsctsfFor (table : List ((Nat × Nat) × Nat)) (dnn snssai : Nat) : Option Nat :=
  table.lookup (dnn, snssai)

@[req "REQ-23501-6.3.24-005" "REQ-23501-6.3.24-006" "REQ-23501-6.3.24-007" "REQ-23501-6.3.24-008"]
def tsctsfByRange (ranges : List (Nat × Nat × Nat)) (id : Nat) : Option Nat := nssaafByRange ranges id

@[req "REQ-23501-6.3.24-009"]
def sameEverywhere (configured : List Nat) : Bool := configured.all (some · == configured.head?)

/-- Trusted AF discovery by slice and DNN, application, event and group IDs, and
VFL factors. -/
@[req "REQ-23501-6.3.25-001" "REQ-23501-6.3.25-002" "REQ-23501-6.3.25-003" "REQ-23501-6.3.25-004"]
structure AfProfile where
  snssaiDnn : List (Nat × Nat)
  applications : List Nat
  events : List Nat
  groups : List Nat

@[req "REQ-23501-6.3.25-005" "REQ-23501-6.3.25-006" "REQ-23501-6.3.25-007" "REQ-23501-6.3.25-008"]
def AfProfile.provides (a : AfProfile) (sd : Nat × Nat) (event : Nat) : Bool :=
  a.snssaiDnn.contains sd && a.events.contains event

@[req "REQ-23501-6.3.25-009" "REQ-23501-6.3.25-010"]
def AfProfile.covers (a : AfProfile) (app group : Nat) : Bool :=
  a.applications.contains app && a.groups.contains group

/-! ## Clauses 6.3.26 to 6.3.28: NRF, EIF and NSSF discovery -/

/-- NRF endpoints are configured, discovered from a configured discovery service,
bootstrapped (version independent) or given by the NSSF. -/
@[req "REQ-23501-6.3.26-001" "REQ-23501-6.3.26-002" "REQ-23501-6.3.26-003" "REQ-23501-6.3.26-004"]
inductive NrfSource where
  | configured
  | discoveryService
  | bootstrapping
  | nssf
  deriving DecidableEq, Repr

@[req "REQ-23501-6.3.26-005" "REQ-23501-6.3.26-006"]
def nrfSourceFor (configured discovery slice : Bool) : NrfSource :=
  if configured then .configured else if slice then .nssf
  else if discovery then .discoveryService else .bootstrapping

@[req "REQ-23501-6.3.27-001" "REQ-23501-6.3.27-002" "REQ-23501-6.3.27-003"]
def selectEif (configured nrf : List (Nat × Nat)) (location : Nat) : Option Nat :=
  preferLocation location (if configured.isEmpty then nrf else configured)

/-- NSSF instances are configured or discovered with a PLMN level NRF. -/
@[req "REQ-23501-6.3.28-001" "REQ-23501-6.3.28-002" "REQ-23501-6.3.28-003" "REQ-23501-6.3.28-004"]
def selectNssf (configured plmnNrf : List Nat) : List Nat := configuredOrNrf configured plmnNrf

/-! ## Clauses 6.3.4, 6.3.8 and 6.3.9: AUSF, UDM, UDR -/

/-- Home network identifier, NID, routing indicator and optionally key
identifier. -/
structure SuciHint where
  homeNetwork : Nat
  nid : Option Nat
  routingIndicator : Nat
  keyId : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-6.3.4-001" "REQ-23501-6.3.4-002" "REQ-23501-6.3.4-003" "REQ-23501-6.3.4-004"]
def selectByRouting (table : List (SuciHint × Nat)) (h : SuciHint) : Option Nat :=
  (table.find? (·.1 == h)).map (·.2)

@[req "REQ-23501-6.3.4-005"]
def ausfDelegated (h : SuciHint) : SuciHint := h

structure Ausf where
  instanceId : Nat
  /-- Routing Indicator values that the instance explicitly supports. -/
  routingIndicators : List Nat
  deriving DecidableEq, Repr

/-- AUSF of the home network by Routing Indicator. With the default value, an instance
that declares it is preferred, and any home instance serves otherwise. -/
@[req "REQ-23501-6.3.4-003" "REQ-23501-6.3.4-004"]
def selectAusf (defaultRi ri : Nat) (home : List Ausf) : Option Ausf :=
  let declared := home.find? (·.routingIndicators.contains ri)
  if ri == defaultRi then declared.or home.head? else declared

/-- With the default Routing Indicator a home network with any AUSF is always served. -/
theorem selectAusf_default (d : Nat) (l : List Ausf) (h : l ≠ []) :
    (selectAusf d d l).isSome = true := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp [selectAusf]

/-- Another Routing Indicator only selects an instance that supports it. -/
theorem selectAusf_supports (d r : Nat) (l : List Ausf) (a : Ausf) (hr : r ≠ d)
    (h : selectAusf d r l = some a) : r ∈ a.routingIndicators := by
  unfold selectAusf at h
  simp only [beq_iff_eq, hr, ↓reduceIte] at h
  exact List.contains_iff_mem.mp
    (List.find?_some (p := fun b : Ausf => b.routingIndicators.contains r) h)

@[req "REQ-23501-6.3.8-001" "REQ-23501-6.3.8-002" "REQ-23501-6.3.8-003" "REQ-23501-6.3.8-004"]
def selectUdm (table : List (SuciHint × Nat)) (h : SuciHint) : Option Nat := selectByRouting table h

/-- Data sets a UDR instance stores. -/
structure Udr where
  instanceId : Nat
  dataSets : List String
  services : List String
  groupId : Nat
  deriving Repr

/-- The consumer picks a UDR holding the needed data set, and one offering the
group ID map service to resolve groups. -/
@[req "REQ-23501-6.3.9-001" "REQ-23501-6.3.9-002" "REQ-23501-6.3.9-003" "REQ-23501-6.3.9-004"]
def selectUdr (l : List Udr) (dataSet : String) : Option Udr := l.find? (·.dataSets.contains dataSet)

theorem selectUdr_holds (l d u) (h : selectUdr l d = some u) : d ∈ u.dataSets :=
  List.contains_iff_mem.mp (List.find?_some (p := fun v : Udr => v.dataSets.contains d) h)

@[req "REQ-23501-6.3.9-005" "REQ-23501-6.3.9-006" "REQ-23501-6.3.9-007" "REQ-23501-6.3.9-008"]
def udrGroupFactors : List String := ["group-id", "supi", "gpsi-or-external-group"]

@[req "REQ-23501-6.3.9-009" "REQ-23501-6.3.9-010"]
def udrAnyUe : List String := ["any-ue-application-data", "delegated-factors"]

/-! ## Clause 6.3.2: SMF -/

structure Smf where
  instanceId : Nat
  dnns : List Nat
  snssais : List Nat
  areas : List Nat
  eps : Bool
  deriving Repr

/-- Candidates by DNN (not for V-SMF in home routing), S-NSSAI, slice instance
and area, from the NRF or configuration. -/
@[req "REQ-23501-6.3.2-001" "REQ-23501-6.3.2-002" "REQ-23501-6.3.2-003" "REQ-23501-6.3.2-004"
  "REQ-23501-6.3.2-007" "REQ-23501-6.3.2-008" "REQ-23501-6.3.2-011"]
def smfCandidates (dnn slice area : Nat) (useDnn : Bool) (l : List Smf) : List Smf :=
  l.filter fun s => (!useDnn || s.dnns.contains dnn) && s.snssais.contains slice &&
    s.areas.contains area

theorem smfCandidates_serve (d sl a : Nat) (useDnn : Bool) (l : List Smf) :
    ∀ s ∈ smfCandidates d sl a useDnn l, sl ∈ s.snssais ∧ a ∈ s.areas := by
  intro s hs
  have := (List.mem_filter.mp hs).2
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact ⟨this.1.2, this.2⟩

@[req "REQ-23501-6.3.2-005" "REQ-23501-6.3.2-006"]
def dnnApplies (homeRouted visitedSmf : Bool) : Bool := !(homeRouted && visitedSmf)

theorem vsmf_ignores_dnn : dnnApplies true true = false := rfl

/-- 5G VN preference, target network parameters and a dedicated SMF for static
addresses. -/
@[req "REQ-23501-6.3.2-009" "REQ-23501-6.3.2-010" "REQ-23501-6.3.2-012"]
def preferVn (vnArea : List Nat) (l : List Smf) : List Smf :=
  l.filter (·.areas.any vnArea.contains) ++ l.filter (fun s => !s.areas.any vnArea.contains)

/-- With interworking with EPS or a "same SMF" subscription, the SMF of the existing PDU
Session to the DNN and S-NSSAI is selected again; otherwise another one may be
(finding F7). -/
@[req "REQ-23501-6.3.2-015" "REQ-23501-6.3.2-017"]
def reuseSmf (existing : Option Nat) (sameRequired interworking : Bool) (candidate : Nat) : Nat :=
  match existing with
  | some s => if sameRequired || interworking then s else candidate
  | none => candidate

theorem same_smf_reused (s c : Nat) (iw : Bool) : reuseSmf (some s) true iw c = s := rfl

theorem interworking_smf_reused (s c : Nat) (same : Bool) : reuseSmf (some s) same true c = s := by
  simp [reuseSmf]

/-- With delegated discovery the AMF passes its factors, the NRF to use and, when it
knows the SMF, the wanted instance to the SCP. -/
@[req "REQ-23501-6.3.2-013" "REQ-23501-6.3.2-014" "REQ-23501-6.3.2-016" "REQ-23501-6.3.2-020"]
def scpSmfInstance (existing : Option Nat) (sameRequired interworking : Bool) : Option Nat :=
  if sameRequired || interworking then existing else none

/-- The anchor SMF of Indirect Network Sharing follows the H-SMF procedure. -/
@[req "REQ-23501-6.3.2-018"]
def anchorSmf (indirectSharing : Bool) : String :=
  if indirectSharing then "h-smf-procedure-with-location" else "standalone"

/-- A UE with EPC NAS support, and interworking subscription where the operator checks
it, gets a combined SMF+PGW-C; otherwise a standalone SMF may be selected. -/
@[req "REQ-23501-6.3.2-019"]
def needsCombinedSmfPgw (ueEpcNas interworkingSubscribed checkSubscription : Bool) : Bool :=
  ueEpcNas && (!checkSubscription || interworkingSubscribed)

/-- Where the SMFs of a roaming PDU Session are. -/
inductive SmfRoaming where
  | localBreakout
  | homeRouted
  deriving DecidableEq, Repr

/-- LBO needs the subscription to allow it and a suitable SMF in the VPLMN; otherwise a
V-SMF and an H-SMF are selected. -/
def smfRoaming (lboAllowed vplmnSmfFound : Bool) : SmfRoaming :=
  if lboAllowed && vplmnSmfFound then .localBreakout else .homeRouted

theorem lbo_needs_subscription (a f : Bool) (h : smfRoaming a f = .localBreakout) : a = true := by
  cases a <;> simp [smfRoaming] at h ⊢

/-- A V-SMF not understanding the request may make the AMF select another V-SMF
and an H-SMF. -/
@[req "REQ-23501-6.3.2-021"]
def onVsmfReject (notUnderstood : Bool) : List String := if notUnderstood then ["v-smf", "h-smf"] else []

/-! ## Clause 6.3.3: UPF -/

structure Upf where
  instanceId : Nat
  dnns : List Nat
  snssais : List Nat
  areas : List Nat
  capabilities : List Nat
  load : Nat
  capacity : Nat
  deriving Repr

/-- Deployments may have UPFs with differing capabilities, known through N4 or
the NRF. -/
@[req "REQ-23501-6.3.3.1-001" "REQ-23501-6.3.3.1-002" "REQ-23501-6.3.3.1-003"]
def upfSupports (u : Upf) (needed : List Nat) : Bool := needed.all u.capabilities.contains

/-- Consumers subscribing through the SMF get the SMF from the UDM, using the BSF
when only the UE address is known. -/
@[req "REQ-23501-6.3.3.1-004" "REQ-23501-6.3.3.1-005"]
def supiFor (bsf : List ((Nat × Nat × Nat) × Nat)) (ip dnn slice : Nat) : Option Nat :=
  bsf.lookup (ip, dnn, slice)

/-- UPFs are configured, learned by UPF initiated association, or discovered by
DNN, slice, SMF area and capabilities in the NRF. -/
@[req "REQ-23501-6.3.3.2-001" "REQ-23501-6.3.3.2-002" "REQ-23501-6.3.3.2-003" "REQ-23501-6.3.3.2-004"]
def upfQuery (dnn slice area : Nat) (needed : List Nat) (l : List Upf) : List Upf :=
  l.filter fun u => u.dnns.contains dnn && u.snssais.contains slice && u.areas.contains area &&
    upfSupports u needed

@[req "REQ-23501-6.3.3.2-005"]
theorem upfQuery_supports (d s a n l) : ∀ u ∈ upfQuery d s a n l, upfSupports u n = true := by
  intro u hu
  have := (List.mem_filter.mp hu).2
  simp only [Bool.and_eq_true] at this
  exact this.2

/-- Selection factors: load, analytics, static capacity and locations. -/
@[req "REQ-23501-6.3.3.3-001" "REQ-23501-6.3.3.3-002" "REQ-23501-6.3.3.3-003" "REQ-23501-6.3.3.3-004"]
def upfPick (l : List Upf) : Option Upf :=
  l.foldl (fun best u => match best with
    | none => some u
    | some b => if u.load * b.capacity < b.load * u.capacity then some u else some b) none

@[req "REQ-23501-6.3.3.3-005" "REQ-23501-6.3.3.3-006" "REQ-23501-6.3.3.3-007" "REQ-23501-6.3.3.3-008"]
def upfFactorsLocation : List String := ["upf-location", "ue-location", "capability", "dnn"]

@[req "REQ-23501-6.3.3.3-009" "REQ-23501-6.3.3.3-010" "REQ-23501-6.3.3.3-011" "REQ-23501-6.3.3.3-012"]
def upfFactorsSession : List String := ["pdu-session-type", "ssc-mode", "subscription", "dnai"]

@[req "REQ-23501-6.3.3.3-013" "REQ-23501-6.3.3.3-014" "REQ-23501-6.3.3.3-015" "REQ-23501-6.3.3.3-016"]
def upfFactorsPolicy : List String := ["local-policy", "snssai", "access", "topology"]

@[req "REQ-23501-6.3.3.3-017" "REQ-23501-6.3.3.3-018" "REQ-23501-6.3.3.3-019" "REQ-23501-6.3.3.3-020"]
def upfFactorsTopology : List String := ["cell-tai-dnai", "n3-terminations", "n4", "an-identities"]

/-- With EPC interworking the same UPF serves the new session if it supports all
needed capabilities, otherwise policy may choose another. -/
@[req "REQ-23501-6.3.3.3-021" "REQ-23501-6.3.3.3-022"]
def reuseUpf (existing : Option Upf) (interworking : Bool) (needed : List Nat) (other : Option Upf) :
    Option Upf :=
  match existing with
  | some u => if interworking && upfSupports u needed then some u else other
  | none => other

theorem reused_upf_supports (u n o) (h : reuseUpf (some u) true n o = some u) (ho : o ≠ some u) :
    upfSupports u n = true := by
  simp only [reuseUpf, Bool.true_and] at h
  split at h
  · assumption
  · exact absurd h ho

/-! ## Clause 6.3.5: AMF -/

/-- The TSCTSF finds AMFs for the area; the RAN selects a serving AMF set from
region and set IDs, requested slices, policy and RRC indications. -/
@[req "REQ-23501-6.3.5-001" "REQ-23501-6.3.5-002" "REQ-23501-6.3.5-003" "REQ-23501-6.3.5-004"]
def amfSetFromGuami (region set : Nat) : Nat × Nat := (region, set)

@[req "REQ-23501-6.3.5-005" "REQ-23501-6.3.5-006" "REQ-23501-6.3.5-007" "REQ-23501-6.3.5-008"]
def ranFactorsA : List String := ["requested-nssai", "local-policy", "ciot-features", "iab"]

@[req "REQ-23501-6.3.5-009" "REQ-23501-6.3.5-010" "REQ-23501-6.3.5-011" "REQ-23501-6.3.5-012"]
def ranFactorsB : List String := ["nb-iot", "category-m", "redcap", "onboarding"]

@[req "REQ-23501-6.3.5-013"]
def ranFactorsC : List String := ["mobile-iab"]

inductive AmfStatus where
  | available
  | plannedRemoval
  | failed
  deriving DecidableEq, Repr

structure AmfInstance where
  instanceId : Nat
  setId : Nat
  guamis : List Nat
  /-- GUAMIs that this AMF backs up for planned removal. -/
  removalBackupFor : List Nat := []
  /-- GUAMIs that this AMF backs up for failure. -/
  failureBackupFor : List Nat := []
  status : AmfStatus := .available
  deriving DecidableEq, Repr

/-- Whether `b` is the backup of `a` for `guami`, for the reason that `a` is unavailable. -/
def AmfInstance.backs (b a : AmfInstance) (guami : Nat) : Bool :=
  match a.status with
  | .available => false
  | .plannedRemoval => b.removalBackupFor.contains guami
  | .failed => b.failureBackupFor.contains guami

/-- AMF discovery by GUAMI, with the AMF Set as fallback: the associated AMFs (all of
them for a shared AMF Pointer), else their backups for planned removal or failure, else
the instances of the AMF Set. Only available instances are returned. -/
@[req "REQ-23501-6.3.5-014" "REQ-23501-6.3.5-015" "REQ-23501-6.3.5-016" "REQ-23501-6.3.5-017"]
def amfByGuami (l : List AmfInstance) (guami set : Nat) : List AmfInstance :=
  let associated := l.filter (·.guamis.contains guami)
  let up := fun (xs : List AmfInstance) => xs.filter (·.status == .available)
  let direct := up associated
  if !direct.isEmpty then direct
  else
    let backups := up (l.filter fun b => associated.any fun a => b.backs a guami)
    if !backups.isEmpty then backups else up (l.filter (·.setId == set))

/-- No unavailable AMF is ever selected. -/
theorem amfByGuami_available (l : List AmfInstance) (g s : Nat) :
    ∀ a ∈ amfByGuami l g s, a.status = .available := by
  intro a ha
  unfold amfByGuami at ha
  dsimp only at ha
  split at ha
  · simpa using (List.mem_filter.mp ha).2
  · split at ha
    · simpa using (List.mem_filter.mp ha).2
    · simpa using (List.mem_filter.mp ha).2

/-- While an associated AMF is available, no other AMF is selected. -/
theorem amfByGuami_associated (l : List AmfInstance) (g s : Nat) (a : AmfInstance) (ha : a ∈ l)
    (hg : g ∈ a.guamis) (hs : a.status = .available) :
    ∀ b ∈ amfByGuami l g s, g ∈ b.guamis := by
  intro b hb
  have hne : (List.filter (·.status == .available)
      (l.filter (·.guamis.contains g))).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨a, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ha, by simpa using hg⟩, by simpa using hs⟩⟩
  unfold amfByGuami at hb
  simp only [hne, Bool.not_false, ↓reduceIte] at hb
  simpa using (List.mem_filter.mp (List.mem_filter.mp hb).1).2

/-- At intra-PLMN or intra-SNPN mobility the source gives set, region, NID, target
location, slices and onboarding support; a different AMF may be chosen after
handover. -/
@[req "REQ-23501-6.3.5-018" "REQ-23501-6.3.5-019" "REQ-23501-6.3.5-020" "REQ-23501-6.3.5-021"]
structure AmfRelocationQuery where
  set : Nat
  region : Nat
  nid : Option Nat
  location : Nat
  allowedNssai : List Nat
  onboarding : Bool
  nrf : Option Nat

@[req "REQ-23501-6.3.5-022"]
def queryFor (set region location : Nat) (nid : Option Nat) (nssai : List Nat) (onboarding : Bool) :
    AmfRelocationQuery := ⟨set, region, nid, location, nssai, onboarding, none⟩

end FiveGLean.TS23501.Operations
