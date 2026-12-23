/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26501.Downlink

/-!
# TS 26.501 clauses 5.10 and 5.12: 5GMS via eMBMS and MBS

Delivery exclusively over the broadcast system, hybrid services, dynamically provisioned
distribution and the operation modes of the MBS case.
-/

namespace FiveGLean.TS26501

/-! ## Exclusive delivery (clauses 5.10.2 and 5.12.2) -/

/-- The player initialises its pipelines, and DRM, from the entry, as over unicast; a notification
may carry parameters of the entry. -/
@[req "REQ-26501-5.10.2-002" "REQ-26501-5.10.2-003" "REQ-26501-5.12.2-002"
  "REQ-26501-5.12.2-003"]
def initialiseFromBroadcast (e : EntryContent) :
    List String × Option String × List (String × String) :=
  initialisePlayer e

/-- The MBSTF Client may repair objects by unicast at MBS-4-UC when that is available. -/
@[req "REQ-26501-5.12.2-001"]
def repairObject (received repairAvailable : Bool) : BroadcastAnswer :=
  broadcastServe received (repairAvailable && !received) false

theorem repaired_is_served : repairObject false true = .object := rfl

/-- The reporting of the broadcast system and of 5GMS may run in parallel, and the broadcast
client may give information that the handler puts into the 5GMS reports. -/
@[req "REQ-26501-5.12.1-001" "REQ-26501-5.12.1-002" "REQ-26501-5.12.2-004"]
def mergedReports (fiveGms broadcast : List String) (integrate : Bool) :
    List String × List String :=
  (fiveGms ++ (if integrate then broadcast else []), broadcast)

theorem broadcast_reporting_continues (a b : List String) (i : Bool) :
    (mergedReports a b i).2 = b := rfl

/-- The consumption parameters may change with user preferences or updates of the AF, and a final
report may be sent. -/
@[req "REQ-26501-5.12.2-005" "REQ-26501-5.12.2-006" "REQ-26501-5.12.2-007"]
def broadcastConsumption (c : ConsumptionConfig) (fromAf : Option ConsumptionConfig)
    (userAllows : Bool) (pending : List String) : Option ConsumptionConfig × List String :=
  (updateParameters c fromAf userAllows, finalReports pending userAllows)

/-- The metrics parameters may change in the same way. -/
@[req "REQ-26501-5.10.4-001" "REQ-26501-5.10.4-002"]
def updateMetrics (current : List MetricsSet) (fromAf : Option (List MetricsSet))
    (userAllows : Bool) : List MetricsSet :=
  if userAllows then fromAf.getD current else []

/-! ## Hybrid services (clauses 5.10.5 and 5.12.4) -/

/-- Where a resource of a hybrid service is available. -/
structure Availability where
  localServer : Bool
  as : Bool
  deriving Repr, DecidableEq

/-- The policy between the local Media Server and the AS. -/
inductive SourcePolicy where
  | preferLocal | preferAs
  deriving DecidableEq, Repr

/-- A resource may come from the local Media Server, from the AS, or from both; different
policies may be considered. -/
@[req "REQ-26501-5.10.5-004" "REQ-26501-5.10.5-005" "REQ-26501-5.12.4-004"
  "REQ-26501-5.12.4-005"]
def chooseSource (p : SourcePolicy) (a : Availability) : Option String :=
  match a.localServer, a.as with
  | true, false => some "local"
  | false, true => some "AS"
  | true, true => some (match p with | .preferLocal => "local" | .preferAs => "AS")
  | false, false => none

theorem source_exists (p : SourcePolicy) (a : Availability) (h : a.localServer = true ∨ a.as = true) :
    (chooseSource p a).isSome = true := by
  obtain ⟨l, s⟩ := a
  cases l <;> cases s <;> simp_all [chooseSource]

/-- The unicast service may be richer, and the application provider may update the manifest. -/
@[req "REQ-26501-5.10.5-001" "REQ-26501-5.10.5-002" "REQ-26501-5.12.4-001"
  "REQ-26501-5.12.4-002"]
def hybridManifest (broadcastItems unicastExtras : List String) (update : Option (List String)) :
    List String :=
  update.getD (broadcastItems ++ unicastExtras)

/-- The AS ingests from the Application Provider, and the broadcast side may in turn ingest from
the AS. -/
@[req "REQ-26501-5.10.5-003" "REQ-26501-5.12.4-003"]
def ingestChain (broadcastIngest : Bool) : List String :=
  ["Application Provider", "5GMSd AS"] ++ (if broadcastIngest then ["broadcast system"] else [])

/-- Interactive content may come over 5GMS while the main media is delivered over broadcast
only. -/
@[req "REQ-26501-5.10.5.2-001" "REQ-26501-5.12.4-006"]
def pathOf (interactive : Bool) : String := if interactive then "unicast" else "broadcast"

/-- Alternatives may coexist with only one of them on the broadcast channel. -/
@[req "REQ-26501-5.10.5.5-001" "REQ-26501-5.12.4.5-001"]
def replacement (alternatives : List String) (broadcastIndex : Nat) (wanted : String) : String :=
  if alternatives[broadcastIndex]? = some wanted then "broadcast" else "unicast"

/-! ## Dynamically provisioned distribution (clauses 5.10.6 and 5.12.5) -/

/-- Broadcast may be used only for services in high demand, identified through consumption
reports; its resources and quality follow the demand. -/
@[req "REQ-26501-5.10.6.1-001" "REQ-26501-5.10.6.1-002" "REQ-26501-5.12.5.1-001"
  "REQ-26501-5.12.5.1-002"]
def useBroadcast (consumingClients threshold : Nat) : Bool := threshold ≤ consumingClients

theorem demand_monotone (a b t : Nat) (h : a ≤ b) (ha : useBroadcast a t = true) :
    useBroadcast b t = true := by
  simp [useBroadcast] at ha ⊢
  exact Nat.le_trans ha h

/-- Particular cases may follow other policies, as in the hybrid services. -/
@[req "REQ-26501-5.10.6.1-003" "REQ-26501-5.12.5.1-003"]
def decideDistribution (special : Option Bool) (clients threshold : Nat) : Bool :=
  special.getD (useBroadcast clients threshold)

/-! ## Operation modes (clause 5.12.5.2) -/

/-- The AF and the AS may each be trusted or not; an NWDAF may subscribe to client data events,
exposed at R6 as the Event Data Processing Configuration says. -/
@[req "REQ-26501-5.12.5.2-001" "REQ-26501-5.12.5.2-002" "REQ-26501-5.12.5.2-009"
  "REQ-26501-5.12.5.2-010"]
def nwdafPath (af : Deployment) : List Function × CoreAccess := ([.af], coreAccess af)

/-- The announcement may carry the whole Service Access Information, with client data collection
and in-band reporting; the handler acquires it at M5 if it did not receive it. -/
@[req "REQ-26501-5.12.5.2-003" "REQ-26501-5.12.5.2-004"]
def serviceAccessSource (announced fetched : Option ServiceAccessInformation) :
    Option ServiceAccessInformation :=
  announced.or fetched

/-- The client data steps repeat during playback; the content may already have been published at
M2, the AS may use client data to fetch segments ahead, and the AF may start media handling
functions such as Network Assistance. -/
@[req "REQ-26501-5.12.5.2-005" "REQ-26501-5.12.5.2-006" "REQ-26501-5.12.5.2-007"
  "REQ-26501-5.12.5.2-008"]
def prefetch (requested ahead : Nat) : List Nat :=
  (List.range ahead).map (fun i => requested + i + 1)

theorem prefetch_is_future (r a s : Nat) (h : s ∈ prefetch r a) : r < s := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
  omega

/-- Server side media handling: content adaptation with preparation, licence servers with their
authorisation server, and the creation of Media Entry Points and content variants. -/
@[req "REQ-26501-5.12.5.2-011" "REQ-26501-5.12.5.2-012" "REQ-26501-5.12.5.2-013"
  "REQ-26501-5.12.5.2-014"]
structure ServerWorkflow where
  authorizationServer : Option String := none
  licenseServers : List String := []
  entryFormats : List String := []
  preparation : List String := []

/-- Different variants of the content may be produced, such as HD, UHD and HDR. -/
@[req "REQ-26501-5.12.5.2-015"]
def variants (formats : List String) (qualities : List String) : List (String × String) :=
  formats.flatMap (fun f => qualities.map (fun q => (f, q)))

end FiveGLean.TS26501
