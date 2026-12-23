/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Player

/-!
# TS 26.512 clauses 4.13 and 4.14: delivery through eMBMS and MBS

Provisioning of a supplementary distribution network, the entity that hosts the presentation
manifest, the routing of the manifest request in the dynamically provisioned case, and the update
of the manifest when a broadcast or multicast User Service appears or disappears (clause 4.7.2.1).
The two clauses are the same procedure with different entities, so they share one model.
-/

namespace FiveGLean.TS26512

/-- The broadcast technology of the supplementary network. -/
inductive Broadcast where
  | embms | mbs
  deriving DecidableEq, Repr

/-- The mode of the supplementary distribution network. -/
inductive DistributionMode where
  | exclusive | hybrid | dynamic
  deriving DecidableEq, Repr

/-- The supplementary distribution network of a Content Hosting Configuration at M1d, with the
consumption reporting provisioned next to it. -/
structure Supplementary where
  technology : Broadcast
  mode : DistributionMode
  accessReporting : Bool
  deriving Repr

/-- The type and mode strings of the provisioned network. -/
@[req "REQ-26512-4.13-001" "REQ-26512-4.13-006" "REQ-26512-4.14-001" "REQ-26512-4.14-006"]
def Supplementary.encoding (s : Supplementary) : String × String :=
  (match s.technology with
    | .embms => "DISTRIBUTION_NETWORK_EMBMS"
    | .mbs => "DISTRIBUTION_NETWORK_MBS",
   match s.mode with
    | .exclusive => "MODE_EXCLUSIVE"
    | .hybrid => "MODE_HYBRID"
    | .dynamic => "MODE_DYNAMIC")

/-- Access reporting may be provisioned in the exclusive and hybrid modes and shall be in the
dynamic mode. -/
@[req "REQ-26512-4.13-002" "REQ-26512-4.13-007" "REQ-26512-4.14-002" "REQ-26512-4.14-007"]
def Supplementary.valid (s : Supplementary) : Bool :=
  s.mode != .dynamic || s.accessReporting

theorem dynamic_needs_reporting (t : Broadcast) :
    (Supplementary.mk t .dynamic false).valid = false := rfl

/-- The entities that may host the manifest or serve a manifest request. -/
inductive ManifestServer where
  /-- The MBMS Client or the MBSTF Client. -/
  | broadcastClient
  | as5gmsd
  deriving DecidableEq, Repr

/-- The host of the Media Entry Point: the broadcast client in the exclusive and hybrid modes,
the 5GMSd AS in the dynamic mode. -/
@[req "REQ-26512-4.13-003" "REQ-26512-4.13-008" "REQ-26512-4.14-003" "REQ-26512-4.14-008"]
def manifestHost (s : Supplementary) : ManifestServer :=
  if s.mode = .dynamic then .as5gmsd else .broadcastClient

/-- The URL of the manifest is signalled to the client in the session establishment. -/
@[req "REQ-26512-4.13-004" "REQ-26512-4.13-009" "REQ-26512-4.14-004" "REQ-26512-4.14-009"]
def signalledEntry (s : Supplementary) (clientUrl asUrl : String) : String :=
  match manifestHost s with
  | .broadcastClient => clientUrl
  | .as5gmsd => asUrl

/-- Where the manifest request goes. In the dynamic mode the client forwards it to the broadcast
client while the content is a User Service, and to the 5GMSd AS over M4d otherwise. -/
def manifestTarget (s : Supplementary) (userServiceAvailable : Bool) : ManifestServer :=
  if s.mode = .dynamic ∧ userServiceAvailable = false then .as5gmsd else .broadcastClient

theorem static_never_as (s : Supplementary) (h : s.mode ≠ .dynamic) (a : Bool) :
    manifestTarget s a = .broadcastClient ∧ manifestHost s = .broadcastClient := by
  simp [manifestTarget, manifestHost, h]

theorem dynamic_target (s : Supplementary) (h : s.mode = .dynamic) :
    manifestTarget s true = .broadcastClient ∧ manifestTarget s false = .as5gmsd := by
  simp [manifestTarget, h]

/-- The commands of the Media Session Handler to the broadcast client. -/
inductive BroadcastCommand where
  | invoke | pause | destroy
  deriving DecidableEq, Repr

/-- The reference point and the specification of the invocation procedures. -/
@[req "REQ-26512-4.13-005" "REQ-26512-4.14-005"]
def invocationInterface : Broadcast → String × String
  | .embms => ("MBMS-API-C", "TS 26.347")
  | .mbs => ("MBS-7", "TS 26.517")

/-- The commands the handler may issue: dynamic provisioning adds pausing and destroying. -/
@[req "REQ-26512-4.13-010" "REQ-26512-4.14-010"]
def handlerCommands (s : Supplementary) : List BroadcastCommand :=
  if s.mode = .dynamic then [.invoke, .pause, .destroy] else [.invoke]

/-! ## Manifest update (clause 4.7.2.1) -/

/-- A change of the User Service carrying the content. -/
inductive UserServiceChange where
  | provisioned (location : String)
  | removed (location : String)
  deriving Repr

/-- The 5GMSd AS updates the locations listed by the presentation manifest. -/
@[req "REQ-26512-4.7.2.1-003" "REQ-26512-4.7.2.1-004"]
def updateLocations (locations : List String) : UserServiceChange → List String
  | .provisioned l => if locations.contains l then locations else locations ++ [l]
  | .removed l => locations.filter (· != l)

theorem provisioned_listed (ls : List String) (l : String) :
    l ∈ updateLocations ls (.provisioned l) := by
  simp only [updateLocations]
  split <;> simp_all

theorem removed_not_listed (ls : List String) (l : String) :
    l ∉ updateLocations ls (.removed l) := by
  simp [updateLocations]

/-- The other locations are unaffected by a change. -/
theorem other_locations_kept (ls : List String) (l x : String) (h : x ≠ l) (hx : x ∈ ls) :
    x ∈ updateLocations ls (.provisioned l) ∧ x ∈ updateLocations ls (.removed l) := by
  constructor
  · simp only [updateLocations]
    split <;> simp [hx]
  · simp [updateLocations, hx, h]

end FiveGLean.TS26512
