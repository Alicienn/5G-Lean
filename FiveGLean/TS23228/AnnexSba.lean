/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexFiveGs

/-!
# TS 23.228: RLOS session initiation and the service based IMS architecture

The requirements grouped under clause Z.4: RLOS sessions, service based interfaces between IMS
entities and the HSS, HSS discovery and selection through the NRF, MRF and IMS AS registration.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## RLOS sessions -/

/-- An originating session of a RLOS user. -/
structure RlosSession where
  identity : String
  rlosIndication : Bool
  authenticated : Bool
  destination : String
  deriving DecidableEq, Repr

/-- The UE marks every originating session; the P-CSCF rejects unmarked ones. -/
@[req "REQ-23228-Z.4-001" "REQ-23228-Z.4-002"]
def pcscfAdmitsRlos (s : RlosSession) : Option RlosSession :=
  if s.rlosIndication then some s else none

theorem unmarked_rejected (s : RlosSession) (h : s.rlosIndication = false) :
    pcscfAdmitsRlos s = none := by
  simp [pcscfAdmitsRlos, h]

/-- The S-CSCF records the indication for charging and forwards to the Telephony AS; the
registered identity is asserted. -/
structure RlosAtScscf where
  chargingRlos : Bool
  nextHop : String
  assertedIdentity : String
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-003" "REQ-23228-Z.4-004" "REQ-23228-Z.4-008"
  "REQ-23228-Z.4-009"]
def scscfRlos (registeredIdentity : String) (s : RlosSession) : RlosAtScscf :=
  { chargingRlos := s.rlosIndication, nextHop := "TAS", assertedIdentity := registeredIdentity }

theorem asserted_is_registered (r : String) (s : RlosSession) :
    (scscfRlos r s).assertedIdentity = r := rfl

/-- The TAS skips originating services for authenticated users and enforces the operator's RLOS
policy, such as the set of allowed destinations of the registration case. -/
structure RlosPolicy where
  allowed : List String
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-005" "REQ-23228-Z.4-006" "REQ-23228-Z.4-007"]
def tasRlos (p : RlosPolicy) (services : List String) (s : RlosSession) :
    Option (List String) :=
  if p.allowed.contains s.destination then
    some (if s.authenticated then [] else services)
  else none

theorem policy_enforced (p : RlosPolicy) (l : List String) (s : RlosSession)
    (h : s.destination ∉ p.allowed) : tasRlos p l s = none := by
  simp [tasRlos, h]

theorem authenticated_bypass (p : RlosPolicy) (l r : List String) (s : RlosSession)
    (h : s.authenticated = true) (hr : tasRlos p l s = some r) : r = [] := by
  unfold tasRlos at hr
  split at hr
  · simpa [h] using hr.symm
  · exact absurd hr (by simp)

/-! ## Service based interfaces -/

/-- IMS nodes may offer SBI and non-SBI interfaces together, to coexist with older nodes. -/
structure ImsNode where
  sbi : Bool
  legacy : Bool
  deriving DecidableEq, Repr

/-- Two nodes can talk when they share an interface kind. -/
@[req "REQ-23228-Z.4-010" "REQ-23228-Z.4-045"]
def canInteract (a b : ImsNode) : Bool := (a.sbi && b.sbi) || (a.legacy && b.legacy)

theorem dual_node_reaches_everyone (b : ImsNode) (h : b.sbi = true ∨ b.legacy = true) :
    canInteract (ImsNode.mk true true) b = true := by
  obtain h | h := h <;> simp [canInteract, h]

/-- What the HSS returns for an authorized query of an IMS user: the assigned S-CSCF and the
profile data of TS 29.228, and data AS or DCSF store for their service logic. -/
structure HssUserData where
  scscf : Option String
  capabilities : List String
  appServers : List String
  barred : Bool
  repositoryData : List (String × String)
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-011" "REQ-23228-Z.4-012" "REQ-23228-Z.4-013"]
def queryIdentity (authorized : Bool) (d : HssUserData) : Option HssUserData :=
  if authorized then some d else none

/-- The HSS authorizes the NF consumer for data and for subscriptions, for repository data also by
service indication. -/
structure HssConsumer where
  name : String
  services : List String
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-014" "REQ-23228-Z.4-015" "REQ-23228-Z.4-016"]
def hssAuthorize (consumers : List String) (c : HssConsumer) (serviceIndication : Option String) :
    Bool :=
  consumers.contains c.name &&
    (match serviceIndication with
    | none => true
    | some s => c.services.contains s)

theorem unknown_consumer_refused (l : List String) (c : HssConsumer) (s : Option String)
    (h : c.name ∉ l) : hssAuthorize l c s = false := by
  simp [hssAuthorize, h]

/-! ## HSS discovery and selection -/

/-- An HSS instance as registered in the NRF. -/
structure HssProfile where
  name : String
  groupId : String
  impiSet : List String := []
  impuSet : List String := []
  psiSet : List String := []
  msisdnSet : List String := []
  sbi : Bool := true
  deriving DecidableEq, Repr

/-- The factors by which an HSS instance is selected. -/
inductive HssKey where
  | groupId (g : String)
  | impi (i : String)
  | impu (i : String)
  | psi (p : String)
  | msisdn (m : String)
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-038" "REQ-23228-Z.4-039" "REQ-23228-Z.4-040"
  "REQ-23228-Z.4-041"]
def serves (h : HssProfile) : HssKey → Bool
  | .groupId g => h.groupId == g
  | .impi i => h.impiSet.contains i
  | .impu i => h.impuSet.contains i
  | .psi p => h.psiSet.contains p
  | .msisdn m => h.msisdnSet.contains m

/-- Selection prefers any instance serving the key; the set of keys comes from whatever the IMS
entity knows. -/
@[req "REQ-23228-Z.4-037" "REQ-23228-Z.4-042" "REQ-23228-Z.4-043"]
def selectHss (known : List HssProfile) (keys : List HssKey) : Option HssProfile :=
  known.find? fun h => keys.any (serves h)

theorem selected_serves (l : List HssProfile) (k : List HssKey) (h : HssProfile)
    (hs : selectHss l k = some h) : h ∈ l ∧ k.any (serves h) = true :=
  ⟨List.mem_of_find?_eq_some hs,
    List.find?_some (p := fun x : HssProfile => k.any (serves x)) hs⟩

/-- An SBI capable entity discovers HSS instances with the NRF unless it knows them otherwise (for
instance locally configured), and may keep the profiles for later use. -/
@[req "REQ-23228-Z.4-036" "REQ-23228-Z.4-044" "REQ-23228-Z.4-047"
  "REQ-23228-Z.4-048"]
def discoverHss (configured cached : List HssProfile) (nrf : Unit → List HssProfile) :
    List HssProfile :=
  if !configured.isEmpty then configured
  else if !cached.isEmpty then cached
  else nrf ()

theorem configured_used_first (c d : List HssProfile) (n : Unit → List HssProfile)
    (h : c ≠ []) : discoverHss c d n = c := by
  simp [discoverHss, h]

/-- What happens with the NRF answer: stored for later (and then subscribed for status changes),
used once, or nothing found, when Diameter is used. -/
inductive HssOutcome where
  | stored (hss : List HssProfile) (subscribed : Bool)
  | perRequest (hss : List HssProfile)
  | diameter
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-046" "REQ-23228-Z.4-051" "REQ-23228-Z.4-052"]
def onNrfAnswer (store : Bool) (found : List HssProfile) : HssOutcome :=
  if found.isEmpty then .diameter
  else if store then .stored found true else .perRequest found

theorem stored_profiles_are_subscribed (b : Bool) (l h : List HssProfile) (s : Bool)
    (hr : onNrfAnswer b l = .stored h s) : s = true := by
  unfold onNrfAnswer at hr
  split at hr
  · cases hr
  · split at hr
    · injection hr with _ h2
      exact h2.symm
    · cases hr

theorem no_result_uses_diameter (b : Bool) : onNrfAnswer b [] = .diameter := rfl

/-- The discovery steps may be run when the registration or the request needs them: entities that
did not prefetch run discovery now. -/
@[req "REQ-23228-Z.4-049" "REQ-23228-Z.4-050"]
def needsDiscovery (cached : List HssProfile) : Bool := cached.isEmpty

/-- The NRF may get the HSS Group ID of an IMPU from the UDR. -/
@[req "REQ-23228-Z.4-053"]
def nrfGroupId (udrGroupIdMap : List (String × String)) (impu : String) : Option String :=
  udrGroupIdMap.lookup impu

/-! ## The HSS Group ID in SIP signalling -/

/-- The procedures whose SIP messages may carry the HSS Group ID. -/
inductive SipProcedure where
  | initialRegistration | terminatingSession | originatingSession
  deriving DecidableEq, Repr

@[req "REQ-23228-Z.4-054" "REQ-23228-Z.4-055" "REQ-23228-Z.4-056"
  "REQ-23228-Z.4-057"]
def mayCarryGroupId : SipProcedure → Bool
  | .initialRegistration => true
  | .terminatingSession => true
  | .originatingSession => true

/-- A SIP message with the HSS Group ID of a UE and the next hop. -/
structure GroupIdMessage where
  groupId : Option String
  insideHomeNetwork : Bool
  servesUe : Bool
  deriving DecidableEq, Repr

/-- The I-CSCF puts the ID in; every IMS node keeps it, uses it to select the HSS and passes it
on, but never outside the home network or to the other party. -/
@[req "REQ-23228-Z.4-058" "REQ-23228-Z.4-059" "REQ-23228-Z.4-060"
  "REQ-23228-Z.4-061"]
def forwardGroupId (m : GroupIdMessage) : GroupIdMessage :=
  if m.insideHomeNetwork && m.servesUe then m else { m with groupId := none }

theorem never_leaves_home (m : GroupIdMessage) (h : m.insideHomeNetwork = false) :
    (forwardGroupId m).groupId = none := by
  simp [forwardGroupId, h]

theorem not_sent_to_other_party (m : GroupIdMessage) (h : m.servesUe = false) :
    (forwardGroupId m).groupId = none := by
  simp [forwardGroupId, h]

theorem kept_in_home (m : GroupIdMessage) (h : m.insideHomeNetwork = true)
    (g : m.servesUe = true) : forwardGroupId m = m := by
  simp [forwardGroupId, h, g]

/-! ## Media functions and IMS AS discovery -/

/-- How a deployment splits the MRF. -/
inductive MrfDeployment where
  | colocated | separated
  deriving DecidableEq, Repr

/-- The service descriptor a discovery request uses: always MRF, except that an MRFC discovering
the MRFP names it. -/
@[req "REQ-23228-Z.4-062" "REQ-23228-Z.4-069" "REQ-23228-Z.4-070"
  "REQ-23228-Z.4-071"]
def mrfDescriptor (dep : MrfDeployment) (requester : String) (wantsMrfp : Bool) : String :=
  match dep with
  | .colocated => "MRF"
  | .separated => if requester == "MRFC" && wantsMrfp then "MRFP" else "MRF"

theorem only_mrfc_discovers_mrfp (r : String) (w : Bool) (h : r ≠ "MRFC") :
    mrfDescriptor .separated r w = "MRF" := by
  simp [mrfDescriptor, h]

/-- An MRF profile: the media services it offers and, optionally, its location. -/
structure MrfProfile where
  name : String
  mediaServices : List String
  location : Option Nat := none
  deriving DecidableEq, Repr

/-- The selected MRF supports the capabilities listed; the NRF answers only MRFs supporting all of
them; other criteria such as proximity may rank them. -/
@[req "REQ-23228-Z.4-063" "REQ-23228-Z.4-064" "REQ-23228-Z.4-068"]
def selectMrf (all : List MrfProfile) (wanted : List String) : List MrfProfile :=
  all.filter fun m => wanted.all m.mediaServices.contains

theorem selected_mrf_supports_all (l : List MrfProfile) (w : List String) (m : MrfProfile)
    (h : m ∈ selectMrf l w) (s : String) (hs : s ∈ w) : s ∈ m.mediaServices := by
  have := (List.mem_filter.1 h).2
  simpa using (List.all_eq_true.1 this s hs)

/-- MRF (and, when separate, MRFP) instances configured for NRF discovery register with their
profile, which may include implementation details such as location. -/
@[req "REQ-23228-Z.4-065" "REQ-23228-Z.4-066" "REQ-23228-Z.4-067"]
def registerMrf (nrf : List MrfProfile) (configured : Bool) (m : MrfProfile) : List MrfProfile :=
  if configured then m :: nrf.filter (·.name != m.name) else nrf

theorem registered_mrf_found (n : List MrfProfile) (m : MrfProfile) :
    m ∈ registerMrf n true m := by
  simp [registerMrf]

/-- An IMS AS profile: the services and data channel events it supports. -/
structure AsProfile where
  name : String
  services : List String
  dcEvents : List String
  imsEventExposure : Bool := false
  deriving DecidableEq, Repr

/-- The NF consumer selects by supported DC events and by the event exposure service; it may ask
for a list, and then only AS supporting all of them are returned. -/
@[req "REQ-23228-Z.4-072" "REQ-23228-Z.4-073" "REQ-23228-Z.4-074"
  "REQ-23228-Z.4-076"]
def selectAs (all : List AsProfile) (services events : List String) : List AsProfile :=
  all.filter fun a => services.all a.services.contains && events.all a.dcEvents.contains

theorem selected_as_supports_events (l : List AsProfile) (s e : List String) (a : AsProfile)
    (h : a ∈ selectAs l s e) (x : String) (hx : x ∈ e) : x ∈ a.dcEvents := by
  have := (List.mem_filter.1 h).2
  rw [Bool.and_eq_true] at this
  simpa using (List.all_eq_true.1 this.2 x hx)

/-- An IMS AS set up for NRF discovery registers, listing the events it supports. -/
@[req "REQ-23228-Z.4-075" "REQ-23228-Z.4-078" "REQ-23228-Z.4-192"
  "REQ-23228-Z.4-193"]
def registerAs (nrf : List AsProfile) (configured : Bool) (a : AsProfile) : List AsProfile :=
  if configured then a :: nrf.filter (·.name != a.name) else nrf

theorem registered_as_found (n : List AsProfile) (a : AsProfile) : a ∈ registerAs n true a := by
  simp [registerAs]

end FiveGLean.TS23228
