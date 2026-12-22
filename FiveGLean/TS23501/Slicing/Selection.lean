/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Nssai

/-!
# TS 23.501: selection of network slices (clause 5.15.5)

The Requested NSSAI built by the UE, routing by the (R)AN, the determination of
the Allowed NSSAI by the AMF or NSSF, the handling of slices subject to
Network Slice-Specific Authentication and Authorization at registration, the
change of the set of slices, AMF redirection, and PDU session establishment.
Operator policies, analytics and choices the specification leaves open are
parameters.
-/

namespace FiveGLean.TS23501.Slicing

open FiveGLean.Spec
open FiveGLean.TS23003.Slicing (Snssai)

/-! ## Clause 5.15.5.2.1: the Requested NSSAI -/

/-- What the UE has for the serving PLMN and the access type used. -/
structure UeNssaiContext where
  defaultConfigured : List Snssai := []
  configured : List Snssai := []
  allowed : List Snssai := []
  rejected : List Snssai := []
  pending : List Snssai := []
  deriving DecidableEq, Repr

/-- The source of a Requested NSSAI. -/
@[req "REQ-23501-5.15.5.2.1-002" "REQ-23501-5.15.5.2.1-003" "REQ-23501-5.15.5.2.1-004"
  "REQ-23501-5.15.5.2.1-005"]
inductive RequestBase where
  | defaultConfigured
  | configured
  | allowed
  /-- Allowed NSSAI plus S-NSSAIs of the Configured NSSAI not yet allowed. -/
  | allowedPlus (extra : List Snssai)
  deriving DecidableEq, Repr

/-- The S-NSSAIs a base offers. The Default Configured NSSAI is only usable
without Configured and Allowed NSSAI, the Configured NSSAI only without
Allowed NSSAI. -/
@[req "REQ-23501-5.15.5.2.1-006" "REQ-23501-5.15.5.2.1-008"]
def UeNssaiContext.offer (u : UeNssaiContext) : RequestBase → List Snssai
  | .defaultConfigured =>
    if u.configured.isEmpty && u.allowed.isEmpty then u.defaultConfigured else []
  | .configured => if u.allowed.isEmpty then u.configured else []
  | .allowed => u.allowed
  | .allowedPlus extra => u.allowed ++ extra.filter u.configured.contains

/-- The Requested NSSAI: the S-NSSAIs the UE wishes (`wanted`) among those the
base offers, without rejected and without pending ones. -/
@[req "REQ-23501-5.15.5.2.1-001" "REQ-23501-5.15.5.2.1-007" "REQ-23501-5.15.5.2.1-057"]
def UeNssaiContext.requested (u : UeNssaiContext) (base : RequestBase)
    (wanted : Snssai → Bool) : List Snssai :=
  (u.offer base).filter fun s => wanted s && !u.rejected.contains s && !u.pending.contains s

theorem requested_not_rejected (u : UeNssaiContext) (b w) :
    ∀ s ∈ u.requested b w, s ∉ u.rejected ∧ s ∉ u.pending := by
  intro s hs
  simp only [UeNssaiContext.requested, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hs
  exact ⟨hs.2.1.2, hs.2.2⟩

/-- Pending and requested S-NSSAIs share a common NSSRG when the UE is still
interested in the Pending NSSAI. -/
@[req "REQ-23501-5.15.5.2.1-009"]
def requestCompatibleWithPending (groups : Snssai → List Nat) (stillInterested : Bool)
    (requested pending : List Snssai) : Bool :=
  !stillInterested || requestAlongPending groups requested pending

/-- The slicing content of a Registration Request. -/
structure RegistrationSlicing where
  requested : List NssaiEntry
  /-- The Requested NSSAI is based on the Default Configured NSSAI. -/
  defaultIndication : Bool
  deriving DecidableEq, Repr

/-- Build it: the base is indicated when it is the Default Configured NSSAI, and
the HPLMN S-NSSAIs of established PDU sessions always appear in the mapping,
with or without a corresponding VPLMN S-NSSAI. -/
@[req "REQ-23501-5.15.5.2.1-010" "REQ-23501-5.15.5.2.1-013"]
def registrationSlicing (base : RequestBase) (requested : List NssaiEntry)
    (sessionHplmn : List Snssai) : RegistrationSlicing :=
  let covered := requested.flatMap (·.mapped)
  let extra := sessionHplmn.filter fun h => !covered.contains h
  { requested := requested ++ extra.map fun h => { snssai := h, mapped := [h] }
    defaultIndication := base == .defaultConfigured }

theorem registrationSlicing_sessions (b r) (hs : List Snssai) :
    ∀ h ∈ hs, h ∈ (registrationSlicing b r hs).requested.flatMap (·.mapped) := by
  intro h hh
  simp only [registrationSlicing, List.flatMap_append, List.mem_append]
  by_cases c : h ∈ r.flatMap (·.mapped)
  · exact Or.inl c
  · refine Or.inr (List.mem_flatMap.mpr ⟨⟨h, [h], []⟩, ?_, by simp⟩)
    exact List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh, by simpa using c⟩, rfl⟩

/-- Where the UE puts the Requested NSSAI. No NSSAI is indicated without a
Configured, Allowed or Default Configured NSSAI; otherwise the access stratum
inclusion follows the inclusion mode (clause 5.15.9). -/
@[req "REQ-23501-5.15.5.2.1-011" "REQ-23501-5.15.5.2.1-012"]
def signalledNssai (u : UeNssaiContext) (asIncluded : Bool) (requested : List Snssai) :
    Option (List Snssai) × Option (List Snssai) :=
  if u.configured.isEmpty && u.allowed.isEmpty && u.defaultConfigured.isEmpty then (none, none)
  else (if asIncluded then some requested else none, some requested)

/-- The AMF the (R)AN selects for the initial NAS signalling. -/
inductive RanTarget where
  | amfForNssai (requested : List Snssai)
  | amfForGuami (guami : Nat)
  | defaultAmf
  deriving DecidableEq, Repr

/-- The (R)AN routes on the GUAMI or the Requested NSSAI obtained when the
connection was established, and to a default AMF without either. -/
@[req "REQ-23501-5.15.5.2.1-014" "REQ-23501-5.15.5.2.1-015"]
def ranRoute (requested : Option (List Snssai)) (guami : Option Nat) : RanTarget :=
  match guami, requested with
  | some g, _ => .amfForGuami g
  | none, some r => .amfForNssai r
  | none, none => .defaultAmf

/-! ## Clause 5.15.5.2.1: determination of the Allowed NSSAI -/

/-- What the AMF or NSSF knows when it determines the Allowed NSSAI. Slice
values are Serving PLMN values; `hplmn` gives the subscribed value. -/
structure SelectionContext where
  subscribed : List Subscribed
  /-- Mapping of a Serving PLMN S-NSSAI to the HPLMN one, from the UE or from
  configuration. -/
  hplmn : Snssai → Snssai := id
  /-- Available in the UE's current Tracking Area. -/
  available : Snssai → Bool
  /-- Restrictions from the NSSF or decisions from load, service experience or
  dispersion analytics. -/
  restricted : Snssai → Bool := fun _ => false
  /-- Defaults of the subscription, as Serving PLMN values. -/
  defaults : List Snssai
  /-- Subscribed S-NSSAIs added by local policy. -/
  policyExtras : List Snssai := []

/-- The subscription entry matching a Serving PLMN S-NSSAI. -/
def SelectionContext.entry (c : SelectionContext) (s : Snssai) : Option Subscribed :=
  c.subscribed.find? fun e => e.snssai == c.hplmn s

/-- NSSRG groups of a Serving PLMN S-NSSAI. -/
def SelectionContext.groups (c : SelectionContext) (s : Snssai) : List Nat :=
  ((c.entry s).map (·.nssrg)).getD []

/-- An S-NSSAI is permitted when it matches a subscribed one, is available in
the TA and is not restricted. -/
@[req "REQ-23501-5.15.5.2.1-017" "REQ-23501-5.15.5.2.1-020" "REQ-23501-5.15.5.2.1-021"
  "REQ-23501-5.15.5.2.1-027"]
def SelectionContext.permitted (c : SelectionContext) (s : Snssai) : Bool :=
  (c.entry s).isSome && c.available s && !c.restricted s

/-- The Requested NSSAI actually checked: the permitted requested S-NSSAIs, or
the permitted defaults when none is requested or permitted. -/
@[req "REQ-23501-5.15.5.2.1-024" "REQ-23501-5.15.5.2.1-025" "REQ-23501-5.15.5.2.1-026"]
def SelectionContext.base (c : SelectionContext) (requested : List Snssai) : List Snssai :=
  match requested.filter c.permitted with
  | [] => c.defaults.filter c.permitted
  | r :: rs => r :: rs

/-- Keep, in order, the S-NSSAIs that still share a common NSSRG. -/
def keepCommon (groups : Snssai → List Nat) (kept : List Snssai) : List Snssai → List Snssai
  | [] => kept
  | s :: rest =>
    keepCommon groups (if commonNssrg groups (kept ++ [s]) then kept ++ [s] else kept) rest

theorem keepCommon_common (g) : ∀ (l kept : List Snssai),
    commonNssrg g kept = true → commonNssrg g (keepCommon g kept l) = true := by
  intro l
  induction l with
  | nil => intro kept h; exact h
  | cons s rest ih =>
    intro kept h
    apply ih
    split
    · assumption
    · exact h

theorem keepCommon_subset (g) : ∀ (l kept : List Snssai),
    ∀ s ∈ keepCommon g kept l, s ∈ kept ∨ s ∈ l := by
  intro l
  induction l with
  | nil => intro kept s h; exact Or.inl h
  | cons x rest ih =>
    intro kept s h
    rcases ih _ s h with h | h
    · split at h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · simp at h; exact Or.inr (h ▸ List.mem_cons_self)
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The Allowed NSSAI: the permitted requested (or default) S-NSSAIs plus the
permitted ones local policy adds, restricted to a common NSSRG and to eight. -/
@[req "REQ-23501-5.15.5.2.1-028" "REQ-23501-5.15.5.2.1-029" "REQ-23501-5.15.5.2.1-030"
  "REQ-23501-5.15.5.2.1-037"]
def SelectionContext.allowed (c : SelectionContext) (requested : List Snssai) : List Snssai :=
  (keepCommon c.groups [] (c.base requested ++ c.policyExtras.filter c.permitted)).take 8

theorem base_permitted (c : SelectionContext) (r) : ∀ s ∈ c.base r, c.permitted s = true := by
  intro s hs
  unfold SelectionContext.base at hs
  split at hs
  · exact (List.mem_filter.mp hs).2
  · rename_i x xs heq
    rw [← heq] at hs
    exact (List.mem_filter.mp hs).2

/-- Every allowed S-NSSAI is subscribed, available and unrestricted. -/
theorem allowed_permitted (c : SelectionContext) (r) :
    ∀ s ∈ c.allowed r, c.permitted s = true := by
  intro s hs
  have h := keepCommon_subset c.groups _ [] s (List.mem_of_mem_take hs)
  rcases h with h | h
  · cases h
  · rcases List.mem_append.mp h with h | h
    · exact base_permitted c r s h
    · exact (List.mem_filter.mp h).2

/-- The mapping of the Allowed NSSAI to the subscribed values. -/
@[req "REQ-23501-5.15.5.2.1-032"]
def SelectionContext.allowedMapping (c : SelectionContext) (requested : List Snssai) :
    List NssaiEntry :=
  (c.allowed requested).map fun s =>
    { snssai := s, mapped := if c.hplmn s = s then [] else [c.hplmn s] }

/-- Why the Configured NSSAI of the UE may have to be updated. -/
structure ConfigurationTrigger where
  noRequested : Bool := false
  incorrectMapping : Bool := false
  invalidInPlmn : Bool := false
  defaultIndication : Bool := false
  deriving DecidableEq, Repr

/-- The AMF or NSSF may then determine the Configured NSSAI and its mapping. -/
@[req "REQ-23501-5.15.5.2.1-033" "REQ-23501-5.15.5.2.1-039" "REQ-23501-5.15.5.2.1-050"]
def ConfigurationTrigger.mayReconfigure (t : ConfigurationTrigger) : Bool :=
  t.noRequested || t.incorrectMapping || t.invalidInPlmn || t.defaultIndication

/-- Subscriptions of AMF and NSSF to NWDAF analytics and NSSF availability
notifications. -/
structure AnalyticsSetup where
  amfAnalytics : Bool := false
  nssfAnalytics : Bool := false
  amfAvailabilityNotifications : Bool := false
  deriving DecidableEq, Repr

/-- Who decides the Allowed NSSAI. -/
inductive Decider where
  | amf
  | nssf
  deriving DecidableEq, Repr

/-- With an Allowed NSSAI in the UE context the AMF may be configured to decide
itself (step A); otherwise it queries the NSSF (step B). -/
@[req "REQ-23501-5.15.5.2.1-018" "REQ-23501-5.15.5.2.1-023" "REQ-23501-5.15.5.2.1-031"
  "REQ-23501-5.15.5.2.1-034"]
def decider (configuredToDecide canServeAll : Bool) : Decider :=
  if configuredToDecide && canServeAll then .amf else .nssf

/-- Whether the NSSF takes analytics into account: only when the AMF did not
itself subscribe to the availability notifications. -/
@[req "REQ-23501-5.15.5.2.1-019" "REQ-23501-5.15.5.2.1-022" "REQ-23501-5.15.5.2.1-035"]
def nssfUsesAnalytics (a : AnalyticsSetup) : Bool :=
  a.nssfAnalytics && !a.amfAvailabilityNotifications

/-- The answer of the NSSF. -/
@[req "REQ-23501-5.15.5.2.1-038" "REQ-23501-5.15.5.2.1-042" "REQ-23501-5.15.5.2.1-043"
  "REQ-23501-5.15.5.2.1-045"]
structure NssfResponse where
  allowed : List NssaiEntry
  configured : Option (List NssaiEntry) := none
  /-- NRF(s) to select NFs within the selected instances. -/
  sliceNrfs : List Nat := []
  /-- NRF to find candidate AMFs of the AMF Set. -/
  amfSetNrf : Option Nat := none
  /-- NSI IDs of the selected instances; absent when selection is deferred. -/
  nsiIds : List (Snssai × Option NsiId) := []
  rejected : List Rejected := []
  targetNssai : Option (List Snssai) := none
  deriving DecidableEq, Repr

/-- The NSSF may choose an instance among those able to serve an S-NSSAI, or
defer the choice until a service of the instance is selected. -/
@[req "REQ-23501-5.15.5.2.1-036"]
def nssfSelectInstance (deferred : Bool) (pick : List NsiId → Option NsiId)
    (able : List NsiId) : Option NsiId :=
  if deferred then none else pick able

/-- The NSSF returns a Configured NSSAI on the Default Configured NSSAI
indication, may return rejected S-NSSAIs and a Target NSSAI. -/
@[req "REQ-23501-5.15.5.2.1-040" "REQ-23501-5.15.5.2.1-041" "REQ-23501-5.15.5.2.1-044"
  "REQ-23501-5.15.5.2.1-046"]
def nssfRespond (c : SelectionContext) (requested : List Snssai) (t : ConfigurationTrigger)
    (configured : List NssaiEntry) : NssfResponse :=
  let unavailable := requested.filter fun s => !c.available s
  { allowed := c.allowedMapping requested
    configured := if t.defaultIndication then some configured else none
    rejected := (requested.filter fun s => !c.permitted s).map fun s =>
      { snssai := s, scope := if c.available s then .plmn else .currentRegistrationArea }
    targetNssai := if unavailable.isEmpty then none else some requested }

theorem nssfRespond_default_configured (c r cfg) :
    (nssfRespond c r ⟨false, false, false, true⟩ cfg).configured = some cfg := rfl

/-- The AMF queries the NRF, configured or given by the NSSF, for the target
AMF Set. -/
@[req "REQ-23501-5.15.5.2.1-047"]
def amfSetNrfToQuery (fromNssf preconfigured : Option Nat) : Option Nat :=
  fromNssf.or preconfigured

/-- A Registration Area fits the Allowed NSSAI when every S-NSSAI is available
in every Tracking Area of it. -/
@[req "REQ-23501-5.15.5.2.1-048"]
def registrationAreaFits (avail : Tai → Snssai → Bool) (ra : List Tai)
    (allowed : List Snssai) : Bool :=
  ra.all fun t => allowed.all (avail t)

/-- The Registration Area built from candidate TAs. -/
def registrationArea (avail : Tai → Snssai → Bool) (candidates : List Tai)
    (allowed : List Snssai) : List Tai :=
  candidates.filter fun t => allowed.all (avail t)

theorem registrationArea_fits (avail c a) :
    registrationAreaFits avail (registrationArea avail c a) a = true := by
  simp only [registrationAreaFits, registrationArea, List.all_eq_true]
  intro t ht
  have := (List.mem_filter.mp ht).2
  simpa [List.all_eq_true] using this

/-- RFSP index for a Target NSSAI: from the PCF, or from local configuration
when no PCF is deployed. -/
@[req "REQ-23501-5.15.5.2.1-054"]
def rfspForTarget (pcf : Option (List Snssai → Nat)) (localCfg : List Snssai → Nat)
    (target : List Snssai) : Nat :=
  match pcf with
  | some f => f target
  | none => localCfg target

/-! ## Clause 5.15.5.2.1: slices subject to NSSAA at registration -/

/-- Outcome of Network Slice-Specific Authentication and Authorization for one
S-NSSAI, as kept in the UE context. -/
inductive NssaaStatus where
  | notStarted
  | ongoing
  | success
  | failure
  deriving DecidableEq, Repr

/-- What the AMF answers to the Registration Request. -/
inductive RegistrationAnswer where
  | accept (allowed pending : List Snssai) (rejected : List Rejected) (nssaaToBePerformed : Bool)
  | reject (rejected : List Rejected)
  deriving DecidableEq, Repr

/-- Answer of the AMF. `permitted` is the outcome of the subscription and
availability checks, `needsNssaa` tells which are subject to NSSAA, and
`status` is the stored result of earlier runs (of any access type). -/
@[req "REQ-23501-5.15.5.2.1-052" "REQ-23501-5.15.5.2.1-053" "REQ-23501-5.15.5.2.1-055"
  "REQ-23501-5.15.5.2.1-058"]
def registrationAnswer (permitted : List Snssai) (rejected : List Rejected)
    (needsNssaa : Snssai → Bool) (status : Snssai → NssaaStatus) : RegistrationAnswer :=
  let allowed := permitted.filter fun s => !needsNssaa s || status s == .success
  let pending := permitted.filter fun s =>
    needsNssaa s && (status s == .notStarted || status s == .ongoing)
  if allowed.isEmpty && pending.isEmpty then .reject rejected
  else .accept allowed pending rejected allowed.isEmpty

/-- An S-NSSAI waiting for NSSAA is never in the Allowed NSSAI. -/
theorem pending_not_allowed {p r n st a pd rj b}
    (h : registrationAnswer p r n st = .accept a pd rj b) : ∀ s ∈ pd, s ∉ a := by
  unfold registrationAnswer at h
  generalize ha : p.filter (fun s => !n s || st s == .success) = al at h
  generalize hp : p.filter (fun s => n s && (st s == .notStarted || st s == .ongoing)) = pe at h
  simp only at h
  split at h
  · cases h
  · cases h
    intro s hs hsa
    rw [← hp] at hs
    rw [← ha] at hsa
    have h1 := (List.mem_filter.mp hs).2
    have h2 := (List.mem_filter.mp hsa).2
    revert h1 h2
    cases n s <;> cases st s <;> decide

/-- With no S-NSSAI subject to NSSAA and nothing permitted, registration is
rejected with the rejected S-NSSAIs and their causes. -/
@[req "REQ-23501-5.15.5.2.1-049" "REQ-23501-5.15.5.2.1-051"]
theorem registration_rejected_without_slice (rj : List Rejected) (n st) :
    registrationAnswer [] rj n st = .reject rj := rfl

/-- The mapping carried by the Pending NSSAI, when applicable. -/
@[req "REQ-23501-5.15.5.2.1-056"]
def pendingWithMapping (hplmn : Snssai → Snssai) (pending : List Snssai) : List NssaiEntry :=
  pending.map fun s => { snssai := s, mapped := if hplmn s = s then [] else [hplmn s] }

/-- While only awaiting NSSAA the UE is registered but uses no service of the
PLMN on any access, except exempted ones such as emergency services. -/
@[req "REQ-23501-5.15.5.2.1-059"]
def mayUseService (allowedReceived emergency : Bool) : Bool := allowedReceived || emergency

/-- The S-NSSAIs for which the AMF starts NSSAA after accepting: those pending,
except, by network policy, those already started on the other access. -/
@[req "REQ-23501-5.15.5.2.1-060"]
def nssaaToStart (pending startedOtherAccess : List Snssai) (skipStarted : Bool) :
    List Snssai :=
  pending.filter fun s => !(skipStarted && startedOtherAccess.contains s)

/-- At the end of NSSAA the new Allowed NSSAI contains the previously allowed
S-NSSAIs and the successful pending ones. -/
@[req "REQ-23501-5.15.5.2.1-061"]
def allowedAfterNssaa (allowed pending : List Snssai) (success : Snssai → Bool) :
    List Snssai :=
  allowed ++ pending.filter success

/-- What the AMF does when all NSSAA runs are finished. -/
inductive NssaaConclusion where
  | updateAllowed (allowed : List Snssai) (reRegister : Bool)
  | deregister (rejected : List Rejected)
  deriving DecidableEq, Repr

/-- If nothing can be allowed, not even a default S-NSSAI, the UE is
deregistered with the rejected S-NSSAIs; otherwise the UE is updated, told to
register again if the AMF has to change. -/
@[req "REQ-23501-5.15.5.2.1-062" "REQ-23501-5.15.5.2.1-063" "REQ-23501-5.15.5.2.1-064"]
def concludeNssaa (allowed defaults : List Snssai) (amfChange : Bool)
    (rejected : List Rejected) : NssaaConclusion :=
  match allowed, defaults with
  | [], [] => .deregister rejected
  | [], d :: ds => .updateAllowed (d :: ds) amfChange
  | a :: as, _ => .updateAllowed (a :: as) amfChange

theorem concludeNssaa_allowed_nonempty {a d c r al rr}
    (h : concludeNssaa a d c r = .updateAllowed al rr) : al ≠ [] := by
  unfold concludeNssaa at h
  split at h <;> cases h <;> simp

/-- The AMF can query the UDM during registration or EPS to 5GS handover. -/
@[req "REQ-23501-5.15.5.2.1-016"]
def udmQueryNeeded (hasSubscribed : Bool) (registrationOrHandover : Bool) : Bool :=
  !hasSubscribed && registrationOrHandover

/-! ## Clause 5.15.5.2.2: modifying the set of network slices -/

/-- Why the set of slices of a registered UE changes. -/
inductive SliceChangeCause where
  | ueRequest
  | localPolicy
  | subscriptionChange
  | mobility
  | dispersionData
  | operational
  deriving DecidableEq, Repr

/-- The procedure carrying the change. -/
inductive ChangeProcedure where
  | registration
  | ueConfigurationUpdate
  deriving DecidableEq, Repr

/-- A change of slices: the UE uses a Registration procedure over that access;
the network uses a Registration or a UE Configuration Update. -/
@[req "REQ-23501-5.15.5.2.2-001" "REQ-23501-5.15.5.2.2-002" "REQ-23501-5.15.5.2.2-004"
  "REQ-23501-5.15.5.2.2-012"]
def changeProcedure (cause : SliceChangeCause) (duringRegistration : Bool) : ChangeProcedure :=
  match cause with
  | .ueRequest => .registration
  | _ => if duringRegistration then .registration else .ueConfigurationUpdate

/-- A network update of the slices. -/
@[req "REQ-23501-5.15.5.2.2-003" "REQ-23501-5.15.5.2.2-005"]
structure SliceUpdate where
  allowed : List NssaiEntry
  configured : Option (List NssaiEntry) := none
  rejected : List Rejected := []
  registrationArea : List Tai := []
  /-- The UE must register again, possibly through another AMF. -/
  reRegister : Bool := false
  deriving DecidableEq, Repr

/-- Steps after an update that requires re-registration. -/
inductive ReRegistrationStep where
  | ueAcknowledges
  | amfReleasesNas
  | ueRegistersMobility (requested : List NssaiEntry) (asHasGuami : Bool)
  deriving DecidableEq, Repr

/-- The AMF releases the NAS connection after the acknowledgement, and the UE
in CM-IDLE registers (Mobility Registration Update) with the Requested NSSAI
and its mapping, without GUAMI in the access stratum. -/
@[req "REQ-23501-5.15.5.2.2-006" "REQ-23501-5.15.5.2.2-007" "REQ-23501-5.15.5.2.2-008"
  "REQ-23501-5.15.5.2.2-009"]
def reRegistrationSteps (requested : List NssaiEntry) : List ReRegistrationStep :=
  [.ueAcknowledges, .amfReleasesNas, .ueRegistersMobility requested false]

/-- A PDU session of a UE, with the slice it uses. -/
structure SliceSession where
  id : Nat
  snssai : Snssai
  deriving DecidableEq, Repr

/-- The sessions the AMF or the SMF releases for slices no longer available
when replacement is not used. -/
@[req "REQ-23501-5.15.5.2.2-010" "REQ-23501-5.15.5.2.2-011" "REQ-23501-5.15.5.2.2-013"]
def sessionsToRelease (sessions : List SliceSession) (stillAllowed : Snssai → Bool)
    (replaced : Snssai → Bool) : List Nat :=
  (sessions.filter fun s => !stillAllowed s.snssai && !replaced s.snssai).map (·.id)

theorem sessionsToRelease_keeps_allowed (ss f g) (s : SliceSession) (_ : s ∈ ss)
    (h : f s.snssai = true) (uniq : ∀ t ∈ ss, t.id = s.id → t = s) :
    s.id ∉ sessionsToRelease ss f g := by
  intro hm
  obtain ⟨t, ht, e⟩ := List.mem_map.mp hm
  obtain ⟨htm, hp⟩ := List.mem_filter.mp ht
  rw [uniq t htm e, h] at hp
  simp at hp

/-- The consequence of a change of the registered slices on AMF and sessions. -/
@[req "REQ-23501-5.15.5.2.2-014" "REQ-23501-5.15.5.2.2-015"]
structure ChangeEffect where
  amfChange : Bool
  replaceSessions : List (Nat × Snssai)
  deriving DecidableEq, Repr

/-- An AF request to replace a slice for a UE, or to end the replacement. -/
@[req "REQ-23501-5.15.5.2.2-016" "REQ-23501-5.15.5.2.2-017" "REQ-23501-5.15.5.2.2-018"
  "REQ-23501-5.15.5.2.2-022"]
inductive AfReplacementRequest where
  | replace (replaced alternative : Snssai) (duration : Option Nat)
  | terminate (replaced : Snssai)
  deriving DecidableEq, Repr

/-- The answer to the PCF about a requested replacement. -/
inductive ReplacementOutcome where
  | triggered
  | notTriggeredNotSubscribed
  | notTriggeredNotSupportedInRa
  | notHandled
  deriving DecidableEq, Repr

/-- Whether the AMF performs the replacement; the outcome is reported to the PCF,
which notifies the AF if it subscribed. -/
@[req "REQ-23501-5.15.5.2.2-019" "REQ-23501-5.15.5.2.2-020" "REQ-23501-5.15.5.2.2-021"]
def replacementOutcome (amfSupports subscribed supportedInRa : Bool) : ReplacementOutcome :=
  if !amfSupports then .notHandled
  else if !subscribed then .notTriggeredNotSubscribed
  else if !supportedInRa then .notTriggeredNotSupportedInRa
  else .triggered

/-- After termination the UE may request the replaced S-NSSAI again. -/
@[req "REQ-23501-5.15.5.2.2-023"]
def afterTermination (u : UeSliceStore) (replaced : Snssai) : UeSliceStore :=
  { u with alternatives := u.alternatives.filter fun a => a.2.1 != replaced }

/-! ## Clause 5.15.5.2.3: AMF re-allocation due to network slicing -/

/-- Candidate target AMFs of a redirection. -/
inductive TargetAmfs where
  | candidateList (amfs : List Nat)
  | amfSet (set : Nat)
  deriving DecidableEq, Repr

/-- The path of the redirected Registration Request. -/
inductive Redirection where
  | direct (targets : TargetAmfs)
  | viaRan (selectionInfo : TargetAmfs)
  deriving DecidableEq, Repr

/-- A list of candidate AMFs is only usable by direct signalling; through the
5G-AN the message carries the information to select the new AMF. -/
@[req "REQ-23501-5.15.5.2.3-001" "REQ-23501-5.15.5.2.3-002" "REQ-23501-5.15.5.2.3-003"]
def redirect (targets : TargetAmfs) (preferRan : Bool) : Redirection :=
  match targets with
  | .candidateList l => .direct (.candidateList l)
  | .amfSet s => if preferRan then .viaRan (.amfSet s) else .direct (.amfSet s)

theorem redirect_list_direct (l p) : redirect (.candidateList l) p = .direct (.candidateList l) :=
  rfl

/-- A newly requested S-NSSAI not supported in the current TA may lead to a
Target NSSAI, which the NG-RAN may use to redirect or hand over the UE. -/
@[req "REQ-23501-5.15.5.2.3-004" "REQ-23501-5.15.5.2.3-005"]
def targetNssaiFor (requested : List Snssai) (availableHere : Snssai → Bool) :
    Option (List Snssai) :=
  if requested.all availableHere then none else some requested

/-- When the UE must move to another AMF: at registration, at EPS to 5GS
handover over N26, or initiated by the network for a registered UE. -/
@[req "REQ-23501-5.15.5.2.3-006" "REQ-23501-5.15.5.2.3-007"]
inductive RedirectTrigger where
  | registration
  | epsHandover
  | networkInitiated
  deriving DecidableEq, Repr

/-! ## Clause 5.15.5.3: PDU Session establishment in a network slice -/

/-- The UE's choice of S-NSSAI for a PDU session: from the URSP (NSSP) rule
matching the application, else the UE Local Configuration, else none. A URSP
default rule is the fallback of the matching function. -/
@[req "REQ-23501-5.15.5.3-001" "REQ-23501-5.15.5.3-002" "REQ-23501-5.15.5.3-003"
  "REQ-23501-5.15.5.3-004"]
def sessionSliceChoice (ursp : Nat → Option Snssai) (defaultRule localCfg : Option Snssai)
    (application : Nat) (allowed : List Snssai) : Option Snssai :=
  (((ursp application).or defaultRule).or localCfg).filter allowed.contains

theorem sessionSliceChoice_allowed {u d l a al s} (h : sessionSliceChoice u d l a al = some s) :
    s ∈ al := by
  unfold sessionSliceChoice at h
  have := (Option.filter_eq_some_iff.mp h).2
  simpa using this

/-- What the UE does to carry an application: reuse the session of the slice,
or request a new one, possibly with the DNN the application gives. -/
inductive SessionAction where
  | reuse (id : Nat)
  | establish (snssai : Option Snssai) (dnn : Option String)
  deriving DecidableEq, Repr

/-- The UE applies the stored rules to find or create the session. -/
@[req "REQ-23501-5.15.5.3-005" "REQ-23501-5.15.5.3-006"]
def sessionFor (sessions : List SliceSession) (choice : Option Snssai) (dnn : Option String) :
    SessionAction :=
  match sessions.find? fun s => some s.snssai == choice with
  | some s => .reuse s.id
  | none => .establish choice dnn

/-- Which function resolves the slice for SMF selection. -/
inductive SmfLookup where
  | nrf (id : Nat)
  | askNssf
  deriving DecidableEq, Repr

/-- The AMF uses the appropriate NRF (of the right level when it belongs to
several instances) or asks the NSSF with the S-NSSAI. -/
@[req "REQ-23501-5.15.5.3-007" "REQ-23501-5.15.5.3-011"]
def smfLookup (configuredNrf : Snssai → Option Nat) (s : Snssai) : SmfLookup :=
  match configuredNrf s with
  | some n => .nrf n
  | none => .askNssf

/-- The NSSF may return an NSI ID; the AMF or NSSF may choose the S-NSSAI and
instance from analytics, and the AMF the SMF instance from the candidates
using analytics. -/
@[req "REQ-23501-5.15.5.3-008" "REQ-23501-5.15.5.3-009" "REQ-23501-5.15.5.3-010"]
def chooseByLoad {α : Type} (load : α → Nat) : List α → Option α
  | [] => none
  | x :: xs =>
    match chooseByLoad load xs with
    | none => some x
    | some y => some (if load x ≤ load y then x else y)

/-- A PDU session is only moved to another access whose Allowed NSSAI contains
its S-NSSAI. -/
@[req "REQ-23501-5.15.5.3-012"]
def mayMoveSession (s : SliceSession) (targetAllowed : List Snssai) : Bool :=
  targetAllowed.contains s.snssai

end FiveGLean.TS23501.Slicing
