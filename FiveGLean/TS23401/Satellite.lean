/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Entities

/-!
# TS 23.401 clauses 4.13 and 4.14: satellite access and Disaster Roaming

Location verification, moving cells, discontinuous coverage, Store and Forward Satellite
operation and Disaster Roaming in EPS.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Satellite access (clauses 4.13.2 to 4.13.5) -/

/-- The MME may detach a UE whose release says it left the PLMN serving area. -/
@[req "REQ-23401-4.13.2-001"]
def detachOnLeftArea (causeLeftServingArea : Bool) : Bool := causeLeftServingArea

/-- A UE with GNSS should choose a PLMN allowed to operate where it is, which the network may
enforce by verifying the location. -/
@[req "REQ-23401-4.13.3-001" "REQ-23401-4.13.3-002"]
def plmnAllowedHere (allowed : List (Nat × Nat)) (plmn country : Nat) : Bool :=
  allowed.contains (plmn, country)

/-- What the MME knows about the location. -/
inductive LocationVerdict where
  | allowed | notAllowed | unknown
  deriving DecidableEq, Repr

/-- The MME verifies during EMM and ESM, from the ULI and, for NB-IoT, from the coarse location
reported in the Security Mode Command (with consent). -/
@[req "REQ-23401-4.13.4-001" "REQ-23401-4.13.4-002" "REQ-23401-4.13.4-003" "REQ-23401-4.13.4-004"]
def requestCoarseLocation (nbIot ueSupports consent : Bool) : Bool := nbIot && ueSupports && consent

/-- Reject, or detach a registered UE, only with a sufficiently accurate location showing that
the PLMN is not allowed; otherwise proceed and maybe locate afterwards. -/
structure VerifyOutcome where
  reject : Bool
  detach : Bool
  locateLater : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-4.13.4-005" "REQ-23401-4.13.4-006" "REQ-23401-4.13.4-007" "REQ-23401-4.13.4-008"]
def onVerdict (v : LocationVerdict) (registered : Bool) : VerifyOutcome :=
  match v with
  | .notAllowed => ⟨true, registered, false⟩
  | .unknown => ⟨false, false, true⟩
  | .allowed => ⟨false, false, false⟩

theorem unknown_location_never_rejects (r : Bool) :
    (onVerdict .unknown r).reject = false ∧ (onVerdict .unknown r).detach = false := ⟨rfl, rfl⟩

/-- On an E-SMLC answer against the PLMN the MME detaches; a NAS procedure may be rejected with a
cause, or accepted and followed by detach, the Detach Request carrying a cause. -/
@[req "REQ-23401-4.13.4-009" "REQ-23401-4.13.4-010" "REQ-23401-4.13.4-011"]
def handleDisallowed (rejectProcedure : Bool) (cause : Nat) : List (String × Nat) :=
  if rejectProcedure then [("reject", cause)] else [("accept", 0), ("Detach Request", cause)]

/-- NAS timers are long enough for the satellite RAT. -/
@[req "REQ-23401-4.13.5-001"]
def satelliteNasTimer (terrestrial satelliteExtra : Nat) (satellite : Bool) : Nat :=
  if satellite then terrestrial + satelliteExtra else terrestrial

/-! ## Moving cells (clauses 4.13.6 and 4.13.7) -/

/-- A cell may broadcast several TACs per PLMN; the UE updates its tracking area only when none
of those of its PLMN is in the list, and indicates the last selected TAI. -/
@[req "REQ-23401-4.13.6-001" "REQ-23401-4.13.6-002" "REQ-23401-4.13.6-003" "REQ-23401-4.13.6-004"]
def movingCellTau (broadcastTacs taiList : List Nat) : Bool :=
  !broadcastTacs.any taiList.contains

theorem no_tau_when_some_tac_listed (b l : List Nat) (t : Nat) (h1 : t ∈ b) (h2 : t ∈ l) :
    movingCellTau b l = false := by
  have : b.any l.contains = true := List.any_eq_true.mpr ⟨t, h1, by simpa using h2⟩
  simp [movingCellTau, this]

/-- To keep TAs Earth stationary the broadcast TACs change as a cell moves, one per PLMN or
several; with a partly forbidden list the MME tells the UE the forbidden TAIs. -/
@[req "REQ-23401-4.13.7-001" "REQ-23401-4.13.7-002" "REQ-23401-4.13.7-003" "REQ-23401-4.13.7-004"]
def forbiddenToSend (received forbidden : List Nat) : List Nat :=
  if received.all forbidden.contains then [] else received.filter forbidden.contains

/-! ## Discontinuous coverage (clause 4.13.8) -/

/-- An unavailability period. -/
structure Unavailability where
  start : Option Nat
  duration : Option Nat
  deriving DecidableEq, Repr

/-- With Enhanced Discontinuous Coverage support the UE may predict unavailability and sends the
TAU early enough. -/
@[req "REQ-23401-4.13.8.2-001" "REQ-23401-4.13.8.2-002" "REQ-23401-4.13.8.2-003"]
def tauStart (unavailabilityStart procedureTime : Nat) : Nat := unavailabilityStart - procedureTime

/-- The MME may determine or update the values, which then go in the accept and are used; the UE
treats them as it likes. -/
@[req "REQ-23401-4.13.8.2-004" "REQ-23401-4.13.8.2-005" "REQ-23401-4.13.8.2-006"]
def agreedUnavailability (ue mme : Option Unavailability) : Option Unavailability :=
  mme.orElse fun _ => ue

theorem mme_value_prevails (u : Option Unavailability) (m : Unavailability) :
    agreedUnavailability u (some m) = some m := rfl

/-- Power saving timers may consider the period; the MME does not implicitly detach a UE out of
coverage and may use high latency communication. -/
@[req "REQ-23401-4.13.8.2-007" "REQ-23401-4.13.8.2-008" "REQ-23401-4.13.8.2-009"]
def implicitDetachWithGap (base : Nat) (duration : Option Nat) : Nat := base + duration.getD 0

/-- A TAU to report unavailability passes a mobility back-off timer; satellite coverage
availability information serves UE and MME, the latter from O&M. -/
@[req "REQ-23401-4.13.8.2-010" "REQ-23401-4.13.8.3-001" "REQ-23401-4.13.8.4-001"
  "REQ-23401-4.13.8.4-002"]
def reportsUnavailability (mmBackoffRunning : Bool) : Bool := ueMayRequest mmBackoffRunning false
  .unavailability

/-- Sub-area paging: last known cell or TA first, then all registered TAs, using the location
received before release or by location reporting. -/
@[req "REQ-23401-4.13.8.5-001" "REQ-23401-4.13.8.5-002" "REQ-23401-4.13.8.5-003"]
def pagingTargets (attempt : Nat) (lastCells allTas : List Nat) : List Nat :=
  if attempt = 0 && !lastCells.isEmpty then lastCells else allTas

/-- The discontinuous coverage wait timer, spread by a Maximum Time Offset. -/
structure WaitTimer where
  offset : Option Nat
  running : Bool
  deriving DecidableEq, Repr

/-- Only with both sides' support; the MME may give a Maximum Time Offset, replacing the old one;
the UE sends the TAU ahead by a random value and stays silent while the timer runs. -/
@[req "REQ-23401-4.13.8.6-001" "REQ-23401-4.13.8.6-002" "REQ-23401-4.13.8.6-003"
  "REQ-23401-4.13.8.6-004"]
def storeOffset (bothSupport : Bool) (old new : Option Nat) : Option Nat :=
  if bothSupport then new.orElse fun _ => old else none

@[req "REQ-23401-4.13.8.6-005" "REQ-23401-4.13.8.6-006"]
def mayInitiateNas (w : WaitTimer) (paged emergency newTa : Bool) : Bool :=
  !w.running || paged || emergency || newTa

#guard !mayInitiateNas ⟨none, true⟩ false false false
#guard mayInitiateNas ⟨none, true⟩ true false false

/-! ## Store and Forward Satellite operation (clause 4.13.9) -/

/-- S&F timers and list given to the UE. -/
structure SfInfo where
  waitTimer : Option Nat
  monitoring : Option (List Nat)
  uplinkDelivery : Option Nat
  deriving DecidableEq, Repr

/-- Data is stored on the satellite and forwarded later; the MME may adapt timers, rejects
procedures it cannot complete with an S&F cause and the UE's state stays unchanged. -/
@[req "REQ-23401-4.13.9.1-001" "REQ-23401-4.13.9.1-002" "REQ-23401-4.13.9.1-003"
  "REQ-23401-4.13.9.1-004"]
def sfReject (canComplete : Bool) : Option String :=
  if canComplete then none else some "Store and Forward Satellite operation"

@[req "REQ-23401-4.13.9.1-005"]
def emmStateAfterSfReject (s : EmmState) : EmmState := s

/-- The wait timer and monitoring list come in accepts, rejects or detach; after expiry the UE
may retry on a satellite of the list (any if the list is deleted). -/
@[req "REQ-23401-4.13.9.1-006" "REQ-23401-4.13.9.1-007" "REQ-23401-4.13.9.1-008"
  "REQ-23401-4.13.9.1-009"]
def sfMayRetry (timerRunning : Bool) : Bool := !timerRunning

@[req "REQ-23401-4.13.9.1-010" "REQ-23401-4.13.9.1-011" "REQ-23401-4.13.9.1-012"
  "REQ-23401-4.13.9.1-013"]
def satelliteAllowed (list : Option (List Nat)) (satellite : Nat) : Bool :=
  (list.map fun l => l.contains satellite).getD true

theorem deleted_list_allows_any (s : Nat) : satelliteAllowed none s = true := rfl

/-- A non S&F UE is rejected with a cause not specific to S&F; the MME may fetch subscription
data and rejects an S&F UE that is not allowed. -/
@[req "REQ-23401-4.13.9.1-014" "REQ-23401-4.13.9.1-015" "REQ-23401-4.13.9.1-016"]
def sfAdmission (ueSupports allowed : Bool) : Option String :=
  if !ueSupports then some "non S&F cause" else if allowed then none else some "not allowed"

/-- The Update Location carries a timestamp so that the HSS does not cancel a newer location; an
early request is marked provisional. -/
structure HssLocation where
  timestamp : Nat
  registered : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-4.13.9.1-017" "REQ-23401-4.13.9.1-018" "REQ-23401-4.13.9.1-019"]
def hssUpdate (stored : HssLocation) (timestamp : Nat) (provisional : Bool) :
    Option HssLocation :=
  if timestamp < stored.timestamp then none else some ⟨timestamp, !provisional⟩

/-- The HSS rejects an older timestamp and stores the newest; without HSS timestamp support S&F
attach and TAU are rejected. -/
@[req "REQ-23401-4.13.9.1-020" "REQ-23401-4.13.9.1-021" "REQ-23401-4.13.9.1-022"]
def sfAttachAllowed (hssSupportsTimestamp : Bool) : Bool := hssSupportsTimestamp

theorem older_update_rejected (s : HssLocation) (t : Nat) (p : Bool) (h : t < s.timestamp) :
    hssUpdate s t p = none := by simp [hssUpdate, h]

theorem stored_timestamp_newest (s n : HssLocation) (t : Nat) (p : Bool)
    (h : hssUpdate s t p = some n) : s.timestamp ≤ n.timestamp := by
  unfold hssUpdate at h
  split at h
  · cases h
  · cases h
    exact Nat.le_of_not_lt ‹_›

/-- The EPS may expose S&F state and timing to the SCS/AS; with a feeder link the satellite may
leave S&F mode. -/
@[req "REQ-23401-4.13.9.1-023" "REQ-23401-4.13.9.2-001"]
def sfMode (feederLink policyLeaves : Bool) : Bool := !(feederLink && policyLeaves)

/-- NB-IoT coarse location, also on eNodeB request in Initial UE message. -/
@[req "REQ-23401-4.13.10-001" "REQ-23401-4.13.10-002"]
def coarseLocationFor (requester : String) (location : Option Nat) : Option (String × Nat) :=
  location.map fun l => (requester, l)

/-! ## Disaster Roaming in EPS (clause 4.14) -/

/-- The conditions under which a UE may attempt Disaster Roaming. -/
structure DisasterUe where
  disasterCondition : Bool
  otherPlmnAvailable : Bool
  registeredNon3gpp : Bool
  epdgPossible : Bool
  supported : Bool
  enabled : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-4.14.1-001" "REQ-23401-4.14.1-002" "REQ-23401-4.14.1-003" "REQ-23401-4.14.1-004"]
def mayDisasterRoam (u : DisasterUe) : Bool :=
  u.disasterCondition && !u.otherPlmnAvailable && !u.registeredNon3gpp && !u.epdgPossible &&
    u.supported && u.enabled

@[req "REQ-23401-4.14.1-005" "REQ-23401-4.14.1-006" "REQ-23401-4.14.1-007" "REQ-23401-4.14.2-001"]
theorem disaster_roaming_needs_enabled (u : DisasterUe) (h : mayDisasterRoam u = true) :
    u.enabled = true ∧ u.supported = true := by
  simp only [mayDisasterRoam, Bool.and_eq_true] at h
  exact ⟨h.2, h.1.2⟩

/-- The HSS gives Disaster Roaming subscription data, possibly allowing interworking with 5GS
for continuity on return. -/
@[req "REQ-23401-4.14.1-008" "REQ-23401-4.14.1-009"]
def disasterSubscription (hplmnProvides interworking : Bool) : Option Bool :=
  if hplmnProvides then some interworking else none

/-- The list of PLMNs to use comes from USIM or HPLMN, over 3GPP or non 3GPP access, also from
the registered PLMN; a VPLMN list never alters the HPLMN one and needs HPLMN permission. -/
@[req "REQ-23401-4.14.2-002" "REQ-23401-4.14.2-003" "REQ-23401-4.14.2-004" "REQ-23401-4.14.2-005"]
def disasterPlmnList (home visited : List Nat) (visitedPermitted : Bool) : List Nat :=
  home ++ (if visitedPermitted then visited else [])

theorem home_list_unchanged (h v : List Nat) (p : Bool) : h <+: disasterPlmnList h v p :=
  List.prefix_append _ _

/-- The MME tells the HSS, Serving GW and PDN GW about Disaster Roaming, over deployed roaming
interfaces. -/
@[req "REQ-23401-4.14.4-001" "REQ-23401-4.14.4-002" "REQ-23401-4.14.4-003"]
def disasterIndicationTargets (disaster : Bool) : List String :=
  if disaster then ["HSS", "Serving GW", "PDN GW"] else []

/-- When the disaster ends the UE selects a PLMN and may return; the HSS may detach inbound
roamers. -/
@[req "REQ-23401-4.14.5-001" "REQ-23401-4.14.5-002"]
def onDisasterEnd (hssDetaches : Bool) : String := if hssDetaches then "detach" else "PLMN selection"

/-- The PLMN may give prioritised PLMN lists and wait ranges for attach and return. -/
@[req "REQ-23401-4.14.6-001" "REQ-23401-4.14.6-002" "REQ-23401-4.14.6-003"]
def waitInRange (low high ue : Nat) : Nat := low + ue % (high - low + 1)

theorem waitInRange_bounds (l h u : Nat) (hl : l ≤ h) :
    l ≤ waitInRange l h u ∧ waitInRange l h u ≤ h := by
  unfold waitInRange
  have : u % (h - l + 1) ≤ h - l := Nat.le_of_lt_succ (Nat.mod_lt u (Nat.succ_pos _))
  omega

end FiveGLean.TS23401
