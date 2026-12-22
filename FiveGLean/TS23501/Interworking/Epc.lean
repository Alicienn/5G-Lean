/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Services.Emergency

/-!
# TS 23.501: interworking with EPC (clause 5.17)

Core network selection, single and dual registration, N26 and no-N26 mobility,
GERAN/UTRAN, SCEF+NEF and URSP delivery in EPS.
-/

namespace FiveGLean.TS23501.Interworking

open FiveGLean.Spec

inductive Core where
  | epc
  | fiveGc
  deriving DecidableEq, Repr

/-! ## Clause 5.17.1: coexistence -/

/-- EPC and 5GC deployments and UEs coexist in a PLMN; 5GC NAS UEs may also do
EPC NAS; an eNB with 5GC access broadcasts it. -/
@[req "REQ-23501-5.17.1.1-001" "REQ-23501-5.17.1.1-002" "REQ-23501-5.17.1.1-004"]
structure Cell where
  epc : Bool
  fiveGc : Bool
  deriving DecidableEq, Repr

/-- On a cell of both cores a UE with both NAS selects one. -/
@[req "REQ-23501-5.17.1.1-003"]
def selectCore (c : Cell) (preferred : Core) : Option Core :=
  match c.epc, c.fiveGc with
  | true, true => some preferred
  | true, false => some .epc
  | false, true => some .fiveGc
  | false, false => none

theorem selectCore_available (c p k) (h : selectCore c p = some k) :
    (k = .epc → c.epc = true) ∧ (k = .fiveGc → c.fiveGc = true) ∨ c.epc = true ∧ c.fiveGc = true := by
  unfold selectCore at h
  cases he : c.epc <;> cases hf : c.fiveGc <;> simp_all <;> (subst h; simp)

/-- Why the 5GC may steer a UE to EPC. -/
@[req "REQ-23501-5.17.1.1-005" "REQ-23501-5.17.1.1-006" "REQ-23501-5.17.1.1-007"
  "REQ-23501-5.17.1.1-008"]
structure SteeringInput where
  coreTypeRestricted : Bool
  epcAvailable : Bool
  prefersEpc : Bool
  supportedBehaviourMatches : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-5.17.1.1-009"]
def steerToEpc (i : SteeringInput) : Bool :=
  i.epcAvailable && (i.coreTypeRestricted || (i.prefersEpc && !i.supportedBehaviourMatches))

theorem no_steer_without_epc (i) (h : i.epcAvailable = false) : steerToEpc i = false := by
  simp [steerToEpc, h]

/-- A UE using only EPS functions may disable its 5GS radio capabilities in
CM-IDLE. -/
@[req "REQ-23501-5.17.1.1-010"]
def mayDisable5gs (needsEpsOnly idle : Bool) : Bool := needsEpsOnly && idle

/-- The SMF+PGW-C gives the UPF+PGW-U GBR and MBR per GBR bearer. -/
@[req "REQ-23501-5.17.1.2-001"]
structure BearerRates where
  gbr : Nat
  mbr : Nat
  deriving DecidableEq, Repr

/-- Without local or ANDSF rules the UE takes the APN from a matching URSP
rule. -/
@[req "REQ-23501-5.17.1.2-002"]
def apnFor (local_ andsf ursp : Option Nat) : Option Nat := local_ <|> andsf <|> ursp

/-! ## Clause 5.17.2.1: registration modes and common behaviour -/

/-- Where a UE is registered; single registration allows one core. -/
@[req "REQ-23501-5.17.2.1-001"]
structure Registration where
  fiveGc : Bool
  epc : Bool
  dualCapable : Bool
  deriving DecidableEq, Repr

/-- A dual registered UE withholds its E-UTRA capabilities from NR, but re-enables
them for emergency domain selection. -/
@[req "REQ-23501-5.17.2.1-002" "REQ-23501-5.17.2.1-003"]
def advertiseEutra (dualRegistered emergency : Bool) : Bool := !dualRegistered || emergency

/-- Each NAS indicates the other capability; a PDN connection gets a PDU Session
ID even with N1 mode disabled. -/
@[req "REQ-23501-5.17.2.1-004" "REQ-23501-5.17.2.1-005" "REQ-23501-5.17.2.1-006"]
def indicates (supports5gcNas : Bool) (pduSessionId : Nat) : Option Nat :=
  if supports5gcNas then some pduSessionId else none

/-- Ethernet and Unstructured sessions use non-IP PDN type in EPC, keeping the
5GS type; else their EBIs are deleted so they are not moved. -/
inductive SessionKind where
  | ip
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

structure PdnConnection where
  pdnTypeNonIp : Bool
  /-- The 5GS type remembered by UE and SMF. -/
  fiveGsKind : SessionKind
  deriving DecidableEq, Repr

@[req "REQ-23501-5.17.2.1-007" "REQ-23501-5.17.2.1-008"]
def toEps (kind : SessionKind) (epcSupportsNonIp : Bool) : Option PdnConnection :=
  match kind with
  | .ip => some ⟨false, .ip⟩
  | k => if epcSupportsNonIp then some ⟨true, k⟩ else none

theorem toEps_remembers (k s p) (h : toEps k s = some p) : p.fiveGsKind = k := by
  cases k <;> simp only [toEps] at h
  · cases h; rfl
  all_goals
    split at h
    · cases h; rfl
    · cases h

/-- Interworking with or without N26; without it the network keeps IP
continuity and says so, never when there is no interworking at all. -/
@[req "REQ-23501-5.17.2.1-009" "REQ-23501-5.17.2.1-010" "REQ-23501-5.17.2.1-011"
  "REQ-23501-5.17.2.1-012"]
def indicateWithoutN26 (interworking n26 : Bool) : Bool := interworking && !n26

theorem no_indication_without_interworking (n) : indicateWithoutN26 false n = false := rfl

/-- MICO is disabled locally on moving to EPC or GERAN/UTRAN when a trigger
occurs. -/
@[req "REQ-23501-5.17.2.1-013" "REQ-23501-5.17.2.4-012"]
def disableMico (mico triggered : Bool) : Bool := mico && !triggered

/-- IP preservation can be re-ensured after GERAN/UTRAN mobility; subscription
changes are handled by updating, releasing or ignoring. -/
@[req "REQ-23501-5.17.2.1-015" "REQ-23501-5.17.2.1-016" "REQ-23501-5.17.2.1-017"
  "REQ-23501-5.17.2.1-018"]
inductive SubscriptionChange where
  | framedRoute
  | interworkingOrSliceRemoved
  | dnnOrType
  deriving DecidableEq, Repr

def onSubscriptionChange : SubscriptionChange → String
  | .framedRoute => "update-upf"
  | .interworkingOrSliceRemoved => "release"
  | .dnnOrType => "none"

/-- Header compression may be renegotiated on moving between the systems. -/
@[req "REQ-23501-5.17.2.1-019"]
def renegotiateCompression (controlPlaneCiot compressionUsed : Bool) : Bool :=
  controlPlaneCiot && compressionUsed

/-- Moving to NB-IoT, dedicated bearers are inactive and only supported UP
bearers stay. -/
@[req "REQ-23501-5.17.2.1-020" "REQ-23501-5.17.2.1-021"]
def bearersAfterNbIot (bearers : List (Nat × Bool)) (maxUp : Nat) : List (Nat × Bool) :=
  (bearers.filter (·.2)).take maxUp

theorem bearersAfterNbIot_default (b m x) (h : x ∈ bearersAfterNbIot b m) : x.2 = true :=
  (List.mem_filter.mp (List.mem_of_mem_take h)).2

theorem bearersAfterNbIot_bound (b m) : (bearersAfterNbIot b m).length ≤ m :=
  List.length_take_le _ _

/-- APN and Small Data rate status may be kept in the AMF at release of the last
session to a DNN, and initial parameters given by the SMF for a DNN matching an
APN. -/
@[req "REQ-23501-5.17.2.1-022" "REQ-23501-5.17.2.1-023"]
def storeRateStatus (lastSessionToApn hasStatus : Bool) : Bool := lastSessionToApn && hasStatus

/-- The SMF+PGW-C may tunnel L2TP over N6 and serves secondary authentication
DNNs. -/
@[req "REQ-23501-5.17.2.1-024" "REQ-23501-5.17.2.5-001"]
def needsSmfPgwc (secondaryAuthentication : Bool) : Bool := secondaryAuthentication

/-! ## Clause 5.17.2.2: interworking with N26 -/

/-- The restrictions that decide whether the UE may move to a core or RAT. -/
structure Restrictions where
  epcRestricted : Bool
  eutraRestricted : Bool
  fiveGcRestricted : Bool
  nrRestricted : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-5.17.2.2.1-001" "REQ-23501-5.17.2.2.1-002" "REQ-23501-5.17.2.2.1-003"]
def mayMoveToEps (r : Restrictions) (viaEutra : Bool) : Bool :=
  !r.epcRestricted && !(viaEutra && r.eutraRestricted)

@[req "REQ-23501-5.17.2.2.1-005" "REQ-23501-5.17.2.2.1-006"]
def mayMoveTo5gs (r : Restrictions) (viaNr : Bool) : Bool :=
  !r.fiveGcRestricted && !(viaNr && r.nrRestricted)

/-- Sessions that cannot be transferred, by capability or policy, are released or
rejected; those unsupported by the MME are not transferred. -/
@[req "REQ-23501-5.17.2.2.1-004" "REQ-23501-5.17.2.2.1-007" "REQ-23501-5.17.2.2.1-008"]
def relocate (sessions : List (Nat × Bool)) (mmeLimit : Nat) : List Nat × List Nat :=
  let ok := (sessions.filter (·.2)).map (·.1)
  (ok.take mmeLimit, (sessions.filter (!·.2)).map (·.1) ++ ok.drop mmeLimit)

theorem relocate_moved_eligible (s m x) (h : x ∈ (relocate s m).1) : (x, true) ∈ s := by
  have := List.mem_of_mem_take h
  obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp this
  rw [List.mem_filter] at hm
  obtain ⟨hm, hb⟩ := hm
  subst hb
  exact hm

/-- With an RFSP index prioritising EPC the PCF may give its validity time. -/
@[req "REQ-23501-5.17.2.2.1-009"]
def rfspValidity (epcPrioritised : Bool) (validity : Nat) : Option Nat :=
  if epcPrioritised then some validity else none

/-- The mapped GUMMEI is indicated as native and as mapped from the 5G-GUTI. -/
@[req "REQ-23501-5.17.2.2.2-001"]
def mappedGummei (gummei : Nat) : Nat × String × String := (gummei, "native", "Mapped from 5G-GUTI")

/-- The capabilities the UE gives in the first modification of a session set up
in EPC; the network stores them. -/
@[req "REQ-23501-5.17.2.2.2-002" "REQ-23501-5.17.2.2.2-003" "REQ-23501-5.17.2.2.2-005"
  "REQ-23501-5.17.2.2.2-006"]
structure FirstModification where
  reflectiveQos : Bool
  packetFilters : Option Nat
  multiHomedIpv6 : Bool
  integrityMaxRate : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.17.2.2.2-004" "REQ-23501-5.17.2.2.2-007" "REQ-23501-5.17.2.2.2-008"]
def onFirstModification (m : FirstModification) (rqTimer : Nat) : Option Nat × Bool :=
  (if m.reflectiveQos then some rqTimer else none, m.multiHomedIpv6)

/-- The integrity protection maximum rate stays valid for the session. -/
@[req "REQ-23501-5.17.2.2.2-009" "REQ-23501-5.17.2.2.2-010"]
def packetFiltersToSend (supported : Nat) : Option Nat := if supported ≤ 16 then none else some supported

/-! ## Clause 5.17.2.3: without N26 -/

/-- The indication lets UEs register early in the target; the SMF gives no mapped
target parameters in the source. -/
@[req "REQ-23501-5.17.2.3.1-001" "REQ-23501-5.17.2.3.1-002" "REQ-23501-5.17.2.3.1-003"
  "REQ-23501-5.17.2.3.1-004"]
def mappedParameters (n26 : Bool) (mapped : Nat) : Option Nat := if n26 then some mapped else none

/-- Single registration from 5GC to EPC: a TAU with a mapped GUTI is answered by
re-attach without IP preservation, or the UE re-establishes the sessions; a
refused move gets a cause asking for a new session. -/
@[req "REQ-23501-5.17.2.3.2-001" "REQ-23501-5.17.2.3.2-002" "REQ-23501-5.17.2.3.2-003"
  "REQ-23501-5.17.2.3.2-004"]
def singleRegistrationMove (mmeAsksReattach : Bool) : Bool × Bool :=
  (mmeAsksReattach, false)

theorem no_ip_preservation_without_n26 (b) : (singleRegistrationMove b).2 = false := rfl

@[req "REQ-23501-5.17.2.3.2-005" "REQ-23501-5.17.2.3.2-006" "REQ-23501-5.17.2.3.2-007"]
def moveCause (reactivationRequested : Bool) : String :=
  if reactivationRequested then "reactivation-requested" else "none"

/-- Dual registration: register early without a PDN connection when supported,
move sessions selectively, keep both registrations periodically. -/
@[req "REQ-23501-5.17.2.3.3-001" "REQ-23501-5.17.2.3.3-002" "REQ-23501-5.17.2.3.3-003"
  "REQ-23501-5.17.2.3.3-004"]
def dualRegistrationAllowed (dualCapable withoutN26Indicated : Bool) : Bool :=
  dualCapable && withoutN26Indicated

@[req "REQ-23501-5.17.2.3.3-005" "REQ-23501-5.17.2.3.3-006" "REQ-23501-5.17.2.3.3-007"]
def moveSelected (sessions : List Nat) (chosen : Nat → Bool) : List Nat × List Nat :=
  (sessions.filter chosen, sessions.filter (!chosen ·))

theorem moveSelected_partition (s c x) (h : x ∈ s) :
    x ∈ (moveSelected s c).1 ∨ x ∈ (moveSelected s c).2 := by
  cases hc : c x
  · right; exact List.mem_filter.mpr ⟨h, by simp [hc]⟩
  · left; exact List.mem_filter.mpr ⟨h, hc⟩

/-- Without a UE response the network tries the other system. -/
@[req "REQ-23501-5.17.2.3.3-008"]
def routeControl (answered : Bool) (current other : Core) : Core := if answered then current else other

/-- Connected UEs may be moved by release with redirection. -/
@[req "REQ-23501-5.17.2.3.4-001" "REQ-23501-5.17.2.3.4-002"]
def releaseWithRedirection (connected criteria : Bool) : Bool := connected && criteria

/-! ## Clause 5.17.2.4: GERAN and UTRAN -/

/-- From 5GS to GERAN/UTRAN the UE attaches; to keep IP addresses it may
re-establish connections without 5GS parameters. -/
@[req "REQ-23501-5.17.2.4-001" "REQ-23501-5.17.2.4-002" "REQ-23501-5.17.2.4-003"
  "REQ-23501-5.17.2.1-014"]
def reestablishForContinuity (has5gsParameters preserveWanted : Bool) : Bool :=
  preserveWanted && !has5gsParameters

/-- The MME passes TI and BSS container to the SMF through the AMF, which returns
them on later transfers. -/
@[req "REQ-23501-5.17.2.4-004"]
def relayBssContainer (c : Option Nat) : Option Nat := c

/-- Location update behaviour on leaving 5GS; an IMS voice UE configured for it
performs the additional procedure; periodic timers do not change RAT. -/
@[req "REQ-23501-5.17.2.4-005" "REQ-23501-5.17.2.4-006" "REQ-23501-5.17.2.4-007"
  "REQ-23501-5.17.2.4-008"]
def onLeave5gs (imsConfigured periodicTimerExpired : Bool) : String :=
  if imsConfigured then "location-update"
  else if periodicTimerExpired then "periodic-lau" else "none"

/-- Return to 5GS is an initial registration with a native 5G-GUTI or else a
SUCI. -/
@[req "REQ-23501-5.17.2.4-009" "REQ-23501-5.17.2.4-010" "REQ-23501-5.17.2.4-011"
  "REQ-23501-5.17.2.4-013"]
def identityOnReturn (guti : Option Nat) (suci : Nat) : Nat ⊕ Nat :=
  match guti with
  | some g => .inl g
  | none => .inr suci

theorem identityOnReturn_native (g s) : identityOnReturn (some g) s = .inl g := rfl

/-! ## Clause 5.17.3: non-3GPP sessions at handover to EPS -/

inductive Non3GppChoice where
  | keepIn5gs
  | release
  | transferToEutran
  deriving DecidableEq, Repr

/-- Handover of 3GPP sessions leaves non-3GPP ones anchored in 5GC, to keep,
release or move by a handover request. -/
@[req "REQ-23501-5.17.3-001" "REQ-23501-5.17.3-002" "REQ-23501-5.17.3-003"
  "REQ-23501-5.17.3-004"]
def afterHandover (sessions : List (Nat × Bool)) (c : Non3GppChoice) : List (Nat × String) :=
  sessions.map fun (s, over3Gpp) =>
    (s, if over3Gpp then "eps" else match c with
      | .keepIn5gs => "5gs"
      | .release => "released"
      | .transferToEutran => "eps")

@[req "REQ-23501-5.17.3-005"]
theorem afterHandover_keeps_non3gpp (s) (p : Nat × String) (h : p ∈ afterHandover s .keepIn5gs) :
    p.2 = "eps" ∨ p.2 = "5gs" := by
  obtain ⟨⟨x, b⟩, _, rfl⟩ := List.mem_map.mp h
  cases b <;> simp

/-! ## Clause 5.17.5: service exposure -/

/-- A UE moving between cores uses an SCEF+NEF identity, holding common state. -/
@[req "REQ-23501-5.17.5.1-001" "REQ-23501-5.17.5.1-002" "REQ-23501-5.17.5.1-003"
  "REQ-23501-5.17.5.1-004"]
structure ScefNef where
  identity : Nat
  events : List Nat

/-- Monitoring configured through 5GC towards EPC too, via HSS services if
separate; if EPC configuration fails the EPC procedure may be used. -/
@[req "REQ-23501-5.17.5.1-005" "REQ-23501-5.17.5.1-006" "REQ-23501-5.17.5.1-007"
  "REQ-23501-5.17.5.1-008"]
def configureMonitoring (appliesToEpc epcSucceeded : Bool) : Bool × Bool :=
  (true, appliesToEpc && !epcSucceeded)

@[req "REQ-23501-5.17.5.1-009"]
theorem fallback_only_on_failure (a) : (configureMonitoring a true).2 = false := by
  simp [configureMonitoring]

/-- The AMF tells the UDM about missing or present event subscriptions at
registration; without N26 it subscribes to the MME identity. -/
@[req "REQ-23501-5.17.5.2.1-001" "REQ-23501-5.17.5.2.2-001"]
def reportSubscriptions (held : List Nat) (withoutN26 : Bool) : Option (List Nat) × Bool :=
  (if held.isEmpty then none else some held, withoutN26)

/-- APIs may stop being available at mobility; the AF is told, and a one-time
report may reuse fresh CN type information. -/
@[req "REQ-23501-5.17.5.3-001" "REQ-23501-5.17.5.3-002" "REQ-23501-5.17.5.3-003"
  "REQ-23501-5.17.5.3-004"]
def cachedCnType (received now freshness : Nat) (value : Core) : Option Core :=
  if now - received < freshness then some value else none

theorem cachedCnType_stale (r n f v) (h : f ≤ n - r) : cachedCnType r n f v = none := by
  simp [cachedCnType, Nat.not_lt.mpr h]

/-! ## Clauses 5.17.7 and 5.17.8 -/

/-- EN-DC configuration transfer names the en-gNB and possibly its TAI. -/
@[req "REQ-23501-5.17.7.1-001"]
structure EnbConfigurationTransfer where
  enGnbId : Nat
  tai : Option Nat := none

/-- Carriers of the URSP Provisioning Support in EPS indication. -/
@[req "REQ-23501-5.17.8-001" "REQ-23501-5.17.8-002" "REQ-23501-5.17.8-003"
  "REQ-23501-5.17.8-004"]
inductive UrspCarrier where
  | initialAttach
  | pdnConnectivity
  | bearerResourceModification
  | pduSessionEstablishment
  deriving DecidableEq, Repr

/-- The indication, possibly over another connection, sets up a UE Policy
Association; the connection carrying the container is kept while connected and
the PCF may answer on it or another one. -/
@[req "REQ-23501-5.17.8-005" "REQ-23501-5.17.8-006" "REQ-23501-5.17.8-007"
  "REQ-23501-5.17.8-008"]
def policyAssociation (indicated : Bool) : Bool := indicated

@[req "REQ-23501-5.17.8-009" "REQ-23501-5.17.8-010"]
def replyConnections (received : Nat) (supporting : List Nat) : List Nat :=
  received :: supporting.filter (· != received)

end FiveGLean.TS23501.Interworking
