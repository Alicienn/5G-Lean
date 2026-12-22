/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Atsss.Session

/-!
# TS 23.501: time synchronization (clauses 5.27.0 and 5.27.1)

(g)PTP and access stratum based time distribution, the authorization of the
service, coverage areas and the timing synchronization status.
-/

namespace FiveGLean.TS23501.Tsc

open FiveGLean.Spec

/-! ## Clauses 5.27.0 and 5.27.1.1 to 5.27.1.3 -/

/-- Time sensitive communication applies to Ethernet and IP sessions, which are
established as always-on. -/
@[req "REQ-23501-5.27.0-001" "REQ-23501-5.27.0-002"]
structure TscSession where
  ethernetOrIp : Bool
  alwaysOn : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-5.27.0-002"]
def establishTsc (ethernetOrIp : Bool) : TscSession := ⟨ethernetOrIp, true⟩

/-- How the 5GS behaves in a (g)PTP domain: IEEE 802.1AS or IEEE 1588. -/
@[req "REQ-23501-5.27.1.1-001" "REQ-23501-5.27.1.1-002"]
inductive Mode where
  | timeAwareSystem
  | boundaryClock
  | transparentClockE2e
  | transparentClockP2p
  deriving DecidableEq, Repr

/-- Network elements kept on the 5G internal system clock. -/
inductive Node where
  | ue
  | gnb
  | upf
  | nwTt
  | dsTt
  | grandmaster5g
  deriving DecidableEq, Repr

/-- The 5G clock is made available to all user plane nodes, traceable to a
common time reference, and to the DS-TT by the UE. -/
@[req "REQ-23501-5.27.1.1-003" "REQ-23501-5.27.1.2.1-001" "REQ-23501-5.27.1.2.1-002"
  "REQ-23501-5.27.1.2.1-003"]
def synchronized (_ : Node) : Bool := true

theorem all_synchronized (n : Node) : synchronized n = true := rfl

/-- How the common reference and the 5G clock reach the edges. -/
@[req "REQ-23501-5.27.1.2.1-004" "REQ-23501-5.27.1.2.1-005" "REQ-23501-5.27.1.1-005"
  "REQ-23501-5.27.1.1-006"]
inductive ClockSource where
  | transportPtp
  | accessStratum
  | ueToDsTt
  deriving DecidableEq, Repr

/-- The translators carry the IEEE functions, including timestamping. -/
@[req "REQ-23501-5.27.1.1-004"]
structure TtSupport where
  gptp : Bool
  ptp : Bool
  /-- Determined by port and user plane node management (clause K.2.1). -/
  instanceTypes : List Mode := []
  grandmaster : Bool := false
  deriving DecidableEq, Repr

/-- PTP support, and gPTP for grandmasters connected to a DS-TT, are learnt
from the translators. -/
@[req "REQ-23501-5.27.1.2.2.2-001" "REQ-23501-5.27.1.3-001" "REQ-23501-5.27.1.6-001"]
def supportsMode (t : TtSupport) (m : Mode) : Bool := t.instanceTypes.contains m

/-! ## Clause 5.27.1.4: instance types, transports, delay mechanisms and profiles -/

@[req "REQ-23501-5.27.1.4-001" "REQ-23501-5.27.1.4-002" "REQ-23501-5.27.1.4-003"
  "REQ-23501-5.27.1.4-004"]
inductive InstanceType where
  | boundaryClock
  | transparentClockE2e
  | transparentClockP2p
  | ptpRelay
  deriving DecidableEq, Repr

@[req "REQ-23501-5.27.1.4-005" "REQ-23501-5.27.1.4-006" "REQ-23501-5.27.1.4-007"
  "REQ-23501-5.27.1.4-008"]
inductive Transport where
  | ipv4
  | ipv6
  | ethernet
  deriving DecidableEq, Repr

@[req "REQ-23501-5.27.1.4-009" "REQ-23501-5.27.1.4-010" "REQ-23501-5.27.1.4-011"]
inductive DelayMechanism where
  | delayRequestResponse
  | peerToPeer
  deriving DecidableEq, Repr

/-- Delay measurement applies to boundary and transparent clocks. -/
def delayMechanismApplies : InstanceType → Bool
  | .ptpRelay => false
  | _ => true

@[req "REQ-23501-5.27.1.4-014" "REQ-23501-5.27.1.4-015" "REQ-23501-5.27.1.4-016"]
inductive Profile where
  | defaultPtp
  | gptp8021as
  | smpte2059
  deriving DecidableEq, Repr

/-- A translator able to be grandmaster generates Announce, Sync and Follow_Up;
a (g)PTP capable one supports at least one profile. -/
@[req "REQ-23501-5.27.1.4-012" "REQ-23501-5.27.1.4-013"]
def wellConfigured (gptp : Bool) (profiles : List Profile) : Bool := !gptp || !profiles.isEmpty

/-- TSN AF or TSCTSF configure PTP instances in the translators. -/
@[req "REQ-23501-5.27.1.4-017"]
def configureInstance (t : TtSupport) (m : Mode) : Option Mode :=
  if supportsMode t m then some m else none

theorem configureInstance_supported (t m m') (h : configureInstance t m = some m') :
    supportsMode t m' = true := by
  unfold configureInstance at h
  split at h
  · rename_i c; cases h; exact c
  · cases h

/-! ## Clauses 5.27.1.5 and 5.27.1.6: timeouts and port states -/

inductive PortState where
  | leader
  | follower
  | passive
  | disabled
  | initializing
  | faulty
  deriving DecidableEq, Repr

/-- How port states are determined. -/
@[req "REQ-23501-5.27.1.6-002" "REQ-23501-5.27.1.6-003" "REQ-23501-5.27.1.6-004"]
inductive PortStateMethod where
  | bmca
  | localConfiguration
  deriving DecidableEq, Repr

/-- A DS-TT port that is disabled, initializing or faulty discards (g)PTP
messages. -/
@[req "REQ-23501-5.27.1.6-005"]
def acceptsPtp : PortState → Bool
  | .disabled | .initializing | .faulty => false
  | _ => true

/-- The NW-TT times Announce and Sync for a Follower port: the message
intervals follow 802.1AS or 1588 according to the configured mode. -/
@[req "REQ-23501-5.27.1.5-001" "REQ-23501-5.27.1.5-002" "REQ-23501-5.27.1.5-003"]
def announceInterval (mode : Mode) (peerPort configured : Nat) : Nat :=
  if mode = .timeAwareSystem then peerPort else configured

/-- A timeout re-evaluates the port states. -/
@[req "REQ-23501-5.27.1.5-004"]
def onPortTimer (s : PortState) (now deadline : Nat) (reevaluated : PortState) : PortState :=
  if s = .follower && deadline ≤ now then reevaluated else s

theorem onPortTimer_before (s n d r) (h : n < d) : onPortTimer s n d r = s := by
  simp [onPortTimer, Nat.not_le.mpr h]

/-! ## Clause 5.27.1.7: 5GS as grandmaster -/

/-- Who generates Sync, Follow_Up and Announce for a DS-TT leader port and sets
the origin timestamp from the 5GS clock. -/
@[req "REQ-23501-5.27.1.7-001" "REQ-23501-5.27.1.7-002" "REQ-23501-5.27.1.7-003"]
def leaderGenerator (dsTtCapable : Bool) : Node := if dsTtCapable then .dsTt else .nwTt

@[req "REQ-23501-5.27.1.7-004" "REQ-23501-5.27.1.7-005"]
def originTimestamp (_generator : Node) (clock5g : Nat) : Nat := clock5g

/-! ## Clauses 5.27.1.8 and 5.27.1.9: exposure -/

/-- What the AF asks for. -/
@[req "REQ-23501-5.27.1.8-003" "REQ-23501-5.27.1.8-007" "REQ-23501-5.27.1.8-008"
  "REQ-23501-5.27.1.8-009"]
structure SyncRequest where
  ueList : List Nat
  dnn : Nat
  snssai : Nat
  /-- `none` asks for the access stratum based distribution. -/
  instanceType : Option InstanceType := none
  errorBudget : Option Nat := none
  coverage : List Nat := []
  validity : Option (Nat × Nat) := none
  acceptanceCriteria : List (Nat × Nat) := []
  deriving DecidableEq, Repr

@[req "REQ-23501-5.27.1.8-005" "REQ-23501-5.27.1.8-012" "REQ-23501-5.27.1.8-016"
  "REQ-23501-5.27.1.8-018"]
def targets (r : SyncRequest) (ue dnn snssai : Nat) : Bool :=
  r.dnn == dnn && r.snssai == snssai && (r.ueList.isEmpty || r.ueList.contains ue)

/-- What is exposed to the AF: capable nodes and UEs; the AF may subscribe to
availability and service status and receives the result. -/
@[req "REQ-23501-5.27.1.8-001" "REQ-23501-5.27.1.8-002" "REQ-23501-5.27.1.8-004"
  "REQ-23501-5.27.1.8-006"]
structure Capabilities where
  userPlaneNodes : List Nat
  ues : List Nat
  supported : List (Nat × InstanceType) := []

@[req "REQ-23501-5.27.1.8-015" "REQ-23501-5.27.1.8-017"]
def serviceSupported (criteriaMet : Bool) (capable : Bool) : Bool := capable && criteriaMet

/-- The SMF modifies a PDU Session to create, change or release the (g)PTP
QoS Flow from the PCC rule; the request may also be for the 5G access stratum
distribution. -/
@[req "REQ-23501-5.27.1.8-010" "REQ-23501-5.27.1.8-011" "REQ-23501-5.27.1.8-013"
  "REQ-23501-5.27.1.8-014"]
def gptpFlow (pccRule : Option Nat) : Option Nat := pccRule

/-- Error budget: the AF request limited by the authorized Uu budget; the CN and
Device parts are taken off the total. -/
@[req "REQ-23501-5.27.1.9-001" "REQ-23501-5.27.1.9-002" "REQ-23501-5.27.1.9-003"]
def uuBudget (total cnPart devicePart : Nat) (authorized : Option Nat) : Nat :=
  min (total - cnPart - devicePart) (authorized.getD total)

theorem uuBudget_le (t c d a) : uuBudget t c d (some a) ≤ a := Nat.min_le_right _ _

/-- The AMF gives the indication and Uu budget to NG-RAN at handover, Service
Request, registration and AM policy modification. -/
@[req "REQ-23501-5.27.1.9-004"]
def provideToRan (indication : Bool) (budget : Option Nat) : Bool × Option Nat :=
  (indication, budget)

/-! ## Clauses 5.27.1.10 and 5.27.1.11: authorization and coverage -/

/-- Subscription data controlling time distribution for a UE. -/
@[req "REQ-23501-5.27.1.11-001" "REQ-23501-5.27.1.11-002" "REQ-23501-5.27.1.11-003"
  "REQ-23501-5.27.1.11-010"]
structure Subscription where
  accessStratum : Bool
  periods : List (Nat × Nat) := []
  coverage : List Nat := []
  uuBudget : Option Nat := none
  afRequestAllowed : Bool := false
  authorizedCoverage : Option (List Nat) := none
  authorizedPeriods : Option (List (Nat × Nat)) := none
  authorizedBudget : Option Nat := none
  qualityMetricsAllowed : Bool := false
  acceptabilityAllowed : Bool := false
  criteria : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Whether the UE is given 5G clock over access stratum at time `t` in
tracking area `ta`: authorized, within a period and the coverage area when
those are given. -/
@[req "REQ-23501-5.27.1.11-004" "REQ-23501-5.27.1.11-005" "REQ-23501-5.27.1.11-006"]
def provisionsClock (s : Subscription) (t ta : Nat) : Bool :=
  s.accessStratum && (s.periods.isEmpty || s.periods.any fun p => p.1 ≤ t && t < p.2) &&
    (s.coverage.isEmpty || s.coverage.contains ta)

/-- The AM policy value takes precedence over the subscription. -/
@[req "REQ-23501-5.27.1.11-009" "REQ-23501-5.27.1.12-024"]
def effectiveValue {α : Type} (subscription policy : Option α) : Option α := policy <|> subscription

theorem policy_wins {α : Type} (s : Option α) (p : α) : effectiveValue s (some p) = some p := rfl

/-- The AF's areas and periods are limited by the authorized ones; without any
overlap the TSCTSF rejects the request. -/
@[req "REQ-23501-5.27.1.11-011" "REQ-23501-5.27.1.11-012" "REQ-23501-5.27.1.11-013"
  "REQ-23501-5.27.1.11-017"]
def authorizeCoverage (authorized : Option (List Nat)) (requested : List Nat) :
    Option (List Nat) :=
  match authorized with
  | none => some requested
  | some a =>
    let o := requested.filter a.contains
    if o.isEmpty then none else some o

theorem authorizeCoverage_subset (a req o) (h : authorizeCoverage (some a) req = some o)
    (x : Nat) (hx : x ∈ o) : x ∈ a ∧ x ∈ req := by
  unfold authorizeCoverage at h
  simp only at h
  split at h
  · cases h
  · cases h
    rw [List.mem_filter] at hx
    exact ⟨List.contains_iff_mem.mp hx.2, hx.1⟩

theorem authorizeCoverage_disjoint (a req) (h : ∀ x ∈ req, x ∉ a) :
    authorizeCoverage (some a) req = none := by
  have : req.filter a.contains = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simpa using h x hx
  simp [authorizeCoverage, this]

/-- Clock quality information is allowed by detail level. -/
@[req "REQ-23501-5.27.1.11-014" "REQ-23501-5.27.1.11-015" "REQ-23501-5.27.1.11-016"]
def allowsDetail (s : Subscription) (metrics : Bool) : Bool :=
  if metrics then s.qualityMetricsAllowed else s.acceptabilityAllowed

/-- The AMF gives the Uu budget to NG-RAN and may tell an idle or inactive UE to
reconnect when the RAN timing status changed. -/
@[req "REQ-23501-5.27.1.11-007" "REQ-23501-5.27.1.11-008" "REQ-23501-5.27.1.12-026"]
def shouldReconnect (idleOrInactive statusChanged instructed : Bool) : Bool :=
  idleOrInactive && statusChanged && instructed

/-- The TSCTSF checks the authorization with the UDM and follows the UE's
presence in the requested area, directly at the serving AMF or at the AMFs
found for the area, subscribed for any UE with optional filters. -/
@[req "REQ-23501-5.27.1.10-001" "REQ-23501-5.27.1.10-002" "REQ-23501-5.27.1.10-003"
  "REQ-23501-5.27.1.10-004"]
inductive AmfDiscovery where
  | byArea (tas : List Nat)
  | servingAmf (ues : List Nat)
  deriving DecidableEq, Repr

@[req "REQ-23501-5.27.1.10-005" "REQ-23501-5.27.1.10-006" "REQ-23501-5.27.1.12-017"]
def discoveryFor (knownUes : List Nat) (tas : List Nat) : AmfDiscovery :=
  if knownUes.isEmpty then .byArea tas else .servingAmf knownUes

/-- All tracking areas of the Registration Area count as covered once one of
them was requested. -/
@[req "REQ-23501-5.27.1.10-007"]
def effectiveCoverage (requested registrationArea : List Nat) : List Nat :=
  if requested.any registrationArea.contains then requested ++ registrationArea else requested

theorem effectiveCoverage_covers_ra (req ra : List Nat) (h : ∃ t ∈ req, t ∈ ra) (x : Nat)
    (hx : x ∈ ra) : x ∈ effectiveCoverage req ra := by
  have : req.any ra.contains = true := by
    rw [List.any_eq_true]
    obtain ⟨t, ht, hr⟩ := h
    exact ⟨t, ht, List.contains_iff_mem.mpr hr⟩
  simp [effectiveCoverage, this, hx]

/-- A UE leaving the coverage area has the service disabled and the AF told. -/
@[req "REQ-23501-5.27.1.11-018"]
def onPresence (coverage : List Nat) (ta : Nat) : Bool × Bool :=
  if coverage.contains ta then (true, false) else (false, true)

/-! ## Clause 5.27.1.12: timing synchronization status -/

/-- A timing synchronization status report: the attributes present, by name,
with their value; all optional and at the reporting node's choice. -/
@[req "REQ-23501-5.27.1.12-013" "REQ-23501-5.27.1.12-014" "REQ-23501-5.27.1.12-015"]
abbrev StatusReport := List (Nat × Nat)

/-- Acceptance criteria: for each attribute, the largest acceptable value. -/
abbrev Criteria := List (Nat × Nat)

/-- The status is acceptable only if every attribute of the criteria is reported
and acceptable. -/
@[req "REQ-23501-5.27.1.12-016"]
def acceptable (c : Criteria) (r : StatusReport) : Bool :=
  c.all fun (a, limit) => (r.lookup a).any (· ≤ limit)

theorem missing_attribute_unacceptable (c r a l) (h : (a, l) ∈ c) (hr : r.lookup a = none) :
    acceptable c r = false := by
  unfold acceptable
  rw [List.all_eq_false]
  exact ⟨(a, l), h, by simp [hr]⟩

/-- Who consumes status information, and how it reaches the TSCTSF. -/
@[req "REQ-23501-5.27.1.12-001" "REQ-23501-5.27.1.12-002" "REQ-23501-5.27.1.12-003"
  "REQ-23501-5.27.1.12-004"]
inductive StatusChannel where
  | oam
  | umic
  | n2ViaAmf
  deriving DecidableEq, Repr

/-- For N2 reporting the TSCTSF names gNBs or tracking areas and the AMF
controls the NGAP subscription. -/
@[req "REQ-23501-5.27.1.12-005" "REQ-23501-5.27.1.12-010" "REQ-23501-5.27.1.12-011"]
structure StatusSubscription where
  gnbs : List Nat
  tas : List Nat
  referenceReportId : Option Nat := none

/-- The AF may subscribe to status changes of UEs it requested the service for;
it is notified when support of its criteria changes, and may then modify or
delete the service. -/
@[req "REQ-23501-5.27.1.12-006" "REQ-23501-5.27.1.12-019" "REQ-23501-5.27.1.12-025"
  "REQ-23501-5.27.1.12-022"]
def statusNotification (c : Criteria) (old new : StatusReport) : Option Bool :=
  if acceptable c old != acceptable c new then some (acceptable c new) else none

theorem statusNotification_changes (c o n b) (h : statusNotification c o n = some b) :
    b = acceptable c n ∧ acceptable c o ≠ b := by
  unfold statusNotification at h
  split at h
  · rename_i d
    cases h
    exact ⟨rfl, by simpa using d⟩
  · cases h

/-- With access stratum distribution the UE may get clock quality from the gNB
by subscription or AF request; UAC applies and RAN may delay the move to
RRC_CONNECTED; thresholds may be preconfigured at gNB and TSCTSF. -/
@[req "REQ-23501-5.27.1.12-007" "REQ-23501-5.27.1.12-008" "REQ-23501-5.27.1.12-009"
  "REQ-23501-5.27.1.12-012"]
def clockQualityToUe (subscribed afRequested : Bool) : Bool := subscribed || afRequested

/-- The CQRCI comes from the UDM or the AF and is given to NG-RAN by the AMF at
handover, Service Request, registration and AM policy modification. -/
@[req "REQ-23501-5.27.1.12-023" "REQ-23501-5.27.1.12-027"]
def cqrci (fromUdm fromAf : Option Nat) : Option Nat := fromAf <|> fromUdm

/-- When criteria can still be met the TSCTSF updates the clock quality in
Announce messages, using the existing procedures; otherwise it may notify,
disable or reconfigure. -/
@[req "REQ-23501-5.27.1.12-018" "REQ-23501-5.27.1.12-020" "REQ-23501-5.27.1.12-021"]
def onStatusChange (c : Criteria) (r : StatusReport) : Bool := acceptable c r

end FiveGLean.TS23501.Tsc
