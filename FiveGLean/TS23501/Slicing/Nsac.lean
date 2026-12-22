/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Nssaa

/-!
# TS 23.501: Network Slice Admission Control (clause 5.15.11)

The NSACF counts the UEs and PDU sessions of a network slice and admits or
rejects requests. The model proves that the configured maximum is never
exceeded by admitted non-exempt entries. Local quotas of the hierarchical
architecture, roaming and EPS counting are included.
-/

namespace FiveGLean.TS23501.Slicing.Nsac

open FiveGLean.Spec
open FiveGLean.TS23003.Slicing (Snssai)

/-! ## Clause 5.15.11.0: deployment -/

/-- A NSACF, possibly an NSACF Set, serving one or more S-NSSAIs. -/
@[req "REQ-23501-5.15.11.0-001" "REQ-23501-5.15.11.0-004"]
structure Nsacf where
  id : Nat
  snssais : List Snssai
  /-- NSAC service area served; `none` for the whole network. -/
  serviceArea : Option Nat := none
  deriving DecidableEq, Repr

/-- The NSAC architectures deployed for one S-NSSAI. -/
@[req "REQ-23501-5.15.11.0-002" "REQ-23501-5.15.11.0-003" "REQ-23501-5.15.11.0-005"
  "REQ-23501-5.15.11.0-009"]
inductive Architecture where
  /-- One NSACF and no service area identifier. -/
  | single (nsacf : Nat)
  /-- Independent NSACFs, one per NSAC service area (option 1). -/
  | nonHierarchical (perArea : List (Nat × Nat))
  /-- One centralized NSACF for all service areas (option 2). -/
  | centralized (nsacf : Nat)
  /-- A Primary NSACF distributing quota to area NSACFs. -/
  | hierarchical (primary : Nat) (perArea : List (Nat × Nat))
  deriving DecidableEq, Repr

/-- The NSACF handling a request from a consumer in service area `area`. -/
@[req "REQ-23501-5.15.11.0-006" "REQ-23501-5.15.11.0-007" "REQ-23501-5.15.11.0-010"]
def Architecture.nsacfFor (a : Architecture) (area : Nat) : Option Nat :=
  match a with
  | .single n => some n
  | .centralized n => some n
  | .nonHierarchical m => m.lookup area
  | .hierarchical _ m => m.lookup area

/-- The request a consumer sends to a centralized NSACF names its service area
when several areas are deployed. -/
@[req "REQ-23501-5.15.11.0-012"]
def requestArea (multipleAreas : Bool) (area : Nat) : Option Nat :=
  if multipleAreas then some area else none

/-- The roles of a NSACF in the hierarchical architecture. -/
@[req "REQ-23501-5.15.11.0-013" "REQ-23501-5.15.11.0-014" "REQ-23501-5.15.11.0-015"]
inductive Role where
  /-- Controls and distributes the maximum numbers, and is ultimately
  responsible for the NSAC of the S-NSSAI. -/
  | primary
  | areaLocal
  deriving DecidableEq, Repr

/-- The configured maxima of one S-NSSAI in one NSACF: per service area, or for
the whole PLMN in the centralized architecture. -/
@[req "REQ-23501-5.15.11.0-008" "REQ-23501-5.15.11.0-011"]
structure Limits where
  maxUes : Nat
  maxSessions : Nat
  deriving DecidableEq, Repr

/-! ## Clause 5.15.11.1: number of UEs per network slice -/

/-- A registration entry: the UE and the access types it is counted for. -/
structure UeEntry where
  ue : Nat
  accesses : List Access
  /-- SMF+PGW-C entries for the same UE in EPC interworking. -/
  smfPgws : List Nat := []
  deriving DecidableEq, Repr

/-- The UE counter of an S-NSSAI. -/
structure UeCounter where
  entries : List UeEntry := []
  deriving DecidableEq, Repr

/-- The current number of registered UEs. -/
def UeCounter.count (c : UeCounter) : Nat := c.entries.length

/-- Whether the UE is already counted. -/
def UeCounter.has (c : UeCounter) (ue : Nat) : Bool := c.entries.any (·.ue == ue)

/-- Admit a UE for an access type: a UE already counted only gains the access
type; a new one needs room. -/
@[req "REQ-23501-5.15.11.1.1-001" "REQ-23501-5.15.11.1.1-002" "REQ-23501-5.15.11.1.1-003"]
def UeCounter.register (c : UeCounter) (max ue : Nat) (a : Access) : Option UeCounter :=
  if c.has ue then
    some ⟨c.entries.map fun e =>
      if e.ue == ue && !e.accesses.contains a then { e with accesses := a :: e.accesses } else e⟩
  else if c.count < max then some ⟨⟨ue, [a], []⟩ :: c.entries⟩ else none

/-- Remove an access type; the UE leaves the count with its last access. -/
def UeCounter.deregister (c : UeCounter) (ue : Nat) (a : Access) : UeCounter :=
  ⟨c.entries.filterMap fun e =>
    if e.ue == ue then
      let rest := e.accesses.filter (· != a)
      if rest.isEmpty then none else some { e with accesses := rest }
    else some e⟩

theorem register_within_max {c c' : UeCounter} {m u a} (h : c.register m u a = some c')
    (le : c.count ≤ m) : c'.count ≤ m := by
  unfold UeCounter.register at h
  split at h
  · cases h; simpa [UeCounter.count] using le
  · split at h
    · cases h; simp only [UeCounter.count, List.length_cons] at *; omega
    · cases h

theorem deregister_count_le (c : UeCounter) (u a) : (c.deregister u a).count ≤ c.count :=
  List.length_filterMap_le ..

/-! ## Exemptions (clause 5.15.11.0) -/

/-- Why a registration or session may be exempted. -/
structure Priority where
  emergency : Bool := false
  priorityIndication : Bool := false
  prioritySubscription : Bool := false
  deriving DecidableEq, Repr

/-- The procedure still runs, but its rejection is ignored for exempted UEs and
sessions, subject to operator policy and regulation. -/
@[req "REQ-23501-5.15.11.0-016" "REQ-23501-5.15.11.0-017" "REQ-23501-5.15.11.0-018"]
def admitted (exemptByPolicy : Bool) (p : Priority) (nsacfAccepts : Bool) : Bool :=
  nsacfAccepts ||
    (exemptByPolicy && (p.emergency || p.priorityIndication || p.prioritySubscription))

/-- A rejection for the maximum number of PDU sessions may carry a back-off. -/
@[req "REQ-23501-5.15.11.0-019"]
structure SessionReject where
  maximumPerSliceReached : Bool := true
  backoff : Option Nat := none
  access : Access
  deriving DecidableEq, Repr

/-- The UE does not request a session for the S-NSSAI on that access while the
back-off timer runs. -/
@[req "REQ-23501-5.15.11.0-020"]
def mayRequestSession (backoffs : List (Snssai × Access × Nat)) (s : Snssai) (a : Access)
    (now : Nat) : Bool :=
  !backoffs.any fun (t, b, expiry) => t == s && b == a && decide (now < expiry)

theorem backoff_blocks (s a now expiry) (h : now < expiry) :
    mayRequestSession [(s, a, expiry)] s a now = false := by
  simp [mayRequestSession, h]

/-! ## Clauses 5.15.11.1.2 and 5.15.11.2.2: hierarchical NSAC -/

/-- State of a local NSACF with a quota from the Primary NSACF. -/
structure LocalQuota where
  localMax : Nat
  /-- Admission threshold in percent of the local maximum. -/
  thresholdPercent : Nat := 100
  count : Nat := 0
  deriving DecidableEq, Repr

/-- Whether the local NSACF can decide alone. -/
@[req "REQ-23501-5.15.11.1.2-004"]
def LocalQuota.withinThreshold (q : LocalQuota) : Bool :=
  decide ((q.count + 1) * 100 ≤ q.localMax * q.thresholdPercent)

/-- The answer of the Primary NSACF to a local NSACF. -/
@[req "REQ-23501-5.15.11.1.2-001" "REQ-23501-5.15.11.1.2-002" "REQ-23501-5.15.11.1.2-003"
  "REQ-23501-5.15.11.1.2-005"]
inductive PrimaryAnswer where
  /-- New local maximum and/or threshold; the local NSACF decides. -/
  | updated (localMax thresholdPercent : Option Nat)
  /-- The Primary NSACF admits and stores the UE entry, keeping continuity. -/
  | admittedByPrimary
  | rejected
  deriving DecidableEq, Repr

/-- Apply updated values to the pending request and the following ones. -/
@[req "REQ-23501-5.15.11.1.2-008" "REQ-23501-5.15.11.1.2-009" "REQ-23501-5.15.11.2.2-001"]
def LocalQuota.apply (q : LocalQuota) (localMax threshold : Option Nat) : LocalQuota :=
  { q with localMax := localMax.getD q.localMax
           thresholdPercent := threshold.getD q.thresholdPercent }

/-- Result of a request at the local NSACF: who stores the entry, or rejection. -/
inductive LocalDecision where
  | admittedLocally (quota : LocalQuota)
  | admittedByPrimary
  | rejected
  deriving DecidableEq, Repr

/-- Decide locally within threshold, otherwise ask the Primary NSACF, which may
update the quota, keep the entry itself, or reject. -/
@[req "REQ-23501-5.15.11.1.2-006" "REQ-23501-5.15.11.1.2-007"]
def LocalQuota.request (q : LocalQuota) (ask : Unit → PrimaryAnswer) : LocalDecision :=
  if q.withinThreshold then .admittedLocally { q with count := q.count + 1 }
  else
    match ask () with
    | .updated m t =>
      let q' := q.apply m t
      if q'.count < q'.localMax then .admittedLocally { q' with count := q'.count + 1 }
      else .rejected
    | .admittedByPrimary => .admittedByPrimary
    | .rejected => .rejected

/-- With a threshold of at most 100 percent, a local admission stays within the
local maximum in force. -/
theorem local_within_max (q q' : LocalQuota) (f) (hp : q.thresholdPercent ≤ 100)
    (h : q.request f = .admittedLocally q') : q'.count ≤ q'.localMax := by
  unfold LocalQuota.request at h
  split at h
  · rename_i w
    cases h
    simp only [LocalQuota.withinThreshold, decide_eq_true_eq] at w
    have := Nat.mul_le_mul_left q.localMax hp
    show q.count + 1 ≤ q.localMax
    omega
  · split at h
    · simp only at h
      split at h
      · cases h; simp only [LocalQuota.apply] at *; omega
      · cases h
    · cases h
    · cases h

/-! ## Clause 5.15.11.3: roaming -/

/-- Who enforces the admission control of roaming UEs. -/
inductive RoamingControl where
  | vplmnManaged
  | hplmnManaged
  deriving DecidableEq, Repr

/-- The NSACF a request is sent to. With VPLMN management the AMF and the
anchor SMF of the VPLMN use a VPLMN NSACF and the HPLMN one is not involved. -/
@[req "REQ-23501-5.15.11.3.1-001" "REQ-23501-5.15.11.3.1-002" "REQ-23501-5.15.11.3.1-003"]
def roamingTarget (c : RoamingControl) (vNsacf hNsacf : Nat) : Nat :=
  match c with
  | .vplmnManaged => vNsacf
  | .hplmnManaged => hNsacf

@[req "REQ-23501-5.15.11.3.1-004" "REQ-23501-5.15.11.3.1-005"]
theorem hplmn_not_involved (v h : Nat) : roamingTarget .vplmnManaged v h = v := rfl

/-- A VPLMN NSACF without configured quota may fetch it from the HPLMN before
processing requests. -/
@[req "REQ-23501-5.15.11.3.1-006"]
def vplmnQuota (configured : Option Nat) (fetchFromHplmn : Option Nat) : Option Nat :=
  configured.or fetchFromHplmn

/-- The primary NSACF of the VPLMN redistributes a roaming quota over its
NSACFs; the shares never exceed the quota. -/
@[req "REQ-23501-5.15.11.3.2-001"]
def redistribute (quota : Nat) (nsacfs : List Nat) : List (Nat × Nat) :=
  nsacfs.map fun n => (n, quota / nsacfs.length)

theorem redistribute_bounded (q : Nat) (l : List Nat) :
    ((redistribute q l).map (·.2)).sum ≤ q := by
  have : ∀ (xs : List Nat) (k : Nat), ((xs.map fun n => (n, k)).map (·.2)).sum =
      xs.length * k := by
    intro xs k
    induction xs with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
      omega
  simp only [redistribute, this]
  exact Nat.mul_div_le q l.length

/-! ## Clause 5.15.11.5: EPS counting -/

/-- What is limited for a slice subject to NSAC with EPS counting. -/
@[req "REQ-23501-5.15.11.5-001" "REQ-23501-5.15.11.5-002" "REQ-23501-5.15.11.5-003"]
inductive EpsCounting where
  | registeredUes (sessionsToo : Bool)
  | uesWithSession (sessionsToo : Bool)
  deriving DecidableEq, Repr

/-- The NSACF may keep one entry per SMF+PGW-C for the same UE, when several
SMF+PGW-Cs report PDN connections or PDU sessions of the slice. -/
@[req "REQ-23501-5.15.11.5-006" "REQ-23501-5.15.11.5-007" "REQ-23501-5.15.11.5-008"]
def UeCounter.reportFromSmfPgw (c : UeCounter) (max ue smfPgw : Nat) : Option UeCounter :=
  if c.has ue then
    some ⟨c.entries.map fun e =>
      if e.ue == ue && !e.smfPgws.contains smfPgw then
        { e with smfPgws := smfPgw :: e.smfPgws } else e⟩
  else if c.count < max then some ⟨⟨ue, [.threeGpp], [smfPgw]⟩ :: c.entries⟩ else none

/-- A PDU session counter keyed by (UE, session). -/
abbrev SessionCounter := List (Nat × Nat)

/-- Remove the reported sessions while decreasing the number of sessions. -/
@[req "REQ-23501-5.15.11.5-009"]
def SessionCounter.release (c : SessionCounter) (ids : List (Nat × Nat)) : SessionCounter :=
  c.filter fun e => !ids.contains e

/-- When a SMF+PGW-C reports to the NSACF for the number of UEs. -/
@[req "REQ-23501-5.15.11.5-010" "REQ-23501-5.15.11.5-011"]
def reportUeUpdate (before after : Nat) : Bool :=
  (before == 0 && decide (0 < after)) || (decide (0 < before) && after == 0)

/-- With this option the NSACF counts UEs with at least one PDU session or PDN
connection, with the same admission control. -/
@[req "REQ-23501-5.15.11.5-012"]
def uesWithSessions (sessions : SessionCounter) : Nat :=
  (sessions.map (·.1)).eraseDups.length

/-- Answer of a SMF+PGW-C to a NSACF rejection. -/
@[req "REQ-23501-5.15.11.5-013"]
def onNsacfReject (operatorOverride : Option Bool) : Option String :=
  if operatorOverride = some true then none
  else some "number of UEs in the network slice exceeded"

/-- Whether the AMF performs NSAC for the slice: not when the NSACF handles both
the UEs with sessions and the session number for EPC interworking. -/
@[req "REQ-23501-5.15.11.5-014" "REQ-23501-5.15.11.5-015" "REQ-23501-5.15.11.5-016"]
def amfPerformsNsac (subjectToNsac nsacfHandlesBoth : Bool) : Bool :=
  subjectToNsac && !nsacfHandlesBoth

/-- A SMF+PGW-C may be configured not to report UE numbers. -/
@[req "REQ-23501-5.15.11.5-017"]
def smfPgwReports (optimised : Bool) (changed : Bool) : Bool := changed && !optimised

/-- In the hierarchical architecture the local NSACF may consult the Primary
NSACF when its maximum or threshold is reached, before answering the
SMF+PGW-C. -/
@[req "REQ-23501-5.15.11.5-004" "REQ-23501-5.15.11.5-005" "REQ-23501-5.15.11.5-018"]
def answerSmfPgw (q : LocalQuota) (hierarchical : Bool) (ask : Unit → PrimaryAnswer) :
    LocalDecision :=
  if hierarchical then q.request ask
  else if q.count < q.localMax then .admittedLocally { q with count := q.count + 1 }
  else .rejected

end FiveGLean.TS23501.Slicing.Nsac
