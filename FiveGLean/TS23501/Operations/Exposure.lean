/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Congestion

/-!
# TS 23.501: external exposure and priority services (clauses 5.20, 5.22 to 5.25)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 5.20: exposure through the NEF -/

/-- What the NEF may expose. -/
@[req "REQ-23501-5.20-003" "REQ-23501-5.20-004" "REQ-23501-5.20-005" "REQ-23501-5.20-006"]
inductive ExposedTopic where
  | capif
  | nwdafAnalytics
  | timeSync
  | nsacf
  | energy
  | userPlaneInformation
  deriving DecidableEq, Repr

@[req "REQ-23501-5.20-007"]
def exposes (supported : List ExposedTopic) (t : ExposedTopic) : Bool := supported.contains t

/-- Expected UE Behaviour and service parameters set MM and SM parameters and
reach the UE. -/
@[req "REQ-23501-5.20-001" "REQ-23501-5.20-002" "REQ-23501-5.20-023"]
def parameterFor (expected : Option Nat) (default : Nat) : Nat := expected.getD default

/-- An AF request may only name the UE by address; the NEF finds the permanent
identifier from the address and DNN/S-NSSAI (needed for IP). -/
@[req "REQ-23501-5.20-008" "REQ-23501-5.20-009" "REQ-23501-5.20-010" "REQ-23501-5.20-011"]
def identify (bindings : List (Nat × Nat × Nat)) (address dnnSnssai : Nat) (isIp : Bool) :
    Option Nat :=
  (bindings.find? fun b => b.1 == address && (!isIp || b.2.1 == dnnSnssai)).map (·.2.2)

/-- The identifier an AF gets for a UE. -/
inductive UeIdentifier where
  | msisdn (v : Nat)
  /-- AF specific External Identifier. -/
  | external (af : Nat) (v : Nat)
  deriving DecidableEq, Repr

/-- An MSISDN only for an authorized AF that asked for a translation and may be
told; otherwise an AF specific external identifier, different per AF. -/
@[req "REQ-23501-5.20-012" "REQ-23501-5.20-013" "REQ-23501-5.20-014" "REQ-23501-5.20-015"]
def translate (af : Nat) (authorized explicitRequest msisdnAllowed : Bool) (msisdn suffix : Nat) :
    Option UeIdentifier :=
  if !authorized then none
  else if explicitRequest && msisdnAllowed then some (.msisdn msisdn)
  else some (.external af suffix)

@[req "REQ-23501-5.20-016" "REQ-23501-5.20-017" "REQ-23501-5.20-020" "REQ-23501-5.20-021"]
theorem external_per_af (a b s) (h : a ≠ b) : UeIdentifier.external a s ≠ .external b s := by
  simp [h]

theorem msisdn_needs_authorization (a e m n s v) (h : translate a false e m n s = some v) : False := by
  simp [translate] at h

/-- The AF keeps its identifier itself, not a mapping to the IP address; MSISDN
verification is also offered to authorized AFs. -/
@[req "REQ-23501-5.20-018" "REQ-23501-5.20-019" "REQ-23501-5.20-022"]
def verifyMsisdn (authorized : Bool) (claimed actual : Nat) : Option Bool :=
  if authorized then some (claimed == actual) else none

/-- Groups may be 5G VN groups or OA&M groups, with DNN and S-NSSAI attributes
such as LADN area and default QoS per member. -/
@[req "REQ-23501-5.20-024" "REQ-23501-5.20-025" "REQ-23501-5.20-026" "REQ-23501-5.20-027"]
structure GroupAttributes where
  members : List Nat
  vnGroup : Bool
  ladnArea : List Nat := []
  defaultQos : Option (Nat × Nat × Nat) := none
  deriving Repr

/-- Network information can be exposed over the user plane by the PSA UPF
(directly or through SMF, PCF and NEF) or by NG-RAN via the SMF, covering QoS
monitoring and TSC management information. -/
@[req "REQ-23501-5.20-028" "REQ-23501-5.20-029" "REQ-23501-5.20-030" "REQ-23501-5.20-031"]
inductive InfoSource where
  | psaUpfDirect
  | psaUpfViaSmf
  | ngRanViaGtpu
  deriving DecidableEq, Repr

@[req "REQ-23501-5.20-032" "REQ-23501-5.20-033"]
inductive InfoKind where
  | qosMonitoring
  | tscManagement
  deriving DecidableEq, Repr

/-! ## Clause 5.22: Multimedia Priority Service -/

/-- A service based message may carry a Message Priority header. -/
@[req "REQ-23501-5.22.1-001"]
def messagePriority (priorityService : Bool) (value : Nat) : Option Nat :=
  if priorityService then some value else none

/-- The AF may provision MPS for Messaging through the NEF; configured 5QI
priority levels override the table. -/
@[req "REQ-23501-5.22.2-001" "REQ-23501-5.22.2-003"]
def priorityLevel (configured : Option Nat) (table : Nat) : Nat := configured.getD table

/-- Priority handling follows a subscription in the UDM even without a high
priority establishment cause, and the UE is told. -/
@[req "REQ-23501-5.22.2-002"]
def priorityHandling (highPriorityCause udmPriority : Bool) : Bool × Bool :=
  (highPriorityCause || udmPriority, udmPriority && !highPriorityCause)

theorem udm_priority_told (h) : (priorityHandling h true).1 = true := by
  cases h <;> rfl

/-- The SMF gives the AMF a PDU Session priority from ARP and 5QI. -/
@[req "REQ-23501-5.22.2-004" "REQ-23501-5.22.3-001" "REQ-23501-5.22.3-002"
  "REQ-23501-5.22.3-003"]
def sessionPriority (arp fiveQiPriority : Nat) : Nat := min arp fiveQiPriority

@[req "REQ-23501-5.22.3-004"]
theorem sessionPriority_le (a q) : sessionPriority a q ≤ a ∧ sessionPriority a q ≤ q :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- A packet of a flow under congestion. -/
structure CongestedPacket where
  priorityTraffic : Bool
  deriving DecidableEq, Repr

/-- Prioritised flows are not released at load rebalancing; under severe
congestion non priority packets are dropped first. -/
@[req "REQ-23501-5.22.4-001" "REQ-23501-5.22.4-002" "REQ-23501-5.22.4-003"]
def dropOrder (queue : List CongestedPacket) : List CongestedPacket :=
  queue.filter (!·.priorityTraffic) ++ queue.filter (·.priorityTraffic)

theorem dropOrder_nonPriority_first (q : List CongestedPacket) (p : CongestedPacket)
    (hp : p ∈ (dropOrder q).take (q.filter (!·.priorityTraffic)).length) :
    p.priorityTraffic = false := by
  rw [dropOrder, List.take_left] at hp
  have := (List.mem_filter.mp hp).2
  simpa using this

/-! ## Clause 5.23: Asynchronous Type Communication -/

/-- For an idle UE the AMF may store the information without paging when the
originator allows it. -/
@[req "REQ-23501-5.23-001" "REQ-23501-5.23-002"]
def page (idle allowAtc supportsAtc : Bool) : Bool := idle && !(allowAtc && supportsAtc)

theorem no_paging_with_atc (i) : page i true true = false := by
  cases i <;> rfl

/-! ## Clause 5.24: 3GPP PS Data Off -/

/-- Data Off works roaming or not, with up to two lists of exempt services
provisioned by the HPLMN. -/
@[req "REQ-23501-5.24-001" "REQ-23501-5.24-002"]
structure DataOff where
  active : Bool
  exempt : List (List Nat)
  twoListsAtMost : exempt.length ≤ 2

def DataOff.blocks (d : DataOff) (service : Nat) : Bool :=
  d.active && !d.exempt.any (·.contains service)

theorem DataOff.exempt_passes (d : DataOff) (s : Nat) (l : List Nat) (hl : l ∈ d.exempt)
    (hs : s ∈ l) : d.blocks s = false := by
  have : d.exempt.any (·.contains s) = true :=
    List.any_eq_true.mpr ⟨l, hl, List.contains_iff_mem.mpr hs⟩
  unfold DataOff.blocks
  rw [this]
  cases d.active <;> rfl

/-- A change of status is reported at once, also outside the Allowed Area or
after leaving a LADN area with the session kept. -/
@[req "REQ-23501-5.24-003" "REQ-23501-5.24-004" "REQ-23501-5.24-005"]
def reportNow (statusChanged : Bool) : Bool := statusChanged

/-! ## Clause 5.25: tracing and group parameters -/

/-- Subscriber tracing targets a SUPI, equipment tracing a PEI, from
subscription data given to AMF, SMF or SMSF. -/
@[req "REQ-23501-5.25.1-001" "REQ-23501-5.25.1-002"]
inductive TraceTarget where
  | supi (v : Nat)
  | pei (v : Nat)
  deriving DecidableEq, Repr

structure TraceRequirements where
  reference : Nat
  depth : Nat
  target : Option TraceTarget
  deriving DecidableEq, Repr

/-- The trace sent to the 5G-AN with N2 procedures carries no SUPI or PEI. -/
@[req "REQ-23501-5.25.1-003" "REQ-23501-5.25.1-004" "REQ-23501-5.25.1-005"
  "REQ-23501-5.25.1-006"]
def toRan (t : TraceRequirements) : TraceRequirements := { t with target := none }

@[req "REQ-23501-5.25.1-007"]
theorem toRan_anonymous (t) : (toRan t).target = none := rfl

/-- VN group parameters come with subscription data; QoE measurement collection
is activated by signalling or management. -/
@[req "REQ-23501-5.25.2-001" "REQ-23501-5.25.3-001" "REQ-23501-5.25.3-002"]
inductive QmcActivation where
  | signalling
  | management
  deriving DecidableEq, Repr

end FiveGLean.TS23501.Operations
