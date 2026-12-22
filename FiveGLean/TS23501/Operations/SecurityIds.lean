/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.AfInfluence

/-!
# TS 23.501: identifiers, UP security, dual connectivity and edge computing
(clauses 5.9 to 5.13)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 5.9: identifiers -/

/-- SUPI forms: IMSI, network specific identifier (NAI), GLI and GCI. -/
@[req "REQ-23501-5.9.2-002" "REQ-23501-5.9.2-003" "REQ-23501-5.9.2-004" "REQ-23501-5.9.2-005"]
inductive Supi where
  | imsi (mcc mnc msin : Nat)
  | nai (user realm : String)
  | gli (line operator : Nat)
  | gci (cable operator : Nat)

/-- A SUPI carries its home network, and interworking with EPC needs an IMSI. -/
@[req "REQ-23501-5.9.2-007" "REQ-23501-5.9.2-008" "REQ-23501-5.9.2-009"]
def Supi.usableInEps : Supi → Bool
  | .imsi .. => true
  | _ => false

@[req "REQ-23501-5.9.2-001" "REQ-23501-5.9.2-006" "REQ-23501-5.9.1-001"]
def uniqueSupis (l : List (Nat × Nat)) : Prop := (l.map (·.1)).Nodup

/-- Each UE has a PEI, presented with its format; it stays bound to the network
subscription while registered; wireline access has its own form. -/
@[req "REQ-23501-5.9.1-002" "REQ-23501-5.9.3-001" "REQ-23501-5.9.3-002" "REQ-23501-5.9.3-003"]
inductive PeiFormat where
  | imeisv
  | imei
  | wireline
  | macAddress
  deriving DecidableEq, Repr

@[req "REQ-23501-5.9.3-004"]
def peiFormatsForWireline : List PeiFormat := [.wireline, .macAddress]

/-- A 5G-GUTI is the GUAMI and a 5G-TMSI, common to both accesses, which the AMF
may reassign at any time, delaying delivery in CM-IDLE. -/
@[req "REQ-23501-5.9.4-001" "REQ-23501-5.9.4-002" "REQ-23501-5.9.4-005" "REQ-23501-5.9.4-007"]
structure Guti where
  mcc : Nat
  mnc : Nat
  region : Fin 256
  set : Fin 1024
  pointer : Fin 64
  tmsi : Nat
  deriving DecidableEq, Repr

/-- The AMF sharing a GUAMI must not reuse a 5G-TMSI in use there. -/
@[req "REQ-23501-5.9.4-003" "REQ-23501-5.9.4-004" "REQ-23501-5.9.4-006"]
def freshTmsi (used : List Nat) (candidates : List Nat) : Option Nat :=
  candidates.find? fun t => !used.contains t

theorem freshTmsi_unused (u c t) (h : freshTmsi u c = some t) : t ∉ u := by
  have := List.find?_some h
  simpa using this

/-- The 10 least significant bits of the 5G-TMSI are evenly distributed. -/
@[req "REQ-23501-5.9.4-008" "REQ-23501-5.9.4-009"]
def tmsiBucket (tmsi : Nat) : Nat := tmsi % 1024

/-- The DNN selects SMF, UPF and N6 and determines policy. -/
@[req "REQ-23501-5.9.6-001" "REQ-23501-5.9.6-002" "REQ-23501-5.9.6-003" "REQ-23501-5.9.6-004"]
structure DnnUse where
  smf : Nat
  n6 : Nat
  policy : Nat
  deriving DecidableEq, Repr

/-- Groups from subscription data used by SMF, PCF and AMF; MSISDN shared with
EPS. -/
@[req "REQ-23501-5.9.7-001" "REQ-23501-5.9.7-002" "REQ-23501-5.9.7-003" "REQ-23501-5.9.7-004"]
structure Groups where
  ids : List Nat
  msisdn : Option Nat

@[req "REQ-23501-5.9.8-001" "REQ-23501-5.9.9-001"]
def sameMsisdn (fiveGs eps : Nat) : Bool := fiveGs == eps

/-- A UE Radio Capability ID is manufacturer assigned, else allocated by the
UCMF per distinct capability set. -/
@[req "REQ-23501-5.9.10-001" "REQ-23501-5.9.10-002"]
def capabilityId (manufacturer : Option Nat) (ucmf : List (Nat × Nat)) (capability : Nat) :
    Option Nat :=
  manufacturer.or (ucmf.lookup capability)

/-! ## Clause 5.10: lawful interception and UP security -/

/-- UP integrity or confidentiality policy. -/
inductive Protection where
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr

/-- What the RAN does for a policy, given it can provide protection. -/
@[req "REQ-23501-5.10.3-001" "REQ-23501-5.10.3-002" "REQ-23501-5.10.3-003"
  "REQ-23501-5.10.3-004"]
def protect (p : Protection) (canProtect : Bool) : Option Bool :=
  match p with
  | .required => if canProtect then some true else none
  | .preferred => some canProtect
  | .notNeeded => some false

@[req "REQ-23501-5.10.3-005" "REQ-23501-5.10.3-006" "REQ-23501-5.10.3-009"
  "REQ-23501-5.10.3-010"]
theorem required_means_protected (c b) (h : protect .required c = some b) : b = true := by
  cases c <;> simp [protect] at h
  exact h

@[req "REQ-23501-5.10.3-011"]
theorem notNeeded_never_protects (c) : protect .notNeeded c = some false := rfl

/-- Full rate IPMDR for standalone NR UEs, NULL otherwise. -/
@[req "REQ-23501-5.10.3-007" "REQ-23501-5.10.3-008" "REQ-23501-5.10.3-017"
  "REQ-23501-5.10.3-018"]
def ipMaxRate (nrPrimary : Bool) : Option String := if nrPrimary then some "full" else none

/-- EPS bearer IDs are allocated for Required sessions only when UE and AMF
support UPIP with EPS; the SMF may reject by local configuration of the maximum
rate. -/
@[req "REQ-23501-5.10.3-012" "REQ-23501-5.10.3-013" "REQ-23501-5.10.3-016"]
def allocateEpsBearer (p : Protection) (ue amf : Bool) : Bool := p != .required || (ue && amf)

/-- A PDN connection with Required UP integrity is rejected over EPS unless UE,
eNB and MME support it, always over GERAN or UTRAN, and on handover without N26. -/
@[req "REQ-23501-5.10.3-014" "REQ-23501-5.10.3-015" "REQ-23501-5.10.3-019"]
def epsAdmit (p : Protection) (geranUtran handoverNoN26 ue enb mme : Bool) : Bool :=
  p != .required || (!geranUtran && !handoverNoN26 && ue && enb && mme)

theorem required_rejected_in_2g3g (h u e m) : epsAdmit .required true h u e m = false := by
  simp [epsAdmit]

/-- At mobility to a node without UPIP support, or to GERAN or UTRAN, the
sessions with Required integrity are released or not handed over; a Master RAN
node may notify when it cannot honour Preferred. -/
@[req "REQ-23501-5.10.3-020" "REQ-23501-5.10.3-021" "REQ-23501-5.10.3-022"
  "REQ-23501-5.10.3-023"]
def releaseOnMobility (sessions : List (Nat × Protection)) (targetSupports : Bool) :
    List (Nat × Protection) :=
  sessions.filter fun s => !targetSupports && s.2 == .required

theorem release_only_required (s t) : ∀ x ∈ releaseOnMobility s t, x.2 = .required := by
  intro x hx
  simp [releaseOnMobility] at hx
  exact hx.2.2

@[req "REQ-23501-5.10.3-024" "REQ-23501-5.10.1-001"]
def notifyUnfulfilled (p : Protection) (fulfilled : Bool) : Bool := p == .preferred && !fulfilled

/-! ## Clauses 5.11 and 5.12: dual connectivity and Secondary RAT usage -/

/-- A Secondary RAN node may carry user plane; redundancy and mobility
restrictions decide whether the Master sets it up; the Master may change the
assignment at any time. -/
@[req "REQ-23501-5.11.1-001" "REQ-23501-5.11.1-002" "REQ-23501-5.11.1-003"
  "REQ-23501-5.11.1-004"]
def setUpDualConnectivity (restricted redundantPair : Bool) : Bool := !restricted || redundantPair

/-- User location may carry the primary cell of the secondary node and is updated
in NGAP messages; Secondary RAT volume may be recorded, only where all RAN nodes
support it, and reported when the interval expires. -/
@[req "REQ-23501-5.11.1-005" "REQ-23501-5.11.1-006" "REQ-23501-5.12.2-001"
  "REQ-23501-5.12.2-002"]
def secondaryRatReporting (allNodesSupport featureUsed : Bool) : Bool :=
  featureUsed && allNodesSupport

@[req "REQ-23501-5.12.3-001"]
def reportUsage (now last interval : Nat) (ongoing : Bool) : Bool := ongoing && last + interval ≤ now

/-! ## Clause 5.13: edge computing -/

/-- UP (re)selection may use subscription, location, AF, EASDF, latency and
delay measurements; continuity may be needed on mobility; the core may expose
network information and the AF may influence routing. -/
@[req "REQ-23501-5.13-001" "REQ-23501-5.13-002" "REQ-23501-5.13-003" "REQ-23501-5.13-004"]
def lowestLatency (candidates : List (Nat × Nat)) (bound : Nat) : List Nat :=
  (candidates.filter fun c => c.2 ≤ bound).map (·.1)

/-- N6 delay considered in L-PSA (re)selection may trigger EAS rediscovery. -/
@[req "REQ-23501-5.13-005"]
def rediscover (n6Delay latencyRequirement : Nat) : Bool := latencyRequirement < n6Delay

end FiveGLean.TS23501.Operations
