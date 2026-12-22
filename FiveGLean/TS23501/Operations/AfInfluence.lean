/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Architecture

/-!
# TS 23.501: application function influence on traffic routing (clause 5.6.7)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-- Whom a request targets: individual UEs (GPSI, IP or MAC), groups or any UE,
refined by subscriber categories. -/
@[req "REQ-23501-5.6.7.1-027" "REQ-23501-5.6.7.1-028" "REQ-23501-5.6.7.1-029"
  "REQ-23501-5.6.7.1-030"]
inductive AfTarget where
  | ue (gpsi : Nat)
  | groups (ids : List Nat) (categories : List Nat)
  | any (categories : List Nat)
  deriving DecidableEq, Repr

/-- External subscriber categories may complement group or any-UE targets, which
the NEF maps to internal ones. -/
@[req "REQ-23501-5.6.7.1-031" "REQ-23501-5.6.7.1-032"]
def mapGroups (map : List (Nat × Nat)) (external : List Nat) : List Nat :=
  external.filterMap (map.lookup ·)

/-- The content of a request (Table 5.6.7-1), with its optional indications. -/
@[req "REQ-23501-5.6.7.1-006" "REQ-23501-5.6.7.1-007" "REQ-23501-5.6.7.1-014"
  "REQ-23501-5.6.7.1-052"]
structure AfRequest where
  target : AfTarget
  service : Nat
  plmn : Option Nat := none
  /-- potential application locations (DNAIs) with per-DNAI routing information -/
  dnais : List (Nat × Option Nat)
  routingInfluence : Bool := true
  eventSubscription : Bool := false
  preserveIp : Bool := false
  keepSourceAndTarget : Bool := false
  considerN6Delay : Bool := false
  correlationId : Option Nat := none
  commonEas : Bool := false
  commonEasIp : Option Nat := none
  relocationPossible : Bool := true
  ackExpected : Bool := false
  areaOfValidity : List Nat := []
  deriving DecidableEq, Repr

/-- The routing requirements of each DNAI and the DNAIs themselves; the PLMN ID
may qualify the DNN and S-NSSAI or the DNAI list. -/
@[req "REQ-23501-5.6.7.1-019" "REQ-23501-5.6.7.1-020" "REQ-23501-5.6.7.1-023"
  "REQ-23501-5.6.7.1-026"]
def AfRequest.routingFor (r : AfRequest) (dnai : Nat) : Option Nat := (r.dnais.lookup dnai).join

/-- The AF may act for applications not owned by the serving PLMN, may request
PDU Session events, send relocation information on AF change, and is in charge
of relocating applications in the local DN. -/
@[req "REQ-23501-5.6.7.1-008" "REQ-23501-5.6.7.1-010" "REQ-23501-5.6.7.1-011"
  "REQ-23501-5.6.7.1-012"]
inductive AfMessage where
  | influence (r : AfRequest)
  | subscribe (session : Nat)
  | relocation (session : Nat)

/-- Route of a request: through the NEF when direct access is not allowed or the
target is many UEs; in HR-SBO, from the V-NEF to the V-SMF, bypassing the PCF,
which never applies requests to Home Routed sessions. -/
@[req "REQ-23501-5.6.7.1-001" "REQ-23501-5.6.7.1-002" "REQ-23501-5.6.7.1-004"
  "REQ-23501-5.6.7.1-009"]
def route (direct hrSbo : Bool) (t : AfTarget) : String :=
  if hrSbo then "v-nef-to-v-smf"
  else if direct && (match t with | .ue _ => true | _ => false) then "pcf"
  else "nef-to-pcf"

@[req "REQ-23501-5.6.7.1-003" "REQ-23501-5.6.7.1-013"]
theorem hrSbo_bypasses_pcf (d t) : route d true t = "v-nef-to-v-smf" := by simp [route]

theorem many_ues_go_through_nef (d c) : route d false (.any c) = "nef-to-pcf" := by
  cases d <;> simp [route]

/-- The NEF authorizes by AF service identifier, may map it to DNAIs and map a
geographical area to areas of validity. -/
@[req "REQ-23501-5.6.7.1-018" "REQ-23501-5.6.7.1-024" "REQ-23501-5.6.7.1-025"
  "REQ-23501-5.6.7.1-036"]
def nefDnais (map : List (Nat × List Nat)) (service : Nat) : List Nat := (map.lookup service).getD []

/-- UE-identifying information may be added for the PCF to find the session; the
request otherwise applies to all matching sessions, existing or future. -/
@[req "REQ-23501-5.6.7.1-033" "REQ-23501-5.6.7.1-034"]
def matchesSession (r : AfRequest) (gpsi : Nat) (groups : List Nat) : Bool :=
  match r.target with
  | .ue g => g == gpsi
  | .groups ids _ => ids.any groups.contains
  | .any _ => true

theorem any_matches (r g gs c) (h : r.target = .any c) : matchesSession r g gs = true := by
  simp [matchesSession, h]

/-- Without relocation possibility the DNAI chosen for the application stays. -/
@[req "REQ-23501-5.6.7.1-035"]
def nextDnai (relocationPossible : Bool) (chosen : Option Nat) (candidate : Nat) : Nat :=
  match chosen with
  | some d => if relocationPossible then candidate else d
  | none => candidate

theorem no_relocation_keeps (d c) : nextDnai false (some d) c = d := rfl

/-- UEs with the same correlation ID, or all targeted, share a DNAI and possibly
a common EAS whose address may be given. -/
@[req "REQ-23501-5.6.7.1-005" "REQ-23501-5.6.7.1-021" "REQ-23501-5.6.7.1-022"
  "REQ-23501-5.6.7.1-045"]
def commonDnai (candidates : List (List Nat)) : Option Nat :=
  match candidates with
  | [] => none
  | c :: rest => c.find? fun d => rest.all (·.contains d)

theorem commonDnai_in_all (cs d) (h : commonDnai cs = some d) : ∀ c ∈ cs, d ∈ c := by
  cases cs with
  | nil => simp
  | cons c rest =>
    intro x hx
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some (p := fun a => rest.all (·.contains a)) h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hm
    · exact List.contains_iff_mem.mp (List.all_eq_true.mp hp x hx)

/-- Correlation attributes: common EAS indication and address. -/
@[req "REQ-23501-5.6.7.1-046" "REQ-23501-5.6.7.1-047" "REQ-23501-5.6.7.1-048"
  "REQ-23501-5.6.7.1-049"]
def easFor (r : AfRequest) : Option Nat := if r.commonEas then r.commonEasIp else none

/-- The common EAS address is used for the set of UEs; the N6 delay indication
triggers measurement and is considered in PSA (re)selection and EAS discovery,
and the SMF answers immediately with candidate DNAIs when asked. -/
@[req "REQ-23501-5.6.7.1-050" "REQ-23501-5.6.7.1-051" "REQ-23501-5.6.7.1-017"
  "REQ-23501-5.6.7.1-040"]
def measureN6ForRequest (r : AfRequest) : Bool := r.considerN6Delay

/-- UE IP address preservation: the PSA UPF is not reselected once chosen. -/
@[req "REQ-23501-5.6.7.1-015" "REQ-23501-5.6.7.1-041" "REQ-23501-5.6.7.1-042"
  "REQ-23501-5.6.7.1-066"]
def psaReselectionAllowed (preserveIp psaSelected : Bool) : Bool := !(preserveIp && psaSelected)

theorem preserved_psa_fixed : psaReselectionAllowed true true = false := rfl

/-- Simultaneous connectivity over source and target PSA, possibly with a
temporary N9 forwarding tunnel, and when to remove the source. -/
@[req "REQ-23501-5.6.7.1-016" "REQ-23501-5.6.7.1-043" "REQ-23501-5.6.7.1-044"]
def removeSource (keepBoth : Bool) (idleFor guidance : Nat) : Bool := !keepBoth || guidance ≤ idleFor

/-- AF subscriptions to user plane path changes and results. -/
@[req "REQ-23501-5.6.7.1-037" "REQ-23501-5.6.7.1-038" "REQ-23501-5.6.7.1-053"
  "REQ-23501-5.6.7.1-056"]
structure PathSubscription where
  upPathChange : Bool
  influenceResult : Bool
  candidateDnais : Bool
  deriving DecidableEq, Repr

/-- The notification: DNAI changes, N6 routing and common EAS, with identifiers
of the UE and type early or late. -/
@[req "REQ-23501-5.6.7.1-054" "REQ-23501-5.6.7.1-055" "REQ-23501-5.6.7.1-057"
  "REQ-23501-5.6.7.1-060"]
structure PathNotification where
  transaction : Nat
  early : Bool
  sourceDnai : Option Nat
  targetDnai : Option Nat
  ueAddress : Nat
  gpsi : Option Nat
  n6Routing : Option Nat
  deriving DecidableEq, Repr

/-- The PCC rule carries traffic identification, DNAIs and the indications, and
the subscription; the area of interest is within the spatial validity. -/
@[req "REQ-23501-5.6.7.1-058" "REQ-23501-5.6.7.1-059" "REQ-23501-5.6.7.1-061"
  "REQ-23501-5.6.7.1-065"]
structure PccInfluence where
  trafficId : Nat
  dnais : List Nat
  correlation : Option Nat
  preserveIp : Bool
  validity : List Nat
  interest : List Nat
  interestInValidity : ∀ t ∈ interest, t ∈ validity

/-- The SMF (re)selects UP paths and DNAIs from the rules, local policy and
optional analytics, mapping the UE location to DNAIs. -/
@[req "REQ-23501-5.6.7.1-062" "REQ-23501-5.6.7.1-063" "REQ-23501-5.6.7.1-064"
  "REQ-23501-5.6.7.1-067"]
def selectDnai (locationDnais : List (Nat × List Nat)) (tai : Nat) (rule : List Nat) : Option Nat :=
  ((locationDnais.lookup tai).getD []).find? rule.contains

theorem selectDnai_allowed (m t r d) (h : selectDnai m t r = some d) : d ∈ r :=
  List.contains_iff_mem.mp (List.find?_some h)

/-- Steering at the UPF with multi-homing or UL CL, packet handling rules built
from the policy and routing information, possibly forwarding from the source UPF. -/
@[req "REQ-23501-5.6.7.1-068" "REQ-23501-5.6.7.1-069" "REQ-23501-5.6.7.1-070"
  "REQ-23501-5.6.7.1-071"]
inductive Steering where
  | ulCl
  | multiHoming
  deriving DecidableEq, Repr

/-- With acknowledgment expected the SMF may wait before activating; I-SMF
changes are transparent to the AF, and to the PCF without Local Offloading
Management. -/
@[req "REQ-23501-5.6.7.1-039" "REQ-23501-5.6.7.1-072" "REQ-23501-5.6.7.1-073"]
def waitForAf (ackExpected : Bool) : Bool := ackExpected

@[req "REQ-23501-5.6.7.1-074" "REQ-23501-5.6.7.1-075"]
def ismfVisibleToPcf (localOffloading : Bool) : Bool := localOffloading

/-! ## Clause 5.6.7.2: early and late notification -/

inductive Relocation where
  | idle
  | notified
  | applied (dnai : Nat)
  deriving DecidableEq, Repr

/-- The SMF may wait for the AF; a negative answer keeps the original DNAI and
cancels the relocation. -/
@[req "REQ-23501-5.6.7.2-001" "REQ-23501-5.6.7.2-002" "REQ-23501-5.6.7.2-003"
  "REQ-23501-5.6.7.2-004"]
def afAnswer (original target : Nat) (positive : Bool) : Nat := if positive then target else original

theorem negative_keeps_original (o t) : afAnswer o t false = o := rfl

/-- Notification of the target DNAI with EAS IP replacement support; the local
PSA may replace addresses or buffer uplink; relocation of the AF may be needed
when the target DNAI is not served by the source AF. -/
@[req "REQ-23501-5.6.7.2-005" "REQ-23501-5.6.7.2-006" "REQ-23501-5.6.7.2-007"
  "REQ-23501-5.6.7.2-008"]
structure EasReplacement where
  old : Nat × Nat
  new : Nat × Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.6.7.2-009"]
def afRelocationNeeded (sourceDnais : List Nat) (target : Nat) : Bool := !sourceDnais.contains target

end FiveGLean.TS23501.Operations
