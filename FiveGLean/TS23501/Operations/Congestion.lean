/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Sharing

/-!
# TS 23.501: load and overload control, NAS congestion control (clause 5.19)

Back-off timers, what a UE may still send while one runs, and the AMF and SMF
rules.
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clauses 5.19.1 to 5.19.6 -/

/-- AMF and SMF may subscribe to Signalling Storm Analytics at the NWDAF and
mitigate. -/
@[req "REQ-23501-5.19.1-001"]
def mitigate (stormDetected policy : Bool) : Bool := stormDetected && policy

/-- A 5G-AN weight factor of zero sends new UEs to other AMFs of the set. -/
@[req "REQ-23501-5.19.3-001"]
def amfsForNewUe (weights : List (Nat × Nat)) : List Nat := (weights.filter (0 < ·.2)).map (·.1)

theorem zero_weight_excluded (w a) (h : ∀ p ∈ w, p.1 = a → p.2 = 0) : a ∉ amfsForNewUe w := by
  simp only [amfsForNewUe, List.mem_map, List.mem_filter, decide_eq_true_eq, not_exists, not_and,
    and_imp]
  intro p hp hpos hpa
  exact absurd (h p hp hpa) (by omega)

/-- Redirection of UEs returning from CM-IDLE to another AMF of the set, of a
GUAMI to a given target or any, only if the target does not overload. -/
@[req "REQ-23501-5.19.4-001" "REQ-23501-5.19.4-002" "REQ-23501-5.19.4-003"
  "REQ-23501-5.19.4-004"]
def redirect (target : Option Nat) (others : List Nat) (load : Nat → Nat) (limit : Nat) :
    Option Nat :=
  match target with
  | some t => if load t < limit then some t else others.find? (fun a => load a < limit)
  | none => others.find? (fun a => load a < limit)

theorem redirect_not_overloaded (t o l n a) (h : redirect t o l n = some a) : l a < n := by
  unfold redirect at h
  split at h
  · split at h
    · cases h; assumption
    · have := List.find?_some (p := fun a => decide (l a < n)) h
      exact of_decide_eq_true this
  · have := List.find?_some (p := fun a => decide (l a < n)) h
    exact of_decide_eq_true this

/-- The AMF handles overload; its OVERLOAD START may name slices and a percentage
of requests to restrict, spread evenly, sparing emergency and MPS. -/
@[req "REQ-23501-5.19.5.1-001" "REQ-23501-5.19.5.2-001" "REQ-23501-5.19.5.2-003"
  "REQ-23501-5.19.5.2-004"]
structure OverloadStart where
  snssais : List Nat := []
  percentage : Option (Fin 101) := none
  deriving DecidableEq, Repr

def OverloadStart.restricts (o : OverloadStart) (snssai roll : Nat) (emergencyOrMps : Bool) :
    Bool :=
  !emergencyOrMps && (o.snssais.isEmpty || o.snssais.contains snssai) &&
    o.percentage.all (fun p => roll % 100 < p.val)

theorem emergency_not_restricted (o : OverloadStart) (s r : Nat) : o.restricts s r true = false := by
  simp [OverloadStart.restricts]

/-- Signalling load is spread evenly over PLMN and AMF set. -/
@[req "REQ-23501-5.19.5.2-002"]
def evenShare (total members : Nat) : Nat := (total + members - 1) / members

/-- SMF overload control, triggered for instance by a UPF restart or partial
failure, may restrict AMF load if the AMF allows it. -/
@[req "REQ-23501-5.19.6-001" "REQ-23501-5.19.6-002" "REQ-23501-5.19.6-003"]
def smfRestrictsAmf (smfOverloaded amfConfigured : Bool) : Bool := smfOverloaded && amfConfigured

/-! ## Clause 5.19.7.1 and 5.19.7.2: NAS MM congestion control -/

/-- The scope of a congestion control. -/
@[req "REQ-23501-5.19.7.1-001"]
inductive Scope where
  | all
  | dnn (d : Nat)
  | snssai (s : Nat)
  | dnnSnssai (d s : Nat)
  | group (g : Nat)
  deriving DecidableEq, Repr

/-- Back-off values are chosen spread out so deferred requests do not
synchronize. -/
@[req "REQ-23501-5.19.7.1-002" "REQ-23501-5.19.7.2-010" "REQ-23501-5.19.7.3-018"
  "REQ-23501-5.19.7.4-019"]
def spreadBackoff (base spread ueIndex : Nat) : Nat := base + ueIndex % (spread + 1)

theorem spreadBackoff_bounds (b s u) : b ≤ spreadBackoff b s u ∧ spreadBackoff b s u ≤ b + s := by
  have := Nat.mod_lt u (Nat.succ_pos s)
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ this) _⟩

/-- Procedures a UE may start under a Mobility Management back-off timer. -/
inductive MmRequest where
  | deregistration
  | emergency
  | highPriority
  | unavailabilityInfo
  | mtService
  | other
  deriving DecidableEq, Repr

@[req "REQ-23501-5.19.7.1-003" "REQ-23501-5.19.7.2-003" "REQ-23501-5.19.7.1-004"]
def allowedUnderBackoff : MmRequest → Bool
  | .other => false
  | _ => true

theorem emergency_always_allowed : allowedUnderBackoff .emergency = true := rfl

/-- A Mobility Management back-off timer: started by the AMF with a rejection,
stopped by paging, a NAS notification or a DL NAS Transport. -/
structure MmBackoff where
  until_ : Option Nat := none
  deriving DecidableEq, Repr

inductive MmEvent where
  | rejected (value : Nat)
  | paged
  | dlNasTransport
  | expiry
  deriving DecidableEq, Repr

/-- The action after an event: paging restarts a Service Request or
registration update. -/
@[req "REQ-23501-5.19.7.2-001" "REQ-23501-5.19.7.2-002" "REQ-23501-5.19.7.2-004"
  "REQ-23501-5.19.7.2-015"]
def mmStep (now : Nat) (b : MmBackoff) : MmEvent → MmBackoff × Option String
  | .rejected v => (⟨some (now + v)⟩, none)
  | .paged => (⟨none⟩, if b.until_.isSome then some "service-request" else none)
  | .dlNasTransport => (⟨none⟩, none)
  | .expiry => (⟨none⟩, none)

theorem paged_stops (n b) : (mmStep n b .paged).1.until_ = none := rfl

/-- Over non-3GPP access an idle UE sends the Service Request when it is
connected again. -/
@[req "REQ-23501-5.19.7.2-005"]
def deferredServiceRequest (stopped idle connectedAgain : Bool) : Bool :=
  stopped && idle && connectedAgain

/-- Exempted messages are not rejected by the AMF and are marked for the SMF,
which rejects those not really exempt. -/
@[req "REQ-23501-5.19.7.2-006" "REQ-23501-5.19.7.2-007" "REQ-23501-5.19.7.3-015"
  "REQ-23501-5.19.7.4-016"]
def amfForwards (congested exempted : Bool) : Option Bool :=
  if congested && !exempted then none else some exempted

@[req "REQ-23501-5.19.7.3-016" "REQ-23501-5.19.7.4-017"]
def smfAccepts (markedExempt dataOffReport : Bool) : Bool := !markedExempt || dataOffReport

theorem exempted_forwarded (c) : amfForwards c true = some true := by
  cases c <;> rfl

/-- The timer changes neither cell, RAT, access type nor PLMN selection. -/
@[req "REQ-23501-5.19.7.2-008" "REQ-23501-5.19.7.2-009"]
def triggersReselection : Bool := false

/-- The AMF may pick values from analytics or communication patterns. -/
@[req "REQ-23501-5.19.7.2-011" "REQ-23501-5.19.7.2-012"]
def backoffValue (analytics scheduled : Option Nat) (default : Nat) : Nat :=
  match scheduled with
  | some s => min s (analytics.getD default)
  | none => analytics.getD default

theorem backoffValue_within_schedule (a s d) : backoffValue a (some s) d ≤ s := Nat.min_le_left _ _

/-- Which requests the AMF rejects with a back-off time: not registration updates
of connected UEs or those reporting unavailability; service requests and UL NAS
transfers even when connected; idle mobility updates may be rejected. -/
@[req "REQ-23501-5.19.7.2-013" "REQ-23501-5.19.7.2-014" "REQ-23501-5.19.7.2-016"]
def mayReject (mobilityUpdate connected unavailability : Bool) : Bool :=
  !(mobilityUpdate && (connected || unavailability))

/-- When the back-off exceeds the reachability timers, the AMF extends them. -/
@[req "REQ-23501-5.19.7.2-017"]
def adjustedImplicitDeregistration (backoff periodic implicit : Nat) : Nat :=
  if periodic + implicit < backoff then backoff - periodic + 1 else implicit

theorem no_implicit_dereg_during_backoff (b p i) :
    b ≤ p + adjustedImplicitDeregistration b p i := by
  unfold adjustedImplicitDeregistration
  split <;> omega

/-! ## Clauses 5.19.7.3 and 5.19.7.4: DNN and S-NSSAI based control -/

/-- The DNN and S-NSSAI timers of a UE, keyed by scope. -/
structure SmBackoff where
  scope : Scope
  /-- Indication of HPLMN congestion: applies in every PLMN. -/
  hplmn : Bool := false
  plmn : Nat
  until_ : Nat
  deriving DecidableEq, Repr

/-- Both ends support DNN based control; the SMF rejects establishment and
modification (except Data Off reporting) and may release with a back-off
timer, never with "reactivation requested". -/
@[req "REQ-23501-5.19.7.3-001" "REQ-23501-5.19.7.3-002" "REQ-23501-5.19.7.3-003"
  "REQ-23501-5.19.7.3-004"]
def smReject (congested dataOffReport : Bool) : Bool := congested && !dataOffReport

/-- Whether a timer blocks a request for a DNN and slice in a PLMN. -/
@[req "REQ-23501-5.19.7.3-006" "REQ-23501-5.19.7.3-007" "REQ-23501-5.19.7.4-007"
  "REQ-23501-5.19.7.4-008"]
def SmBackoff.blocks (b : SmBackoff) (dnn snssai plmn now : Nat) : Bool :=
  decide (now < b.until_) && (b.hplmn || b.plmn == plmn) &&
  match b.scope with
  | .dnn d => d == dnn
  | .snssai s => s == snssai
  | .dnnSnssai d s => d == dnn && s == snssai
  | .all => true
  | .group _ => false

/-- A UE keeps one timer per DNN, per S-NSSAI and per combination. -/
@[req "REQ-23501-5.19.7.3-017" "REQ-23501-5.19.7.4-015"]
def setTimer (ts : List SmBackoff) (t : SmBackoff) : List SmBackoff :=
  t :: ts.filter (fun x => x.scope != t.scope || x.plmn != t.plmn)

def smAllowed (ts : List SmBackoff) (dnn snssai plmn now : Nat) : Bool :=
  !ts.any (·.blocks dnn snssai plmn now)

theorem other_dnn_allowed (d d' s p n u) (h : d' ≠ d) :
    smAllowed [⟨.dnn d, false, p, u⟩] d' s p n = true := by
  simp [smAllowed, SmBackoff.blocks, Ne.symm h]

theorem hplmn_backoff_follows (s n p p' u dnn) (h : n < u) :
    smAllowed [⟨.snssai s, true, p, u⟩] dnn s p' n = false := by
  simp [smAllowed, SmBackoff.blocks, h]

theorem local_backoff_stays (s n p p' u dnn) (h : p ≠ p') :
    smAllowed [⟨.snssai s, false, p, u⟩] dnn s p' n = true := by
  simp [smAllowed, SmBackoff.blocks, h]

/-- The S-NSSAI timer applies to the receiving PLMN, or everywhere with the HPLMN
congestion indication, and only in 5GS. -/
@[req "REQ-23501-5.19.7.4-001" "REQ-23501-5.19.7.4-002" "REQ-23501-5.19.7.4-003"
  "REQ-23501-5.19.7.4-018"]
def appliesInEps (_b : SmBackoff) : Bool := false

/-- A DNN timer carries over to the APN in EPS; other APNs stay usable. -/
@[req "REQ-23501-5.19.7.3-008" "REQ-23501-5.19.7.3-009"]
def apnBlockedInEps (b : SmBackoff) (apn now : Nat) : Bool :=
  match b.scope with
  | .dnn d => d == apn && decide (now < b.until_)
  | _ => false

/-- A timer without DNN or slice still lets requests for specific ones. -/
@[req "REQ-23501-5.19.7.3-010" "REQ-23501-5.19.7.4-012" "REQ-23501-5.19.7.4-013"]
def allowedUnderGeneralTimer (specificDnn specificSnssai : Bool) : Bool :=
  specificDnn || specificSnssai

/-- Mobility and access changes keep the timer; a network SM message stops it
(a release command with a new value restarts it); releasing the session does
not. -/
inductive SmEvent where
  | mobilityOrAccessChange
  | networkMessage
  | releaseCommand (newValue : Option Nat)
  | sessionReleased
  deriving DecidableEq, Repr

@[req "REQ-23501-5.19.7.3-011" "REQ-23501-5.19.7.3-012" "REQ-23501-5.19.7.3-013"
  "REQ-23501-5.19.7.3-014"]
def smStep (now : Nat) (t : SmBackoff) : SmEvent → Option SmBackoff
  | .mobilityOrAccessChange => some t
  | .networkMessage => none
  | .releaseCommand v => v.map fun x => { t with until_ := now + x }
  | .sessionReleased => some t

@[req "REQ-23501-5.19.7.4-009" "REQ-23501-5.19.7.4-010" "REQ-23501-5.19.7.4-011"
  "REQ-23501-5.19.7.4-014"]
theorem mobility_and_release_keep (n t) :
    smStep n t .mobilityOrAccessChange = some t ∧ smStep n t .sessionReleased = some t := ⟨rfl, rfl⟩

/-- SMF releases sessions of a congested slice with a back-off time, for the
slice or the slice and DNN; analytics may set it; the AMF can instead return a
NAS Transport Error with a back-off timer. -/
@[req "REQ-23501-5.19.7.4-004" "REQ-23501-5.19.7.4-005" "REQ-23501-5.19.7.4-006"
  "REQ-23501-5.19.7.3-005"]
def releaseTimer (snssai : Nat) (dnn : Option Nat) (value : Nat) : Scope × Nat :=
  (match dnn with
    | some d => .dnnSnssai d snssai
    | none => .snssai snssai, value)

/-- Group based control for an Internal-Group Identifier. -/
@[req "REQ-23501-5.19.7.5-001"]
def groupBlocked (groups congested : List Nat) : Bool := groups.any congested.contains

/-! ## Clause 5.19.7.6: Control Plane data back-off -/

/-- The per UE Control Plane data timer. -/
structure CpBackoff where
  until_ : Option Nat := none
  deriving DecidableEq, Repr

def CpBackoff.running (b : CpBackoff) (now : Nat) : Bool := b.until_.any (now < ·)

/-- While running, no Control Plane data is sent or processed except exception
reports and paging responses. -/
@[req "REQ-23501-5.19.7.6-001" "REQ-23501-5.19.7.6-002" "REQ-23501-5.19.7.6-003"
  "REQ-23501-5.19.7.6-004"]
def mayProcess (b : CpBackoff) (now : Nat) (exceptionReport pagingResponse : Bool) : Bool :=
  !b.running now || exceptionReport || pagingResponse

@[req "REQ-23501-5.19.7.6-005" "REQ-23501-5.19.7.6-006"]
theorem exception_and_paging (b n p) : mayProcess b n true p = true ∧ mayProcess b n p true = true := by
  simp [mayProcess]

/-- Accepting a paging response without the timer stops it at both ends. -/
@[req "REQ-23501-5.19.7.6-007" "REQ-23501-5.19.7.6-008"]
def onServiceAccept (_b : CpBackoff) (timer : Option Nat) (now : Nat) : CpBackoff :=
  match timer with
  | some v => ⟨some (now + v)⟩
  | none => ⟨none⟩

theorem accept_without_timer_stops (b n) : onServiceAccept b none n = ⟨none⟩ := rfl

/-- With uplink data and a back-off: with Release Assistance Information process
and accept; otherwise reject, or move to user plane when possible. -/
inductive CpDecision where
  | processAndAccept
  | reject
  | establishN3
  deriving DecidableEq, Repr

@[req "REQ-23501-5.19.7.6-009" "REQ-23501-5.19.7.6-010" "REQ-23501-5.19.7.6-012"
  "REQ-23501-5.19.7.6-015"]
def decideCp (releaseAssistance cpOnly ueSupportsN3 : Bool) : CpDecision :=
  if releaseAssistance then .processAndAccept
  else if !cpOnly && ueSupportsN3 then .establishN3 else .reject

theorem cpOnly_never_moved (u) : decideCp false true u ≠ .establishN3 := by
  cases u <;> decide

/-- The UE reads accept as delivery and reject as failure, starting the timer in
both; the choice may consider whether the session is Control Plane only, and
establishing N3 may also return the timer. -/
@[req "REQ-23501-5.19.7.6-011" "REQ-23501-5.19.7.6-013" "REQ-23501-5.19.7.6-014"
  "REQ-23501-5.19.7.6-016"]
def delivered : CpDecision → Bool
  | .reject => false
  | _ => true

end FiveGLean.TS23501.Operations
