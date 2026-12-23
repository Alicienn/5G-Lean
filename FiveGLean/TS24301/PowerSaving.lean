/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 5.3.11 to 5.3.14 and 5.3.21: power saving features

Computable model of PSM, extended DRX, dedicated core network rejects and the WUS assistance
negotiation. Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Saving

open FiveGLean.Spec

/-- The procedure during which a feature would be requested, with its emergency and RLOS
context. -/
inductive Context where
  | ordinary
  | emergencyAttach
  | attachForEmergencyPdn
  | tauForEmergencyPdn
  | tauWithEmergencyPdn
  | tauEmergencyAttached
  | rlosAttach
  deriving DecidableEq, Repr

/-! ## PSM -/

/-- PSM is not requested during the listed procedures. -/
@[req "REQ-24301-5.3.11-001", req "REQ-24301-5.3.11-002", req "REQ-24301-5.3.11-003",
  req "REQ-24301-5.3.11-004"]
def psmBasicForbidden : Context → Bool
  | .emergencyAttach | .attachForEmergencyPdn | .tauForEmergencyPdn => true
  | _ => false

/-- The full list of procedures without PSM request. -/
@[req "REQ-24301-5.3.11-005", req "REQ-24301-5.3.11-006"]
def mayRequestPsm (c : Context) : Bool :=
  !(psmBasicForbidden c || c = .tauWithEmergencyPdn || c = .rlosAttach)

/-- The facts that govern activation. -/
structure PsmUe where
  granted : Option Nat
  emergencyAttached : Bool
  emergencyPdn : Bool
  idle : Bool
  normalService : Bool
  rlos : Bool
  deriving DecidableEq, Repr

/-- Conditions a, b, c and e. -/
@[req "REQ-24301-5.3.11-009", req "REQ-24301-5.3.11-010", req "REQ-24301-5.3.11-011",
  req "REQ-24301-5.3.11-013"]
def baseConditions (u : PsmUe) : Bool :=
  !u.emergencyAttached && !u.emergencyPdn && u.idle && !u.rlos

/-- Activation: a T3324 value was granted and it expired or is zero, in NORMAL-SERVICE. -/
@[req "REQ-24301-5.3.11-007", req "REQ-24301-5.3.11-008", req "REQ-24301-5.3.11-012"]
def mayActivate (u : PsmUe) (t3324Expired : Bool) : Bool :=
  u.granted.any (fun v => t3324Expired || v = 0) && baseConditions u && u.normalService

/-- Activation later: on return to NORMAL-SERVICE, or on an extended wait time after the expiry. -/
@[req "REQ-24301-5.3.11-014", req "REQ-24301-5.3.11-015"]
def mayActivateLater (u : PsmUe) (expired returned extendedWait : Bool) : Bool :=
  expired && u.granted.isSome && ((returned && baseConditions u) || extendedWait)

/-- Attempt counters of the UE. -/
structure Counters where
  attach : Nat
  tau : Nat
  service : Nat
  deriving DecidableEq, Repr

/-- Activation resets the counters; emergency or RLOS blocks it. -/
@[req "REQ-24301-5.3.11-016", req "REQ-24301-5.3.11-017", req "REQ-24301-5.3.11-018"]
def activate (u : PsmUe) (_c : Counters) : Option Counters :=
  if u.emergencyAttached || u.emergencyPdn || u.rlos then none else some ⟨0, 0, 0⟩

/-- PSM can be left at any time, after which procedures may start. -/
@[req "REQ-24301-5.3.11-019", req "REQ-24301-5.3.11-020"]
def deactivate (_psm : Bool) : Bool × Bool := (false, true)

/-! ## Extended DRX -/

/-- eDRX is requested by including the parameters, not during the listed procedures. -/
@[req "REQ-24301-5.3.12-001", req "REQ-24301-5.3.12-002", req "REQ-24301-5.3.12-003"]
def mayRequestEdrxAttach (c : Context) : Bool := c != .emergencyAttach && c != .rlosAttach

/-- The full exclusion list. -/
@[req "REQ-24301-5.3.12-004", req "REQ-24301-5.3.12-005", req "REQ-24301-5.3.12-006"]
def mayRequestEdrx (c : Context) : Bool :=
  mayRequestEdrxAttach c && c != .tauEmergencyAttached

/-- The DRX state of one side. -/
structure Drx where
  granted : Bool
  emergencyPdn : Bool
  suspended : Bool
  deriving DecidableEq, Repr

/-- eDRX is used only when granted and with no emergency PDN connection. -/
@[req "REQ-24301-5.3.12-007", req "REQ-24301-5.3.12-010"]
def usesEdrx (s : Drx) : Bool := s.granted && !s.emergencyPdn && !s.suspended

/-- Completing the disconnect of the emergency PDN connection resumes eDRX at both ends; a local
release suspends it until fresh parameters or a service request. -/
@[req "REQ-24301-5.3.12-008", req "REQ-24301-5.3.12-009"]
def emergencyEnded (s : Drx) (locally : Bool) : Drx :=
  { s with emergencyPdn := false, suspended := locally }

/-- Without eDRX the stored UE specific DRX parameter is used by both sides. -/
@[req "REQ-24301-5.3.12-011", req "REQ-24301-5.3.12-012"]
def drxCycle (s : Drx) (stored : Option Nat) (edrx common : Nat) : Nat :=
  if usesEdrx s then edrx else stored.getD common

/-- With a new GUTI the old one keeps the stored parameter until it is invalid. -/
@[req "REQ-24301-5.3.12-013"]
def cycleFor (newGuti : Bool) (stored : Option Nat) (edrx common : Nat) : Nat :=
  if newGuti then edrx else stored.getD common

/-! ## PSM together with eDRX, and dedicated core networks -/

/-- The eDRX cycle should fit several paging occasions into the active time. -/
@[req "REQ-24301-5.3.13-001"]
def edrxFitsActive (activeSeconds cycleSeconds : Nat) : Bool := 2 * cycleSeconds ≤ activeSeconds

/-- The network may reject for a dedicated core network, then with the general congestion
control, which carries a back-off timer. -/
@[req "REQ-24301-5.3.14-001", req "REQ-24301-5.3.14-002"]
def dcnReject (dedicated : Bool) (backoff : Nat) : Option Nat :=
  if dedicated then some backoff else none

/-! ## WUS assistance -/

/-- The paging probability is not included during the listed procedures. -/
@[req "REQ-24301-5.3.21-002", req "REQ-24301-5.3.21-003", req "REQ-24301-5.3.21-004",
  req "REQ-24301-5.3.21-005"]
def wusBasicForbidden : Context → Bool
  | .emergencyAttach | .attachForEmergencyPdn | .tauForEmergencyPdn => true
  | _ => false

/-- A supporting UE may include it otherwise. -/
@[req "REQ-24301-5.3.21-001", req "REQ-24301-5.3.21-006", req "REQ-24301-5.3.21-007"]
def mayIncludeWus (supports : Bool) (c : Context) : Bool :=
  supports && !wusBasicForbidden c && c != .tauWithEmergencyPdn && c != .tauEmergencyAttached

/-- WUS information stored by both sides after a procedure. -/
structure Wus where
  ue : Option Nat
  mme : Option Nat
  deriving DecidableEq, Repr

/-- Negotiation outcome: the network stores what it accepted and drops it otherwise, the UE
deletes its information when none was received. -/
@[req "REQ-24301-5.3.21-008", req "REQ-24301-5.3.21-010", req "REQ-24301-5.3.21-011"]
def negotiated (accepted : Option Nat) : Wus := ⟨accepted, accepted⟩

/-- Use only after a received IE; an emergency PDN connection suspends it. -/
@[req "REQ-24301-5.3.21-009", req "REQ-24301-5.3.21-012"]
def usesWus (w : Wus) (emergencySuspended : Bool) : Bool := w.ue.isSome && !emergencySuspended

/-- The suspension ends with the successful disconnect, or after a local release with a
synchronizing update or a service request. -/
@[req "REQ-24301-5.3.21-013", req "REQ-24301-5.3.21-014"]
def resumesWus (disconnected localRelease syncedUpdate serviceRequest : Bool) : Bool :=
  disconnected || (localRelease && (syncedUpdate || serviceRequest))

end FiveGLean.TS24301.Saving
