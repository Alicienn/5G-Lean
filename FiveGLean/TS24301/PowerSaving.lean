/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PeriodicTimers

/-!
# TS 24.301 clauses 5.3.11 to 5.3.14 and 5.3.21: power saving features

Computable model of PSM, extended DRX, dedicated core network rejects and the WUS assistance
negotiation. Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Saving

open FiveGLean.Spec

/-- The two procedures during which the features are requested. -/
inductive ProcKind where
  | attach
  | tau
  deriving DecidableEq, Repr

/-- The procedure during which a feature would be requested, with the circumstances that the
exclusions depend on. -/
structure Request where
  procedure : ProcKind
  /-- Attach type "EPS emergency attach": attach for emergency bearer services. -/
  emergencyAttachType : Bool := false
  initiatesEmergencyPdn : Bool := false
  hasEmergencyPdn : Bool := false
  attachedForEmergency : Bool := false
  rlos : Bool := false
  deriving DecidableEq, Repr

/-! ## PSM -/

/-- PSM is not requested in an attach for emergency bearer services, or in an attach of another
type that initiates an emergency PDN connection. -/
@[req "REQ-24301-5.3.11-002", req "REQ-24301-5.3.11-003"]
def psmForbiddenInAttach (r : Request) : Bool :=
  r.procedure == .attach && (r.emergencyAttachType || r.initiatesEmergencyPdn)

/-- PSM is not requested in an update that initiates an emergency PDN connection, or while one is
established. -/
@[req "REQ-24301-5.3.11-004", req "REQ-24301-5.3.11-005"]
def psmForbiddenInTau (r : Request) : Bool :=
  r.procedure == .tau && (r.initiatesEmergencyPdn || r.hasEmergencyPdn)

/-- The full list of procedures without PSM request. -/
@[req "REQ-24301-5.3.11-001", req "REQ-24301-5.3.11-006"]
def mayRequestPsm (r : Request) : Bool :=
  !(psmForbiddenInAttach r || psmForbiddenInTau r || (r.procedure == .attach && r.rlos))

/-- The T3324 value IE of the last attach or tracking area updating procedure. -/
inductive T3324 where
  | deactivated
  | seconds (n : Nat)
  deriving DecidableEq, Repr

/-- PSM is used only after a T3324 value other than "deactivated" was received. -/
@[req "REQ-24301-5.3.11-007"]
def mayUsePsm : Option T3324 → Bool
  | some (.seconds _) => true
  | _ => false

/-- The facts that govern activation. -/
structure PsmUe where
  t3324 : Option T3324
  emergencyAttached : Bool
  emergencyPdn : Bool
  idle : Bool
  normalService : Bool
  rlos : Bool
  deriving DecidableEq, Repr

/-- PSM is not activated with emergency bearer services or with RLOS. -/
@[req "REQ-24301-5.3.11-017", req "REQ-24301-5.3.11-018"]
def activationForbidden (u : PsmUe) : Bool := u.emergencyAttached || u.emergencyPdn || u.rlos

/-- At the expiry of T3324, or with a value of zero, the UE may activate PSM in EMM-IDLE mode
and NORMAL-SERVICE. -/
@[req "REQ-24301-5.3.11-012"]
def mayActivate (u : PsmUe) (t3324Expired : Bool) : Bool :=
  mayUsePsm u.t3324 && (t3324Expired || u.t3324 == some (.seconds 0)) &&
    !activationForbidden u && u.idle && u.normalService

/-- What activating PSM does. -/
structure Activation where
  asLayerDeactivated : Bool
  psmActive : Bool
  enteredNoCellAvailable : Bool
  deriving DecidableEq, Repr

/-- Where activation is allowed, the UE may deactivate the AS layer and activate PSM by entering
EMM-REGISTERED.NO-CELL-AVAILABLE; `takesOption` is its choice. -/
@[req "REQ-24301-5.3.11-008"]
def activatePsm (u : PsmUe) (t3324Expired takesOption : Bool) : Option Activation :=
  if mayActivate u t3324Expired && takesOption then
    some { asLayerDeactivated := true, psmActive := true, enteredNoCellAvailable := true }
  else none

/-- Activation needs every one of the conditions of the list. -/
@[req "REQ-24301-5.3.11-009", req "REQ-24301-5.3.11-010", req "REQ-24301-5.3.11-011",
  req "REQ-24301-5.3.11-013"]
theorem activation_conditions (u : PsmUe) (expired : Bool) (h : mayActivate u expired = true) :
    u.emergencyAttached = false ∧ u.emergencyPdn = false ∧ u.idle = true ∧ u.rlos = false := by
  simp only [mayActivate, activationForbidden, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h
  exact ⟨h.1.1.2.1.1, h.1.1.2.1.2, h.1.2, h.1.1.2.2⟩

/-- Conditions a, b, c and e hold, but T3324 expired outside NORMAL-SERVICE: the UE may
activate PSM when it returns there. -/
@[req "REQ-24301-5.3.11-014"]
def mayActivateOnReturn (u : PsmUe) (expiredOutsideNormalService returns : Bool) : Bool :=
  mayUsePsm u.t3324 && expiredOutsideNormalService && returns && !activationForbidden u && u.idle

/-- After the expiry, an "Extended wait time" from the lower layers also allows activation. -/
@[req "REQ-24301-5.3.11-015"]
def mayActivateOnExtendedWait (u : PsmUe) (expired extendedWaitTime : Bool) : Bool :=
  mayUsePsm u.t3324 && expired && extendedWaitTime && !activationForbidden u

/-- Attempt counters of the UE. -/
structure Counters where
  attach : Nat
  tau : Nat
  service : Nat
  deriving DecidableEq, Repr

/-- Activation of PSM resets the three attempt counters. -/
@[req "REQ-24301-5.3.11-016"]
def onActivation (c : Counters) : Counters := { c with attach := 0, tau := 0, service := 0 }

/-- PSM and the AS layer of a UE. -/
structure PsmState where
  psm : Bool
  asActive : Bool
  deriving DecidableEq, Repr

/-- At any time the UE may stay or leave PSM and activate the AS layer. -/
@[req "REQ-24301-5.3.11-019"]
def deactivationChoices (s : PsmState) : List PsmState :=
  if s.psm then [s, ⟨false, true⟩] else [s]

/-- EMM procedures can be initiated once PSM is deactivated. -/
def mayInitiateEmm (s : PsmState) : Bool := !s.psm && s.asActive

/-- After deactivating PSM the UE may initiate EMM procedures. -/
@[req "REQ-24301-5.3.11-020"]
theorem emm_after_deactivation (s : PsmState) (hs : s.psm = true) :
    ∀ t ∈ deactivationChoices s, t.psm = false → mayInitiateEmm t = true := by
  intro t ht hp
  simp [deactivationChoices, hs] at ht
  rcases ht with rfl | rfl
  · simp [hs] at hp
  · rfl

/-! ## Extended DRX -/

/-- eDRX is not requested in an emergency attach, in an update of a UE attached for emergency
bearer services, or in an attach for RLOS. -/
@[req "REQ-24301-5.3.12-002", req "REQ-24301-5.3.12-003", req "REQ-24301-5.3.12-004",
  req "REQ-24301-5.3.12-005"]
def mayRequestEdrx (r : Request) : Bool :=
  !((r.procedure == .attach && (r.emergencyAttachType || r.rlos)) ||
    (r.procedure == .tau && r.attachedForEmergency))

/-- Whether the extended DRX parameters IE may be included. -/
def mayIncludeExtendedDrxParameters (r : Request) : Bool := mayRequestEdrx r

/-- The extended DRX parameters IE of an attach or update request: a UE that wants eDRX, and may
ask for it in this procedure, includes it. -/
@[req "REQ-24301-5.3.12-001"]
def extendedDrxIe (r : Request) (wantsEdrx : Bool) (parameters : Nat) : Option Nat :=
  if wantsEdrx && mayIncludeExtendedDrxParameters r then some parameters else none

/-- The eDRX parameters that the negotiation yields: those the network grants to a UE that asked
for them, if it accepts. -/
def negotiatedEdrx (r : Request) (wantsEdrx : Bool) (requested : Nat) (networkAccepts : Bool)
    (granted : Nat) : Option Nat :=
  if (extendedDrxIe r wantsEdrx requested).isSome && networkAccepts then some granted else none

/-- An update of a UE with an emergency PDN connection may still negotiate eDRX: the UE asks and
the network may grant. -/
@[req "REQ-24301-5.3.12-006"]
theorem negotiates_with_emergency_pdn (r : Request) (requested granted : Nat)
    (ht : r.procedure = .tau) (_hp : r.hasEmergencyPdn = true)
    (ha : r.attachedForEmergency = false) :
    negotiatedEdrx r true requested true granted = some granted := by
  simp [negotiatedEdrx, extendedDrxIe, mayIncludeExtendedDrxParameters, mayRequestEdrx, ht, ha]

/-- An update of a UE with an emergency PDN connection may still include the request. -/
theorem edrx_with_emergency_pdn (r : Request) (ht : r.procedure = .tau)
    (_hp : r.hasEmergencyPdn = true) (ha : r.attachedForEmergency = false) :
    mayIncludeExtendedDrxParameters r = true := by
  simp [mayIncludeExtendedDrxParameters, mayRequestEdrx, ht, ha]

/-- The eDRX state of one side. -/
structure Drx where
  /-- The extended DRX parameters IE was in the last attach or tracking area updating. -/
  provided : Bool
  emergencyPdn : Bool
  /-- Set by a local release of the emergency PDN connection. -/
  held : Bool
  deriving DecidableEq, Repr

/-- eDRX is used only when provided and with no emergency PDN connection. -/
@[req "REQ-24301-5.3.12-007"]
def usesEdrx (s : Drx) : Bool := s.provided && !s.emergencyPdn && !s.held

/-- What changes the eDRX state. -/
inductive DrxEvent where
  | emergencyPdnDisconnected
  | emergencyBearerDeactivated
  | emergencyPdnLocallyReleased
  | tauWithBearerSynchronisation (edrxParameters : Bool)
  | serviceRequestCompleted
  deriving DecidableEq, Repr

/-- After a local release eDRX is held until new parameters arrive in an update with bearer
synchronisation or a service request succeeds. -/
@[req "REQ-24301-5.3.12-010"]
def onDrxEvent (s : Drx) : DrxEvent → Drx
  | .emergencyPdnDisconnected | .emergencyBearerDeactivated => { s with emergencyPdn := false }
  | .emergencyPdnLocallyReleased => { s with emergencyPdn := false, held := true }
  | .tauWithBearerSynchronisation r => { s with provided := r, held := false }
  | .serviceRequestCompleted => { s with held := false }

/-- After the emergency PDN connection is disconnected or its bearer deactivated, the UE and the
network resume eDRX when it had been provided. -/
@[req "REQ-24301-5.3.12-008", req "REQ-24301-5.3.12-009"]
theorem edrx_resumes (s : Drx) (hp : s.provided = true) (hh : s.held = false) :
    usesEdrx (onDrxEvent s .emergencyPdnDisconnected) = true ∧
      usesEdrx (onDrxEvent s .emergencyBearerDeactivated) = true := by
  simp [onDrxEvent, usesEdrx, hp, hh]

/-- Without eDRX the stored UE specific DRX parameter is used by both sides. -/
@[req "REQ-24301-5.3.12-011", req "REQ-24301-5.3.12-012"]
def drxCycle (s : Drx) (stored : Option Nat) (edrx common : Nat) : Nat :=
  if usesEdrx s then edrx else stored.getD common

/-- The two identities a network may page with after assigning a new GUTI. -/
inductive Guti where
  | old
  | new
  deriving DecidableEq, Repr

/-- The cycle per GUTI when the last update gave eDRX parameters and a new GUTI: the stored one
with the old GUTI while it is valid, eDRX with the new one. -/
@[req "REQ-24301-5.3.12-013"]
def cycleWithGuti (edrxAndNewGuti oldGutiStillValid : Bool) (g : Guti) (stored : Option Nat)
    (edrx common : Nat) : Option Nat :=
  if !edrxAndNewGuti then none
  else match g with
    | .new => some edrx
    | .old => if oldGutiStillValid then some (stored.getD common) else none

/-! ## PSM together with eDRX, and dedicated core networks -/

/-- With both accepted, the eDRX cycle should fit several paging occasions into the active
time. -/
@[req "REQ-24301-5.3.13-001"]
def acceptableEdrxCycle (psmAccepted edrxAccepted : Bool) (activeSeconds cycleSeconds : Nat) :
    Bool :=
  !(psmAccepted && edrxAccepted) || 2 * cycleSeconds ≤ activeSeconds

/-- The network may reject a request due to dedicated core network. -/
@[req "REQ-24301-5.3.14-001"]
def mayRejectForDcn (dedicatedCoreNetwork : Bool) (r : Periodic.MmRequest) : Bool :=
  dedicatedCoreNetwork && !Periodic.shouldNotReject r

/-- Such a reject follows the general congestion control: the exempt requests are spared, the
network may include a back-off value (`includes`), and the values are spread. -/
@[req "REQ-24301-5.3.14-002"]
def dcnRejectBackoff (r : Periodic.MmRequest) (includes : Bool) (base spread ueIndex : Nat) :
    Option Nat :=
  if mayRejectForDcn true r && includes then some (Periodic.spreadValue base spread ueIndex)
  else none

/-! ## WUS assistance -/

/-- The paging probability is not included in an attach for, or initiating, emergency bearer
services. -/
@[req "REQ-24301-5.3.21-003", req "REQ-24301-5.3.21-004"]
def wusForbiddenInAttach (r : Request) : Bool :=
  r.procedure == .attach && (r.emergencyAttachType || r.initiatesEmergencyPdn)

/-- Nor in an update that initiates an emergency PDN connection or while one is established. -/
@[req "REQ-24301-5.3.21-005", req "REQ-24301-5.3.21-006"]
def wusForbiddenInTau (r : Request) : Bool :=
  r.procedure == .tau && (r.initiatesEmergencyPdn || r.hasEmergencyPdn)

/-- A supporting UE may include it in the Requested WUS assistance information IE otherwise. -/
@[req "REQ-24301-5.3.21-001", req "REQ-24301-5.3.21-002"]
def mayIncludeWus (supports : Bool) (r : Request) : Bool :=
  supports && !(wusForbiddenInAttach r || wusForbiddenInTau r)

/-- Negotiation of the paging probability while not attached for emergency bearer services. -/
@[req "REQ-24301-5.3.21-007"]
def mayNegotiateWus (_procedure : ProcKind) (attachedForEmergency : Bool) : Bool :=
  !attachedForEmergency

/-- The WUS assistance state of one side. -/
structure Wus where
  /-- A Negotiated WUS assistance information IE was in the last attach or update. -/
  negotiated : Bool
  suspended : Bool := false
  locallyReleased : Bool := false
  deriving DecidableEq, Repr

/-- The assistance information is used only when negotiated. -/
@[req "REQ-24301-5.3.21-009"]
def usesWus (w : Wus) : Bool := w.negotiated && !w.suspended

/-- What changes the WUS state. -/
inductive WusEvent where
  | emergencyPdnEstablished
  | emergencyPdnDisconnected
  | emergencyBearerDeactivated
  | emergencyPdnLocallyReleased
  | tauWithBearerSynchronisation (wusInformation : Bool)
  | serviceRequestCompleted
  deriving DecidableEq, Repr

/-- An emergency PDN connection established after the negotiation suspends the use until it ends;
after a local release it ends with WUS information in a synchronising update or a successful
service request. -/
@[req "REQ-24301-5.3.21-012", req "REQ-24301-5.3.21-013", req "REQ-24301-5.3.21-014"]
def onWusEvent (w : Wus) : WusEvent → Wus
  | .emergencyPdnEstablished => { w with suspended := w.negotiated }
  | .emergencyPdnDisconnected | .emergencyBearerDeactivated =>
    { w with suspended := false, locallyReleased := false }
  | .emergencyPdnLocallyReleased => { w with locallyReleased := true }
  | .tauWithBearerSynchronisation info =>
    if w.locallyReleased && info then
      { negotiated := true, suspended := false, locallyReleased := false }
    else w
  | .serviceRequestCompleted =>
    if w.locallyReleased then { w with suspended := false, locallyReleased := false } else w

end FiveGLean.TS24301.Saving
