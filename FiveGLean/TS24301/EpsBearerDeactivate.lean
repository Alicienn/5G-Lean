/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 6.4.4: EPS bearer context deactivation

Computable model of the triggers (6.4.4.1), the initiation by the MME (6.4.4.2), the handling in
the UE with timer T3396 (6.4.4.3), the last PDN connection (6.4.4.4), the abnormal cases
(6.4.4.5) and the local deactivation (6.4.4.6). Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Deact

open FiveGLean.Spec

/-- An EPS bearer context. -/
structure Bearer where
  ebi : Nat
  /-- Identity of the PDN connection: the EPS bearer identity of its default bearer. -/
  pdn : Nat
  emergency : Bool := false
  gbr : Bool := false
  userPlane : Bool := true
  deriving DecidableEq, Repr

/-- Whether the bearer is the default one of its connection. -/
def Bearer.isDefault (b : Bearer) : Bool := b.ebi == b.pdn

/-! ## 6.4.4.1 Triggers -/

/-- Who asked for the deactivation. -/
inductive Trigger where
  | network
  | bearerResourceModification
  | pdnDisconnect
  deriving DecidableEq, Repr

/-- The network starts the procedure, possibly for a UE requested procedure. -/
def startedByNetwork (_ : Trigger) : Bool := true

/-- The bearers not allocated for emergency services; the emergency ones are not deactivated. -/
@[req "REQ-24301-6.4.4.1-003"]
def nonEmergencyBearers (bearers : List Bearer) : List Bearer := bearers.filter (!·.emergency)

/-- A UE receiving emergency services in a CSG cell whose subscription expired or was removed has
all its non-emergency bearers deactivated. -/
@[req "REQ-24301-6.4.4.1-002"]
def deactivatedAtCsgExpiry (emergencyFromCsgCell subscriptionEnded : Bool) (bearers : List Bearer) :
    List Bearer :=
  if emergencyFromCsgCell && subscriptionEnded then nonEmergencyBearers bearers else []

/-- At a detach requested by the HSS for a UE with emergency bearers, the bearers that get a
DEACTIVATE EPS BEARER CONTEXT REQUEST are the others. -/
@[req "REQ-24301-6.4.4.1-004"]
def deactivatedAtHssDetach (hssRequestsDetach : Bool) (bearers : List Bearer) : List Bearer :=
  if hssRequestsDetach && bearers.any (·.emergency) then nonEmergencyBearers bearers else []

/-! ## 6.4.4.2 Initiation by the MME -/

/-- The DEACTIVATE EPS BEARER CONTEXT REQUEST. -/
structure Request where
  ebi : Nat
  pti : Option Nat
  wlanOffload : Option Nat
  cause : Nat := 36
  t3396 : Option Nat := none
  deriving DecidableEq, Repr

/-- State of the MME side. -/
inductive MmeState where
  | inactivePending
  | inactive
  deriving DecidableEq, Repr

/-- The MME side of the procedure. -/
structure Mme where
  state : MmeState
  t3495 : Bool
  expiries : Nat := 0
  deriving DecidableEq, Repr

/-- With a connection the MME sends the request, starts T3495 and waits; a UE requested
procedure gives the PTI. -/
@[req "REQ-24301-6.4.4.2-001", req "REQ-24301-6.4.4.2-002"]
def initiate (connectionExists : Bool) (ebi : Nat) (uePti : Option Nat) :
    Option (Request × Mme) :=
  if connectionExists then some (⟨ebi, uePti, none, 36, none⟩, ⟨.inactivePending, true, 0⟩)
  else none

/-- Without a NAS signalling connection the MME deactivates the context locally. -/
@[req "REQ-24301-6.4.4.2-005"]
def withoutConnection (connectionExists : Bool) (m : Mme) : Mme :=
  if connectionExists then m else { m with state := .inactive, t3495 := false }

/-- To disconnect a PDN the request names its default bearer. -/
@[req "REQ-24301-6.4.4.2-003"]
def disconnectRequest (b : Bearer) : Request := ⟨b.pdn, none, none, 36, none⟩

/-- The WLAN offload indication of a DEACTIVATE EPS BEARER CONTEXT REQUEST: the one the MME
includes and the one the UE uses. -/
structure Offload where
  included : Option Nat
  usedByUe : Option Nat
  deriving DecidableEq, Repr

/-- When the request disconnects the PDN, the MME includes no indication and the UE ignores a
received one. -/
@[req "REQ-24301-6.4.4.2-004"]
def wlanOffload (disconnectsPdn : Bool) (wanted received : Option Nat) : Offload :=
  if disconnectsPdn then ⟨none, none⟩ else ⟨wanted, received⟩

/-! ## 6.4.4.3 Handling in the UE -/

/-- The bearers left after deactivating the identified one; a default bearer takes the whole
connection. -/
@[req "REQ-24301-6.4.4.3-001", req "REQ-24301-6.4.4.3-003"]
def remaining (bearers : List Bearer) (ebi : Nat) : List Bearer :=
  if bearers.any (fun b => b.ebi == ebi && b.isDefault) then
    bearers.filter (fun b => b.pdn != ebi)
  else bearers.filter (fun b => b.ebi != ebi)

/-- The answer of the UE: an ACCEPT, after which the context is inactive. -/
structure Accept where
  ebi : Nat
  inactive : Bool
  deriving DecidableEq, Repr

/-- The UE deactivates and then accepts, for one or all bearers. -/
@[req "REQ-24301-6.4.4.3-002", req "REQ-24301-6.4.4.3-004", req "REQ-24301-6.4.4.3-005"]
def answer (ebi : Nat) : Accept := ⟨ebi, true⟩

/-- A UE left with the emergency connection alone is attached for emergency services only. -/
@[req "REQ-24301-6.4.4.3-006"]
def emergencyOnly (bearers : List Bearer) : Bool := !bearers.isEmpty && bearers.all (·.emergency)

/-- Actions for a default bearer deactivated with cause #39. -/
structure Reactivation where
  stopApnTimer : Bool
  stopNoApnTimer : Bool
  reconnectSameApn : Bool
  reconnectWithoutApn : Bool
  reconnectEmergency : Bool
  deriving DecidableEq, Repr

/-- A default bearer deactivated with cause #39: with an APN given by the UE, stop its T3396 and
reconnect; without one, stop the timer without APN and reconnect without APN; for an emergency
connection, leave that timer and re-establish the emergency connection. -/
@[req "REQ-24301-6.4.4.3-007", req "REQ-24301-6.4.4.3-009", req "REQ-24301-6.4.4.3-011",
  req "REQ-24301-6.4.4.3-012"]
def onReactivation (cause : Nat) (defaultBearer apnProvided emergencyPdn : Bool) : Reactivation :=
  if cause = 39 && defaultBearer then
    if emergencyPdn then ⟨false, false, false, false, true⟩
    else if apnProvided then ⟨true, false, true, false, false⟩
    else ⟨false, true, false, true, false⟩
  else ⟨false, false, false, false, false⟩

/-- Dedicated resources the UE had asked for are requested again. -/
@[req "REQ-24301-6.4.4.3-010"]
def resourcesToRequestAgain (ueRequested : List Nat) (released : List Nat) : List Nat :=
  ueRequested.filter (released.contains ·)

/-- A PTI other than "no PTI" and "reserved" releases its traffic flow aggregate. -/
@[req "REQ-24301-6.4.4.3-013"]
def releasesAggregate (pti : Nat) : Option Nat :=
  if pti = 0 ∨ pti = 255 then none else some pti

/-! ## 6.4.4.3 Timer T3396 -/

/-- Value of the T3396 IE. -/
inductive Value where
  | running (seconds : Nat)
  | zero
  | deactivated
  deriving DecidableEq, Repr

/-- State of T3396. -/
inductive Timer where
  | stopped
  | started (seconds : Nat)
  | deactivated
  deriving DecidableEq, Repr

/-- The network may include T3396 with cause #26. -/
@[req "REQ-24301-6.4.4.3-014"]
def withT3396 (r : Request) (value : Option Nat) : Request :=
  if r.cause = 26 then { r with t3396 := value } else r

/-- The T3396 state a received value leads to; a running value restarts a running timer. -/
def timerFor : Value → Timer
  | .running s => .started s
  | .deactivated => .deactivated
  | .zero => .stopped

/-- The T3396 instance: of the APN, or the one without APN. -/
inductive Instance where
  | apn
  | noApn
  deriving DecidableEq, Repr

/-- What a received value does: the instance, its new state and whether the UE may send another
PDN CONNECTIVITY REQUEST, BEARER RESOURCE MODIFICATION REQUEST or BEARER RESOURCE ALLOCATION
REQUEST for it. A running value or "deactivated" blocks these requests. -/
structure Action where
  target : Instance
  timer : Timer
  mayRequest : Bool
  deriving DecidableEq, Repr

/-- The handling for the APN of the connection: a running value restarts the timer and blocks
requests until it expires or stops, zero stops it and allows them. -/
@[req "REQ-24301-6.4.4.3-016", req "REQ-24301-6.4.4.3-017", req "REQ-24301-6.4.4.3-024"]
def apnAction (v : Value) : Action := ⟨.apn, timerFor v, v == .zero⟩

/-- The same for the timer without APN, when the UE gave none and the request type was neither
"emergency" nor "handover of emergency bearer services". -/
@[req "REQ-24301-6.4.4.3-018", req "REQ-24301-6.4.4.3-019", req "REQ-24301-6.4.4.3-025"]
def noApnAction (apnProvided emergency : Bool) (v : Value) : Option Action :=
  if !apnProvided && !emergency then some ⟨.noApn, timerFor v, v == .zero⟩ else none

/-- The actions depend on the received value and on the APN. -/
@[req "REQ-24301-6.4.4.3-015"]
def onValue (apnProvided emergency : Bool) (v : Value) : Option Action :=
  if apnProvided then some (apnAction v) else noApnAction apnProvided emergency v

/-- The events that may end a deactivated T3396. -/
inductive Release where
  | switchedOff
  | usimRemoved
  | activateDefaultRequest
  | activateDedicatedRequest
  | modifyRequest
  | deactivateWithReactivation (defaultBearer : Bool)
  deriving DecidableEq, Repr

/-- A deactivated T3396 ends at switch off or USIM removal, and on network requests for the same
APN, or for a connection established without APN when it is the timer without APN. -/
@[req "REQ-24301-6.4.4.3-021", req "REQ-24301-6.4.4.3-022"]
def releasesDeactivated (e : Release) (sameTarget : Bool) : Bool :=
  match e with
  | .switchedOff | .usimRemoved => true
  | .activateDefaultRequest | .activateDedicatedRequest | .modifyRequest => sameTarget
  | .deactivateWithReactivation defaultBearer => defaultBearer && sameTarget

/-- A PLMN or inter-system change leaves T3396 as it is. -/
def afterChange (t : Timer) : Timer := t

/-- Time left after switching on again, with `t1` left at switch off and `t` elapsed. -/
@[req "REQ-24301-6.4.4.3-028", req "REQ-24301-6.4.4.3-029"]
def afterSwitchOn (t1 : Nat) : Option Nat → Option Nat
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

/-- A timer running at switch off, `remaining` then, resumes at switch on with the same USIM. -/
@[req "REQ-24301-6.4.4.3-026"]
def resumeAtSwitchOn (sameUsim : Bool) (remaining elapsed : Option Nat) : Option Nat :=
  match remaining with
  | some t1 => if sameUsim then afterSwitchOn t1 elapsed else none
  | none => none

/-- The requests with low access priority whose rejection started T3396. -/
inductive LowPriorityRejected where
  | pdnConnectivityForApn
  | bearerResourceModificationForApn
  | bearerResourceAllocationForApn
  /-- A PDN CONNECTIVITY REQUEST without APN sent with an ATTACH REQUEST. -/
  | attachPdnConnectivityWithoutApn
  deriving DecidableEq, Repr

/-- A dual priority UE whose restarted timer comes from such a rejection follows 6.5.5. -/
@[req "REQ-24301-6.4.4.3-030", req "REQ-24301-6.4.4.3-031"]
def dualPriorityClause (dualPriority restarted : Bool) (rejected : Option LowPriorityRejected) :
    Option String :=
  if dualPriority && restarted && rejected.isSome then some "6.5.5" else none

/-- Without a T3396 IE the UE deactivates and accepts. -/
@[req "REQ-24301-6.4.4.3-032"]
def acceptWithoutT3396 (t3396 : Option Value) (ebi : Nat) : Option Accept :=
  if t3396.isNone then some (answer ebi) else none

/-- The ACCEPT stops T3495 and the context is inactive at the MME. -/
@[req "REQ-24301-6.4.4.3-033"]
def onAccept (m : Mme) : Mme := { m with state := .inactive, t3495 := false }

/-! ## 6.4.4.4 Last PDN connection -/

/-- What the UE does about the last default bearer. -/
inductive LastAction where
  | detach (thenAttach : Bool)
  | deactivate
  deriving DecidableEq, Repr

/-- For the default bearer of the last PDN connection: without EMM-REGISTERED without PDN
connection the UE detaches and should attach again; with it the UE just deactivates. -/
@[req "REQ-24301-6.4.4.4-001", req "REQ-24301-6.4.4.4-002", req "REQ-24301-6.4.4.4-003"]
def onLastDefault (defaultOfLastConnection emmRegisteredWithoutPdn : Bool) : LastAction :=
  if defaultOfLastConnection && !emmRegisteredWithoutPdn then .detach true else .deactivate

/-! ## 6.4.4.5 Abnormal cases -/

/-- What the MME does on expiry of T3495. -/
inductive Expiry where
  | retransmit
  | abortLocally
  deriving DecidableEq, Repr

/-- Four retransmissions, then a local deactivation. -/
@[req "REQ-24301-6.4.4.5-001", req "REQ-24301-6.4.4.5-002"]
def onExpiry (m : Mme) : Expiry × Mme :=
  if m.expiries < 4 then (.retransmit, { m with t3495 := true, expiries := m.expiries + 1 })
  else (.abortLocally, ⟨.inactive, false, m.expiries + 1⟩)

/-- How the MME continues after a colliding PDN DISCONNECT REQUEST. -/
inductive Collision where
  | proceedBoth
  | proceedDeactivation
  deriving DecidableEq, Repr

/-- A PDN DISCONNECT REQUEST during the deactivation: with a dedicated bearer of the connection to
disconnect both procedures proceed, with a default bearer the deactivation proceeds. -/
@[req "REQ-24301-6.4.4.5-003", req "REQ-24301-6.4.4.5-004"]
def onPdnDisconnect (indicatedIsDefault indicatedOfDisconnectedPdn : Bool) : Option Collision :=
  if indicatedIsDefault then some .proceedDeactivation
  else if indicatedOfDisconnectedPdn then some .proceedBoth else none

/-! ## 6.4.4.6 Local deactivation -/

/-- Lower layer indication: keep the bearers with a user plane bearer, and drop a whole
connection when its default one has none. -/
@[req "REQ-24301-6.4.4.6-001", req "REQ-24301-6.4.4.6-002", req "REQ-24301-6.4.4.6-009"]
def localDeactivate (bearers : List Bearer) : List Bearer :=
  bearers.filter fun b =>
    b.userPlane && bearers.all fun d => !(d.pdn == b.pdn && d.isDefault && !d.userPlane)

/-- State after the last connection is gone. -/
inductive Registration where
  | localDetach
  | registered
  | emergencyOnly
  deriving DecidableEq, Repr

/-- Without EMM-REGISTERED without PDN connection, losing the last connection detaches the UE
locally, else it stays registered; with only the emergency connection it is attached for
emergency. -/
def afterDeactivation (withoutPdnSupported : Bool) (bearers : List Bearer) : Registration :=
  if bearers.isEmpty then
    if withoutPdnSupported then .registered else .localDetach
  else if bearers.all (·.emergency) then .emergencyOnly
  else .registered

/-- The UE side of this rule. -/
@[req "REQ-24301-6.4.4.6-003", req "REQ-24301-6.4.4.6-005", req "REQ-24301-6.4.4.6-006"]
def ueAfter (withoutPdnSupported : Bool) (bearers : List Bearer) : Registration :=
  afterDeactivation withoutPdnSupported bearers

/-- The MME side of this rule. -/
@[req "REQ-24301-6.4.4.6-010", req "REQ-24301-6.4.4.6-011", req "REQ-24301-6.4.4.6-012"]
def mmeAfter (withoutPdnSupported : Bool) (bearers : List Bearer) : Registration :=
  afterDeactivation withoutPdnSupported bearers

/-- What follows a UE local detach. -/
inductive Next where
  | reselectForCs
  | attach
  deriving DecidableEq, Repr

/-- In a CS fallback service request the UE reselects to continue the CS service. -/
@[req "REQ-24301-6.4.4.6-004"]
def afterLocalDetach (csFallback : Bool) : Next := if csFallback then .reselectForCs else .attach

/-- On a lost S1AP connection the MME deactivates the GBR bearers locally. -/
@[req "REQ-24301-6.4.4.6-007"]
def onS1apLost (bearers : List Bearer) : List Bearer := bearers.filter (!·.gbr)

/-- On a release requested by E-UTRAN the GBR bearers are deactivated or preserved. -/
@[req "REQ-24301-6.4.4.6-008"]
def onS1apRelease (preserveGbr : Bool) (bearers : List Bearer) : List Bearer :=
  if preserveGbr then bearers else onS1apLost bearers

/-! ## Properties -/

/-- Local deactivation never adds a bearer. -/
theorem local_deactivate_subset (bearers : List Bearer) :
    ∀ b ∈ localDeactivate bearers, b ∈ bearers :=
  fun _ h => (List.mem_filter.mp h).1

/-- Deactivating a default bearer removes its whole connection. -/
theorem default_takes_connection (bearers : List Bearer) (ebi : Nat)
    (h : bearers.any (fun b => b.ebi == ebi && b.isDefault) = true) :
    ∀ b ∈ remaining bearers ebi, b.pdn ≠ ebi := by
  intro b hb
  unfold remaining at hb
  rw [ite_eq_left h] at hb
  simpa using (List.mem_filter.mp hb).2

end FiveGLean.TS24301.Deact
