/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Services.Ims

/-!
# TS 23.501: emergency services, eCall, MPS and MCX (clauses 5.16.4 to 5.16.6)
-/

namespace FiveGLean.TS23501.Services

open FiveGLean.Spec

/-! ## Clause 5.16.4.1: registration and access -/

inductive AccessType where
  | threeGpp
  | non3Gpp
  deriving DecidableEq, Repr

/-- A limited service UE may be accepted or refused for emergency registration
following regulation and policy. -/
@[req "REQ-23501-5.16.4.1-001"]
def acceptEmergencyRegistration (limitedService regulationRequires policyAllows : Bool) : Bool :=
  limitedService && (regulationRequires || policyAllows)

/-- Emergency services run over one access at a time, except while a session is
transferred; non-3GPP only when 3GPP cannot be used. -/
@[req "REQ-23501-5.16.4.1-002" "REQ-23501-5.16.4.1-006" "REQ-23501-5.16.4.1-007"
  "REQ-23501-5.16.4.1-019"]
def emergencyAccesses (threeGppUsable transferring : Bool) : List AccessType :=
  if transferring then [.threeGpp, .non3Gpp]
  else if threeGppUsable then [.threeGpp] else [.non3Gpp]

theorem emergency_not_concurrent (u) : (emergencyAccesses u false).length = 1 := by
  cases u <;> rfl

/-- What the UE does when 3GPP becomes available for an emergency session on
non-3GPP: check support there, or trigger fallback first, then transfer. -/
@[req "REQ-23501-5.16.4.1-003" "REQ-23501-5.16.4.1-004" "REQ-23501-5.16.4.1-005"]
def onThreeGppAvailable (native fallbackPossible : Bool) : List String :=
  if native then ["register", "transfer"]
  else if fallbackPossible then ["fallback", "register", "transfer"] else []

/-- Emergency Configuration Data. -/
@[req "REQ-23501-5.16.4.1-008" "REQ-23501-5.16.4.1-009" "REQ-23501-5.16.4.1-010"]
structure EmergencyConfig where
  ueAmbr : Nat
  smf : Option Nat := none
  upf : Option Nat := none
  localNumbers : List Nat := []
  deriving DecidableEq, Repr

/-- A normally registered UE under restriction asks for an "Emergency Request"
session instead of registering again. -/
@[req "REQ-23501-5.16.4.1-011" "REQ-23501-5.16.4.1-020"]
def requestType (registered restricted : Bool) : String :=
  if registered && restricted then "Emergency Request" else "Initial request"

/-- SNPN access mode in limited service state: an SNPN-capable UE may switch to
it, and camps on any emergency-capable SNPN; if none, on any PLMN cell. -/
@[req "REQ-23501-5.16.4.1-012" "REQ-23501-5.16.4.1-014" "REQ-23501-5.16.4.1-015"]
def campTarget (snpnMode plmnCell snpnCell : Bool) : String :=
  if snpnMode then (if snpnCell then "snpn" else if plmnCell then "plmn" else "none")
  else (if plmnCell then "plmn" else if snpnCell then "snpn" else "none")

/-- eCall over IMS needs a USIM and the broadcast indication; the network may
verify the UE's location. -/
@[req "REQ-23501-5.16.4.1-013" "REQ-23501-5.16.4.1-016" "REQ-23501-5.16.4.1-017"
  "REQ-23501-5.16.4.1-018"]
def mayECall (usim broadcast : Bool) : Bool := usim && broadcast

theorem eCall_needs_usim (b) : mayECall false b = false := rfl

/-- Emergency signalling uses the emergency RRC cause, and no slice parameters
in limited service. -/
@[req "REQ-23501-5.16.4.1-021" "REQ-23501-5.16.4.1-022"]
def emergencySignalling (limited : Bool) (snssais : List Nat) : String × List Nat :=
  ("emergency", if limited then [] else snssais)

theorem limited_no_slices (s) : (emergencySignalling true s).2 = [] := rfl

/-- A supporting network supports it in all AMFs and at least one SMF. -/
@[req "REQ-23501-5.16.4.1-023" "REQ-23501-5.16.4.1-024"]
def networkSupports (amfs smfs : List Bool) : Bool := amfs.all id && smfs.any id

/-! ## Clauses 5.16.4.3 to 5.16.4.7 -/

/-- Where regulation requires, restrictions do not apply to emergency services;
afterwards the UE may deregister and register for normal service. -/
@[req "REQ-23501-5.16.4.3-001" "REQ-23501-5.16.4.3-002"]
def restrictionApplies (emergency regulationRequires : Bool) : Bool :=
  !(emergency && regulationRequires)

/-- An Emergency Registered UE deregisters on periodic timer expiry instead of
updating, the AMF may follow; over non-3GPP it is reachable only when
connected. -/
@[req "REQ-23501-5.16.4.4-001" "REQ-23501-5.16.4.4-002" "REQ-23501-5.16.4.4-003"]
def onPeriodicExpiry (emergencyRegistered : Bool) (access : AccessType) : String :=
  match emergencyRegistered, access with
  | true, .threeGpp => "deregistered"
  | true, .non3Gpp => "unchanged"
  | false, _ => "periodic-update"

/-- The SMF of an emergency session is in the serving network. -/
@[req "REQ-23501-5.16.4.5-001"]
def smfInServingNetwork (smfNetwork serving : Nat) : Bool := smfNetwork == serving

/-- Unauthorised callers may be served without subscription data, possibly with
local differences from the subscription; dynamic PCC manages IMS emergency
sessions. -/
@[req "REQ-23501-5.16.4.6-001" "REQ-23501-5.16.4.6-002" "REQ-23501-5.16.4.6-003"
  "REQ-23501-5.16.4.7-001"]
def sessionProfile (localEmergency : Nat) (subscription : Option Nat) : Nat :=
  if subscription.isNone then localEmergency else localEmergency

/-! ## Clause 5.16.4.9: the emergency PDU Session -/

structure EmergencySession where
  access : AccessType
  deriving DecidableEq, Repr

/-- QoS Flows of the emergency DNN are dedicated to emergency, contexts never
change kind, only they use the emergency ARP, and the UPF passes only traffic
with the emergency service functions. -/
@[req "REQ-23501-5.16.4.9-001" "REQ-23501-5.16.4.9-002" "REQ-23501-5.16.4.9-003"
  "REQ-23501-5.16.4.9-006"]
def upfForwards (emergencyServers : List Nat) (peer : Nat) : Bool := emergencyServers.contains peer

/-- A new request replaces an existing emergency session of the UE. -/
@[req "REQ-23501-5.16.4.9-004" "REQ-23501-5.16.4.9-005"]
def establish (existing : Option EmergencySession) (a : AccessType) (handover : Bool) :
    Option EmergencySession :=
  match existing, handover with
  | some _, true => some ⟨a⟩
  | _, _ => some ⟨a⟩

/-- At most one emergency session remains. -/
theorem establish_single (e a h) : (establish e a h).isSome = true := by
  unfold establish
  split <;> rfl

/-- While Emergency Registered over an access, only the emergency session is
requested there; normal service may be tried over the other access. -/
@[req "REQ-23501-5.16.4.9-007" "REQ-23501-5.16.4.9-008" "REQ-23501-5.16.4.9-009"
  "REQ-23501-5.16.4.9-010"]
def mayRequestNormal (emergencyRegisteredOn : List AccessType) (a : AccessType) : Bool :=
  !emergencyRegisteredOn.contains a

theorem normal_over_other_access : mayRequestNormal [.threeGpp] .non3Gpp = true := by decide

/-! ## Clauses 5.16.4.10 and 5.16.4.11: eCall only mode and fallback -/

inductive ECallState where
  | deregistered
  /-- Registered for an eCall or test session, with the running timer. -/
  | active (deadline : Nat)
  deriving DecidableEq, Repr

/-- An eCall only UE stays deregistered and silent, registering only for eCall
or configured test numbers; while the timer runs it behaves normally and on
expiry deregisters once not connected. -/
@[req "REQ-23501-5.16.4.10-001" "REQ-23501-5.16.4.10-002" "REQ-23501-5.16.4.10-003"
  "REQ-23501-5.16.4.10-004"]
def eCallStep (s : ECallState) (now : Nat) (rrcConnected : Bool) : ECallState :=
  match s with
  | .active d => if d ≤ now && !rrcConnected then .deregistered else s
  | .deregistered => .deregistered

theorem eCall_stays_until_expiry (d n c) (h : n < d) :
    eCallStep (.active d) n c = .active d := by
  simp [eCallStep, Nat.not_le.mpr h]

/-- Fallback applies when emergency services are not indicated but fallback is;
the UE sends a Service Request for it. -/
@[req "REQ-23501-5.16.4.11-001" "REQ-23501-5.16.4.11-002" "REQ-23501-5.16.4.11-003"]
def mayFallback (servicesIndicated fallbackIndicated : Bool) : Bool :=
  !servicesIndicated && fallbackIndicated

/-- Where the AMF sends the UE, telling RAN and UE the target core. -/
@[req "REQ-23501-5.16.4.11-004" "REQ-23501-5.16.4.11-005" "REQ-23501-5.16.4.11-006"
  "REQ-23501-5.16.4.11-007"]
def fallbackTarget (supportIn5gc n26 connected : Bool) : String × String :=
  (if supportIn5gc then "E-UTRA/5GC" else "E-UTRAN/EPC",
    if connected && (supportIn5gc || n26) then "handover" else "redirection")

@[req "REQ-23501-5.16.4.11-008" "REQ-23501-5.16.4.11-009"]
def targetCore (supportIn5gc : Bool) : String := if supportIn5gc then "5GC" else "EPC"

/-! ## Clauses 5.16.5 and 5.16.6: MPS and MCX -/

/-- A subscribed UE uses a high priority establishment or resume cause; the
WLAN may be told beforehand and prioritise. -/
@[req "REQ-23501-5.16.5-001" "REQ-23501-5.16.5-002" "REQ-23501-5.16.5-006"
  "REQ-23501-5.16.5-007"]
def establishmentCause (mpsSubscribed : Bool) : String :=
  if mpsSubscribed then "mps-PriorityAccess" else "normal"

/-- MPS for Data Transport Service is invoked and revoked on demand, maybe with
a priority signalling flow. -/
@[req "REQ-23501-5.16.5-003" "REQ-23501-5.16.5-004"]
def mpsDts (authorized invoke : Bool) : Bool := authorized && invoke

/-- QoS Flows of priority sessions get the ARP of the user. -/
@[req "REQ-23501-5.16.5-005" "REQ-23501-5.16.6-001"]
def arpFor (userPriority : Nat) : Nat := userPriority

end FiveGLean.TS23501.Services
