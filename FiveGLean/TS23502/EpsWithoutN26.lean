/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: interworking without N26, ePDG and common EPS features
(clauses 4.11.2 to 4.11.6)
-/

namespace FiveGLean.TS23502.EpsWithoutN26

open FiveGLean.Spec

/-- The UE never requests handover of an SSC mode 2 or 3 session towards EPS or
EPC/ePDG. -/
@[req "REQ-23502-4.11.2.1-001" "REQ-23502-4.11.4.2-001"]
def mayRequestHandover (sscMode : Nat) : Bool := sscMode != 2 && sscMode != 3

/-- Discovery of the SMF uses the FQDN of the S5/S8 interface from the UDM. -/
@[req "REQ-23502-4.11.2.1-002"]
def discoveryKey (fqdn : String) : String × String := ("s5s8Fqdn", fqdn)

/-- The UE gives the EPS-GUTI mapped from its 5G-GUTI. -/
@[req "REQ-23502-4.11.2.2-001"]
def mappedEpsGuti (guti5g : Nat) (map : Nat → Nat) : Nat := map guti5g

/-- A dual registration UE may move sessions any time after the attach or
registration, and only a subset of them. -/
@[req "REQ-23502-4.11.2.2-002" "REQ-23502-4.11.2.2-003" "REQ-23502-4.11.2.3-007"
  "REQ-23502-4.11.2.3-008"]
def dualRegistrationMove (dual : Bool) (all subset : List Nat) : List Nat :=
  if dual then all.filter subset.contains else all

/-- Only sessions of the UE are moved. -/
theorem dualRegistrationMove_sub (d : Bool) (a s : List Nat) :
    ∀ x ∈ dualRegistrationMove d a s, x ∈ a := by
  unfold dualRegistrationMove
  intro x h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

/-- The MME finds the SMF+PGW-C from the APN, the local emergency configuration
and the subscription, including emergency information. -/
@[req "REQ-23502-4.11.2.2-004"]
def selectAnchor (apn emergency subscription : Option Nat) : Option Nat :=
  apn.orElse fun _ => emergency.orElse fun _ => subscription

/-- The IP address or prefix of the PDU session is kept when it moves. -/
@[req "REQ-23502-4.11.2.2-005"]
def keepAddress (address : Nat) : Nat := address

/-- A native 5G-GUTI of the additional GUTI is chosen by preference. -/
@[req "REQ-23502-4.11.2.3-001" "REQ-23502-4.11.2.3-002" "REQ-23502-4.11.2.3-003"
  "REQ-23502-4.11.2.3-004"]
def additionalGuti (own equivalent other : Option Nat) : Option Nat :=
  own.orElse fun _ => equivalent.orElse fun _ => other

/-- Without N26, an AMF serving a UE moving from EPC tells the HSS+UDM not to
cancel a registered MME. -/
@[req "REQ-23502-4.11.2.3-005"]
def keepMmeRegistration (fromEpc n26less initialOrMobility : Bool) : Bool :=
  fromEpc && n26less && initialOrMobility

/-- Emergency handover: the AMF uses the SMF+PGW-C FQDN from the HSS+UDM and the
S-NSSAI of the Emergency Configuration Data. -/
@[req "REQ-23502-4.11.2.3-006" "REQ-23502-4.11.3.1-001" "REQ-23502-4.11.4.1-001"
  "REQ-23502-4.11.4.1-002"]
def emergencyRouting (existingEmergency : Bool) (udmFqdn : String) (configuredSlice : Nat) :
    Option (String × Nat) :=
  if existingEmergency then some (udmFqdn, configuredSlice) else none

/-- The same choice on N10 use and at PDU Session establishment. -/
@[req "REQ-23502-4.11.4.3.6-002" "REQ-23502-4.11.5.3-001"]
def emergencyRoutingNew (existingEmergency : Bool) (udmFqdn : String) (slice : Nat) :
    Option (String × Nat) :=
  emergencyRouting existingEmergency udmFqdn slice

/-- The UE states 5G NAS support in a NAS indicator or, on IKEv2, to the ePDG. -/
@[req "REQ-23502-4.11.2.4.1-001" "REQ-23502-4.11.4.3.3-001"]
def nasIndicator (supports5gcNas : Bool) : Bool := supports5gcNas

/-- Without N26 the MME tells the HSS+UDM not to cancel a registered AMF, and may
indicate that interworking without N26 is supported. -/
@[req "REQ-23502-4.11.2.4.1-002" "REQ-23502-4.11.2.4.1-003"]
def mmeAttachWithoutN26 (fromFiveGc n26less ue5gc indicate : Bool) : Bool × Bool :=
  (fromFiveGc && n26less, ue5gc && n26less && indicate)

/-- An emergency PDN request of an unauthenticated or roaming UE causes no Notify
Request towards an HSS. -/
@[req "REQ-23502-4.11.2.4.2.1-001"]
def notifyHss (emergency unauthenticatedOrRoaming : Bool) : Bool :=
  !(emergency && unauthenticatedOrRoaming)

/-- Result of the handover from non-3GPP 5GC or EPC in home routed roaming. -/
structure Result where
  ueNotified : Bool
  policyDeleted : Bool
  deriving DecidableEq, Repr

/-- The H-SMF marks the update so that the UE is not notified: the V-SMF sends no
release command and the policy association is kept. -/
@[req "REQ-23502-4.11.3.2-001" "REQ-23502-4.11.3.2-002" "REQ-23502-4.11.3.2-003"
  "REQ-23502-4.11.4.2-002"]
def homeRoutedMove : Result := ⟨false, false⟩

/-- The same for the handover to EPC/ePDG. -/
@[req "REQ-23502-4.11.4.2-003" "REQ-23502-4.11.4.2-004"]
theorem homeRoutedMove_keeps : homeRoutedMove.ueNotified = false ∧
    homeRoutedMove.policyDeleted = false := ⟨rfl, rfl⟩

/-- Over trusted non-3GPP access registration and release use clauses 4.12a.2 and
4.12a.7. -/
@[req "REQ-23502-4.11.3.2-004" "REQ-23502-4.11.3.2-005"]
def trustedClauses : List String := ["4.12a.2", "4.12a.7"]

/-- A UE with 5GC NAS, even disabled, may allocate a PDU Session ID for the ePDG,
which uses the parameters to choose a combined SMF+PGW-C or a standalone PGW. -/
@[req "REQ-23502-4.11.4.3.3-002" "REQ-23502-4.11.4.3.3-003"]
def epdgSelectsCombined (nasIndicator sessionId : Bool) : Bool := nasIndicator && sessionId

/-- With a PDU Session ID and unrestricted interworking the ePDG sends the 5GC
indications to the SMF+PGW-C. -/
@[req "REQ-23502-4.11.4.3.3-004"]
def epdgIndications (restricted : Bool) (sessionId : Option Nat) : Option (Nat × Bool × Bool) :=
  if restricted then none else sessionId.map fun i => (i, true, true)

/-- A UE without 5GC NAS gets no 5GS parameter. -/
@[req "REQ-23502-4.11.4.3.3-005"]
def fiveGsParameters (supports : Bool) (params : List Nat) : List Nat :=
  if supports then params else []

/-- An emergency SMF+PGW-C identity is part of the Emergency Configuration
Data. -/
@[req "REQ-23502-4.11.4.3.3-006"]
def emergencyIdentityConfigured (identity : Option String) : Bool := identity.isSome

/-- When S6b is not deployed, the SMF+PGW-C uses the N10 interface instead. With
LBO roaming this may depend on the HSS+UDM supporting it. -/
@[req "REQ-23502-4.11.4.3.6-001"]
def useN10 (localBreakout udmSupports : Bool) : Bool := !localBreakout || udmSupports

/-- Registration type handling when moving from EPC. -/
@[req "REQ-23502-4.11.5.2-001"]
def identificationToMme (initialRegistration choose : Bool) : Bool :=
  initialRegistration && choose

/-- With GERAN or UTRAN mobility, initial registration always registers the AMF
in the UDM. -/
@[req "REQ-23502-4.11.5.2-002"]
def mustRegisterUdm (geranUtran initial : Bool) (validContext : Bool) : Bool :=
  geranUtran && initial || !validContext

/-- The AMF may synchronise event subscriptions with the UDM unless it reported
them unavailable. -/
@[req "REQ-23502-4.11.5.2-003"]
def mayResync (reportedUnavailable synchronise : Bool) : Bool :=
  !reportedUnavailable && synchronise

/-- Triggers of a modification related to EPS interworking. -/
inductive ModificationTrigger where
  | subscriptionChange
  | capabilityChange
  deriving DecidableEq, Repr

/-- When EPS interworking support changes, the AMF updates the SMF with the new
status; the step also applies to AMF initiated modification and the SMF may
evaluate the change. -/
@[req "REQ-23502-4.11.5.4-001" "REQ-23502-4.11.5.4-002" "REQ-23502-4.11.5.4-003"
  "REQ-23502-4.11.5.4-004"]
def interworkingUpdate (old new : Bool) (_t : ModificationTrigger) : Option Bool :=
  if old != new then some new else none

/-- NSAC for PDN connections follows clause 4.2.11 and the NSACF may consult the
Primary NSACF when a local maximum is reached. -/
@[req "REQ-23502-4.11.5.9-001" "REQ-23502-4.11.5.9-002" "REQ-23502-4.11.5.9-011"
  "REQ-23502-4.11.5.9-013"]
def askPrimary (localReached ask : Bool) : Bool := localReached && ask

/-- The SMF+PGW-C continues establishment only when both the number of UEs and
the number of PDU Sessions allow it. -/
@[req "REQ-23502-4.11.5.9-003"]
def continueEstablishment (uesOk sessionsOk : Bool) : Bool := uesOk && sessionsOk

/-- Update flag values of the PDN connection count. -/
@[req "REQ-23502-4.11.5.9-004"]
def updateFlags : List String := ["increase", "decrease", "update"]

/-- One UE entry of the NSACF: access types with the NF instances. -/
structure UeEntry where
  nfIds : List Nat
  deriving DecidableEq, Repr

/-- UE counting with a new access type: nothing changes for the same NF, a new NF
is added without counting again, and a UE without entry is counted. -/
@[req "REQ-23502-4.11.5.9-005" "REQ-23502-4.11.5.9-006" "REQ-23502-4.11.5.9-007"
  "REQ-23502-4.11.5.9-008"]
def countAccess (entry : Option UeEntry) (nf count : Nat) : UeEntry × Nat :=
  match entry with
  | none => (⟨[nf]⟩, count + 1)
  | some e => (if e.nfIds.contains nf then e else ⟨nf :: e.nfIds⟩, count)

/-- A known UE is never counted twice. -/
theorem countAccess_known (e : UeEntry) (nf n : Nat) : (countAccess (some e) nf n).2 = n := rfl

/-- Removing one NF from a UE entry keeps the count while other NFs remain. -/
@[req "REQ-23502-4.11.5.9-009"]
def removeNf (e : UeEntry) (nf count : Nat) : UeEntry × Nat :=
  let rest : UeEntry := ⟨e.nfIds.filter (· != nf)⟩
  (rest, if rest.nfIds.isEmpty then count - 1 else count)

/-- With option 2 both NSAC checks are done by the same NSACF, which indicates
which maximum is exceeded to the Primary NSACF. -/
@[req "REQ-23502-4.11.5.9-010" "REQ-23502-4.11.5.9-012"]
def exceededIndications (ues sessions : Bool) : List String :=
  (if ues then ["maximum number of UEs"] else []) ++
    (if sessions then ["maximum number of PDUs"] else [])

/-- A subscription for an API support or a core network type change may carry the
Duration of Reporting, which is then forwarded. -/
@[req "REQ-23502-4.11.6.1-001" "REQ-23502-4.11.6.1-002" "REQ-23502-4.11.6.1-003"
  "REQ-23502-4.11.6.1-004"]
def forwardDuration (duration : Option Nat) : Option Nat := duration

/-- The SCEF+NEF may include its address for events configured in the MME with
direct notification. -/
@[req "REQ-23502-4.11.6.3-001"]
def scefAddress (direct : Bool) (address : Nat) : Option Nat :=
  if direct then some address else none

/-- With separate HSS and UDM, the UDM configures EPC monitoring through HSS
services. -/
@[req "REQ-23502-4.11.6.3-002"]
def useHssServices (separateNodes : Bool) : Bool := separateNodes

end FiveGLean.TS23502.EpsWithoutN26
