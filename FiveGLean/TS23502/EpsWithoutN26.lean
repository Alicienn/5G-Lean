/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.EpsGeneral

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

/-- Query of an NF discovery for the SMF of a session coming from EPS. -/
structure SmfDiscoveryQuery where
  s5s8Fqdn : String
  deriving DecidableEq, Repr

/-- From EPS to 5GS the AMF discovers the SMF by NF discovery with the S5/S8
FQDN received from the UDM as a query parameter, since the SMF+PGW-C may have
other addresses on N11/N16. -/
@[req "REQ-23502-4.11.2.1-002"]
def discoverSmf (s5s8FqdnFromUdm : String) (nfDiscovery : SmfDiscoveryQuery → List Nat) :
    List Nat :=
  nfDiscovery ⟨s5s8FqdnFromUdm⟩

/-- A dual registration UE may move only a subset of its sessions. -/
@[req "REQ-23502-4.11.2.2-003" "REQ-23502-4.11.2.3-008"]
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

/-- A dual registration UE may move a session at any time after the attach or the
registration is complete. -/
@[req "REQ-23502-4.11.2.2-002" "REQ-23502-4.11.2.3-007"]
def dualMayMoveAt (completedAt now : Nat) : Bool := completedAt ≤ now

/-- At the release of a PDU session moved to EPS the SMF+PGW-C does not release
its IP address or prefix. -/
@[req "REQ-23502-4.11.2.2-005"]
def releasesAddress (movedToEps : Bool) : Bool := !movedToEps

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

/-- Indication of 5G NAS support in a message of the UE. -/
inductive NasSupport where
  | fiveGNas
  deriving DecidableEq, Repr

/-- A UE that supports 5GC NAS states it in the NAS indicator of the Attach
Request. -/
@[req "REQ-23502-4.11.2.4.1-001"]
def attachNasIndicator (supports5gcNas : Bool) : List NasSupport :=
  if supports5gcNas then [.fiveGNas] else []

/-- A 5GC NAS capable UE states it in IKEv2 to the ePDG. -/
@[req "REQ-23502-4.11.4.3.3-001"]
def ikeNasIndication (capable5gcNas : Bool) : List NasSupport :=
  if capable5gcNas then [.fiveGNas] else []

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

/-- Nsmf_PDUSession_Update Request of the H-SMF that releases a moved session. -/
structure ReleaseUpdate where
  ueNotToBeNotified : Bool
  deriving DecidableEq, Repr

/-- When the session moved to the other system, the H-SMF indicates that the UE
is not to be notified. -/
@[req "REQ-23502-4.11.3.2-001" "REQ-23502-4.11.4.2-002"]
def hSmfReleaseUpdate (movedToOtherSystem : Bool) : ReleaseUpdate := ⟨movedToOtherSystem⟩

/-- The V-SMF sends the PDU Session Release Command to the UE only when the
update does not forbid it. -/
@[req "REQ-23502-4.11.3.2-002" "REQ-23502-4.11.4.2-003"]
def sendsReleaseCommand (update : ReleaseUpdate) : Bool := !update.ueNotToBeNotified

/-- No Npcf_SMPolicyControl_Delete is done for a session that moved to the other
system. -/
@[req "REQ-23502-4.11.3.2-003" "REQ-23502-4.11.4.2-004"]
def deletesSmPolicy (movedToOtherSystem : Bool) : Bool := !movedToOtherSystem

/-- A UE with 5GC NAS, even with N1 mode disabled, may allocate a PDU Session ID
and put it in IKEv2 signalling towards the ePDG. -/
@[req "REQ-23502-4.11.4.3.3-002"]
def ikeSessionId (capable5gcNas allocate : Bool) (used : List Nat) : Option Nat :=
  if capable5gcNas && allocate then some (used.foldl max 0 + 1) else none

/-- The ePDG may use the 5GS restriction and interworking parameters and the 5G
NAS support of the UE to choose between a combined SMF+PGW-C and a standalone
PGW. -/
@[req "REQ-23502-4.11.4.3.3-003"]
def epdgSelectGateway (use restricted apnInterworking ue5gcNas : Bool) :
    Option EpsGeneral.Gateway :=
  if use then
    some (EpsGeneral.selectGateway
      { ue5gcNas := ue5gcNas, subscriptionInterworking := apnInterworking,
        emergency := false, restricted := restricted, localConfig5gc := false })
  else none

/-- With a PDU Session ID and unrestricted interworking the ePDG sends the 5GC
indications to the SMF+PGW-C. -/
@[req "REQ-23502-4.11.4.3.3-004"]
def epdgIndications (restricted : Bool) (sessionId : Option Nat) : Option (Nat × Bool × Bool) :=
  if restricted then none else sessionId.map fun i => (i, true, true)

/-- A UE without 5GC NAS gets no 5GS parameter. -/
@[req "REQ-23502-4.11.4.3.3-005"]
def fiveGsParameters (supports : Bool) (params : List Nat) : List Nat :=
  if supports then params else []

/-- In local breakout roaming the choice of N10 instead of S6b may follow the
support that the HSS+UDM announces on N10; otherwise another criterion holds. -/
@[req "REQ-23502-4.11.4.3.6-001"]
def lboUsesN10 (followUdm udmSupportsFeature otherwise : Bool) : Bool :=
  if followUdm then udmSupportsFeature else otherwise

/-- Identification Request towards the MME with the whole EPS Attach Request. -/
structure MmeIdentificationRequest where
  epsAttachRequest : List UInt8
  deriving DecidableEq, Repr

/-- At an Initial Registration the target AMF may ask the MME to verify the EPS
Attach Request with an Identification Request that carries it whole. -/
@[req "REQ-23502-4.11.5.2-001"]
def identificationRequest (initialRegistration perform : Bool) (attach : List UInt8) :
    Option MmeIdentificationRequest :=
  if initialRegistration && perform then some ⟨attach⟩ else none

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
status, and the SMF may evaluate the change. -/
@[req "REQ-23502-4.11.5.4-002" "REQ-23502-4.11.5.4-004"]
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

/-- Value of the update flag of a PDN connection count. -/
inductive UpdateFlag where
  | increase
  | decrease
  | update
  deriving DecidableEq, Repr

/-- The update flag takes the values increase, decrease or update. -/
@[req "REQ-23502-4.11.5.9-004"]
def parseUpdateFlag : String → Option UpdateFlag
  | "increase" => some .increase
  | "decrease" => some .decrease
  | "update" => some .update
  | _ => none

/-- Key under which the NSACF counts a UE: local policy may add the Access
Type. -/
@[req "REQ-23502-4.11.5.9-005"]
def countingKey (policyUsesAccessType : Bool) (ue access : Nat) : Nat × Option Nat :=
  (ue, if policyUsesAccessType then some access else none)

/-- One UE entry of the NSACF: access types with the NF instances. -/
structure UeEntry where
  nfIds : List Nat
  deriving DecidableEq, Repr

/-- UE counting with a new access type: nothing changes for the same NF, a new NF
is added without counting again, and a UE without entry is counted. -/
@[req "REQ-23502-4.11.5.9-005" "REQ-23502-4.11.5.9-007" "REQ-23502-4.11.5.9-008"]
def countAccess (entry : Option UeEntry) (nf count : Nat) : UeEntry × Nat :=
  match entry with
  | none => (⟨[nf]⟩, count + 1)
  | some e => (if e.nfIds.contains nf then e else ⟨nf :: e.nfIds⟩, count)

/-- A known UE is never counted twice. -/
theorem countAccess_known (e : UeEntry) (nf n : Nat) : (countAccess (some e) nf n).2 = n := rfl

/-- With one entry of the new Access Type under another NF ID, the NSACF may add
the new NF ID and does not increase the count. -/
@[req "REQ-23502-4.11.5.9-006"]
def countOtherNf (addNf : Bool) (e : UeEntry) (nf count : Nat) : UeEntry × Nat :=
  (if addNf then ⟨nf :: e.nfIds⟩ else e, count)

/-- Removing one NF from a UE entry keeps the count while other NFs remain. -/
@[req "REQ-23502-4.11.5.9-009"]
def removeNf (e : UeEntry) (nf count : Nat) : UeEntry × Nat :=
  let rest : UeEntry := ⟨e.nfIds.filter (· != nf)⟩
  (rest, if rest.nfIds.isEmpty then count - 1 else count)

/-- Indications of the maxima that are exceeded. -/
def exceededIndications (ues sessions : Bool) : List String :=
  (if ues then ["maximum number of UEs"] else []) ++
    (if sessions then ["maximum number of PDUs"] else [])

/-- With option 2 the NSAC for the number of UEs and the one for the number of
PDU sessions are handled by the same NSACF. -/
@[req "REQ-23502-4.11.5.9-010"]
def validNsacfAssignment (option uesNsacf sessionsNsacf : Nat) : Bool :=
  option != 2 || uesNsacf == sessionsNsacf

/-- With option 2 the NSACF may tell the Primary NSACF, in
Nnsacf_NSAC_NumOfPDUsUpdate, which maximum is exceeded. -/
@[req "REQ-23502-4.11.5.9-012"]
def indicationsToPrimary (option2 include_ ues sessions : Bool) : List String :=
  if option2 && include_ then exceededIndications ues sessions else []

/-- Nudm_EventExposure_Subscribe Request of a CN Type Change subscription. -/
structure CnTypeSubscribe where
  ue : Nat
  durationOfReporting : Option Nat
  deriving DecidableEq, Repr

/-- The SCEF+NEF puts the Duration of Reporting it received in its subscription
to the HSS+UDM. -/
@[req "REQ-23502-4.11.6.1-004"]
def cnTypeSubscribe (ue : Nat) (receivedDuration : Option Nat) : CnTypeSubscribe :=
  ⟨ue, receivedDuration⟩

/-- The SCEF+NEF may include its address for events configured in the MME with
direct notification. -/
@[req "REQ-23502-4.11.6.3-001"]
def scefAddress (direct : Bool) (address : Nat) : Option Nat :=
  if direct then some address else none

/-- How the UDM configures a monitoring event in EPC. -/
inductive EpcMonitoringPath where
  | hssServices
  | internal
  deriving DecidableEq, Repr

/-- With HSS and UDM as separate entities, the UDM configures the EPC monitoring
event through HSS services. -/
@[req "REQ-23502-4.11.6.3-002"]
def epcMonitoringPath (separateHssAndUdm : Bool) : EpcMonitoringPath :=
  if separateHssAndUdm then .hssServices else .internal

end FiveGLean.TS23502.EpsWithoutN26
