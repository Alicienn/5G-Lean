/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Sipto

/-!
# TS 23.401 clauses 4.3.17 to 4.3.22: machine type communication and power saving

MTC optimisations, low access priority, long periodic timers, high latency communication,
Non-IP data, Service Gap Control, priority services, relays, Core Network assistance and Power
Saving Mode.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Machine type communication (clauses 4.3.17.1 to 4.3.17.3) -/

/-- MTC functions apply at home and roaming with agreements; the many devices need generic
overload control, per APN as in clause 4.3.7.4.2, and low priority UEs may be steered to
dedicated MMEs. -/
@[req "REQ-23401-4.3.17.1-001" "REQ-23401-4.3.17.2-001" "REQ-23401-4.3.17.2-002"
  "REQ-23401-4.3.17.2-003"]
def mtcMmeFor (lowPriority : Bool) (dedicated general : List Nat) : List Nat :=
  if lowPriority && !dedicated.isEmpty then dedicated else general

@[req "REQ-23401-4.3.17.2-004"]
def mtcSteering := mtcMmeFor true

/-- Long periodic timers, configured or subscribed; a visited MME may take the subscribed value
as a hint; with none from the HSS a configured one applies. -/
@[req "REQ-23401-4.3.17.3-001" "REQ-23401-4.3.17.3-002" "REQ-23401-4.3.17.3-003"
  "REQ-23401-4.3.17.3-004"]
def periodicTimer (subscribed : Option Nat) (visited : Bool) (localValue dflt : Nat) : Nat :=
  match subscribed with
  | some v => if visited then localValue else v
  | none => dflt

/-! ## Low access priority and Extended Access Barring (clause 4.3.17.4) -/

/-- The device configuration. -/
structure LapConfig where
  lowPriority : Bool
  eab : Bool
  overrideLowPriority : Bool
  overrideEab : Bool
  deriving DecidableEq, Repr

/-- Low access priority and EAB are configured together, and so are their overrides; both can be
set by OMA DM and (U)SIM OTA. -/
@[req "REQ-23401-4.3.17.4-001" "REQ-23401-4.3.17.4-002" "REQ-23401-4.3.17.4-003"
  "REQ-23401-4.3.17.4-004"]
def LapConfig.consistent (c : LapConfig) : Bool :=
  c.lowPriority == c.eab && c.overrideLowPriority == c.overrideEab

#guard (LapConfig.mk true true false false).consistent
#guard !(LapConfig.mk true false false false).consistent

@[req "REQ-23401-4.3.17.4-005"]
def configurationMethods : List String := ["OMA DM", "(U)SIM OTA"]

/-- A low priority UE indicates it in NAS and RRC, except where it does not apply (emergency and
the situations listed for override). -/
@[req "REQ-23401-4.3.17.4-006" "REQ-23401-4.3.17.4-007"]
def lapIndicated (c : LapConfig) (emergency override : Bool) : Bool :=
  c.lowPriority && !emergency && !(override && c.overrideLowPriority)

theorem no_low_priority_for_emergency (c : LapConfig) (o : Bool) :
    lapIndicated c true o = false := by simp [lapIndicated]

/-- An emergency PDN connection may make the MME disconnect the others. -/
@[req "REQ-23401-4.3.17.4-008"]
def disconnectNonEmergency (configured : Bool) (conns : List PdnConn) : List PdnConn :=
  if configured then conns.filter fun c => c.emergency else conns

/-- The low priority indication is forwarded in Create Session Request, sticks to the PDN
connection, may appear in charging records and travels with the bearer contexts. -/
@[req "REQ-23401-4.3.17.4-009" "REQ-23401-4.3.17.4-010" "REQ-23401-4.3.17.4-011"
  "REQ-23401-4.3.17.4-012"]
def chargingLowPriority (establishedWith : Bool) (_later : Bool) : Bool := establishedWith

theorem lap_does_not_change (a b c : Bool) : chargingLowPriority a b = chargingLowPriority a c :=
  rfl

/-- Network mechanisms of clause 4.3.17.2 selected by the NAS indicator (bullets e, h, i, k, l)
or the RRC priority (bullets b, c, q); UEs apply those of their configuration. -/
@[req "REQ-23401-4.3.17.4-013" "REQ-23401-4.3.17.4-014" "REQ-23401-4.3.17.4-015"
  "REQ-23401-4.3.17.4-016"]
def lapMechanisms (nasIndicator rrcIndicator : Bool) : List String :=
  (if nasIndicator then ["e", "h", "i", "k", "l"] else []) ++
    (if rrcIndicator then ["b", "c", "q"] else [])

/-! ## High latency communication and pending data (clause 4.3.17.7) -/

/-- Buffered downlink data for unreachable UEs is delivered when the UE comes back at TAU or
RAU; its expiry time is cleared at user plane setup, and it follows the UE to a new CN node,
which then sets up the user plane. -/
structure BufferedData where
  waiting : Bool
  expiry : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.17.7-001" "REQ-23401-4.3.17.7-002"]
def onUeContact (d : BufferedData) : Bool := d.waiting

@[req "REQ-23401-4.3.17.7-003"]
def onUserPlaneSetup (_d : BufferedData) : BufferedData := ⟨false, none⟩

theorem expiry_cleared (d : BufferedData) : (onUserPlaneSetup d).expiry = none := rfl

@[req "REQ-23401-4.3.17.7-004"]
def contextResponseFlag (d : BufferedData) : Bool := d.waiting

/-- Pending data for long unreachable UEs is indicated to the eNodeB, which may weigh it when
judging inactivity, and to the target node at handover. -/
@[req "REQ-23401-4.3.17.7-005" "REQ-23401-4.3.17.7-006" "REQ-23401-4.3.17.7-007"]
def pendingDataIndication (longUnreachable pending : Bool) : Bool := longUnreachable && pending

/-! ## Non-IP data (clause 4.3.17.8) -/

/-- Without Reliable Data Service delivery order is not guaranteed; SMS also carries non IP
data, and the UE requests the Non-IP PDN type. -/
@[req "REQ-23401-4.3.17.8.1-001" "REQ-23401-4.3.17.8.1-002" "REQ-23401-4.3.17.8.2-001"]
def nonIpDelivery (reliableService : Bool) : String :=
  if reliableService then "reliable" else "best effort"

/-- The APN says whether SCEF or SGi delivery is used; on SGi several tunnelling methods
exist. -/
@[req "REQ-23401-4.3.17.8.3.1-001" "REQ-23401-4.3.17.8.3.3.1-001" "REQ-23401-4.3.17.8.3.3.1-002"]
def nonIpPath (apnScef : Bool) : String := if apnScef then "SCEF" else "SGi"

/-- UDP/IP or other point to point tunnels carry the data, the P-GW telling the MME the
address; the tunnel is set up at attach or at first MO datagram. -/
@[req "REQ-23401-4.3.17.8.3.3.2-001" "REQ-23401-4.3.17.8.3.3.2-002"
  "REQ-23401-4.3.17.8.3.3.3-001" "REQ-23401-4.3.17.8.3.3.3-002"]
def tunnelSetupAt (atAttach : Bool) : String := if atAttach then "attach" else "first MO datagram"

/-- Allowed even without NG-RAN coverage if a 5GS UDM record exists. -/
@[req "REQ-23401-4.3.17.8.3.3.3-003"]
def nonIpWithoutNr (udmRecord : Bool) : Bool := udmRecord

/-- A rejected Ethernet request may be retried as Non-IP; with only an Ethernet connection,
GERAN/UTRAN mobility is prevented through the Handover Restriction List. -/
@[req "REQ-23401-4.3.17.8.3.3.3-004" "REQ-23401-4.3.17.8.3.3.3-005"
  "REQ-23401-4.3.17.8.3.3.3-006"]
def ethernetRestriction (types : List PdnType) : List String :=
  if !types.isEmpty && types.all (· == .ethernet) then ["GERAN", "UTRAN"] else []

#guard ethernetRestriction [.ethernet] = ["GERAN", "UTRAN"]
#guard ethernetRestriction [.ethernet, .ipv4] = []

/-! ## Service Gap Control (clause 4.3.17.9) -/

/-- Where the gap time is stored, the control applies: UE context and MM context. -/
structure ServiceGap where
  time : Nat
  until_ : Option Nat
  deriving DecidableEq, Repr

/-- The timer starts at each transition to ECM-IDLE, except after a paged connection or a TAU
without active flag; the MME uses a slightly shorter value. -/
@[req "REQ-23401-4.3.17.9-001" "REQ-23401-4.3.17.9-002" "REQ-23401-4.3.17.9-009"]
def onIdleTransition (g : ServiceGap) (now margin : Nat) (paged tauOnly mmeSide : Bool) :
    ServiceGap :=
  if paged || tauOnly then g
  else { g with until_ := some (now + (if mmeSide then g.time - margin else g.time)) }

def gapRunning (g : ServiceGap) (now : Nat) : Bool := g.until_.any fun u => decide (now < u)

/-- Requests while the timer runs. -/
inductive GapRequest where
  | moUserData | moControlData | moSms | attach | attachWithoutPdn | emergencyAttach
  | pagingResponse
  deriving DecidableEq, Repr

/-- UE and MME refuse MO data and attach (except without PDN connectivity or emergency), also
after waking from power saving and across detach and reattach; paging is answered. -/
@[req "REQ-23401-4.3.17.9-003" "REQ-23401-4.3.17.9-004" "REQ-23401-4.3.17.9-005"
  "REQ-23401-4.3.17.9-006"]
def gapAllows (g : ServiceGap) (now : Nat) : GapRequest → Bool
  | .attachWithoutPdn | .emergencyAttach | .pagingResponse => true
  | _ => !gapRunning g now

@[req "REQ-23401-4.3.17.9-010" "REQ-23401-4.3.17.9-011" "REQ-23401-4.3.17.9-012"]
theorem paging_and_emergency_pass (g : ServiceGap) (now : Nat) :
    gapAllows g now .pagingResponse = true ∧ gapAllows g now .emergencyAttach = true := ⟨rfl, rfl⟩

/-- A rejection may carry a back-off timer with the remaining gap; UEs without the feature are
handled by general mobility control. -/
@[req "REQ-23401-4.3.17.9-007" "REQ-23401-4.3.17.9-008"]
def gapBackoff (g : ServiceGap) (now : Nat) (supported : Bool) : Option Nat :=
  if supported then g.until_.map (· - now) else none

/-! ## Priority services (clause 4.3.18) -/

/-- MPS for Messaging is one indication for SMS over NAS and IP and IMS messaging, provisioned
possibly by SCS/AS; MPS bearers get an ARP fitting the user's priority. -/
@[req "REQ-23401-4.3.18.1-001" "REQ-23401-4.3.18.1-002" "REQ-23401-4.3.18.1-003"]
def mpsArp (mps : Bool) (priorityArp normalArp : Nat) : Nat :=
  if mps then priorityArp else normalArp

/-- Default and IMS signalling bearers may get priority before and during MPS; signalling and
media by dynamic PCC; the default bearer needs a suitable ARP for handover. -/
@[req "REQ-23401-4.3.18.2.1-001" "REQ-23401-4.3.18.2.1-002" "REQ-23401-4.3.18.2.1-003"]
def mpsPriorityBearers (subscribed : Bool) : List String :=
  if subscribed then ["default", "IMS signalling", "media"] else []

/-- MPS for Data Transport Service is invoked on demand by authorised users; the AF may add a
signalling priority SDF. -/
@[req "REQ-23401-4.3.18.3-001" "REQ-23401-4.3.18.3-002"]
def mpsDataTransport (authorised invoked : Bool) : Bool := authorised && invoked

/-- MPS is exempt from congestion control until instability: no NAS control for high priority
access or MPS related terminations. -/
@[req "REQ-23401-4.3.18.5-001" "REQ-23401-4.3.18.5-002" "REQ-23401-4.3.18.5-003"]
def mpsSubjectToControl (mps unstable : Bool) : Bool := !mps || unstable

/-- The MME does not release an MPS UE for rebalancing but waits, except under critical
conditions. -/
@[req "REQ-23401-4.3.18.6-001" "REQ-23401-4.3.18.6-002"]
def mpsRelease (mps idleOrTau critical : Bool) : Bool := critical || !mps || idleOrTau

/-! ## Native or mapped identities and relays (clauses 4.3.19 and 4.3.20) -/

/-- The UE says explicitly whether GUTI, or P-TMSI/RAI, is mapped or native. -/
@[req "REQ-23401-4.3.19.1-001" "REQ-23401-4.3.19.1-002"]
def identityKind (mapped : Bool) : String := if mapped then "mapped" else "native"

/-- A Relay Node attaches as a UE without the RN indication; the DeNB ensures the MME supports
relays, which rejects non permitted RNs; a pool has uniform relay capability, and an RN detaches
normally after its UEs left. -/
@[req "REQ-23401-4.3.20.2.2-001" "REQ-23401-4.3.20.2.3-001"]
def rnMmeFor (rnCapable : List Nat) (current : Nat) : Option Nat :=
  if rnCapable.contains current then some current else rnCapable.head?

@[req "REQ-23401-4.3.20.2.3-002" "REQ-23401-4.3.20.2.3-003"]
def rnPermission (rnIndicated subscriptionPermits : Bool) : Bool :=
  !rnIndicated || subscriptionPermits

@[req "REQ-23401-4.3.20.2.3-004"]
def rnMayDetach (connectedUes : Nat) : Bool := connectedUes == 0

/-! ## Core Network assistance and Wake Up Signal (clause 4.3.21) -/

/-- The MME derives assistance from behaviour statistics or subscription data such as
Communication Patterns, enabled by configuration. -/
structure CnAssistance where
  source : String
  highMobility : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.21.1-001" "REQ-23401-4.3.21.1-002" "REQ-23401-4.3.21.1-003"
  "REQ-23401-4.3.21.1-004"]
def assistance (cp : Option Bool) (statistics : Bool) : CnAssistance :=
  match cp with
  | some m => ⟨"communication pattern", m⟩
  | none => ⟨"statistics", statistics⟩

/-- A highly mobile UE may get shorter ECM-CONNECTED periods, unless its activity would turn the
saving into more Service Request signalling. -/
@[req "REQ-23401-4.3.21.1-005" "REQ-23401-4.3.21.1-006"]
def shortenConnected (highMobility activityJustifies : Bool) : Bool :=
  highMobility && activityJustifies

/-- WUS saves idle power; the eNodeB returns recommended cells at release or suspend, which the
MME drops on a new S1 association, and the WUS is broadcast only on the last used cell. -/
@[req "REQ-23401-4.3.21.4.1-001" "REQ-23401-4.3.21.4.1-002" "REQ-23401-4.3.21.4.1-003"
  "REQ-23401-4.3.21.4.1-004"]
def wusBroadcastCells (lastCell : Nat) (recommended : List Nat) : List Nat :=
  recommended.filter (· == lastCell)

theorem wus_only_last_cell (c : Nat) (r : List Nat) : ∀ x ∈ wusBroadcastCells c r, x = c := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-- A UE supporting WUS Assistance Information may give a paging probability; the MME decides
from it, configuration or statistics, also without it; not with emergency. -/
@[req "REQ-23401-4.3.21.4.2-001" "REQ-23401-4.3.21.4.2-002" "REQ-23401-4.3.21.4.2-003"
  "REQ-23401-4.3.21.4.2-004"]
def wusAssistance (supports : Bool) (ueProbability : Option Nat) (configured : Nat) : Option Nat :=
  if supports then some (ueProbability.getD configured) else none

@[req "REQ-23401-4.3.21.4.2-005"]
def wusInMessage (emergencyAttach activeEmergencyPdn : Bool) : Bool :=
  !emergencyAttach && !activeEmergencyPdn

/-! ## Power Saving Mode (clause 4.3.22) -/

/-- A UE asking for PSM requests an Active Time at each attach and TAU, and a periodic timer only
with it; the network gives an Active Time only on request. -/
structure PsmRequest where
  activeTime : Option Nat
  periodicTimer : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.22-001" "REQ-23401-4.3.22-002" "REQ-23401-4.3.22-003"]
def psmRequest (active periodic : Option Nat) : PsmRequest :=
  ⟨active, if active.isSome then periodic else none⟩

theorem no_periodic_without_active (p : Option Nat) : (psmRequest none p).periodicTimer = none :=
  rfl

@[req "REQ-23401-4.3.22-004"]
def grantActiveTime (requested : Option Nat) (allowed : Nat) : Option Nat :=
  requested.map fun r => min r allowed

theorem no_unrequested_active_time (a : Nat) : grantActiveTime none a = none := rfl

/-- PSM stops the Active timer on entering connected mode, stops idle procedures but keeps NAS
timers, resumes before the periodic TAU and may resume at any time. -/
inductive PsmEvent where
  | connected | periodicTauDue | moData | mtData
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.22-005" "REQ-23401-4.3.22-006" "REQ-23401-4.3.22-007" "REQ-23401-4.3.22-008"]
def resumesOn : PsmEvent → Bool
  | .mtData => false
  | _ => true

/-- Mobile terminated data uses high latency communication; no PSM with emergency bearers or
RLOS. -/
@[req "REQ-23401-4.3.22-009" "REQ-23401-4.3.22-010" "REQ-23401-4.3.22-011"]
def psmAllowed (emergency rlos : Bool) : Bool := !emergency && !rlos

end FiveGLean.TS23401
