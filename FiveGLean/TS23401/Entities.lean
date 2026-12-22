/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Features

/-!
# TS 23.401 clauses 4.4 to 4.12: network elements, state models and related functions

MME, gateways, PCRF, AAA, relay and UCMF functions, EPS mobility and connection management
states, interworking restrictions, paging policy, CIoT and support of 15 EPS bearers.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## MME and UE Time Zone (clause 4.4.2) -/

/-- Procedures at which a time zone change may be signalled. -/
inductive TimeZoneTrigger where
  | mobility | serviceRequest | pdnDisconnection | detach | dstChange
  deriving DecidableEq, Repr

/-- A time zone change is signalled at mobility, UE service request, PDN disconnection and
detach; not when the MME cannot tell whether it changed, nor on a daylight saving switch, which
waits for the next such event. -/
@[req "REQ-23401-4.4.2-001" "REQ-23401-4.4.2-002" "REQ-23401-4.4.2-003" "REQ-23401-4.4.2-004"]
def signalTimeZone (t : TimeZoneTrigger) (changed : Option Bool) : Bool :=
  t != .dstChange && changed == some true

theorem no_signalling_on_dst (c : Option Bool) : signalTimeZone .dstChange c = false := rfl

/-- The MME may support Disaster Roaming. -/
@[req "REQ-23401-4.4.2-005"]
def disasterRoamingRole (supported : Bool) : List String :=
  if supported then ["Disaster Roaming"] else []

/-! ## Serving GW and PDN GW (clauses 4.4.3) -/

/-- An "end marker" does not trigger a Downlink Data Notification. -/
@[req "REQ-23401-4.4.3.2-001"]
def notifyOnPacket (endMarker idle : Bool) : Bool := idle && !endMarker

/-- A UE with several PDN GWs does not mix S5/S8 and Gn/Gp; home routed charging counts the
volume per bearer; the PDN GW may offer PPP, Non-IP and, as PGW+SMF, Ethernet. -/
@[req "REQ-23401-4.4.3.3-001" "REQ-23401-4.4.3.3-002"]
def mixedConnectivityAllowed (s5s8 gngp : Bool) : Bool := !(s5s8 && gngp)

@[req "REQ-23401-4.4.3.3-003" "REQ-23401-4.4.3.3-004" "REQ-23401-4.4.3.3-005"]
def pgwDataTypes (nonIp ethernet : Bool) : List String :=
  ["IP", "PPP"] ++ (if nonIp then ["Non-IP"] else []) ++ (if ethernet then ["Ethernet"] else [])

/-! ## PCRF, AAA and relay (clauses 4.4.7 to 4.4.11) -/

/-- With local breakout a UE session has an H-PCRF and a V-PCRF; the PDN GW may use an AAA over
SGi for authorisation and other services. -/
@[req "REQ-23401-4.4.7.1-001" "REQ-23401-4.4.7.1-002" "REQ-23401-4.4.7.1-003"]
def pcrfsFor (localBreakout : Bool) : List String :=
  if localBreakout then ["H-PCRF", "V-PCRF"] else ["H-PCRF"]

@[req "REQ-23401-4.4.8-001" "REQ-23401-4.4.8-002"]
def aaaAuthorise (authorised : List Nat) (ue : Nat) : Bool := authorised.contains ue

/-- The DeNB hosts P-GW and S-GW functions for the relay node: address allocation, DSCP to
bearer QoS mapping both ways, and S11 termination. -/
@[req "REQ-23401-4.4.10-001" "REQ-23401-4.4.10-002" "REQ-23401-4.4.10-003" "REQ-23401-4.4.10-004"]
def denbDownlinkBearer (map : List (Nat × Nat)) (dscp dflt : Nat) : Nat :=
  (map.lookup dscp).getD dflt

@[req "REQ-23401-4.4.10-005" "REQ-23401-4.4.10-006"]
def denbUplinkDscp (map : List (Nat × Nat)) (qci dflt : Nat) : Nat := (map.lookup qci).getD dflt

/-- CSG data from the HSS prevail over the CSS ones for the same CSG ID. -/
@[req "REQ-23401-4.4.11-001"]
def csgData (hss css : List (Nat × Nat)) (csg : Nat) : Option Nat :=
  (hss.lookup csg).orElse fun _ => css.lookup csg

theorem hss_prevails (h c : List (Nat × Nat)) (i v : Nat) (e : h.lookup i = some v) :
    csgData h c i = some v := by simp [csgData, e]

/-! ## UCMF (clause 4.4.13) -/

/-- A UCMF dictionary entry: the capability ID, formats and paging capability. -/
structure UcmfEntry where
  id : Nat
  vendor : Option Nat
  tacs : List Nat
  formats : List RacsFormat
  pagingCapability : List (RacsFormat × Nat)
  deriving DecidableEq, Repr

/-- The MME may subscribe to new IDs; an EPS and 5GS UCMF is provisioned in one or both formats;
manufacturer IDs with Vendor ID and TAC list are configured; each entry has paging
capability per RAT. -/
@[req "REQ-23401-4.4.13-001" "REQ-23401-4.4.13-002"]
def validEntry (e : UcmfEntry) : Bool := !e.formats.isEmpty

@[req "REQ-23401-4.4.13-003" "REQ-23401-4.4.13-004" "REQ-23401-4.4.13-005"]
def manufacturerEntry (e : UcmfEntry) (tac : Nat) : Bool :=
  e.vendor.isSome && e.tacs.contains tac

/-! ## EPS Mobility and Connection Management (clause 4.6) -/

/-- UE mobility management state. -/
inductive EmmState where
  | deregistered | registered
  deriving DecidableEq, Repr

/-- A registered UE has a security context and, unless it supports attach without PDN
connectivity, at least one PDN connection. -/
structure EmmContext where
  state : EmmState
  securityContext : Bool
  pdnConnections : Nat
  noPdnSupported : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-4.6.2.2-001" "REQ-23401-4.6.2.2-002" "REQ-23401-4.6.2.2-003"]
def validRegistered (c : EmmContext) : Bool :=
  c.state == .deregistered ||
    (c.securityContext && (c.noPdnSupported || decide (0 < c.pdnConnections)))

/-- When all bearers go and the UE does not support attach without PDN connectivity, MME and
UE (on E-UTRAN) become deregistered. -/
@[req "REQ-23401-4.6.2.2-004" "REQ-23401-4.6.2.2-005"]
def afterBearerRelease (c : EmmContext) (remaining : Nat) : EmmContext :=
  if remaining = 0 && !c.noPdnSupported then { c with state := .deregistered, pdnConnections := 0 }
  else { c with pdnConnections := remaining }

theorem release_keeps_valid (c : EmmContext) (n : Nat) (h : c.securityContext = true) :
    validRegistered (afterBearerRelease c n) = true := by
  unfold validRegistered afterBearerRelease
  split
  · rfl
  · rename_i hc
    cases hn : c.noPdnSupported <;> cases c.state <;> simp [h, hn] at hc ⊢ <;> omega

/-- On GERAN/UTRAN the UE deactivates ISR when all PDP contexts are gone; switching E-UTRAN off
after handover to non-3GPP deregisters; the MME may implicitly detach after its timer. -/
@[req "REQ-23401-4.6.2.2-006" "REQ-23401-4.6.2.2-007" "REQ-23401-4.6.2.2-008"]
def implicitDetachAllowed (timerExpired : Bool) : Bool := timerExpired

/-- Events of an idle registered UE that start a tracking area update. -/
inductive TauTrigger where
  | taNotInList | periodic | loadBalancing | tinPtmsi | capabilityOrDrx | edrxChange | manualCsg
  deriving DecidableEq, Repr

structure IdleUe where
  tai : Nat
  taiList : List Nat
  periodicExpired : Bool
  loadBalancingCause : Bool
  tinIsPtmsi : Bool
  capabilityChanged : Bool
  edrxChanged : Bool
  manualCsgUnlisted : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-4.6.3.1-001" "REQ-23401-4.6.3.1-002" "REQ-23401-4.6.3.1-003"
  "REQ-23401-4.6.3.1-004"]
def tauNeeded (u : IdleUe) : Bool :=
  !u.taiList.contains u.tai || u.periodicExpired || u.loadBalancingCause || u.tinIsPtmsi ||
    u.capabilityChanged || u.edrxChanged || u.manualCsgUnlisted

@[req "REQ-23401-4.6.3.1-005" "REQ-23401-4.6.3.1-006" "REQ-23401-4.6.3.1-007"
  "REQ-23401-4.6.3.1-008"]
theorem tau_when_ta_not_listed (u : IdleUe) (h : u.taiList.contains u.tai = false) :
    tauNeeded u = true := by simp only [tauNeeded, h, Bool.not_false, Bool.true_or]

/-- An idle UE answers paging and sends uplink data or NAS signalling by Service Request, or
resumes a suspended connection; the states may be unsynchronised in bearers. -/
@[req "REQ-23401-4.6.3.1-009" "REQ-23401-4.6.3.1-010"]
def idleUplinkProcedure (suspended : Bool) : String :=
  if suspended then "Connection Resume" else "Service Request"

/-- Connection management states. -/
inductive EcmState where
  | idle | connected
  deriving DecidableEq, Repr

/-- The signalling connection decides ECM state, which the MME may release after a procedure. -/
@[req "REQ-23401-4.6.3.1-011" "REQ-23401-4.6.3.2-001" "REQ-23401-4.6.3.2-002"]
def ecmOf (signallingConnection : Bool) : EcmState :=
  if signallingConnection then .connected else .idle

@[req "REQ-23401-4.6.3.1-012"]
def bearersInSync (ue network : List Nat) : Bool := ue == network

/-! ## Interworking restrictions, paging policy, CIoT (clauses 4.8 to 4.11) -/

/-- A network with E-UTRAN and GERAN/UTRAN does not use GPRS "reordering required" for IP PDP
types, lossless PDCP, or acknowledged mode LLC/SNDCP. -/
@[req "REQ-23401-4.8.1-001" "REQ-23401-4.8.1-002"]
def forbiddenGprsFeatures : List String :=
  ["reordering required", "lossless PDCP", "acknowledged mode LLC/NSAPI/SNDCP"]

/-- The Paging Policy Indication: the P-CSCF may mark packets, the PDN GW leaves the DSCP, the
Serving GW copies it into the Downlink Data Notification, and the MME may restrict it. -/
@[req "REQ-23401-4.9-001" "REQ-23401-4.9-002" "REQ-23401-4.9-003" "REQ-23401-4.9-004"]
def pagingPolicyIndication (dscp : Nat) (applies : Bool) : Option Nat :=
  if applies then some dscp else none

/-- CIoT: the Control Plane Only Indicator on all SGi connections or none, and all of them use
S11-U or S1-U. -/
@[req "REQ-23401-4.10-001" "REQ-23401-4.10-002"]
def consistentIndicator (flags : List Bool) : Bool := flags.all fun f => flags.head? == some f

/-- E-UTRAN routes to a capable MME, CIoT is not limited to low complexity UEs, and S11-U may be
separate from S1-U, each with its own address and TEID. -/
@[req "REQ-23401-4.10-003" "REQ-23401-4.10-004" "REQ-23401-4.10-005"]
def tunnelEndpoints (separate : Bool) (s1u s11u : Nat × Nat) : List (Nat × Nat) :=
  if separate then [s1u, s11u] else [s1u]

/-- With suspended connections the NAS layer triggers resume (without early data transfer for
control plane CIoT), AS context moves between eNodeBs, and stale S1AP associations are deleted. -/
@[req "REQ-23401-4.11-001" "REQ-23401-4.11-002" "REQ-23401-4.11-003" "REQ-23401-4.11-004"]
def deleteStaleAssociation (procedureElsewhere reattached detached : Bool) : Bool :=
  procedureElsewhere || reattached || detached

/-! ## Support of 15 EPS bearers (clause 4.12) -/

/-- UEs may support 8 or 15 bearers, indicated in NAS; the network interworks with nodes not yet
upgraded. -/
@[req "REQ-23401-4.12-001" "REQ-23401-4.12-002" "REQ-23401-4.12-003"]
def bearerLimit (ueSupports15 nodeSupports15 : Bool) : Nat :=
  if ueSupports15 && nodeSupports15 then 15 else 8

/-- A bearer to keep, with its ARP priority (lower is more important). -/
structure RankedBearer where
  ebi : Nat
  arp : Nat
  deriving DecidableEq, Repr

/-- Bearers exceeding the target limit are released, the most important ones kept; the MME gives
identities so that preferred bearers survive mobility to older nodes, using ARP first. -/
@[req "REQ-23401-4.12-004" "REQ-23401-4.12-007" "REQ-23401-4.12-008" "REQ-23401-4.12-009"]
def keptBearers (limit : Nat) (bearers : List RankedBearer) : List RankedBearer :=
  (bearers.mergeSort fun a b => decide (a.arp ≤ b.arp)).take limit

theorem keptBearers_le (n : Nat) (l : List RankedBearer) : (keptBearers n l).length ≤ n := by
  simpa [keptBearers] using Nat.min_le_left _ _

/-- Homogeneous support per MME pool or SGW area, through the TAI list; PDN GWs all support 15
and the HPLMN support may be weighed when selecting. -/
@[req "REQ-23401-4.12-005" "REQ-23401-4.12-006" "REQ-23401-4.12-010" "REQ-23401-4.12-011"]
def homogeneousArea (nodes : List Bool) : Bool := nodes.all fun n => nodes.head? == some n

end FiveGLean.TS23401
