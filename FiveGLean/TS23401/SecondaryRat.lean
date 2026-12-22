/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Bearer

/-!
# TS 23.401 clauses 5.4.7 and 5.7A: E-RAB modification and Secondary RAT usage data (NSA)

E-UTRAN initiated E-RAB modification (the path switch used by Dual Connectivity with
NR, that is EN-DC), end markers, and collection and reporting of the data volume sent
on the Secondary RAT from the eNodeB through MME and S-GW to the P-GW.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## E-RAB Modification (clause 5.4.7) -/

/-- Data volume sent on a Secondary RAT for one bearer. -/
structure UsageData where
  ebi : Nat
  ulBytes : Nat
  dlBytes : Nat
  deriving DecidableEq, Repr

/-- Downlink tunnel endpoint of a bearer. -/
structure DlTunnel where
  ebi : Nat
  address : Nat
  teid : Nat
  deriving DecidableEq, Repr

/-- E-RAB Modification Indication from the eNodeB. -/
structure ErabModIndication where
  ecgi : Nat
  psCellId : Option Nat
  tunnels : List DlTunnel
  usage : List UsageData := []
  deriving DecidableEq, Repr

/-- The eNodeB adds the ECGI and, under Dual Connectivity, the PSCell ID. -/
@[req "REQ-23401-5.4.7-001"]
def mkErabModIndication (ecgi : Nat) (dcPsCell : Option Nat) (tunnels : List DlTunnel)
    (usage : List UsageData) : ErabModIndication := ⟨ecgi, dcPsCell, tunnels, usage⟩

/-- Modify Bearer or Modify Access Bearers Request towards the S-GW. -/
structure ModifyRequest where
  accessBearersOnly : Bool
  tunnels : List DlTunnel
  isrActivated : Bool
  usage : List UsageData
  psCellId : Option Nat
  deriving DecidableEq, Repr

/-- The MME relays the tunnels. ISR is maintained. When the S-GW supports it and nothing
has to reach the P-GW, a Modify Access Bearers Request may be used. Usage data and PSCell
ID received from the eNodeB are included. -/
@[req "REQ-23401-5.4.7-002" "REQ-23401-5.4.7-003" "REQ-23401-5.4.7-004"
  "REQ-23401-5.4.7-005"]
def mmeModify (sgwSupportsAccessOnly pgwSignallingNeeded useIt isr : Bool)
    (m : ErabModIndication) : ModifyRequest :=
  { accessBearersOnly := useIt && sgwSupportsAccessOnly && !pgwSignallingNeeded
    tunnels := m.tunnels
    isrActivated := isr
    usage := m.usage
    psCellId := m.psCellId }

theorem mmeModify_keeps_isr (a b c : Bool) (m) : (mmeModify a b c true m).isrActivated = true :=
  rfl

theorem mmeModify_forwards (a b c d : Bool) (m) :
    (mmeModify a b c d m).usage = m.usage ∧ (mmeModify a b c d m).psCellId = m.psCellId :=
  ⟨rfl, rfl⟩

/-- Modify Bearer Request (Secondary RAT usage data) from the S-GW to the P-GW. -/
structure UsageReport where
  pdn : Nat
  usage : List UsageData
  deriving DecidableEq, Repr

/-- The S-GW reports usage to the P-GW once per PDN connection when P-GW reporting is
active. `pdns` lists the bearers of each PDN connection. -/
@[req "REQ-23401-5.4.7-006"]
def sgwReportToPgw (pgwReportingActive : Bool) (pdns : List (Nat × List Nat))
    (usage : List UsageData) : List UsageReport :=
  if pgwReportingActive && !usage.isEmpty then
    pdns.filterMap fun (p, ebis) =>
      let u := usage.filter (ebis.contains ·.ebi)
      if u.isEmpty then none else some ⟨p, u⟩
  else []

theorem sgwReportToPgw_inactive (p u) : sgwReportToPgw false p u = [] := rfl

/-- Downlink user plane actions at the S-GW. -/
inductive SgwDlAction where
  | endMarker (t : DlTunnel)
  | switchTo (t : DlTunnel)
  deriving DecidableEq, Repr

/-- On a path switch between master and secondary node the S-GW sends end markers on the
old path right after switching, to help reordering. -/
@[req "REQ-23401-5.4.7-007"]
def sgwSwitch (old new : DlTunnel) : List SgwDlAction :=
  if old = new then [] else [.switchTo new, .endMarker old]

theorem sgwSwitch_marker_after_switch (o n : DlTunnel) (h : o ≠ n) :
    sgwSwitch o n = [.switchTo n, .endMarker o] := by simp [sgwSwitch, h]

/-! ## Accounting at S-GW and P-GW (clause 5.7A.1) -/

/-- Direction of a packet. -/
inductive Direction where
  | ul | dl
  deriving DecidableEq, Repr

/-- A counted packet of a bearer. -/
structure CountedPacket where
  ue : Nat
  pdn : Nat
  qci : Nat
  arp : Arp
  dir : Direction
  bytes : Nat
  indirectForwardingOnly : Bool := false
  deriving DecidableEq, Repr

/-- Volume of one (UE, PDN connection, QCI, ARP) category and direction. Packets handled
only for indirect forwarding are not counted. -/
@[req "REQ-23401-5.7A.1-002" "REQ-23401-5.7A.1-003" "REQ-23401-5.7A.1-008"]
def volume (ps : List CountedPacket) (ue pdn qci : Nat) (arp : Arp) (d : Direction) : Nat :=
  ((ps.filter fun p => !p.indirectForwardingOnly && p.ue == ue && p.pdn == pdn &&
      p.qci == qci && p.arp == arp && p.dir == d).map (·.bytes)).sum

theorem volume_ignores_forwarding (p : CountedPacket) (ps ue pdn qci arp d)
    (h : p.indirectForwardingOnly = true) :
    volume (p :: ps) ue pdn qci arp d = volume ps ue pdn qci arp d := by
  simp [volume, h]

/-- Charging interfaces and functions of the gateways. -/
structure ChargingCapability where
  ofcs : Bool
  ocs : Bool
  perUeCharging : Bool
  flowBasedWithoutGx : Bool
  deriving DecidableEq, Repr

/-- The S-GW used for inter operator charging and the P-GW interface the OFCS; the P-GW
charges per UE and, without Gx, still supports flow based charging from local
configuration and the charging systems. -/
@[req "REQ-23401-5.7A.1-004" "REQ-23401-5.7A.1-005" "REQ-23401-5.7A.1-006"]
def gatewayCharging (isPgw interOperator : Bool) : ChargingCapability :=
  { ofcs := isPgw || interOperator, ocs := isPgw, perUeCharging := isPgw
    flowBasedWithoutGx := isPgw }

/-- Presence Reporting Area subscriptions of the P-GW. -/
@[req "REQ-23401-5.7A.1-007"]
def subscribePra (subscribed fromOcs : List Nat) : List Nat :=
  subscribed ++ fromOcs.filter (! subscribed.contains ·)

/-- CSG information held by S-GW and P-GW while the UE is connected. -/
@[req "REQ-23401-5.7A.1-009"]
def csgAtGateways (connected : Bool) (csg : Option Nat) : Option Nat :=
  if connected then csg else none

/-- The PCRF, if deployed, gives the CSG information reporting rules at attach and PDN
connectivity request. -/
@[req "REQ-23401-5.7A.1-010"]
def csgReportingRules (pcrfDeployed : Bool) (rules : List Nat) : List Nat :=
  if pcrfDeployed then rules else []

/-- The S-GW and P-GW can be helped by E-UTRAN reports when a Secondary RAT is used. -/
@[req "REQ-23401-5.7A.1-001"]
def assistanceUsable (secondaryRatUsed eutranReports : Bool) : Bool :=
  secondaryRatUsed && eutranReports

/-! ## Secondary RAT usage data reporting (clauses 5.7A.2 to 5.7A.4) -/

/-- Operator configuration of Secondary RAT usage reporting. -/
structure UsageFeature where
  enabled : Bool
  /-- eNodeBs of the PLMN that support the Secondary RAT and whether they report. -/
  enbSupports : List (Nat × Bool)
  deriving Repr

/-- A PLMN using the feature should ensure every Secondary RAT capable eNodeB reports. -/
@[req "REQ-23401-5.7A.2-001" "REQ-23401-5.7A.2-002"]
def featureConsistent (f : UsageFeature) : Bool :=
  !f.enabled || f.enbSupports.all (·.2)

/-- RAN Usage Data Report from the eNodeB to the MME, with optional location. -/
structure RanUsageReport where
  usage : List UsageData
  ecgi : Option Nat
  psCellId : Option Nat
  sinceRelease : Option Nat
  deriving DecidableEq, Repr

/-- Whether Dual Connectivity is or was active at this eNodeB. -/
inductive DcState where
  | never
  | active (psCell : Nat)
  | released (psCell : Nat) (elapsed : Nat)
  deriving DecidableEq, Repr

/-- The eNodeB supporting and configured for reporting sends the Secondary RAT usage
data, with the PSCell ID and, after release, the time elapsed. -/
@[req "REQ-23401-5.7A.3-006" "REQ-23401-5.7A.3-007" "REQ-23401-5.7A.3-004"]
def mkRanReport (supports configured : Bool) (ecgi : Option Nat) (dc : DcState)
    (usage : List UsageData) : Option RanUsageReport :=
  if supports && configured && !usage.isEmpty then
    some (match dc with
      | .never => ⟨usage, ecgi, none, none⟩
      | .active c => ⟨usage, ecgi, some c, none⟩
      | .released c t => ⟨usage, ecgi, some c, some t⟩)
  else none

theorem mkRanReport_unconfigured (s e d u) : mkRanReport s false e d u = none := by
  simp [mkRanReport]

/-- S1AP messages that can carry the usage data besides the dedicated report. -/
inductive UsageCarrier where
  | ranUsageReport | s1Release | erabModificationIndication | pathSwitch | handover
  deriving DecidableEq, Repr

/-- The usage data is sent to the MME in the message of the running procedure, with the
dedicated report otherwise. -/
@[req "REQ-23401-5.7A.3-001" "REQ-23401-5.7A.3-008"]
def usageCarrier (running : Option UsageCarrier) : UsageCarrier :=
  running.getD .ranUsageReport

/-- How the MME passes usage data to the S-GW. -/
structure MmeUsageForward where
  usage : List UsageData
  sgwMustNotProcess : Bool
  viaHandoverSignalling : Bool
  deriving DecidableEq, Repr

/-- The MME forwards the data, flags the S-GW not to process it on relocation where the
target S-GW receives it, and may use inter-RAT handover signalling when P-GW reporting
is inactive. -/
@[req "REQ-23401-5.7A.3-002" "REQ-23401-5.7A.3-003" "REQ-23401-5.7A.3-005"
  "REQ-23401-5.7A.3-009"]
def mmeForwardUsage (u : List UsageData) (sgwRelocation interRatHo pgwReporting : Bool) :
    MmeUsageForward :=
  { usage := u, sgwMustNotProcess := sgwRelocation
    viaHandoverSignalling := interRatHo && !pgwReporting }

/-- The S-GW sends a Change Notification with the usage data according to the flags and
its configuration. -/
@[req "REQ-23401-5.7A.3-010"]
def sgwChangeNotification (cfg : Bool) (f : MmeUsageForward) : Option (List UsageData) :=
  if cfg && !f.sgwMustNotProcess then some f.usage else none

theorem sgw_never_processes_when_flagged (c : Bool) (f : MmeUsageForward)
    (h : f.sgwMustNotProcess = true) : sgwChangeNotification c f = none := by
  simp [sgwChangeNotification, h]

/-- With a configured reporting interval, a periodic report is sent only when the timer
expires for a UE with ongoing reporting. -/
@[req "REQ-23401-5.7A.4-001"]
def periodicReport (interval : Option Nat) (sinceLast : Nat) (ongoing : Bool) : Bool :=
  match interval with
  | some i => ongoing && i ≤ sinceLast
  | none => false

theorem periodicReport_needs_expiry (i s : Nat) (h : s < i) (o : Bool) :
    periodicReport (some i) s o = false := by
  simp [periodicReport]; omega

#guard sgwReportToPgw true [(1, [5]), (2, [6])] [⟨6, 1, 2⟩] = [⟨2, [⟨6, 1, 2⟩]⟩]

end FiveGLean.TS23401
