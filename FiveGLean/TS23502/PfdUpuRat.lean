/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: PFD management, UE parameter update and Secondary RAT usage reports
(clauses 4.18, 4.20 and 4.21)
-/

namespace FiveGLean.TS23502.PfdUpuRat

open FiveGLean.Spec

/-- PFDs of one application. -/
structure PfdSet where
  app : Nat
  pfds : List Nat
  deriving DecidableEq, Repr

/-- How a management request changes the PFDs. -/
inductive PfdOp where
  | replaceAll
  | partialUpdate
  | remove
  deriving DecidableEq, Repr

/-- One change to the PFDs of one application. -/
def applyPfd (store : List PfdSet) (op : PfdOp) (u : PfdSet) : List PfdSet :=
  match op with
  | .replaceAll => store.filter (·.app != u.app) ++ [u]
  | .partialUpdate =>
      store.map fun s =>
        if s.app == u.app then { s with pfds := s.pfds ++ u.pfds.filter (!s.pfds.contains ·) }
        else s
  | .remove => store.filter (·.app != u.app)

/-- Removal leaves no PFDs for the application. -/
theorem applyPfd_remove (store : List PfdSet) (u s : PfdSet)
    (h : s ∈ applyPfd store .remove u) : s.app ≠ u.app := by
  simp [applyPfd] at h
  exact h.2

/-- What a PFD management transaction covers. -/
inductive PfdScope where
  | allApplications (sets : List PfdSet)
  | applications (sets : List PfdSet)
  | subsets (changes : List (PfdOp × PfdSet))
  deriving DecidableEq, Repr

/-- The complete list of the PFDs of all applications, the complete list of some
applications, or subsets of the PFDs of single applications may be managed. -/
@[req "REQ-23502-4.18.3.2-001"]
def managePfds (store : List PfdSet) : PfdScope → List PfdSet
  | .allApplications sets => sets
  | .applications sets => sets.foldl (fun acc u => applyPfd acc .replaceAll u) store
  | .subsets changes => changes.foldl (fun acc c => applyPfd acc c.1 c.2) store

/-- The SMF may retrieve the PFDs of one or more Application Identifiers in one
request. -/
@[req "REQ-23502-4.18.3.1-001"]
def fetchPfds (store : List PfdSet) (apps : List Nat) : List PfdSet :=
  store.filter fun s => apps.contains s.app

/-- Nnef_PFDManagement_Notify to one SMF. -/
structure PfdNotify where
  smf : Nat
  content : PfdSet
  op : PfdOp
  deriving DecidableEq, Repr

/-- The NEF (PFDF) notifies each SMF to which the PFDs shall be provided, with the
Application Identifier, the PFDs and the operation. -/
@[req "REQ-23502-4.18.3.2-002"]
def pfdNotifications (smfs : List Nat) (content : PfdSet) (op : PfdOp) : List PfdNotify :=
  smfs.map fun s => ⟨s, content, op⟩

/-- Time at which the NEF (PFDF) distributes a PFD: it may delay, but within the
Allowed Delay. -/
@[req "REQ-23502-4.18.3.2-003" "REQ-23502-4.18.3.2-004"]
def distributionDelay (wanted : Nat) (allowed : Option Nat) : Nat :=
  match allowed with
  | some d => min wanted d
  | none => wanted

/-- The delay never exceeds the Allowed Delay. -/
theorem delay_bounded (w d : Nat) : distributionDelay w (some d) ≤ d :=
  Nat.min_le_right w d

/-- The list of a request with an Allowed Delay is to be provisioned within that
delay to every SMF subscribed to PFD management: (SMF, latest time). -/
@[req "REQ-23502-4.18.2.1-001"]
def provisioningDeadlines (subscribedSmfs : List Nat) (received : Nat) (allowed : Option Nat) :
    List (Nat × Nat) :=
  match allowed with
  | some d => subscribedSmfs.map (·, received + d)
  | none => []

/-- The NEF (PFDF) may subscribe to the NWDAF for PFD Determination analytics of
the Application Identifier. -/
@[req "REQ-23502-4.18.2.1-002"]
def pfdAnalyticsSubscription (subscribe : Bool) (app : Nat) : Option (String × Nat) :=
  if subscribe then some ("PFD Determination", app) else none

/-- The NEF (PFDF) may forward new or updated PFDs to the UPF through the SMF:
hops with the content. -/
@[req "REQ-23502-4.18.2.2-001"]
def forwardToUpf (forward : Bool) (smf upf : Nat) (content : PfdSet) :
    List (Nat × PfdSet) :=
  if forward then [(smf, content), (upf, content)] else []

/-- Content of the UE parameters update data. -/
structure UpuData where
  defaultNssai : Option (List Nat) := none
  routingIndicator : Option Nat := none
  disasterRoaming : Option Bool := none
  disasterRoamingEps : Option Bool := none
  disasterPlmnLists : Option Bool := none
  ackRequested : Bool := false
  reregistrationRequested : Bool := false
  deriving DecidableEq, Repr

/-- Where a parameter is stored in the UE. -/
inductive Consumer where
  | me
  | usim
  deriving DecidableEq, Repr

/-- Final consumer of the Routing Indicator: the USIM when the credential is
stored there, else the ME. -/
@[req "REQ-23502-4.20.1-003"]
def routingConsumer (credentialOnUsim : Bool) : Consumer :=
  if credentialOnUsim then .usim else .me

/-- The Default Configured NSSAI of the update data, with its final consumer, the
ME. -/
@[req "REQ-23502-4.20.1-002"]
def defaultNssaiDelivery (d : UpuData) : Option (Consumer × List Nat) :=
  d.defaultNssai.map (Consumer.me, ·)

/-- The update data may carry the "UE acknowledgement requested" and the
"re-registration requested" indications. -/
@[req "REQ-23502-4.20.1-007" "REQ-23502-4.20.1-008"]
def withIndications (d : UpuData) (ack reregistration : Bool) : UpuData :=
  { d with ackRequested := ack, reregistrationRequested := reregistration }

/-- UE support indications. -/
structure MintSupport where
  mint : Bool
  mintEps : Bool
  disasterRoamingRegistered : Bool
  deriving DecidableEq, Repr

/-- The disaster roaming indications are sent only to UEs that support them or are
registered for Disaster Roaming. -/
@[req "REQ-23502-4.20.1-004" "REQ-23502-4.20.1-005" "REQ-23502-4.20.1-006"]
def disasterData (s : MintSupport) (enabled enabledEps lists : Bool) : UpuData :=
  { disasterRoaming := if s.mint || s.disasterRoamingRegistered then some enabled else none,
    disasterRoamingEps := if s.mintEps then some enabledEps else none,
    disasterPlmnLists :=
      if s.mint || s.mintEps || s.disasterRoamingRegistered then some lists else none }

/-- UDM decision after a Routing Indicator update. -/
@[req "REQ-23502-4.20.2-001"]
def requestReregistration (indicatorUpdated supported : Bool) (d : UpuData) : UpuData :=
  if indicatorUpdated && !supported then { d with reregistrationRequested := true } else d

/-- For a Routing Indicator update with a supported value, an acknowledgement
requested and no re-registration, the UDM on reception of the acknowledgement
notifies the AMF with Nudm_SDM_Notification of the new data. -/
@[req "REQ-23502-4.20.2-002"]
def notifyAmfOnAck (supported : Bool) (d : UpuData) (ackReceived : Bool) :
    Option (String × Nat) :=
  if supported && d.ackRequested && !d.reregistrationRequested && ackReceived then
    d.routingIndicator.map ("Nudm_SDM_Notification", ·)
  else none

/-- Messages of the NG-RAN that carry Secondary RAT usage data. -/
inductive RanMessage where
  | ranUsageDataReport
  | other (name : String)
  deriving DecidableEq, Repr

/-- The two reporting procedures. -/
inductive ReportLeg where
  | ranToAmf
  | amfToSmf
  deriving DecidableEq, Repr

/-- The procedure from NG-RAN to AMF, and the one from AMF to SMF, may be used to
report Secondary RAT usage data. -/
@[req "REQ-23502-4.21-001" "REQ-23502-4.21-002"]
def reportLegs (useRanProcedure useAmfProcedure : Bool) : List ReportLeg :=
  (if useRanProcedure then [.ranToAmf] else []) ++ (if useAmfProcedure then [.amfToSmf] else [])

/-- An NG-RAN with Dual Connectivity and reporting configured sends, when the
conditions for it are met, a RAN Usage Data Report with the data to the AMF. -/
@[req "REQ-23502-4.21-003"]
def usageReport (dualConnectivity configured conditionsMet : Bool) (data : Nat) :
    Option (RanMessage × Nat) :=
  if dualConnectivity && configured && conditionsMet then some (.ranUsageDataReport, data)
  else none

/-- Such an NG-RAN also includes the data in other messages to the AMF, under the
conditions of those messages. -/
@[req "REQ-23502-4.21-004"]
def usageInMessage (dualConnectivity configured conditionsMet : Bool) (message : String)
    (data : Nat) : RanMessage × Option Nat :=
  (.other message,
   if dualConnectivity && configured && conditionsMet then some data else none)

/-- Nothing is reported unless the NG-RAN is configured to report. -/
theorem no_report_unconfigured (d c : Bool) (n : Nat) : usageReport d false c n = none := by
  simp [usageReport]

end FiveGLean.TS23502.PfdUpuRat
