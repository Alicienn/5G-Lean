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

/-- The SMF may manage the complete list, the list of some applications, or a
subset of the PFDs of single applications. -/
@[req "REQ-23502-4.18.3.1-001" "REQ-23502-4.18.3.2-001" "REQ-23502-4.18.3.2-002"]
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

/-- Time at which the NEF (PFDF) distributes a PFD: it may delay, but within the
Allowed Delay. -/
@[req "REQ-23502-4.18.2.1-001" "REQ-23502-4.18.3.2-003" "REQ-23502-4.18.3.2-004"]
def distributionDelay (wanted : Nat) (allowed : Option Nat) : Nat :=
  match allowed with
  | some d => min wanted d
  | none => wanted

/-- The delay never exceeds the Allowed Delay. -/
theorem delay_bounded (w d : Nat) : distributionDelay w (some d) ≤ d :=
  Nat.min_le_right w d

/-- The NEF may subscribe to PFD determination analytics and forward new or
updated PFDs to the UPF through the SMF. -/
@[req "REQ-23502-4.18.2.1-002" "REQ-23502-4.18.2.2-001"]
def forwardPfds (useAnalytics : Bool) (determined : List Nat) : List Nat :=
  if useAnalytics then determined else []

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

/-- Final consumer of the Routing Indicator follows where the credential is
stored; the other parameters are for the ME. -/
@[req "REQ-23502-4.20.1-001" "REQ-23502-4.20.1-002" "REQ-23502-4.20.1-003"]
def routingConsumer (credentialOnUsim : Bool) : Consumer :=
  if credentialOnUsim then .usim else .me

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
@[req "REQ-23502-4.20.1-007" "REQ-23502-4.20.1-008" "REQ-23502-4.20.2-001"]
def requestReregistration (indicatorUpdated supported : Bool) (d : UpuData) : UpuData :=
  if indicatorUpdated && !supported then { d with reregistrationRequested := true } else d

/-- With a supported new Routing Indicator, an acknowledgement and no
re-registration, the UDM notifies the AMF on reception of the acknowledgement. -/
@[req "REQ-23502-4.20.2-002"]
def notifyAmfOnAck (supported : Bool) (d : UpuData) (ackReceived : Bool) : Bool :=
  supported && d.ackRequested && !d.reregistrationRequested && ackReceived

/-- Secondary RAT usage report path. -/
inductive ReportHop where
  | ranToAmf
  | amfToSmf
  deriving DecidableEq, Repr

/-- An NG-RAN with Dual Connectivity and reporting configured sends usage data to
the AMF, in a RAN Usage Data Report or in other messages, and the AMF passes it to
the SMF. -/
@[req "REQ-23502-4.21-001" "REQ-23502-4.21-002" "REQ-23502-4.21-003"
  "REQ-23502-4.21-004"]
def usageReportPath (dualConnectivity configured hasData : Bool) : List ReportHop :=
  if dualConnectivity && configured && hasData then [.ranToAmf, .amfToSmf] else []

/-- Nothing reaches the SMF unless the NG-RAN is configured to report. -/
theorem no_report_unconfigured (d h : Bool) : usageReportPath d false h = [] := by
  simp [usageReportPath]

end FiveGLean.TS23502.PfdUpuRat
