/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: AM and SM policy association procedures (clauses 4.16.1 to 4.16.6)

A policy association is a small state machine between a consumer (AMF or SMF)
and a PCF. Optional behaviour ("may") is modelled by a flag of the PCF policy,
so that every variant of the text is reachable.
-/

namespace FiveGLean.TS23502.PolicyAssociation

open FiveGLean.Spec

/-- Local policy of a PCF: which of the optional interactions it performs. -/
structure PcfPolicy where
  usesUdr : Bool
  subscribesUdr : Bool
  usesNwdaf : Bool
  usesChf : Bool
  registersBsf : Bool
  storesCounters : Bool
  roaming : Bool
  deriving DecidableEq, Repr

/-- Interactions of the PCF with its peers. -/
inductive Action where
  | udrQuery
  | udrSubscribe
  | udrUnsubscribe
  | udrStoreCounters
  | nwdafSubscribe
  | nwdafUnsubscribe
  | chfInitialReport
  | chfModifyReport
  | chfTerminateReport
  | bsfRegister
  | bsfUpdate
  | bsfDeregister
  | notifyEventSubscribers
  | answer
  | reject
  deriving DecidableEq, Repr

/-- Access and mobility data the AMF puts in the create request. -/
structure AmRequest where
  supi : Nat
  mandatory : List String
  optional : List String
  nwdafInstance : Option Nat := none
  deriving DecidableEq, Repr

/-- The create request carries the SUPI and the subscribed data retrieved from
the UDM, and may add the NWDAF instance serving the UE. -/
@[req "REQ-23502-4.16.1.2-001" "REQ-23502-4.16.1.2-002"]
def amRequest (supi : Nat) (subscribed optional : List String) (nwdaf : Option Nat) :
    AmRequest :=
  { supi, mandatory := subscribed, optional, nwdafInstance := nwdaf }

/-- AM Policy Association Establishment at the PCF. -/
@[req "REQ-23502-4.16.1.2-003" "REQ-23502-4.16.1.2-004" "REQ-23502-4.16.1.2-005"
  "REQ-23502-4.16.1.2-006"]
def establishAm (p : PcfPolicy) : List Action :=
  (if p.usesUdr then [.udrQuery] else []) ++
  (if p.subscribesUdr && !p.roaming then [.udrSubscribe] else []) ++
  (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++
  (if p.registersBsf then [.bsfRegister] else []) ++ [.answer]

/-- The (V-)PCF may register in the BSF at the establishment. -/
@[req "REQ-23502-4.16.1.2-007" "REQ-23502-4.16.2.0-001" "REQ-23502-4.16.3.1-001"]
def spendingLimitInteraction (p : PcfPolicy) : Bool := p.usesChf && !p.roaming

/-- What triggers a modification of the AM association. -/
inductive AmTrigger where
  | amfTrigger (countersChanged : Bool)
  | relocation (nwdaf : Option Nat)
  | pcfEvent
  | analytics
  deriving DecidableEq, Repr

/-- AM Policy Association Modification, AMF or PCF initiated. -/
@[req "REQ-23502-4.16.2.1.1-001" "REQ-23502-4.16.2.1.1-002" "REQ-23502-4.16.2.1.2-002"
  "REQ-23502-4.16.2.1.2-003"]
def modifyAm (p : PcfPolicy) : AmTrigger → List Action
  | .amfTrigger changed =>
      (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++
      (if changed && p.usesChf && !p.roaming then [.chfModifyReport] else []) ++ [.answer]
  | .relocation _ =>
      (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++ [.answer]
  | .pcfEvent => [.answer]
  | .analytics => (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++ [.answer]

/-- Fields the AMF may add when the AMF is relocated, and the updated decision
returned by the (V-)PCF. -/
@[req "REQ-23502-4.16.2.1.2-001" "REQ-23502-4.16.2.1.2-004" "REQ-23502-4.16.2.1.2-005"]
def relocationRequest (triggers : List String) (nwdaf : Option Nat) :
    List String × Option Nat := (triggers, nwdaf)

/-- Access and mobility policy items that an update may carry. -/
inductive AmItem where
  | serviceAreaRestriction
  | ueAmbr
  | rfspIndex
  | rfspValidity
  | sliceReplacement
  | astiIndication
  | timeSyncErrorBudget
  | clockQualityDetail
  | clockQualityAcceptance
  deriving DecidableEq, Repr

/-- A PCF initiated update is triggered by an internal event or by analytics and
carries the listed policy items; the PCF may subscribe to another analytics. -/
@[req "REQ-23502-4.16.2.2-001" "REQ-23502-4.16.2.2-002" "REQ-23502-4.16.2.2-003"
  "REQ-23502-4.16.2.2-004"]
def amUpdate (items : List AmItem) (byAnalytics resubscribe : Bool) :
    List AmItem × List Action :=
  (items, if byAnalytics && resubscribe then [.nwdafSubscribe] else [])

/-- AM Policy Association Termination initiated by the AMF. A PCF that subscribed
to policy counters, which only happens without roaming, unsubscribes. -/
@[req "REQ-23502-4.16.3.2-001" "REQ-23502-4.16.3.2-002" "REQ-23502-4.16.3.2-003"]
def terminateAm (p : PcfPolicy) : List Action :=
  (if p.usesNwdaf && !p.roaming then [.nwdafUnsubscribe] else []) ++
  (if p.registersBsf then [.bsfDeregister] else []) ++
  (if p.usesChf && !p.roaming then [.chfTerminateReport] else []) ++
  (if p.storesCounters then [.udrStoreCounters] else []) ++ [.answer]

/-- Inputs of the SM Policy Association establishment at the PCF. -/
structure SmContext where
  dnnExplicitlySubscribed : Bool
  validationSatisfied : Bool
  deriving DecidableEq, Repr

/-- Where the PDU Session policy control data comes from. -/
inductive SmData where
  | udr
  | local
  deriving DecidableEq, Repr

/-- A DNN that is not explicitly subscribed allows local configuration. -/
@[req "REQ-23502-4.16.4-001"]
def smData (c : SmContext) : SmData :=
  if c.dnnExplicitlySubscribed then .udr else .local

/-- SM Policy Association establishment. -/
@[req "REQ-23502-4.16.4-002" "REQ-23502-4.16.4-003" "REQ-23502-4.16.4-004"
  "REQ-23502-4.16.4-005"]
def establishSm (p : PcfPolicy) (c : SmContext) : List Action :=
  if !c.validationSatisfied then [.reject]
  else
    (if p.subscribesUdr && smData c == .udr then [.udrSubscribe] else []) ++
    (if p.registersBsf then [.bsfRegister] else []) ++
    (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++
    [.notifyEventSubscribers, .answer]

/-- The create response carries the policy information; in the non-roaming case
the PCF may also subscribe to analytics, and the modification may be started by
either side. -/
@[req "REQ-23502-4.16.4-006" "REQ-23502-4.16.4-007" "REQ-23502-4.16.5.0-001"]
def modificationInitiators : List String := ["SMF", "PCF"]

/-- What the SMF does when its stored PCF instance cannot be reached. -/
inductive PcfChoice where
  | same (id : Nat)
  | other (id : Nat)
  deriving DecidableEq, Repr

/-- When the NRF reports the stored PCF unreachable, the SMF queries for the PCF
set and selects another instance; the new PCF updates the BSF binding. -/
@[req "REQ-23502-4.16.5.1-001" "REQ-23502-4.16.5.1-002" "REQ-23502-4.16.5.1-010"]
def selectPcf (stored : Nat) (reachable : Nat → Bool) (pcfSet : List Nat) :
    Option PcfChoice :=
  if reachable stored then some (.same stored)
  else (pcfSet.find? fun i => i != stored && reachable i).map .other

/-- Address of a PDU Session towards the time sensitive network functions. -/
inductive SessionAddress where
  | macAddress (mac : Nat)
  | ipv4Private (ip dnn snssai : Nat)
  | ip (addr : Nat)
  deriving DecidableEq, Repr

/-- AF session requested by the TSN AF or the TSCTSF for a new bridge or router
notification. -/
structure AfSession where
  address : SessionAddress
  subscribeBridgeInfo : Bool
  portManagementContainer : Option (Nat × List UInt8) := none
  deriving DecidableEq, Repr

/-- Without an AF session for the PDU Session, the TSN AF (Ethernet DS-TT MAC) or
the TSCTSF (MAC or IP address, with DNN and S-NSSAI for private IPv4) creates
one. -/
@[req "REQ-23502-4.16.5.1-003" "REQ-23502-4.16.5.1-004" "REQ-23502-4.16.5.1-005"
  "REQ-23502-4.16.5.1-006"]
def onBridgeNotification (existing : Option AfSession) (a : SessionAddress) : AfSession :=
  existing.getD { address := a, subscribeBridgeInfo := true }

/-- The creation request may carry a port or user plane management information
container with its port number. -/
@[req "REQ-23502-4.16.5.1-007"]
def withContainer (s : AfSession) (port : Nat) (c : List UInt8) : AfSession :=
  { s with portManagementContainer := some (port, c) }

/-- SMF initiated modification at the PCF. -/
@[req "REQ-23502-4.16.5.1-008" "REQ-23502-4.16.5.1-009" "REQ-23502-4.16.5.1-011"]
def onSmfModification (p : PcfPolicy) (countersChanged newInstance : Bool) : List Action :=
  (if newInstance then [.bsfUpdate] else []) ++
  (if countersChanged && p.usesChf then [.chfModifyReport] else []) ++
  (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++ [.answer]

/-- Peers that may trigger a PCF initiated modification. -/
inductive Peer where
  | internal
  | af (bdtReference : Option Nat)
  | nwdaf
  | chf
  | udr
  | tsctsf
  deriving DecidableEq, Repr

/-- PCF initiated SM Policy Association modification: the PCF decides updated
policy information and may query the BDT policy of an AF reference. -/
@[req "REQ-23502-4.16.5.2-001" "REQ-23502-4.16.5.2-002" "REQ-23502-4.16.5.2-004"
  "REQ-23502-4.16.5.2-006"]
def onPcfModification (p : PcfPolicy) (trigger : Peer) : List Action :=
  (match trigger with
   | .af (some _) => [.udrQuery]
   | _ => []) ++
  (if p.usesNwdaf && !p.roaming && trigger == .nwdaf then [.nwdafSubscribe] else []) ++ [.answer]

/-- A change of policy counter reporting uses the spending limit retrieval, and a
new analytics ID may be subscribed. -/
@[req "REQ-23502-4.16.5.2-003" "REQ-23502-4.16.5.2-005"]
def pcfCounterChange (p : PcfPolicy) (changed : Bool) : List Action :=
  if changed && p.usesChf then [.chfModifyReport] else []

/-- Who terminates an SM Policy Association. -/
inductive Terminator where
  | pcf
  | smf
  deriving DecidableEq, Repr

/-- The PCF asks for the release with an update notification; the SMF deletes the
association. -/
@[req "REQ-23502-4.16.6-001" "REQ-23502-4.16.6-002" "REQ-23502-4.16.6-003"
  "REQ-23502-4.16.6-004"]
def terminationMessage : Terminator → String
  | .pcf => "Npcf_SMPolicyControl_UpdateNotify"
  | .smf => "Npcf_SMPolicyControl_Delete"

/-- State of the subscriber's other sessions at a termination. -/
structure Remaining where
  sessionsNeedingCounters : Nat
  sessionsOnSlice : Nat
  deriving DecidableEq, Repr

/-- PCF actions on the deletion of an SM Policy Association. -/
@[req "REQ-23502-4.16.6-005" "REQ-23502-4.16.6-006" "REQ-23502-4.16.6-007"
  "REQ-23502-4.16.6-008"]
def terminateSm (p : PcfPolicy) (r : Remaining) : List Action :=
  (if p.registersBsf then [.bsfDeregister] else []) ++ [.notifyEventSubscribers] ++
  (if p.usesNwdaf && !p.roaming then [.nwdafUnsubscribe] else []) ++
  (if p.usesChf then
     [if r.sessionsNeedingCounters == 0 then .chfTerminateReport else .chfModifyReport]
   else []) ++
  (if p.storesCounters then [.udrStoreCounters] else []) ++
  (if p.subscribesUdr && r.sessionsOnSlice == 0 then [.udrUnsubscribe] else []) ++ [.answer]

/-- The reporting to the CHF is released when no session needs it, otherwise
modified; the counters may be stored and the UDR subscription removed. -/
@[req "REQ-23502-4.16.6-009" "REQ-23502-4.16.6-010" "REQ-23502-4.16.6-011"]
theorem lastSession_releases_counters (p : PcfPolicy) (r : Remaining)
    (hc : p.usesChf = true) (h0 : r.sessionsNeedingCounters = 0) :
    Action.chfTerminateReport ∈ terminateSm p r := by
  simp [terminateSm, hc, h0]

/-- No subscription to policy counters survives the AM Policy Association. -/
theorem terminateAm_releases_counters (p : PcfPolicy)
    (h : spendingLimitInteraction p = true) : Action.chfTerminateReport ∈ terminateAm p := by
  simp only [spendingLimitInteraction, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  simp [terminateAm, h.1, h.2]

/-- A rejected SM association has no effect at any peer. -/
theorem rejected_no_side_effect (p : PcfPolicy) (c : SmContext)
    (h : c.validationSatisfied = false) : establishSm p c = [.reject] := by
  simp [establishSm, h]

/-- In roaming, the V-PCF never subscribes to the NWDAF at the AM establishment. -/
theorem roaming_no_analytics (p : PcfPolicy) (h : p.roaming = true) :
    Action.nwdafSubscribe ∉ establishAm p := by
  cases p; simp_all [establishAm]

end FiveGLean.TS23502.PolicyAssociation
