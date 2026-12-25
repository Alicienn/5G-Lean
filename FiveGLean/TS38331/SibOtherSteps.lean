/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.IdleMeas
import FiveGLean.TS38331.SibReception

/-!
# TS 38.331 clauses 5.2.2.4.5 and 5.2.2.4.10 to 5.2.2.4.13

Steps of the SIB4, SIB9, SIB11 and SIB12 procedures that need more than the
declarations of `SibReception.lean`: the idle measurement configuration update
of clause 5.7.8.1a, the source of `gNB-ID-Length`, and the condition under
which the sidelink resources of SIB12 are used.
-/

namespace FiveGLean.TS38331.SibRx

open FiveGLean.Spec
open FiveGLean.TS38331.IdleMeas

/-- What `VarMeasIdleConfig` holds of the items that system information can
give. -/
structure IdleConfig (ε ν α γ : Type) where
  lists : CarrierLists ε ν
  validity : Stored Nat
  carriers : List (NrCarrier α)
  reselection : ReselectionConfig γ

/-- When the selected network is not reached through an NPN entry, the UE uses
the values of the PLMN entry that holds the selected PLMN. -/
@[req "REQ-38331-5.2.2.4.2-022"]
theorem plmn_entry_used (selected : Nat) (viaNpn : Bool) (npn plmn : List AccessEntry)
    (h : viaNpn = false ∨ npn.find? (·.identity == selected) = none) :
    accessEntry selected viaNpn npn plmn = plmn.find? (·.identity == selected) := by
  cases viaNpn
  · simp [accessEntry]
  · rcases h with h | h
    · simp at h
    · simp [accessEntry, h]

/-- On SIB4 or SIB11 the UE performs the actions of 5.7.8.1a: carrier lists,
validity duration, SSB configurations and reselection carriers. Each of them
tests the RRC state, and the first three that T331 is running. -/
@[req "REQ-38331-5.2.2.4.5-011" "REQ-38331-5.2.2.4.12-002"]
def idleConfigOnSib {ε ν α γ : Type} (st : IdleState)
    (eutraSupported nrSupported validitySupported reselectionSupported : Bool)
    (sibEutra : Option ε) (sibNr : Option ν) (sibValidity : Option Nat)
    (sib11 sib4 : List (SibCarrier α)) (sibCarriers : Option γ) (sibDuration : Option Nat)
    (c : IdleConfig ε ν α γ) : IdleConfig ε ν α γ :=
  { lists := updateLists st eutraSupported nrSupported sibEutra sibNr c.lists
    validity := updateValidity st validitySupported sibValidity c.validity
    carriers := c.carriers.map (updateSsb st sib11 sib4)
    reselection := updateReselection st reselectionSupported sibCarriers sibDuration
      c.reselection }

/-- The global gNB identity, the cell identity, the network identity and
`gNB-ID-Length` all coming from the same identity information entry: the first
NPN one for an NPN capable UE in an NPN-only cell, else the first PLMN one. -/
@[req "REQ-38331-5.2.2.4.10-003" "REQ-38331-5.2.2.4.10-004"]
def globalGnbIdOf (npnCapable npnOnly : Bool) (npn plmn : AccessEntry × Nat) : Nat × Nat :=
  let e := if npnCapable && npnOnly then npn else plmn
  globalGnbId npnCapable npnOnly npn.1 plmn.1 e.2

/-- With `sl-FreqInfoList` in SIB12, a UE configured for NR sidelink
communication uses the pools and the synchronization parameters. -/
@[req "REQ-38331-5.2.2.4.13-005" "REQ-38331-5.2.2.4.13-006" "REQ-38331-5.2.2.4.13-007"
  "REQ-38331-5.2.2.4.13-008"]
theorem sib12_uses_communication_resources (u : SlUe) (c : Sib12Content)
    (h : c.freqInfoList = true) :
    (u.rxCommunication = true → .useRxPool ∈ sib12Actions u c) ∧
      (u.txCommunication = true → .useTxPool ∈ sib12Actions u c ∧
        .measureCbr ∈ sib12Actions u c ∧ .useSync ∈ sib12Actions u c) := by
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp [sib12Actions, communicationActions, h, a]

/-- The same for SL-PRS measurement and transmission. -/
@[req "REQ-38331-5.2.2.4.13-009" "REQ-38331-5.2.2.4.13-010" "REQ-38331-5.2.2.4.13-011"
  "REQ-38331-5.2.2.4.13-012"]
theorem sib12_uses_positioning_resources (u : SlUe) (c : Sib12Content)
    (h : c.freqInfoList = true) :
    (u.prsMeasurement = true → .useRxPoolForPrs ∈ sib12Actions u c) ∧
      (u.prsTransmission = true → .useTxPoolForPrs ∈ sib12Actions u c ∧
        .measureCbrForPrs ∈ sib12Actions u c ∧ .useSyncForPositioning ∈ sib12Actions u c) := by
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp [sib12Actions, positioningActions, h, a]

/-- With `sl-FreqInfoList` in SIB12, a UE configured to transmit NR sidelink
discovery, for a kind whose field SIB12 includes, uses the discovery transmit
resources and the synchronization parameters. -/
@[req "REQ-38331-5.2.2.4.13-013" "REQ-38331-5.2.2.4.13-014" "REQ-38331-5.2.2.4.13-015"
  "REQ-38331-5.2.2.4.13-016"]
theorem sib12_uses_discovery_resources (u : SlUe) (c : Sib12Content)
    (h : c.freqInfoList = true) :
    (u.rxDiscovery = true → .useDiscoveryRxPool ∈ sib12Actions u c) ∧
      (u.txDiscovery = true → u.discoveryAllowed = true →
        .useDiscoveryTxPool ∈ sib12Actions u c ∧ .measureCbrForDiscovery ∈ sib12Actions u c ∧
          .useSyncForDiscovery ∈ sib12Actions u c) := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · simp [sib12Actions, discoveryActions, h, a]
  · simp [sib12Actions, discoveryActions, h, a, b]

/-- The two things a UE does with `sl-DRX-ConfigCommonGC-BC`. -/
inductive SlDrxStep where
  /-- Store the NR sidelink DRX configuration. -/
  | storeConfiguration
  /-- Configure lower layers to perform sidelink DRX operation for the named
  casts. -/
  | configureLowerLayers (groupcast broadcast : Bool)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.13-020"]
def sib12Drx (c : Sib12Content) : List SlDrxStep :=
  if c.drxConfig then [.storeConfiguration, .configureLowerLayers true true] else []

/-- The timers whose values an L2 U2N Remote UE takes from system
information. -/
inductive RemoteTimer where
  | t300
  | t301
  | t319
  deriving Repr, DecidableEq

/-- An L2 U2N Remote UE takes each of T300, T301 and T319 from SIB12 when
SIB12 includes `sl-TimersAndConstantsRemoteUE`, else from SIB1. -/
@[req "REQ-38331-5.2.2.4.13-021" "REQ-38331-5.2.2.4.13-022"]
def remoteTimerSources (u : SlUe) (c : Sib12Content) : List (RemoteTimer × TimerSource) :=
  match timerSource u c with
  | some source => [(.t300, source), (.t301, source), (.t319, source)]
  | none => []

end FiveGLean.TS38331.SibRx
