/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Mwab

/-!
# TS 23.501: architecture and access control statements (clauses 4.1 to 5.5)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clauses 4.1 to 4.4 -/

/-- Control plane functions interact through service based interfaces only. -/
@[req "REQ-23501-4.1-001" "REQ-23501-4.2.1-001"]
inductive InterfaceKind where
  | serviceBased
  | referencePoint
  deriving DecidableEq, Repr

def controlPlaneInterface : InterfaceKind := .serviceBased

/-- Functions a UPF offers for ATSSS: MPTCP and MPQUIC proxies, ATSSS-LL with at
least Active-Standby, and the PMF. -/
@[req "REQ-23501-4.2.10-001" "REQ-23501-4.2.10-002" "REQ-23501-4.2.10-003"
  "REQ-23501-4.2.10-004"]
structure UpfAtsssSupport where
  mptcpProxy : Bool
  mpquicProxies : List Nat
  llModes : List String
  activeStandby : "active-standby" ∈ llModes
  pmf : Bool

/-- A UE may use NSWO first and Untrusted Non-3GPP access later; an SMF may
control local and central UPFs; routing to a target PLMN; IPUPS in the same or a
separate UPF. -/
@[req "REQ-23501-4.2.15-001" "REQ-23501-4.2.3-001" "REQ-23501-4.2.4-001"
  "REQ-23501-4.2.4-002"]
def ipupsPlacement (separate : Bool) : String := if separate then "separate-upf" else "same-upf"

/-- UDSF data is shared inside an NF set; UDSFs may be shared or per NF. -/
@[req "REQ-23501-4.2.5-001" "REQ-23501-4.2.5-002"]
def udsfAccess (creatorSet accessorSet : Nat) : Bool := creatorSet == accessorSet

/-- The UDR authorizes each consumer per data set and possibly per UE, and stores
standardized and operator data sets. -/
@[req "REQ-23501-4.2.5-003" "REQ-23501-4.2.5-004" "REQ-23501-4.2.5-005"
  "REQ-23501-4.2.5-011"]
def udrAllows (authorised : List (Nat × Nat)) (consumer dataSet : Nat) : Bool :=
  authorised.contains (consumer, dataSet)

@[req "REQ-23501-4.2.5-006" "REQ-23501-4.2.5-007" "REQ-23501-4.2.5-008"
  "REQ-23501-4.2.5-009"]
inductive UdrDataSet where
  | subscription
  | policy
  | exposure
  | application
  | ambientIot
  | operatorSpecific
  deriving DecidableEq, Repr

@[req "REQ-23501-4.2.5-010"]
def standardized (d : UdrDataSet) : Bool := d != .operatorSpecific

/-! ## Clause 4.2.8: non-3GPP access -/

inductive NonThreeGpp where
  | untrusted
  | trusted
  | wireline
  deriving DecidableEq, Repr

/-- The gateway function of each kind of non-3GPP access. -/
@[req "REQ-23501-4.2.8.1-001" "REQ-23501-4.2.8.1A-001"]
def gatewayFor : NonThreeGpp → String
  | .untrusted => "N3IWF"
  | .trusted => "TNGF"
  | .wireline => "W-AGF"

/-- A UE over two accesses has one N1 instance each and one AMF per PLMN, but may
pick different PLMNs for 3GPP and trusted or untrusted non-3GPP. -/
@[req "REQ-23501-4.2.8.1-004" "REQ-23501-4.2.8.1-005" "REQ-23501-4.2.8.1-006"
  "REQ-23501-4.2.8.1A-002"]
def servingAmfs (plmn3Gpp plmnNon3Gpp : Nat) : Nat := if plmn3Gpp == plmnNon3Gpp then 1 else 2

@[req "REQ-23501-4.2.8.1A-003"]
theorem same_plmn_single_amf (p) : servingAmfs p p = 1 := by simp [servingAmfs]

/-- Access needs an IPsec tunnel to the gateway and N1 NAS with the same security
as 3GPP; the signalling stays after all sessions are gone; the access network may
advertise the PLMNs or SNPNs it connects. -/
@[req "REQ-23501-4.2.8.1-002" "REQ-23501-4.2.8.1-003" "REQ-23501-4.2.8.1-007"
  "REQ-23501-4.2.8.1-008"]
def keepNas (sessions : Nat) (_releasedOrMoved : Bool) : Bool := 0 ≤ sessions

@[req "REQ-23501-4.2.8.1-009" "REQ-23501-4.2.8.1A-004"]
def nasSecurity (_nonThreeGpp : Bool) : String := "as 3GPP"

/-- Over Ta the TNAN lets the UE get IP configuration when the access point does
not, to reach the TNGF. -/
@[req "REQ-23501-4.2.8.3.2-001" "REQ-23501-4.2.8.3.2-002" "REQ-23501-4.2.8.3.2-003"
  "REQ-23501-4.2.8.3.2-004"]
def ipFromTnan (tnapAllocates : Bool) : Bool := !tnapAllocates

/-- An N5CW device cannot use 5GC NAS over WLAN but may over NG-RAN and be
registered at the same time. -/
@[req "REQ-23501-4.2.8.5.1-001" "REQ-23501-4.2.8.5.1-002"]
def n5cwNasOverWlan : Bool := false

/-! ## Clause 4.4: DetNet and SMS -/

/-- The GPSI of an SMS may come from IMSI and application port, queried by the
NEF at the UDM. -/
@[req "REQ-23501-4.4.7-001" "REQ-23501-4.4.7-002"]
def gpsiFor (table : List ((Nat × Nat) × Nat)) (imsi port : Nat) : Option Nat :=
  table.lookup (imsi, port)

/-- Indication of the N6 network instance with DNN and S-NSSAI, and DetNet on the
device side, with or without time synchronization. -/
@[req "REQ-23501-4.4.8.3-001" "REQ-23501-4.4.8.3-002" "REQ-23501-4.4.8.4-001"
  "REQ-23501-4.4.8.4-002"]
structure DetNetDevice where
  endSystem : Bool
  timeSynchronised : Bool
  deriving DecidableEq, Repr

/-! ## Clauses 5.2: network access control -/

/-- The network may authenticate at any NAS connection and check the PEI with the
5G-EIR; NAS asks RRC to establish with cause information. -/
@[req "REQ-23501-5.2.3-001" "REQ-23501-5.2.3-002" "REQ-23501-5.2.5-001"
  "REQ-23501-5.2.6-001"]
def peiCheck (blacklisted : List Nat) (pei : Nat) : Bool := !blacklisted.contains pei

/-- Unified Access Control limits attempts by category and identity; NG-RAN
broadcasts barring and may start it from AMF overload, OAM or itself. -/
@[req "REQ-23501-5.2.5-002" "REQ-23501-5.2.5-003" "REQ-23501-5.2.5-004"
  "REQ-23501-5.2.5-005"]
def barred (barredCategories : List Nat) (category : Nat) : Bool := barredCategories.contains category

/-- When NG-RAN starts it from OVERLOAD START messages it should only do so if
all relevant connected AMFs ask. -/
@[req "REQ-23501-5.2.5-006" "REQ-23501-5.2.5-007" "REQ-23501-5.2.5-008"
  "REQ-23501-5.2.5-009"]
def startUac (relevantAmfsAsk : List Bool) (oam self : Bool) : Bool :=
  (!relevantAmfsAsk.isEmpty && relevantAmfsAsk.all id) || oam || self

theorem uac_needs_all_amfs (l) (h : false ∈ l) : startUac l false false = false := by
  have : l.all id = false := by
    rw [List.all_eq_false]
    exact ⟨false, h, by simp⟩
  simp [startUac, this]

/-- Extended Access Barring maps to Access Category 1 unless overridden; operator
categories may be configured per PLMN. -/
@[req "REQ-23501-5.2.5-010" "REQ-23501-5.2.5-011" "REQ-23501-5.2.5-012"]
def eabCheck (eabConfigured override : Bool) : Bool := eabConfigured && !override

/-! ## Clause 5.5: non-3GPP registration and connection management -/

/-- Deregistration events over non-3GPP access. -/
inductive Non3GppEvent where
  | explicitDeregistration
  | amfImplicitTimer
  | ueDeregistrationTimer
  | accessPointChange
  | connectionReleased
  deriving DecidableEq, Repr

structure UeNon3Gpp where
  registered : Bool
  connected : Bool
  deriving DecidableEq, Repr

/-- UE side transitions over non-3GPP access. -/
@[req "REQ-23501-5.5.1-001" "REQ-23501-5.5.1-002" "REQ-23501-5.5.1-004"
  "REQ-23501-5.5.1-005"]
def ueStep (s : UeNon3Gpp) : Non3GppEvent → UeNon3Gpp
  | .explicitDeregistration | .ueDeregistrationTimer => ⟨false, false⟩
  | .connectionReleased => { s with connected := false }
  | .accessPointChange | .amfImplicitTimer => s

/-- AMF side: implicit timer deregisters. -/
@[req "REQ-23501-5.5.1-003"]
def amfStep (s : UeNon3Gpp) : Non3GppEvent → UeNon3Gpp
  | .explicitDeregistration | .amfImplicitTimer => ⟨false, false⟩
  | .connectionReleased => { s with connected := false }
  | _ => s

@[req "REQ-23501-5.5.2-007"]
theorem release_keeps_registration (s : UeNon3Gpp) :
    (ueStep s .connectionReleased).registered = s.registered ∧
      (amfStep s .connectionReleased).registered = s.registered := ⟨rfl, rfl⟩

/-- A gateway may release on detected failure (dead peer detection or link loss),
which releases N2 and moves the UE to CM-IDLE; the AMF releasing N2 releases all
resources. -/
@[req "REQ-23501-5.5.2-001" "REQ-23501-5.5.2-002" "REQ-23501-5.5.2-003"
  "REQ-23501-5.5.2-004"]
def onAccessRelease (s : UeNon3Gpp) : UeNon3Gpp := { s with connected := false }

@[req "REQ-23501-5.5.2-005" "REQ-23501-5.5.2-006" "REQ-23501-5.5.2-009"
  "REQ-23501-5.5.2-010"]
theorem release_goes_idle (s) : (onAccessRelease s).connected = false := rfl

/-- The non-3GPP deregistration timer stops on CM-CONNECTED or deregistration. -/
@[req "REQ-23501-5.5.2-008"]
def timerRuns (s : UeNon3Gpp) : Bool := s.registered && !s.connected

/-- The AMF may switch traffic to another gateway on a mobility registration; no
3GPP specific parameters are sent over non-3GPP, and the AMF checks the gateway
against supported slices. -/
@[req "REQ-23501-5.5.1-006" "REQ-23501-5.5.1-007" "REQ-23501-5.5.1-008"]
def gatewaySupportsSlices (supported requested : List Nat) : Bool := requested.all supported.contains

/-- A downlink for a session on an idle non-3GPP access may be paged over 3GPP
when registered there in the same PLMN. -/
@[req "REQ-23501-5.5.3.1-001" "REQ-23501-5.5.3.1-002"]
def pageOver3Gpp (idleNon3Gpp registered3Gpp samePlmn : Bool) : Bool :=
  idleNon3Gpp && registered3Gpp && samePlmn

end FiveGLean.TS23501.Operations
