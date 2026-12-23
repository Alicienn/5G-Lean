/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.Common
import FiveGLean.TS29274.MessageRules

/-!
# TS 29.274 clause 7.2.1: the Indication flags of a Create Session Request

Each function says whether one flag is set, from the facts its condition cell
names and the interface the request is on.
-/

namespace FiveGLean.TS29274.CreateSession

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.Transport (Interface)
open FiveGLean.TS29274.MessageRules (Node)

/-! ## Flags about the data path -/

/-- S5/S8 Protocol Type: PMIP was chosen. -/
@[req "REQ-29274-7.2.1-086"]
def pmipFlag (pmipChosen : Bool) (i : Interface) : Bool := fromCore i && pmipChosen

/-- Dual Address Bearer: the PDN type is IPv4v6 and every SGSN the UE may move to
supports dual addressing, which the operator configures in the node. -/
@[req "REQ-29274-7.2.1-087" "REQ-29274-7.2.1-088"]
def dualAddressFlag (pdnTypeIsDual configuredAllSgsnsDual : Bool) (i : Interface) : Bool :=
  (i == .s2b || fromCore i || toPgw i) && pdnTypeIsDual && configuredAllSgsnsDual

/-- The TWAN sets Dual Address Bearer when it supports both versions, the UE
asked for IPv4v6 (in the modes where it asks) and the subscription is IPv4v6. -/
@[req "REQ-29274-7.2.1-089"]
def twanDualAddressFlag (supportsBoth ueAsks requestedDual subscribedDual : Bool)
    (i : Interface) : Bool :=
  i == .s2a && supportsBoth && (!ueAsks || requestedDual) && subscribedDual

/-- Handover Indication on S11, S4, S5 and S8. -/
@[req "REQ-29274-7.2.1-090"]
def handoverFlagThreeGpp (p : Procedure) (i : Interface) : Bool :=
  (fromCore i || toPgw i) &&
    [Procedure.handoverNon3gppToEutran, .handoverNon3gppToUtran, .nbifomAdd3gpp,
      .fiveGsToEpsHandover false].contains p

/-- Handover Indication on S2b and S2a. -/
@[req "REQ-29274-7.2.1-091" "REQ-29274-7.2.1-092"]
def handoverFlagAccess (p : Procedure) (preserveAddress : Bool) (i : Interface) : Bool :=
  (i == .s2b && ((p == .handoverToUntrusted && preserveAddress) || p == .nbifomAddS2b)) ||
    (i == .s2a && ((p == .handoverToTwan && preserveAddress) || p == .nbifomAddS2a))

/-- The procedures that set the Operation Indication of a Create Session
Request. -/
@[req "REQ-29274-7.2.1-093"]
def operationFlag (p : Procedure) (i : Interface) : Bool :=
  fromCore i &&
    [Mobility.tau, .rau, .enhancedSrns, .x2Handover, .mmeTriggered].any
      (fun m => p == .relocation m)

/-- Direct Tunnel on S4. -/
@[req "REQ-29274-7.2.1-094"]
def directTunnelFlag (directTunnel : Bool) (i : Interface) : Bool := i == .s4 && directTunnel

/-- Piggybacking Supported: from the MME on S11, and on S5 and S8 only when the
SGW supports it too. -/
@[req "REQ-29274-7.2.1-095" "REQ-29274-7.2.1-096"]
def piggybackingFlag (mme sgw : Bool) (i : Interface) : Bool :=
  (i == .s11 && mme) || (toPgw i && mme && sgw)

/-- S11-U Tunnel: user data is carried in NAS signalling. -/
@[req "REQ-29274-7.2.1-109"]
def s11uFlag (dataOverNas : Bool) (i : Interface) : Bool := i == .s11 && dataOverNas

/-- Control Plane Only PDN Connection. -/
@[req "REQ-29274-7.2.1-111"]
def controlPlaneOnlyFlag (controlPlaneOnly : Bool) (i : Interface) : Bool :=
  (i == .s11 || toPgw i) && controlPlaneOnly

/-! ## Reporting and support indications -/

/-- Change Reporting and CSG Change Reporting support: the node supports the
reporting and its policy allows reporting to the operator of the PGW. -/
@[req "REQ-29274-7.2.1-097" "REQ-29274-7.2.1-098"]
def changeReportingFlag (supports permitted : Bool) (i : Interface) : Bool :=
  (fromCore i || toPgw i) && supports && permitted

/-- eNB Change Reporting support, between MME and PGW only. -/
@[req "REQ-29274-7.2.1-112"]
def enbReportingFlag (supports permitted : Bool) (i : Interface) : Bool :=
  (i == .s11 || toPgw i) && supports && permitted

/-- Unauthenticated IMSI: the IMSI is present and not authenticated, for an
emergency attached UE, or on S11, S5 and S8 for an RLOS attached UE. -/
@[req "REQ-29274-7.2.1-099" "REQ-29274-7.2.1-100"]
def unauthenticatedImsiFlag (imsiPresent authenticated emergency rlos : Bool) (i : Interface) :
    Bool :=
  imsiPresent && !authenticated &&
    ((emergency && (fromCore i || toPgw i || fromAccess i)) ||
      (rlos && (i == .s11 || toPgw i)))

/-- PDN Pause Support. -/
@[req "REQ-29274-7.2.1-101"]
def pdnPauseFlag (sgwSupports : Bool) (i : Interface) : Bool := toPgw i && sgwSupports

/-- NBIFOM Support on S11 and S4, and on S5 and S8 where both nodes support it. -/
@[req "REQ-29274-7.2.1-102" "REQ-29274-7.2.1-103"]
def nbifomFlag (core sgw : Bool) (i : Interface) : Bool :=
  (fromCore i && core) || (toPgw i && core && sgw)

/-- NBIFOM Support from the TWAN or ePDG. -/
@[req "REQ-29274-7.2.1-104"]
def nbifomAccessFlag (supports : Bool) (i : Interface) : Bool := fromAccess i && supports

/-- WLCP PDN Connection Modification Support. -/
@[req "REQ-29274-7.2.1-105"]
def wlcpFlag (supports : Bool) (i : Interface) : Bool := i == .s2a && supports

/-- UE Not Authorised Cause Code Support. -/
@[req "REQ-29274-7.2.1-106"]
def notAuthorisedCauseFlag (supports : Bool) (i : Interface) : Bool :=
  (fromCore i || toPgw i) && supports

/-- UE Available for Signalling: network initiated signalling is pending during
a TAU or RAU with SGW relocation. -/
@[req "REQ-29274-7.2.1-107"]
def availableForSignallingFlag (p : Procedure) (pending : Bool) (i : Interface) : Bool :=
  fromCore i && (p == .relocation .tau || p == .relocation .rau) && pending

/-- The SGW repeats that flag on S5 and S8. -/
@[req "REQ-29274-7.2.1-108"]
def sgwAvailableForSignallingFlag (received : Bool) (i : Interface) : Bool := toPgw i && received

/-- Extended PCO Support: from the MME when it and the UE support ePCO, then from
the SGW when it supports it and the MME set it. -/
@[req "REQ-29274-7.2.1-110"]
def epcoFlag (ue mme sgw : Bool) (i : Interface) : Bool :=
  (i == .s11 && ue && mme) || (toPgw i && sgw && ue && mme)

/-- LTE-M and Satellite RAT Type reporting to PGW: policy or roaming agreements
require the SGW to forward the RAT type. -/
@[req "REQ-29274-7.2.1-113" "REQ-29274-7.2.1-128"]
def ratReportingFlag (policyRequiresForwarding : Bool) (i : Interface) : Bool :=
  i == .s11 && policyRequiresForwarding

/-! ## Interworking with 5GS -/

/-- 5GS Interworking: the UE supports N1 mode and the subscription does not
restrict interworking. -/
@[req "REQ-29274-7.2.1-114"]
def interworkingFlag (ueN1 restricted : Bool) (i : Interface) : Bool :=
  (i == .s11 || i == .s2b || toPgw i) && ueN1 && !restricted

/-- 5GS Interworking without N26. -/
@[req "REQ-29274-7.2.1-115"]
def interworkingWithoutN26Flag (interworking n26 : Bool) (i : Interface) : Bool :=
  (i == .s11 || toPgw i) && interworking && !n26

/-- 5GC Not Restricted. -/
@[req "REQ-29274-7.2.1-116"]
def notRestrictedFlag (restricted : Bool) (i : Interface) : Bool :=
  (i == .s11 || i == .s2b || toPgw i) && !restricted

/-- 5GC Not Restricted Support: the sending node can set the flag above. -/
@[req "REQ-29274-7.2.1-117"]
def notRestrictedSupportFlag (supports : Bool) (i : Interface) : Bool :=
  (i == .s11 || i == .s2b || toPgw i) && supports

/-- The nodes that have to support setting 5GC Not Restricted. -/
@[req "REQ-29274-7.2.1-118"]
def mustSupportNotRestricted (n : Node) : Bool := n == .mme || n == .epdg

/-! ## Other indications -/

/-- MT-EDT Applicable: the UE indicates support and local policy asks for it. -/
@[req "REQ-29274-7.2.1-119"]
def mtEdtFlag (ueSupports policy : Bool) (i : Interface) : Bool :=
  i == .s11 && ueSupports && policy

/-- A PGW that forwards a Create Session Request sets CSRMFI. -/
@[req "REQ-29274-7.2.1-120"]
def forwardedFlag (forwarded : Bool) (i : Interface) : Bool := toPgw i && forwarded

/-- Restoration after a PGW-C or SMF change is supported. -/
@[req "REQ-29274-7.2.1-121" "REQ-29274-7.2.1-122"]
def restorationSupportFlag (access sgw : Bool) (i : Interface) : Bool :=
  ((i == .s11 || i == .s2b) && access) || (toPgw i && sgw && access)

/-- PGW Change: the request moves an existing connection to a new PGW. -/
@[req "REQ-29274-7.2.1-123"]
def pgwChangeFlag (movesConnection : Bool) (i : Interface) : Bool :=
  (i == .s11 || i == .s2b) && movesConnection

/-- The SGW forwards the PGW Change flag. -/
@[req "REQ-29274-7.2.1-124"]
def sgwPgwChangeFlag (received : Bool) (i : Interface) : Bool := toPgw i && received

/-- PGW Redirection due to slice mismatch is understood by the MME. -/
@[req "REQ-29274-7.2.1-125"]
def redirectionSupportFlag (mmeSupports : Bool) (i : Interface) : Bool :=
  (i == .s11 || toPgw i) && mmeSupports

/-- User Plane Integrity Protection: supported by UE, MME and E-UTRAN. -/
@[req "REQ-29274-7.2.1-126"]
def integrityFlag (ue mme ran : Bool) (i : Interface) : Bool := i == .s11 && ue && mme && ran

/-- The SGW sets it on S5 and S8 when the MME did on S11. -/
@[req "REQ-29274-7.2.1-127"]
def sgwIntegrityFlag (setOnS11 : Bool) (i : Interface) : Bool := toPgw i && setOnS11

/-- The ePDG can receive an APCO content larger than 253 octets. -/
@[req "REQ-29274-7.2.1-129"]
def largeApcoFlag (supports : Bool) (i : Interface) : Bool := i == .s2b && supports

/-- Disaster Roaming service in EPS. -/
@[req "REQ-29274-7.2.1-130"]
def disasterRoamingFlag (disasterRoaming : Bool) (i : Interface) : Bool :=
  (i == .s11 || i == .s8) && disasterRoaming

/-! ## UP Function Selection Indication Flags -/

/-- DCNR: a user plane for Dual Connectivity with NR is wanted for a UE that
supports it and may use NR. -/
@[req "REQ-29274-7.2.1-276"]
def dcnrFlag (wanted ueSupports restricted : Bool) : Bool := wanted && ueSupports && !restricted

/-- The element is sent on S4 and S11 when policy asks for it and a flag is
set. -/
@[req "REQ-29274-7.2.1-275"]
def upSelectionPresent (policy : Bool) (flags : List Bool) (i : Interface) : Bool :=
  fromCore i && policy && flags.any id

/-- The SGW repeats it on S5 and S8. -/
@[req "REQ-29274-7.2.1-277"]
def sgwUpSelection (received : Option (List Bool)) (i : Interface) : Option (List Bool) :=
  if toPgw i then received else none

end FiveGLean.TS29274.CreateSession
