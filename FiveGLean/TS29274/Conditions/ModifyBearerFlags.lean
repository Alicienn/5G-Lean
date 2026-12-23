/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.ModifyBearer

/-!
# TS 29.274 clause 7.2.7: the Indication flags of a Modify Bearer Request
-/

namespace FiveGLean.TS29274.ModifyBearer

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.Transport (Interface)

/-- Idle mode Signalling Reduction Activation: ISR is established. -/
@[req "REQ-29274-7.2.7-102"]
def isrActivationFlag (isr : Bool) (i : Interface) : Bool := fromCore i && isr

/-- Handover Indication at a handover from non-3GPP access. -/
@[req "REQ-29274-7.2.7-103"]
def handoverFlag (t : Trigger) (i : Interface) : Bool :=
  (fromCore i || toPgw i) && (t == .handoverNon3gppToEutran || t == .handoverNon3gppToUtran)

/-- Direct Tunnel on S4. -/
@[req "REQ-29274-7.2.7-104"]
def directTunnelFlag (directTunnel : Bool) (i : Interface) : Bool := i == .s4 && directTunnel

/-- Change Reporting and CSG Change Reporting support. -/
@[req "REQ-29274-7.2.7-105" "REQ-29274-7.2.7-107"]
def changeReportingFlag (supports permitted : Bool) (i : Interface) : Bool :=
  (fromCore i || toPgw i) && supports && permitted

/-- The SGW disregards those flags when it sends nothing on S5 or S8. -/
@[req "REQ-29274-7.2.7-106" "REQ-29274-7.2.7-108"]
def sgwReadsReportingFlag (messageSentToPgw received : Bool) : Option Bool :=
  if messageSentToPgw then some received else none

/-- Change F-TEID support: an idle UE initiated TAU or RAU lets the SGW change
its GTP-U F-TEID. -/
@[req "REQ-29274-7.2.7-109"]
def changeFteidFlag (t : Trigger) (idle : Bool) (i : Interface) : Bool :=
  fromCore i && isUpdate t && idle

/-- The H(e)NB information flag: without a node change when the address or port
changed, and at a mobility with node change, both when the PGW asked. -/
@[req "REQ-29274-7.2.7-110" "REQ-29274-7.2.7-111"]
def henbFlag (t : Trigger) (nodeChange requested changed : Bool) (i : Interface) : Bool :=
  fromCore i && requested && (if nodeChange then isMobility t else changed)

/-- CS to PS SRVCC. -/
@[req "REQ-29274-7.2.7-112"]
def srvccFlag (srvccProcedure : Bool) (i : Interface) : Bool :=
  (fromCore i || toPgw i) && srvccProcedure

/-- Change of Location Information: only with ISR, when the ULI is included and
has changed since last reported. -/
@[req "REQ-29274-7.2.7-113" "REQ-29274-7.2.7-114"]
def locationChangeFlag (isr uliIncluded changed : Bool) (i : Interface) : Bool :=
  fromCore i && isr && uliIncluded && changed

/-- PDN Pause Support of a new SGW. -/
@[req "REQ-29274-7.2.7-115"]
def pauseSupportFlag (t : Trigger) (sgwChange newSgwSupports : Bool) (i : Interface) : Bool :=
  toPgw i && isMobility t && sgwChange && newSgwSupports

/-- PDN Pause On and Off: `some true` asks the PGW to pause charging, `some false`
to resume it. -/
@[req "REQ-29274-7.2.7-116" "REQ-29274-7.2.7-117"]
def pauseFlags (request : Option Bool) (i : Interface) : Bool × Bool :=
  (toPgw i && request == some true, toPgw i && request == some false)

/-- Change of Presence Reporting Area information. -/
@[req "REQ-29274-7.2.7-118"]
def areaChangeFlag (isr included changed : Bool) (i : Interface) : Bool :=
  fromCore i && isr && included && changed

/-- P-CSCF Restoration, for the IMS connection, on the HSS's indication. -/
@[req "REQ-29274-7.2.7-119"]
def pcscfRestorationFlag (imsConnection hssAsked : Bool) (i : Interface) : Bool :=
  (fromCore i || toPgw i) && imsConnection && hssAsked

/-- UE Available for Signalling: at a TAU, RAU, Service Request, Connection
Resume or uplink frame from GERAN, with signalling pending for a delay tolerant
connection. -/
@[req "REQ-29274-7.2.7-120"]
def availableForSignallingFlag (t : Trigger) (geranFrame delayTolerant pending : Bool)
    (i : Interface) : Bool :=
  fromCore i && (isUpdate t || t == .serviceRequest || t == .connectionResume || geranFrame) &&
    delayTolerant && pending

/-- The SGW repeats it. -/
@[req "REQ-29274-7.2.7-121"]
def sgwAvailableForSignallingFlag (received : Bool) (i : Interface) : Bool := toPgw i && received

/-- S11-U Tunnel: user data is carried in NAS signalling. -/
@[req "REQ-29274-7.2.7-122"]
def s11uFlag (dataOverNas : Bool) (i : Interface) : Bool := i == .s11 && dataOverNas

/-- Extended PCO Support, then forwarded by a SGW that supports it. -/
@[req "REQ-29274-7.2.7-123" "REQ-29274-7.2.7-124"]
def epcoFlag (ue mme sgw : Bool) (i : Interface) : Bool :=
  (i == .s11 && ue && mme) || (toPgw i && sgw && ue && mme)

/-- NBIFOM Support at an inter PLMN mobility. -/
@[req "REQ-29274-7.2.7-125" "REQ-29274-7.2.7-126"]
def nbifomFlag (interPlmnMobility core sgw : Bool) (i : Interface) : Bool :=
  interPlmnMobility && ((fromCore i && core) || (toPgw i && core && sgw))

/-- eNB Change Reporting support. -/
@[req "REQ-29274-7.2.7-127"]
def enbReportingFlag (supports permitted : Bool) (i : Interface) : Bool :=
  (i == .s11 || toPgw i) && supports && permitted

/-- LTE-M and Satellite RAT Type reporting to the PGW. -/
@[req "REQ-29274-7.2.7-128" "REQ-29274-7.2.7-135"]
def ratReportingFlag (policyRequiresForwarding : Bool) (i : Interface) : Bool :=
  i == .s11 && policyRequiresForwarding

/-- MT-EDT Applicable and MT-EDT Not Applicable. -/
@[req "REQ-29274-7.2.7-129" "REQ-29274-7.2.7-130"]
def mtEdtFlags (applicable : Bool) (i : Interface) : Bool × Bool :=
  (i == .s11 && applicable, i == .s11 && !applicable)

/-- Restoration support at a 5GS to EPS handover over N26, from the MME. -/
@[req "REQ-29274-7.2.7-131"]
def mmeRestorationSupportFlag (handoverOverN26 mmeSupports : Bool) (i : Interface) : Bool :=
  i == .s11 && handoverOverN26 && mmeSupports

/-- And from a SGW that supports it and was given the flag, at a handover or idle
mobility over N26. -/
@[req "REQ-29274-7.2.7-132"]
def sgwRestorationSupportFlag (mobilityOverN26 sgwSupports received : Bool) (i : Interface) :
    Bool :=
  toPgw i && mobilityOverN26 && sgwSupports && received

/-- User Plane Integrity Protection support, then repeated by the SGW. -/
@[req "REQ-29274-7.2.7-133" "REQ-29274-7.2.7-134"]
def integrityFlag (ue mme ran : Bool) (i : Interface) : Bool :=
  (i == .s11 || toPgw i) && ue && mme && ran

/-- Disaster Roaming at a SGW change, as set in the Create Session Request. -/
@[req "REQ-29274-7.2.7-136"]
def disasterRoamingFlag (sgwChange setAtCreation : Bool) (i : Interface) : Bool :=
  i == .s8 && sgwChange && setAtCreation

/-- The PGW drops the Disaster Roaming state when a SGW change carries the flag
as 0. -/
@[req "REQ-29274-7.2.7-137"]
def pgwDisasterRoaming (sgwChange flag before : Bool) : Bool :=
  if sgwChange then flag else before

end FiveGLean.TS29274.ModifyBearer
