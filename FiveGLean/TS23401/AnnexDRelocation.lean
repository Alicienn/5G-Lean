/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Satellite

/-!
# TS 23.401 annex D (D.1 to D.3.4): interworking with Gn/Gp SGSNs, relocation

Interoperation with pre Release 8 SGSNs, SRNS relocation between Gn/Gp SGSNs and between Gn/Gp
SGSN and MME.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## General interworking rules (clauses D.1 to D.3.1) -/

/-- Monitoring Event information is not exchanged with Gn/Gp SGSNs. -/
@[req "REQ-23401-D.1-001"]
def monitoringEventsTo (gnGp : Bool) (events : List Nat) : List Nat := if gnGp then [] else events

/-- The normative SGSN descriptions are not changed by interworking; with pre Release 8 SGSNs use
separate IPv4 and IPv6 bearers, the Dual Address Bearer Flag following the handover
possibility; with emergency services there are no pre Release 9 SGSNs in reach. -/
@[req "REQ-23401-D.3.1-001" "REQ-23401-D.3.1-002" "REQ-23401-D.3.1-003" "REQ-23401-D.3.1-004"]
def gnGpDualAddressFlag (mayMoveToPreRel8 : Bool) : Bool := !mayMoveToPreRel8

theorem pre_rel8_reachable_clears_flag : gnGpDualAddressFlag true = false := rfl

/-! ## SRNS relocation between Gn/Gp SGSNs (clause D.3.3) -/

/-- With Intra Domain Connection to multiple CN nodes, one of the SGSNs of the pool is
chosen. -/
@[req "REQ-23401-D.3.3-001"]
def pickPoolSgsn (pool : List Nat) (draw : Nat) : Option Nat := pool[draw % pool.length]?

@[req "REQ-23401-D.3.3-002"]
def gnGpRabSetup := rabToBeSetup

/-- A RAB request with its maximum bit rates. -/
structure RabRequest where
  id : Nat
  maxUl : Nat
  maxDl : Nat
  existedAtSource : Bool
  deriving DecidableEq, Repr

/-- No RAB for zero rate PDP contexts; the target RNC does not set up RABs the source did not
have. -/
@[req "REQ-23401-D.3.3-003" "REQ-23401-D.3.3-004" "REQ-23401-D.3.3-005"]
def rabsToEstablish (rs : List RabRequest) : List RabRequest :=
  rs.filter fun r => (r.maxUl != 0 || r.maxDl != 0) && r.existedAtSource

#guard rabsToEstablish [⟨1, 0, 0, true⟩, ⟨2, 1, 1, false⟩] = []

/-- Direct Tunnel unless the GCSI flag is set; access restrictions give Service Handover
information; the RNC acknowledges once resources are set and may then receive from both
sources. -/
@[req "REQ-23401-D.3.3-006" "REQ-23401-D.3.3-007" "REQ-23401-D.3.3-008" "REQ-23401-D.3.3-009"]
def mayUseDirectTunnel (gcsiSet : Bool) : Bool := !gcsiSet

/-- Without data forwarding support the Serving GW returns a cause; the forwarding list is
direct or through the Serving GW. -/
@[req "REQ-23401-D.3.3-010"]
def gnGpForwardingResponse := forwardingResponse

@[req "REQ-23401-D.3.3-011" "REQ-23401-D.3.3-012"]
def gnGpForwardingList := forwardingList

/-- The target RNC detects the relocation on the trigger, starts SRNC operation and, when the
identities are exchanged, sends Relocation Complete; the CN then switches the user plane; a
timer supervises release. -/
@[req "REQ-23401-D.3.3-018"]
inductive RelocationStep where
  | detect | srncOperation | complete | switchPath
  deriving DecidableEq, Repr

@[req "REQ-23401-D.3.3-013" "REQ-23401-D.3.3-014" "REQ-23401-D.3.3-015" "REQ-23401-D.3.3-016"]
def relocationSteps (identitiesExchanged : Bool) : List RelocationStep :=
  [.detect, .srncOperation] ++
    (if identitiesExchanged then [.complete, .switchPath] else [])

@[req "REQ-23401-D.3.3-017"]
def releaseAfterComplete (now started expiry : Nat) : Bool := releaseSupervision now started expiry

/-- The SGSN sends the serving network and, with Direct Tunnel, the RNC address, TEID and DTI to
the GGSN; the gateway gives a Charging Id and the prohibit compression flag means no data
compression. -/
structure GgsnUpdate where
  servingNetwork : Nat
  rncEndpoint : Option Nat
  chargingId : Nat
  compression : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-D.3.3-019" "REQ-23401-D.3.3-020" "REQ-23401-D.3.3-021" "REQ-23401-D.3.3-022"]
def ggsnUpdate (serving : Nat) (directTunnel : Option Nat) (chargingId : Nat)
    (prohibitCompression : Bool) : GgsnUpdate :=
  ⟨serving, directTunnel, chargingId, !prohibitCompression⟩

@[req "REQ-23401-D.3.3-023"]
theorem charging_id_recorded (s c : Nat) (d : Option Nat) (p : Bool) :
    (ggsnUpdate s d c p).chargingId = c := rfl

/-- A CIoT MS releases bearers missing from the status in the RAU Accept; the operation flag is
not set; with ISR the old Serving GW cleans the other node. -/
@[req "REQ-23401-D.3.3-024"]
def gnGpStatusRelease := ueStatusRelease

@[req "REQ-23401-D.3.3-025"]
def gnGpOperationFlag : Bool := oldSgwDeletesPdn false

@[req "REQ-23401-D.3.3-026"]
def gnGpOtherNodeCleanup := otherNodeCleanup

/-- After relocation: CAMEL procedures only between SGSNs, the Maximum APN restriction from the
GGSN values, and on RAU the Direct Tunnel decision from the CAMEL information, else RAB and PDP
context update. -/
@[req "REQ-23401-D.3.3-027" "REQ-23401-D.3.3-029" "REQ-23401-D.3.3-032"]
def camelPerformed (interSgsn routingAreaUpdate : Bool) : Bool := interSgsn || routingAreaUpdate

@[req "REQ-23401-D.3.3-028"]
def gnGpMaxApnRestriction := maxApnRestriction

@[req "REQ-23401-D.3.3-030" "REQ-23401-D.3.3-031"]
def onRauTunnel (gcsiSet established : Bool) : String :=
  if !gcsiSet && established then "keep Direct Tunnel" else "re-establish RABs, Update PDP Context"

/-! ## Relocation between Gn/Gp SGSN and MME (clause D.3.4) -/

/-- The source SRNC uses "UE Involved"; one of the target nodes of a pool is chosen. -/
@[req "REQ-23401-D.3.4-001" "REQ-23401-D.3.4-002"]
def srnsRelocationType : String := "UE Involved"

/-- A bearer handed from a Gn/Gp SGSN. -/
structure GnGpBearer where
  ebi : Nat
  gbr : Bool
  maxBitrate : Nat
  deriving DecidableEq, Repr

/-- GBR bearers with a zero maximum bit rate are not set up and are deactivated by the MME. -/
@[req "REQ-23401-D.3.4-003"]
def splitZeroGbr (bs : List GnGpBearer) : List GnGpBearer × List GnGpBearer :=
  bs.partition fun b => !(b.gbr && b.maxBitrate == 0)

#guard (splitZeroGbr [⟨5, true, 0⟩, ⟨6, true, 1⟩]).1.map (·.ebi) = [6]

/-- The MME computes the UE-AMBR from explicit APN-AMBR values, else sends a local UE-AMBR. -/
@[req "REQ-23401-D.3.4-004" "REQ-23401-D.3.4-005"]
def ueAmbrFromGnGp (explicit : Option (List Nat)) (subscribed localValue : Nat) : Nat :=
  match explicit with
  | some l => ueAmbr subscribed l
  | none => localValue

@[req "REQ-23401-D.3.4-006"]
def gnGpForwardingFlag := forwardingNotPossibleFlag

@[req "REQ-23401-D.3.4-007"]
def gnGpAllocatedBearers := allocatedBearers

/-- A new Serving GW counts as a Serving GW change. -/
@[req "REQ-23401-D.3.4-008"]
def sgwChanged (old new : Nat) : Bool := old != new

@[req "REQ-23401-D.3.4-009"]
def gnGpNoForwarding := forwardingResponse

/-- The old SGSN picks RABs for forwarding from QoS, each with ID, transport address and Iu
association; the SRNC may forward according to QoS, over Iu at SRNS relocation. -/
structure ForwardingRab where
  id : Nat
  address : Nat
  association : Nat
  qos : Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-D.3.4-010" "REQ-23401-D.3.4-011" "REQ-23401-D.3.4-012" "REQ-23401-D.3.4-013"]
def rabsForForwarding (rs : List ForwardingRab) (needs : Nat → Bool) : List ForwardingRab :=
  rs.filter fun r => needs r.qos

/-- The target RNC may buffer or drop early downlink packets; before the relocation message data
of RABs needing order is suspended, then the MS is sent the message; sequence numbers or no
ordering need allow the exchange to start. -/
@[req "REQ-23401-D.3.4-014" "REQ-23401-D.3.4-015" "REQ-23401-D.3.4-016"]
def suspendOrdered (rabs : List (Nat × Bool)) : List Nat := (rabs.filter (·.2)).map (·.1)

@[req "REQ-23401-D.3.4-017" "REQ-23401-D.3.4-018"]
def mayStartTransfer (sequenceReceived needsOrder : Bool) : Bool := sequenceReceived || !needsOrder

/-- The UE releases bearers without an E-RAB; with dual connectivity the PSCell ID goes in
Handover Notify and on to the next message. -/
@[req "REQ-23401-D.3.4-019"]
def gnGpLocalRelease := ueLocalRelease

@[req "REQ-23401-D.3.4-020" "REQ-23401-D.3.4-021"]
def gnGpPscell := pscellForward

/-- Towards the MME the PDN GW gives the APN restriction of each bearer, which the Serving GW
forwards. -/
@[req "REQ-23401-D.3.4-022" "REQ-23401-D.3.4-023"]
def apnRestrictionToMme (restrictions : List (Nat × Nat)) : List (Nat × Nat) := restrictions

/-- The MME starts Subscribed QoS Modification when the UE-AMBR, the APN-AMBR or the default
bearer QoS differ from the values held or subscribed. -/
structure QosView where
  ueAmbr : Nat
  apnAmbr : Nat
  defaultQos : Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-D.3.4-024"]
def needsSubscribedQosModification (computed subscribed : QosView) : Bool := computed != subscribed

@[req "REQ-23401-D.3.4-025" "REQ-23401-D.3.4-027" "REQ-23401-D.3.4-030"]
def gnGpCamel := camelPerformed

@[req "REQ-23401-D.3.4-026"]
def gnGpNewRestriction := maxApnRestriction

@[req "REQ-23401-D.3.4-028" "REQ-23401-D.3.4-029"]
def gnGpRauTunnel := onRauTunnel

end FiveGLean.TS23401
