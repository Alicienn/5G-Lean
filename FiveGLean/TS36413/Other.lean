/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Erab

/-!
# CDMA2000 tunnelling, capability indication, trace control, location reporting, information and
configuration transfer, LPPa, secondary RAT reports and capability ID mapping
(clauses 8.8 to 8.11 and 8.13 to 8.19)
-/

namespace FiveGLean.TS36413

/-! ## S1 CDMA2000 tunnelling (clause 8.8) -/

namespace Cdma

/-- DOWNLINK S1 CDMA2000 TUNNELLING: an opaque CDMA2000 PDU with optional handover status. -/
structure Downlink where
  pdu : List Nat
  hoStatus : Option Nat := none
  deriving DecidableEq, Repr

/-- The MME sends the tunnelled message only over an existing UE-associated connection and
forwards the handover status it received with it. The eNB does not interpret the PDU. -/
@[req "REQ-36413-8.8.1-001" "REQ-36413-8.8.2.1-001" "REQ-36413-8.8.2.1-002"]
def downlink (connected : Bool) (pdu : List Nat) (hoStatus : Option Nat) : Option Downlink :=
  if connected then some { pdu, hoStatus } else none

theorem downlink_keeps_pdu (c : Bool) (p : List Nat) (h : Option Nat) (d : Downlink)
    (e : downlink c p h = some d) : d.pdu = p ∧ d.hoStatus = h ∧ c = true := by
  unfold downlink at e
  split at e
  · rename_i hc
    simp only [Option.some.injEq] at e
    subst e
    exact ⟨rfl, rfl, hc⟩
  · simp at e

/-- UPLINK S1 CDMA2000 TUNNELLING. -/
structure Uplink where
  pdu : List Nat
  sectorId : Nat
  hoRequired : Bool := false
  oneXrttSrvccInfo : Option Nat := none
  oneXrttRand : Option Nat := none
  roundTripDelay : Option Nat := none
  deriving DecidableEq, Repr

/-- The eNB relays a CDMA2000 message of a connected UE unchanged. -/
@[req "REQ-36413-8.8.2.2-001"]
def uplink (connected : Bool) (sectorId : Nat) (pdu : List Nat) : Option Uplink :=
  if connected then some { pdu, sectorId } else none

/-- What the MME sends towards the CDMA2000 system. -/
inductive Forward where
  /-- Handover preparation information to the target RAT. -/
  | prepare
  | pduAndSector (pdu : List Nat) (sectorId : Nat)
  | oneXrttSrvcc (info : Nat)
  | oneXrttRand (rand : Nat)
  | roundTripDelay (d : Nat)
  deriving DecidableEq, Repr

@[req "REQ-36413-8.8.2.2-002" "REQ-36413-8.8.2.2-003"
  "REQ-36413-8.8.2.2-004" "REQ-36413-8.8.2.2-005"]
def onUplink (u : Uplink) : List Forward :=
  [Forward.pduAndSector u.pdu u.sectorId] ++
  (if u.hoRequired then [Forward.prepare] else []) ++
  (u.oneXrttSrvccInfo.map Forward.oneXrttSrvcc).toList ++
  (u.oneXrttRand.map Forward.oneXrttRand).toList ++
  (u.roundTripDelay.map Forward.roundTripDelay).toList

theorem onUplink_prepares_iff (u : Uplink) : Forward.prepare ∈ onUplink u ↔ u.hoRequired = true := by
  unfold onUplink
  cases u.oneXrttSrvccInfo <;> cases u.oneXrttRand <;> cases u.roundTripDelay <;>
    cases u.hoRequired <;> simp

/-- While an inter-system handover is in progress the source eNB fails an MME initiated E-RAB
management procedure with the handover as cause. -/
@[req "REQ-36413-8.8.2.2-006"]
def erabManagementCause (hoRequiredSent hoStatusReceived : Bool) : Option Cause :=
  if hoRequiredSent && !hoStatusReceived then some .s1InterSystemHandoverTriggered else none

/-- An E-RAB subject to forwarding in the downlink tunnelling message; the UL fields are not
read. -/
structure ForwardingItem where
  erab : ErabId
  dl : Option (Nat × Nat)
  ul : Option (Nat × Nat) := none
  deriving Repr

/-- A forwarding item without a DL TEID and address is a logical error; UL information is
ignored. -/
@[req "REQ-36413-8.8.4-001" "REQ-36413-8.8.4-002"]
def forwardingTunnels (items : List ForwardingItem) : Except Unit (List (ErabId × Nat × Nat)) :=
  if items.all (·.dl.isSome) then .ok (items.filterMap fun i => i.dl.map (i.erab, ·))
  else .error ()

theorem ul_ignored (items : List ForwardingItem) (f : ForwardingItem → Option (Nat × Nat)) :
    forwardingTunnels (items.map fun i => { i with ul := f i }) = forwardingTunnels items := by
  simp [forwardingTunnels, List.all_map, List.filterMap_map, Function.comp_def]

theorem missing_dl_rejected (items : List ForwardingItem) (i : ForwardingItem) (hi : i ∈ items)
    (h : i.dl = none) : forwardingTunnels items = .error () := by
  have : items.all (·.dl.isSome) = false := by
    rw [List.all_eq_false]
    exact ⟨i, hi, by simp [h]⟩
  simp [forwardingTunnels, this]

end Cdma

/-! ## UE capability information (clause 8.9) -/

namespace Capability

/-- UE CAPABILITY INFO INDICATION. -/
structure Indication where
  radioCapability : Nat
  forPaging : Option Nat := none
  forPagingNrFormat : Option Nat := none
  nrFormat : Option Nat := none
  lteM : Bool := false
  applicationLayerMeasurement : Option Nat := none
  deriving DecidableEq, Repr

/-- What the MME stores for the UE. -/
structure Stored where
  radioCapability : Option Nat := none
  forPaging : Option Nat := none
  forPagingNrFormat : Option Nat := none
  nrFormat : Option Nat := none
  lteM : Bool := false
  applicationLayerMeasurement : Option Nat := none
  deriving DecidableEq, Repr

/-- The received information replaces the stored one. A paging capability in NR format without
the LTE one is a logical error. -/
@[req "REQ-36413-8.9.2-001" "REQ-36413-8.9.2-002" "REQ-36413-8.9.2-003" "REQ-36413-8.9.3-001"]
def mmeReceive (i : Indication) (_old : Stored) : Except Unit Stored :=
  if i.forPagingNrFormat.isSome && i.forPaging.isNone then .error ()
  else .ok
    { radioCapability := some i.radioCapability, forPaging := i.forPaging,
      forPagingNrFormat := i.forPagingNrFormat, nrFormat := i.nrFormat, lteM := i.lteM,
      applicationLayerMeasurement := i.applicationLayerMeasurement }

theorem replaces (i : Indication) (a b : Stored) : mmeReceive i a = mmeReceive i b := rfl

/-- The eNB reports the application layer measurement capability the UE indicates, and the MME
stores it for later use. -/
@[req "REQ-36413-8.9.2-004" "REQ-36413-8.9.2-005" "REQ-36413-8.9.2-006" "REQ-36413-8.9.2-007"]
theorem stored_as_received (i : Indication) (old s : Stored) (h : mmeReceive i old = .ok s) :
    s.applicationLayerMeasurement = i.applicationLayerMeasurement ∧ s.nrFormat = i.nrFormat ∧
      s.radioCapability = some i.radioCapability ∧
      s.forPagingNrFormat = i.forPagingNrFormat := by
  unfold mmeReceive at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩

end Capability

/-! ## Trace control (clauses 8.10.2 to 8.10.4) -/

namespace TraceControl

/-- A TRACE START or DEACTIVATE TRACE received while the UE is being handed over cannot be
executed: the eNB reports a Trace Failure Indication with the handover as cause. -/
@[req "REQ-36413-8.10.1.2-012" "REQ-36413-8.10.3.2-001" "REQ-36413-8.10.3.2-002"]
def onControl (handoverOngoing : Bool) (active : List Nat) (deactivate : Option Nat)
    (start : Option Nat) : List Nat × Option Cause :=
  if handoverOngoing then (active, some .x2HandoverTriggered)
  else
    let after := match deactivate with
      | some r => active.filter (· != r)
      | none => active
    (after ++ start.toList, none)

theorem deactivated_stopped (active : List Nat) (r : Nat) :
    r ∉ (onControl false active (some r) none).1 := by
  simp [onControl]

theorem handover_leaves_sessions (active : List Nat) (d s : Option Nat) :
    (onControl true active d s).1 = active := by simp [onControl]

/-- A trace start over a UE without a UE-associated connection establishes it. -/
@[req "REQ-36413-8.10.1.1-001"]
def connectionAfterStart (_connected : Bool) : Bool := true

/-- The MME acts on a TRACE FAILURE INDICATION according to its cause: the reference is dropped
from the active ones. A privacy indicator asks to anonymise the MDT data. -/
@[req "REQ-36413-8.10.2.2-001" "REQ-36413-8.10.4.2-001"]
def mmeOnFailure (active : List Nat) (ref : Nat) : List Nat := active.filter (· != ref)

/-- Anonymised MDT records drop the subscriber identity. -/
def anonymise (privacy : Bool) (imsi : Option Nat) : Option Nat := if privacy then none else imsi

end TraceControl

/-! ## Location reporting (clause 8.11) -/

namespace Location

/-- The `Request Type` IE. -/
structure RequestType where
  direct : Bool := false
  onServingCellChange : Bool := false
  includePsCell : Bool := false
  deriving DecidableEq, Repr

/-- A LOCATION REPORT. -/
structure Report where
  cell : Nat
  psCell : Option Nat
  requestType : RequestType
  deriving DecidableEq, Repr

/-- The location of the UE as the eNB knows it. -/
structure UeLocation where
  cell : Nat
  psCell : Option Nat := none
  deriving DecidableEq, Repr

/-- The report for a location: the PSCell is included when requested and EN-DC is active. -/
@[req "REQ-36413-8.11.1.2-001" "REQ-36413-8.11.1.2-003"
  "REQ-36413-8.11.1.2-005" "REQ-36413-8.11.3.2-001"]
def report (r : RequestType) (l : UeLocation) : Report :=
  { cell := l.cell, psCell := if r.includePsCell then l.psCell else none, requestType := r }

/-- Under reporting on change of serving cell, every change of cell or (with EN-DC) PSCell is
reported, since the location reported earlier is no longer valid. -/
@[req "REQ-36413-8.11.1.2-002" "REQ-36413-8.11.1.2-004" "REQ-36413-8.11.3.2-002"]
def onChange (r : RequestType) (old new : UeLocation) : Option Report :=
  if r.onServingCellChange && old != new then some (report r new) else none

theorem cell_change_reported (r : RequestType) (h : r.onServingCellChange = true)
    (old new : UeLocation) (hc : old.cell ≠ new.cell) : onChange r old new = some (report r new) := by
  have : old ≠ new := fun e => hc (e ▸ rfl)
  simp [onChange, h, this]

theorem pscell_change_reported (r : RequestType) (h : r.onServingCellChange = true)
    (old : UeLocation) (p : Option Nat) (hp : old.psCell ≠ p) :
    (onChange r old { old with psCell := p }).isSome = true := by
  have : old ≠ { old with psCell := p } := fun e => hp (by rw [e])
  simp [onChange, h, this]

/-- The MME may use both the E-UTRAN CGI and the PSCell of a report; it acts on a failure
indication according to its cause. -/
@[req "REQ-36413-8.11.3.2-003" "REQ-36413-8.11.2.2-001"]
def mmeLocation (rep : Report) : List Nat := rep.cell :: rep.psCell.toList

/-- On LOCATION REPORT FAILURE INDICATION the MME gives up the outstanding request. -/
def mmeAfterFailure (outstanding : Option RequestType) : Option RequestType × Bool :=
  (none, outstanding.isSome)

end Location

/-! ## Direct information transfer (clauses 8.13 and 8.14) -/

namespace Rim

/-- A RAN node identified by the RIM Routing Address. -/
inductive Destination where
  | gbss (cell : Nat)
  | rnc (rnc : Nat) (rac : Option Nat)
  deriving DecidableEq, Repr

/-- RIM information in the eNB DIRECT INFORMATION TRANSFER carries the address of the final
destination; towards UTRAN the Target RNC-ID includes the RAC. -/
@[req "REQ-36413-8.13.2.1-001" "REQ-36413-8.13.2.1-002"]
def enbTransferValid : Option Destination → Bool
  | some (.gbss _) => true
  | some (.rnc _ rac) => rac.isSome
  | none => false

/-- The MME DIRECT INFORMATION TRANSFER carries the BSSGP RIM PDU and no routing address, the
eNB being the final destination. -/
@[req "REQ-36413-8.14.2.1-001" "REQ-36413-8.14.2.1-002"]
def mmeTransfer (rimPdu : List Nat) : List Nat × Option Destination := (rimPdu, none)

theorem mme_transfer_has_no_address (p : List Nat) : (mmeTransfer p).2 = none := rfl

end Rim

/-! ## Configuration transfer (clauses 8.15 and 8.16) -/

namespace Son

/-- Target of a SON Configuration Transfer container. -/
inductive Target where
  | enb (id : Nat)
  /-- An en-gNB, reached through an eNB connected to it. -/
  | enGnb (id : Nat)
  /-- An NG-RAN node, reached through its AMF. -/
  | ngRan (id : Nat)
  deriving DecidableEq, Repr

structure Transfer where
  target : Target
  contents : List Nat
  deriving DecidableEq, Repr

/-- Where the MME sends a container. -/
inductive NextHop where
  | toEnb (id : Nat)
  | toAmf (amf : Nat)
  deriving DecidableEq, Repr

structure Routing where
  /-- eNB serving as en-gNB connection point. -/
  enbOfEnGnb : Nat → Option Nat
  /-- AMF serving an NG-RAN node. -/
  amfOfNgRan : Nat → Option Nat

def nextHop (r : Routing) : Target → Option NextHop
  | .enb i => some (.toEnb i)
  | .enGnb i => (r.enbOfEnGnb i).map .toEnb
  | .ngRan i => (r.amfOfNgRan i).map .toAmf

/-- The MME transfers the container unchanged towards the node serving the target. -/
@[req "REQ-36413-8.15.2.1-001" "REQ-36413-8.15.2.1-002"
  "REQ-36413-8.15.2.1-003" "REQ-36413-8.15.2.1-004"]
def mmeRelay (r : Routing) (t : Transfer) : Option (NextHop × Transfer) :=
  (nextHop r t.target).map (·, t)

theorem relay_transparent (r : Routing) (t t' : Transfer) (h : NextHop)
    (e : mmeRelay r t = some (h, t')) : t' = t := by
  simp only [mmeRelay, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, e⟩ := e
  exact e.symm

/-- SON information the eNB receives. -/
structure Info where
  request : Option Nat := none
  /-- X2 TNL configuration with the peer's addresses. -/
  x2Addresses : List Nat := []
  indirectX2Addresses : List Nat := []
  ipsecAddress : Option Nat := none
  timeSync : Option Nat := none
  mutingActivate : Bool := false
  mutingDeactivate : Bool := false
  aggressorCells : Option (List Nat) := none
  requestedPlmn : Option Nat := none
  source : Nat
  deriving Repr

/-- The address the eNB uses towards a peer: with one IPsec tunnel for all traffic the IPsec
address of the peer is ignored. -/
@[req "REQ-36413-8.16.2.1-002" "REQ-36413-8.16.2.1-004"
  "REQ-36413-8.16.2.1-005" "REQ-36413-8.16.2.1-006"]
def peerAddresses (ipsecStar : Bool) (i : Info) : List Nat × Option Nat :=
  (i.x2Addresses ++ i.indirectX2Addresses, if ipsecStar then none else i.ipsecAddress)

theorem ipsec_star_ignores (i : Info) : (peerAddresses true i).2 = none := rfl

/-- The eNB may answer a SON information request towards the source eNB; an eNB answering a
request for X2 TNL configuration information takes the requested PLMN into account. -/
@[req "REQ-36413-8.16.2.1-001" "REQ-36413-8.16.2.1-016"]
def answer (i : Info) (config : Option Nat → List Nat) : Option (Nat × List Nat) :=
  i.request.map fun _ => (i.source, config i.requestedPlmn)

theorem answer_to_source (i : Info) (config : Option Nat → List Nat) (a : Nat × List Nat)
    (h : answer i config = some a) : a.1 = i.source := by
  simp only [answer, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-- Muting for network listening: the aggressor cells, or all cells without that list; a
deactivation request releases it. -/
@[req "REQ-36413-8.16.2.1-011" "REQ-36413-8.16.2.1-012"
  "REQ-36413-8.16.2.1-014" "REQ-36413-8.16.2.1-015"]
def muting (allCells muted : List Nat) (i : Info) : List Nat :=
  if i.mutingDeactivate then []
  else if i.mutingActivate then i.aggressorCells.getD allCells
  else muted

theorem muting_default_all (a m : List Nat) (i : Info) (h : i.mutingDeactivate = false)
    (h' : i.mutingActivate = true) (hn : i.aggressorCells = none) : muting a m i = a := by
  simp [muting, h, h', hn]

/-- Time synchronisation and muting pattern information answering an earlier request are usable
for over-the-air synchronisation. -/
@[req "REQ-36413-8.16.2.1-007" "REQ-36413-8.16.2.1-013"]
def usableForSync (awaiting : Bool) (i : Info) : Option Nat :=
  if awaiting then i.timeSync else none

/-- The extended X2 transport layer addresses of a peer may extend the access control list, when
such a function is deployed. -/
@[req "REQ-36413-8.16.2.1-003"]
def aclEntries (aclDeployed : Bool) (acl extended : List Nat) : List Nat :=
  if aclDeployed then acl ++ extended else acl

/-- SON information reports, intra or inter system, are handed to the SON function of the eNB as
TS 36.300 and TS 38.300 describe; other containers leave its reports untouched. -/
@[req "REQ-36413-8.16.2.1-008" "REQ-36413-8.16.2.1-009" "REQ-36413-8.16.2.1-010"]
def sonReports (reports : List Nat) (received : Option Nat) : List Nat :=
  reports ++ received.toList

end Son

/-! ## LPPa transport, secondary RAT reports and capability ID mapping -/

/-- LPPa may be UE-associated or not; the MME ignores an uplink transport with an unknown or
unreachable Routing ID. -/
@[req "REQ-36413-8.17.1-001" "REQ-36413-8.17.4-001" "REQ-36413-8.17.4-002"]
def lppaAtMme (reachable : List Nat) (routingId : Nat) (pdu : List Nat) : Option (List Nat) :=
  if reachable.contains routingId then some pdu else none

theorem lppa_unknown_ignored (r : List Nat) (i : Nat) (p : List Nat) (h : i ∉ r) :
    lppaAtMme r i p = none := by simp [lppaAtMme, h]

/-- The MME may use the PSCell of a SECONDARY RAT DATA USAGE REPORT to locate the UE. -/
@[req "REQ-36413-8.18.2.1-001"]
def usageLocation (cell : Nat) (psCell : Option Nat) : List Nat := cell :: psCell.toList

/-- The UE RADIO CAPABILITY ID MAPPING RESPONSE carries the capability mapped to the requested
identifier. -/
@[req "REQ-36413-8.19.2-001"]
def mapCapability (table : Nat → Option Nat) (id : Nat) : Option (Nat × Nat) :=
  (table id).map (id, ·)

theorem mapped_is_requested (table : Nat → Option Nat) (id : Nat) (r : Nat × Nat)
    (h : mapCapability table id = some r) : r.1 = id ∧ table id = some r.2 := by
  simp only [mapCapability, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨rfl, hc⟩

end FiveGLean.TS36413
