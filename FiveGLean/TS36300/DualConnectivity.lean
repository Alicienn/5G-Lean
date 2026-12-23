/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Handover

/-!
# TS 36.300 clauses 10.1.2.8, 10.1.2.9 and 10.1.6: dual connectivity, LWA mobility and PSCell
failure

The SeNB keeps the bearers of one UE. A modification may be refused only when it asks for more
than releases, so releases always go through; the GTP tunnel end points are switched at the
re-establishment points named by the text.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## The SeNB's view of a UE (10.1.2.8.1 to 10.1.2.8.2) -/

structure ScgBearer where
  id : Nat
  option : BearerOption
  deriving DecidableEq, Repr

structure SenbUe where
  bearers : List ScgBearer := []
  cells : List Nat := []
  deriving Repr

inductive Initiator where | menb | senb
  deriving DecidableEq, Repr

structure ModRequest where
  initiator : Initiator
  addBearers : List ScgBearer := []
  releaseBearers : List Nat := []
  releaseCells : List Nat := []
  deriving Repr

/-- A request that only releases. -/
def ModRequest.releaseOnly (r : ModRequest) : Bool := r.addBearers.isEmpty

/-- The SeNB may reject an addition or a modification, but not one that only releases SCG cells,
SCG bearers or the SCG part of split bearers. -/
@[req "REQ-36300-10.1.2.8.1-001" "REQ-36300-10.1.2.8.2-002"]
def mayReject (r : ModRequest) : Bool := !r.releaseOnly

def SenbUe.apply (s : SenbUe) (r : ModRequest) : SenbUe :=
  { bearers := s.bearers.filter (fun b => !r.releaseBearers.contains b.id) ++ r.addBearers,
    cells := s.cells.filter (!r.releaseCells.contains ·) }

/-- The SeNB modification procedure, started by either node: rejected only when allowed. -/
@[req "REQ-36300-10.1.2.8.2-001" "REQ-36300-10.1.2.8.2-007"]
def SenbUe.modify (s : SenbUe) (r : ModRequest) (accept : Bool) : Option SenbUe :=
  if accept || !mayReject r then some (s.apply r) else none

theorem release_always_applied (s : SenbUe) (r : ModRequest) (a : Bool)
    (h : r.releaseOnly = true) : s.modify r a = some (s.apply r) := by
  have : mayReject r = false := by simp [mayReject, h]
  cases a <;> simp [SenbUe.modify, this]

theorem released_bearer_gone (s : SenbUe) (r : ModRequest) (i : Nat) (hr : i ∈ r.releaseBearers)
    (hn : ∀ b ∈ r.addBearers, b.id ≠ i) : ∀ b ∈ (s.apply r).bearers, b.id ≠ i := by
  intro b hb
  simp only [SenbUe.apply, List.mem_append, List.mem_filter] at hb
  rcases hb with ⟨_, hb⟩ | hb
  · intro e
    simp [e, hr] at hb
  · exact hn b hb

/-- The MeNB may smooth the activation of dual connectivity for SCG bearers with data
forwarding and SN status transfer. -/
@[req "REQ-36300-10.1.2.8.1-002"]
def minimiseInterruption (scgBearer lossSensitive : Bool) : List String :=
  if scgBearer && lossSensitive then ["data forwarding", "SN status transfer"] else []

/-- The modification request and its acknowledgement: bearer and UE context, forwarding
addresses where applicable, SCG-ConfigInfo with the MCG configuration and the whole UE
capabilities, answered with SCG-Config. -/
structure ModRequestMessage where
  bearerContexts : List ScgBearer
  forwardingAddresses : List Nat
  mcgConfiguration : Nat
  ueCapabilities : List Nat
  deriving Repr

structure ModAckMessage where
  scgConfig : Option Nat
  forwardingAddresses : List Nat
  deriving Repr

@[req "REQ-36300-10.1.2.8.2-003" "REQ-36300-10.1.2.8.2.1-001"]
def mkModRequest (bearers : List ScgBearer) (forwarding : List Nat) (mcg : Nat)
    (caps : List Nat) : ModRequestMessage := ⟨bearers, forwarding, mcg, caps⟩

theorem all_capabilities_sent (b : List ScgBearer) (f : List Nat) (m : Nat) (c : List Nat) :
    (mkModRequest b f m c).ueCapabilities = c := rfl

@[req "REQ-36300-10.1.2.8.2-004" "REQ-36300-10.1.2.8.2.1-003"]
def mkModAck (scgConfig : Option Nat) (forwarding : List Nat) : ModAckMessage :=
  ⟨scgConfig, forwarding⟩

/-- The SeNB Modification Required message carries bearer or other context and the new SCG
radio configuration. -/
structure ModRequired where
  bearerContexts : List ScgBearer
  scgConfig : Nat
  deriving Repr

@[req "REQ-36300-10.1.2.8.2-008"]
def mkModRequired (bearers : List ScgBearer) (scgConfig : Nat) : ModRequired :=
  ⟨bearers, scgConfig⟩

/-- A tunnel end point that changes with a re-establishment or recovery. -/
structure Teid where
  old : Nat
  new : Nat
  switched : Bool := false
  deriving DecidableEq, Repr

def Teid.current (t : Teid) : Nat := if t.switched then t.new else t.old

/-- The MeNB keeps sending downlink PDUs with the previous DL TEID until it re-establishes
PDCP or performs data recovery. -/
@[req "REQ-36300-10.1.2.8.2-005"]
def Teid.onPdcpEvent (t : Teid) (reestablishOrRecover : Bool) : Teid :=
  { t with switched := t.switched || reestablishOrRecover }

/-- The SeNB keeps sending uplink PDUs with the previous UL TEID until it re-establishes RLC. -/
@[req "REQ-36300-10.1.2.8.2.1-002"]
def Teid.onRlcReestablishment (t : Teid) (reestablished : Bool) : Teid :=
  { t with switched := t.switched || reestablished }

theorem teid_old_until_event (t : Teid) (h : t.switched = false) :
    (t.onPdcpEvent false).current = t.old ∧ (t.onRlcReestablishment false).current = t.old := by
  simp [Teid.current, Teid.onPdcpEvent, Teid.onRlcReestablishment, h]

/-- After the new configuration is applied the UE may send uplink. -/
@[req "REQ-36300-10.1.2.8.2-006" "REQ-36300-10.1.2.8.2-009"]
def ueUplinkAllowed (configurationApplied randomAccessNeeded randomAccessDone : Bool) : Bool :=
  configurationApplied && (!randomAccessNeeded || randomAccessDone)

/-- Data forwarding between MeNB and SeNB may take place, also at an intra-MeNB handover that
involves an SCG change. -/
@[req "REQ-36300-10.1.2.8.2.1-004"]
def forwardBetweenNodes (bearers : List ScgBearer) : List Nat :=
  (bearers.filter fun b => b.option != .mcg).map (·.id)

/-! ## SeNB release and change (10.1.2.8.3 to 10.1.2.8.8) -/

structure ReleaseState where
  forwarding : Bool
  providingData : Bool
  contextHeld : Bool
  deriving DecidableEq, Repr

/-- Either node may start the SeNB release; the MeNB tells the UE, if needed, to release the
entire SCG configuration. -/
@[req "REQ-36300-10.1.2.8.3-001" "REQ-36300-10.1.2.8.3-002" "REQ-36300-10.1.2.8.3-005"]
def menbReleaseIndication (_i : Initiator) (ueHasScg : Bool) : Bool := ueHasScg

/-- The SeNB may start forwarding and stop providing data as early as it receives the release
confirmation. -/
@[req "REQ-36300-10.1.2.8.3-004"]
def ReleaseState.onReleaseConfirm (s : ReleaseState) (start : Bool) : ReleaseState :=
  { s with forwarding := s.forwarding || start, providingData := s.providingData && !start }

/-- Data forwarding that is running goes on across the release, at a SeNB change, an
MeNB-to-eNB change and an inter-MeNB handover without SeNB change. -/
@[req "REQ-36300-10.1.2.8.3-003" "REQ-36300-10.1.2.8.3-006" "REQ-36300-10.1.2.8.4-004"
  "REQ-36300-10.1.2.8.5-003"]
def ReleaseState.release (s : ReleaseState) : ReleaseState := { s with contextHeld := false }

theorem release_keeps_forwarding (s : ReleaseState) : s.release.forwarding = s.forwarding := rfl

@[req "REQ-36300-10.1.2.8.8-003"]
def ReleaseState.handover (s : ReleaseState) : ReleaseState := s

/-- Forwarding may start as early as the source SeNB receives the release request. -/
@[req "REQ-36300-10.1.2.8.4-003" "REQ-36300-10.1.2.8.5-002"]
def ReleaseState.onReleaseRequest (s : ReleaseState) (start : Bool) : ReleaseState :=
  { s with forwarding := s.forwarding || start }

/-- RACH-less change: the preallocated grant may be in the reconfiguration message, otherwise
the UE watches PDCCH of the target SeNB. -/
@[req "REQ-36300-10.1.2.8.4-001" "REQ-36300-10.1.2.8.4-002"]
def rachlessUplink (grant : Option Nat) : Bool := grant.isNone

theorem no_grant_monitor : rachlessUplink none = true := rfl

/-- At an MeNB to eNB change the target's handover command releases the SCG configuration and
may give forwarding addresses. -/
structure ScgHandoverAck where
  releaseScg : Bool
  scgConfig : Option Nat
  forwardingAddresses : List Nat
  deriving Repr

@[req "REQ-36300-10.1.2.8.5-001"]
def ackToEnb (forwarding : List Nat) : ScgHandoverAck := ⟨true, none, forwarding⟩

/-- At an eNB to MeNB change and at an inter-MeNB handover without SeNB change, the target MeNB
sends a container with the SCG configuration and may give forwarding addresses. -/
@[req "REQ-36300-10.1.2.8.7-001" "REQ-36300-10.1.2.8.8-001"]
def ackToMenb (scg : Nat) (forwarding : List Nat) : ScgHandoverAck := ⟨false, some scg, forwarding⟩

theorem menb_ack_keeps_scg (s : Nat) (f : List Nat) : (ackToMenb s f).releaseScg = false := rfl

/-- SCG change within one SeNB uses the modification procedure, where the path switch and the
forwarding of an SCG bearer may be suppressed. -/
@[req "REQ-36300-10.1.2.8.6-001"]
def scgChangeSteps (suppress : Bool) : List String :=
  "SeNB Modification" :: if suppress then [] else ["path switch", "data forwarding"]

/-- At an inter-MeNB handover without SeNB change, forwarding of SCG bearers may be omitted. -/
@[req "REQ-36300-10.1.2.8.8-002"]
def forwardingForBearer (b : ScgBearer) (omitScg : Bool) : Bool := !(b.option == .scg && omitScg)

/-- The SeNB keeps the UE context of the target MeNB when the release request says so. -/
@[req "REQ-36300-10.1.2.8.8-004"]
def senbReleasesContext (keepIndication : Bool) : Bool := !keepIndication

theorem keep_indication_keeps : senbReleasesContext true = false := rfl

/-! ## LWA at an inter-eNB handover without WT change (10.1.2.9) -/

/-- The WT checks that the UE context is present. -/
@[req "REQ-36300-10.1.2.9.1-001"]
def wtContextPresent (contexts : List Nat) (ue : Nat) : Bool := contexts.contains ue

structure LwaHandoverAck where
  lwaConfiguration : Nat
  contextKept : Bool
  forwardingAddresses : List Nat
  deriving Repr

/-- Only if both the target eNB and the WT keep the LWA connection does the acknowledgement carry
the LWA configuration and the context kept indicator. -/
@[req "REQ-36300-10.1.2.9.1-002"]
def lwaHandoverAck (targetKeeps wtKeeps : Bool) (config : Nat) (forwarding : List Nat) :
    Option LwaHandoverAck :=
  if targetKeeps && wtKeeps then some ⟨config, true, forwarding⟩ else none

/-- End markers: the WT may pass them on when it can tell them apart and may use them to decide
where to forward; the UE may switch PDCP keys on them and the source eNB may use them to
process or discard what arrives. -/
inductive LwaNode where | wt | ue | sourceEnb | targetEnb
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.2.9.1-003" "REQ-36300-10.1.2.9.1-005"]
def wtForwardsTo (distinguishes seenEndMarker : Bool) : LwaNode :=
  if distinguishes && seenEndMarker then .targetEnb else .sourceEnb

@[req "REQ-36300-10.1.2.9.1-004"]
def ueKeyAfterEndMarker (oldKey newKey : Nat) (seen : Bool) : Nat := if seen then newKey else oldKey

@[req "REQ-36300-10.1.2.9.1-006"]
def sourceHandles (beforeEndMarker : Bool) : Bool := beforeEndMarker

/-! ## Radio link failure of the PSCell (10.1.6) -/

/-- At a failure of the PSCell the UE reports it to the MeNB and does not re-establish its
connection. -/
inductive FailureAction where | reportToMenb | reestablish
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.6-001"]
def onRadioLinkFailure (pscell : Bool) : FailureAction :=
  if pscell then .reportToMenb else .reestablish

theorem pscell_failure_reports : onRadioLinkFailure true = .reportToMenb := rfl

end FiveGLean.TS36300
