/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.300: permissions and list items of the overview

Statements of the stage 2 description that say what a UE or node need not do, and
single items of lists: NR Femto path switch, bandwidth adaptation, system
information of secondary cells, paging monitoring, uplink priorities, the number
of slices, NTN operation and PDU Set information.

The two sentences of clauses 16.1.1 and 16.15.1 that only say that the mechanisms
are not limited to URLLC or XR services are not modelled, see `Waivers.md`.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## NR Femto path switch (4.10.2.1) -/

/-- What the NR Femto node includes in `PATH SWITCH REQUEST` to its gateway. -/
structure FemtoPathSwitch where
  servingAmfGuami : Nat
  sourceAmfUeNgapId : Nat
  deriving DecidableEq, Repr

/-- The GUAMI of the serving AMF and the source AMF UE NGAP ID are both
included. -/
@[req "REQ-38300-4.10.2.1-006" "REQ-38300-4.10.2.1-007"]
def femtoPathSwitch (guami sourceId : Nat) : FemtoPathSwitch :=
  { servingAmfGuami := guami, sourceAmfUeNgapId := sourceId }

/-! ## Bandwidth adaptation (6.10) -/

/-- The part of the cell bandwidth a UE uses: width, position and subcarrier
spacing, all changeable by order. -/
structure AdaptedBandwidth where
  width : Nat
  location : Nat
  scs : Nat
  deriving DecidableEq, Repr

/-- The bandwidth of the UE only has to fit inside the cell: it need not be as
large. -/
@[req "REQ-38300-6.10-001"]
def AdaptedBandwidth.fits (cellWidth : Nat) (b : AdaptedBandwidth) : Bool :=
  decide (b.location + b.width ≤ cellWidth)

theorem AdaptedBandwidth.narrower_fits (cellWidth w l s : Nat) (h : l + w ≤ cellWidth) :
    AdaptedBandwidth.fits cellWidth ⟨w, l, s⟩ = true := by
  simp [AdaptedBandwidth.fits, h]

/-! ## System information of secondary cells (7.7, 16.10.6.3) -/

/-- How a UE in connected mode obtains system information of an SCell. -/
inductive SiSource where
  | dedicatedRrc
  | scellBroadcast
  deriving DecidableEq, Repr

/-- When an SCell is added, dedicated RRC signalling gives all the required
system information, so the UE need not read the broadcast of the SCell. -/
@[req "REQ-38300-7.7-001"]
def scellSiSource : SiSource := .dedicatedRrc

/-- The same for SIB20 of an SCell for multicast and broadcast services. -/
@[req "REQ-38300-16.10.6.3-001"]
def scellSib20Source : SiSource := .dedicatedRrc

/-! ## Paging (9.2.5) -/

/-- In RRC_IDLE and RRC_INACTIVE the UE is only required to monitor one paging
occasion per DRX cycle. -/
@[req "REQ-38300-9.2.5-019"]
def requiredPagingOccasions (cycle po : Nat) : List Nat := [cycle * 1024 + po]

theorem requiredPagingOccasions_one (cycle po : Nat) :
    (requiredPagingOccasions cycle po).length = 1 := rfl

/-! ## Uplink priorities (10.5.2) -/

/-- The priority, prioritised bit rate and bucket size duration RRC gives to a
logical channel. -/
structure LogicalChannelRate where
  priority : Nat
  prioritisedBitRate : Nat
  bucketSizeDuration : Nat
  deriving DecidableEq, Repr

/-- The values are those RRC chooses; the ones signalled over NG to the gNB need
not be related to them. -/
@[req "REQ-38300-10.5.2-002"]
def rrcChannelRate (rrc : LogicalChannelRate) (_fromNg : Option LogicalChannelRate) :
    LogicalChannelRate :=
  rrc

theorem rrcChannelRate_independent (r : LogicalChannelRate) (a b : Option LogicalChannelRate) :
    rrcChannelRate r a = rrcChannelRate r b := rfl

/-! ## Number of slices (16.3.1) -/

/-- The number of slices a UE has to support at the same time: eight, although
the network may support hundreds. -/
@[req "REQ-38300-16.3.1-019"]
def requiredSimultaneousSlices : Nat := 8

/-- A UE that supports eight slices meets the requirement, whatever the network
supports. -/
def meetsSliceRequirement (supported : Nat) : Bool :=
  decide (requiredSimultaneousSlices ≤ supported)

theorem eight_slices_suffice : meetsSliceRequirement 8 = true := by decide

/-! ## NTN operation and maintenance (16.14.7) -/

/-- Additional information for the gNB to switch a feeder or service link over. -/
structure LinkSwitchInfo where
  feederLink : Option Nat := none
  serviceLink : Option Nat := none
  switchTime : Nat := 0
  deriving DecidableEq, Repr

/-- A switch-over can be prepared when the information names a link. -/
@[req "REQ-38300-16.14.7-017"]
def LinkSwitchInfo.usable (i : LinkSwitchInfo) : Bool :=
  i.feederLink.isSome || i.serviceLink.isSome

/-! ## PDU Set Integrated Handling Information (16.15.2) -/

/-- PSIHI: whether all the PDUs of a PDU Set are needed by the application. -/
structure Psihi where
  allPdusNeeded : Bool
  deriving DecidableEq, Repr

/-- When all PDUs are needed, losing one makes the received set unusable. -/
@[req "REQ-38300-16.15.2-018"]
def Psihi.setUsable (i : Psihi) (total received : Nat) : Bool :=
  if i.allPdusNeeded then decide (total ≤ received) else decide (0 < received)

theorem Psihi.incomplete_unusable (total received : Nat) (h : received < total) :
    Psihi.setUsable ⟨true⟩ total received = false := by
  simp [Psihi.setUsable, h]

end FiveGLean.TS38300
