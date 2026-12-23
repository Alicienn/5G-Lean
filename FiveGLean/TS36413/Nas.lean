/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Ids

/-!
# NAS transport (clause 8.6)

INITIAL UE MESSAGE, DOWNLINK and UPLINK NAS TRANSPORT, NAS NON DELIVERY INDICATION and REROUTE
NAS REQUEST.
-/

namespace FiveGLean.TS36413

/-- The UE-associated logical S1-connection may already exist; if not, the NAS transport
initiates it. -/
@[req "REQ-36413-8.6.1-001" "REQ-36413-8.6.1-002"]
def nasConnection (existing : Option Nat) (newEnbId : Nat) : Nat := existing.getD newEnbId

/-- What the eNB knows when the first uplink NAS message arrives. -/
structure RrcFirstNas where
  nas : Nat
  sTmsi : Option Nat := none
  gummei : Option Nat := none
  gummeiType : Option Nat := none
  csgCell : Option Nat := none
  hybridCell : Option Nat := none
  relayNode : Bool := false
  lgwAddress : Option Nat := none

/-- The INITIAL UE MESSAGE. -/
structure InitialUeMessage where
  enbUeS1apId : Nat
  nas : Nat
  sTmsi : Option Nat
  gummei : Option Nat
  gummeiType : Option Nat
  csgId : Option Nat
  cellAccessMode : Bool
  gwTransportAddress : Option Nat
  relayNodeIndicator : Bool
  deriving DecidableEq, Repr

/-- The eNB forwards the first NAS message with a unique eNB UE S1AP ID and what it received
from the radio: the S-TMSI, the GUMMEI (without NNSF), CSG information and the L-GW address. -/
@[req "REQ-36413-8.6.2.1-001" "REQ-36413-8.6.2.1-003"
  "REQ-36413-8.6.2.1-004" "REQ-36413-8.6.2.1-005"]
def initialUeMessage (usedIds : List Nat) (nnsf : Bool) (r : RrcFirstNas) : InitialUeMessage :=
  { enbUeS1apId := enbAllocate usedIds, nas := r.nas, sTmsi := r.sTmsi,
    gummei := if nnsf then none else r.gummei,
    gummeiType := if nnsf then none else r.gummeiType,
    csgId := r.csgCell.orElse fun _ => r.hybridCell, cellAccessMode := r.hybridCell.isSome,
    gwTransportAddress := r.lgwAddress, relayNodeIndicator := r.relayNode }

theorem initial_message_fresh (used : List Nat) (n : Bool) (r : RrcFirstNas) :
    (initialUeMessage used n r).enbUeS1apId ∉ used := freshId_unused used

/-- A CSG cell puts the CSG Id in the message, a hybrid cell also the Cell Access Mode. -/
@[req "REQ-36413-8.6.2.1-006" "REQ-36413-8.6.2.1-007"]
theorem csg_in_initial (used : List Nat) (n : Bool) (r : RrcFirstNas) (c : Nat) :
    (r.csgCell = some c → (initialUeMessage used n r).csgId = some c) ∧
      (r.csgCell = none → r.hybridCell = some c →
        (initialUeMessage used n r).csgId = some c ∧
          (initialUeMessage used n r).cellAccessMode = true) := by
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · simp [initialUeMessage, h, Option.orElse]
  · simp [initialUeMessage, h, h', Option.orElse]

/-- A relay node connection carries the GW address and the Relay Node Indicator, and an eNB
with an L-GW for LIPA the GW address. -/
@[req "REQ-36413-8.6.2.1-008" "REQ-36413-8.6.2.1-009"]
theorem relay_and_lipa (used : List Nat) (n : Bool) (r : RrcFirstNas) (a : Nat)
    (h : r.lgwAddress = some a) :
    (initialUeMessage used n r).gwTransportAddress = some a ∧
      (r.relayNode = true → (initialUeMessage used n r).relayNodeIndicator = true) := by
  exact ⟨by simp [initialUeMessage, h], fun hr => by simp [initialUeMessage, hr]⟩

/-- The information of the INITIAL UE MESSAGE the MME uses: what it uses as TS 23.401,
TS 23.139 and TS 24.301 define. -/
@[req "REQ-36413-8.6.2.1-010" "REQ-36413-8.6.2.1-011"
  "REQ-36413-8.6.2.1-012" "REQ-36413-8.6.2.1-013"]
def mmeUsesFromInitial (supported : Bool) (ies : List (Nat × Nat)) : List (Nat × Nat) :=
  if supported then ies else []

@[req "REQ-36413-8.6.2.1-014" "REQ-36413-8.6.2.1-015"
  "REQ-36413-8.6.2.1-016" "REQ-36413-8.6.2.1-017"]
theorem mme_uses_supported (ies : List (Nat × Nat)) : mmeUsesFromInitial true ies = ies := rfl

/-- The application layer measurement capability, the EDT session indication, the IAB node
indication and the coarse location request mark the UE context accordingly. -/
@[req "REQ-36413-8.6.2.1-018" "REQ-36413-8.6.2.1-019"
  "REQ-36413-8.6.2.1-020" "REQ-36413-8.6.2.1-021"]
def initialMarks (supported : Bool) (measurement edt iabNode coarse : Bool) : List Bool :=
  [supported && measurement, supported && edt, iabNode, supported && coarse]

theorem iab_marked_regardless (s m e c : Bool) :
    (initialMarks s m e true c)[2]? = some true := rfl

/-- UPLINK NAS TRANSPORT: sent for a UE with a UE-associated connection, with the NAS message
and the TAI and ECGI of the current cell, and the PSCell information with EN-DC. -/
structure UplinkNasTransport where
  nas : Nat
  tai : Nat
  ecgi : Nat
  pscell : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36413-8.6.2.3-001" "REQ-36413-8.6.2.3-002" "REQ-36413-8.6.2.3-006"]
def uplinkNas (connected enDc : Bool) (nas tai ecgi : Nat) (pscell : Option Nat) :
    Option UplinkNasTransport :=
  if connected then some { nas, tai, ecgi, pscell := if enDc then pscell else none } else none

theorem uplink_needs_connection (enDc : Bool) (n t e : Nat) (p : Option Nat) :
    uplinkNas false enDc n t e p = none := rfl

/-- The MME uses the GW and SIPTO L-GW addresses and the LHN ID of the uplink transport for
LIPA and SIPTO@LN. -/
@[req "REQ-36413-8.6.2.3-003" "REQ-36413-8.6.2.3-004" "REQ-36413-8.6.2.3-005"]
def mmeUsesFromUplink (supported : Bool) (gw sipto lhn : Option Nat) : List (Option Nat) :=
  if supported then [gw, sipto, lhn] else [none, none, none]

/-- A NAS message the eNB does not start to deliver, or cannot be sure the UE received, is
reported with the NAS message and a cause. -/
@[req "REQ-36413-8.6.2.4-001"]
def nonDelivery (delivered started : Bool) (nas : Nat) (cause : Cause) : Option (Nat × Cause) :=
  if started && delivered then none else some (nas, cause)

theorem undelivered_reported (d s : Bool) (n : Nat) (c : Cause) (h : ¬(d = true ∧ s = true)) :
    nonDelivery d s n c = some (n, c) := by
  cases d <;> cases s <;> simp [nonDelivery] at h ⊢

/-- On REROUTE NAS REQUEST the eNB sends the INITIAL UE MESSAGE to an MME of the indicated
dedicated core network, with the Additional GUTI and UE Usage Type when present. -/
structure Reroute where
  mmeGroupId : Nat
  additionalGuti : Option Nat := none
  ueUsageType : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-36413-8.6.2.5-001" "REQ-36413-8.6.2.5-002" "REQ-36413-8.6.2.5-003"]
def rerouteTarget (supported : Bool) (select : Nat → Option Nat → Nat) (r : Reroute) :
    Option (Nat × Option Nat) :=
  if supported then some (select r.mmeGroupId r.additionalGuti, r.ueUsageType) else none

theorem reroute_keeps_usage (select : Nat → Option Nat → Nat) (r : Reroute) :
    (rerouteTarget true select r).map (·.2) = some r.ueUsageType := rfl

/-- An expected S-TMSI that is missing from the INITIAL UE MESSAGE fails the procedure. -/
@[req "REQ-36413-8.6.4-001"]
def initialAccepted (expected : Bool) (sTmsi : Option Nat) : Bool := !expected || sTmsi.isSome

end FiveGLean.TS36413
