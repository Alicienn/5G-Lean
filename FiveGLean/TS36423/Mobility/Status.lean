/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Types
import FiveGLean.TS36423.Mobility.Target

/-!
# SN Status Transfer and Early Status Transfer (TS 36.423 clauses 8.2.2 and 8.2.7)

PDCP COUNT values are pairs of sequence number and hyper frame number. Sequence numbers are
natural numbers, without wrap around.
-/

namespace FiveGLean.TS36423.Mobility

open FiveGLean.TS36423.EnDc (ErabId)

/-- A PDCP COUNT. -/
structure Count where
  sn : Nat
  hfn : Nat
  deriving DecidableEq, Repr

/-- A COUNT IE with its extended (or PDCP SN length 18) form. -/
structure CountValue where
  base : Count
  extended : Option Count := none
  deriving DecidableEq, Repr

/-- The extended value replaces the base one, when the node supports it. -/
@[req "REQ-36423-8.2.2.2-008" "REQ-36423-8.2.2.2-010" "REQ-36423-8.2.7.2-002"
  "REQ-36423-8.2.7.2-003"]
def CountValue.effective (supported : Bool) (v : CountValue) : Count :=
  if supported then v.extended.getD v.base else v.base

/-- One entry of `E-RABs Subject To Status Transfer List`. -/
structure StatusItem where
  erab : ErabId
  dlCount : Option CountValue := none
  ulCount : Option CountValue := none
  /-- `Receive Status Of UL PDCP SDUs`. -/
  receiveStatus : Option Nat := none
  deriving DecidableEq, Repr

/-- What a target does with the status of one E-RAB. -/
structure StatusUse where
  erab : ErabId
  /-- PDCP SN given to the first downlink packet without one. -/
  firstDlSn : Option Nat
  /-- Uplink packets below this SN are not delivered. -/
  ulFloor : Option Nat
  statusReport : Option Nat
  deriving DecidableEq, Repr

/-- How a target handles the message. -/
structure StatusPolicy where
  fullConfiguration : Bool := false
  /-- E-RABs with a change of PDCP version, PDCP SN length or RLC mode (EN-DC). -/
  changed : ErabId → Bool := fun _ => false
  supportsExtended : Bool := true
  /-- Uplink forwarding was requested and accepted. -/
  ulForwarding : ErabId → Bool := fun _ => false

/-- The target's use of the message. With full configuration the whole message is ignored, and a
reconfigured E-RAB is ignored. -/
@[req "REQ-36423-8.2.2.2-001" "REQ-36423-8.2.2.2-002" "REQ-36423-8.2.2.2-007"
  "REQ-36423-8.2.2.2-006"]
def useStatus (p : StatusPolicy) (items : List StatusItem) : List StatusUse :=
  if p.fullConfiguration then []
  else (items.filter (fun i => !p.changed i.erab)).map (fun i =>
    { erab := i.erab
      firstDlSn := i.dlCount.map (fun c => (c.effective p.supportsExtended).sn)
      ulFloor := i.ulCount.map (fun c => (c.effective p.supportsExtended).sn)
      statusReport := if p.ulForwarding i.erab then i.receiveStatus else none })

theorem useStatus_full (p : StatusPolicy) (items : List StatusItem)
    (h : p.fullConfiguration = true) : useStatus p items = [] := by
  simp [useStatus, h]

/-- Whether the target delivers an uplink packet with PDCP SN `sn`. -/
@[req "REQ-36423-8.2.2.2-009"]
def mayDeliverUl (floor : Option Nat) (sn : Nat) : Bool := floor.all (· ≤ sn)

theorem not_delivered_below (f sn : Nat) (h : sn < f) : mayDeliverUl (some f) sn = false := by
  have : ¬f ≤ sn := by omega
  simp [mayDeliverUl, this]

/-- The E-RABs listed for status transfer: those whose SN and HFN are to be preserved, and in a
DAPS handover also the RLC UM ones. -/
@[req "REQ-36423-8.2.2.2-004" "REQ-36423-8.2.2.2-005"]
def statusList (preserve rlcUm : ErabId → Bool) (daps : Bool) (erabs : List ErabId) :
    List ErabId :=
  erabs.filter (fun e => preserve e || (daps && rlcUm e))

/-- Whether the source keeps assigning PDCP SNs to an E-RAB after initiating the procedure: in a
DAPS handover, for E-RABs not configured with DAPS. -/
@[req "REQ-36423-8.2.2.2-003"]
def keepsAssigningSn (dapsHandover erabDaps : Bool) : Bool := dapsHandover && !erabDaps

/-! ## Early status -/

/-- The COUNT of the first forwarded downlink SDU, and the value to discard up to. -/
structure EarlyStatusItem where
  erab : ErabId
  firstDl : Option CountValue := none
  discardDl : Option CountValue := none
  deriving DecidableEq, Repr

/-- The target's first forwarded downlink COUNT per E-RAB. -/
@[req "REQ-36423-8.2.7.2-001"]
def firstForwardedCounts (supported : Bool) (items : List EarlyStatusItem) :
    List (ErabId × Count) :=
  items.filterMap (fun i => i.firstDl.map (fun c => (i.erab, c.effective supported)))

/-- The values the source (or CPAC sending node) passes on to the receiver: the extended value,
when included and supported, is forwarded instead of the basic one. -/
@[req "REQ-36423-8.2.7.2-004"]
def forwardedEarlyStatus (supported : Bool) (items : List EarlyStatusItem) :
    List EarlyStatusItem :=
  items.map fun i =>
    { i with firstDl := i.firstDl.map (fun c => { base := c.effective supported })
             discardDl := i.discardDl.map (fun c => { base := c.effective supported }) }

/-! ## Which context a status message concerns -/

/-- The X2AP IDs a UE-associated message can carry. -/
structure X2Ids where
  oldEnb : Option Nat := none
  newEnb : Option Nat := none
  sgnb : Option Nat := none
  deriving DecidableEq, Repr

/-- In EN-DC signalling the SgNB UE X2AP ID identifies the UE, and the handover IDs are
ignored. -/
@[req "REQ-36423-8.2.2.2-011" "REQ-36423-8.2.2.2-012" "REQ-36423-8.2.3.2-010"
  "REQ-36423-8.2.7.2-005"]
def endcIdentity (ids : X2Ids) : Option Nat := ids.sgnb

theorem endcIdentity_ignores (a b : Option Nat) (i : X2Ids) :
    endcIdentity { i with oldEnb := a, newEnb := b } = endcIdentity i := rfl

/-- A status transfer for a UE without prepared handover is ignored. -/
@[req "REQ-36423-8.2.2.3-001"]
def statusAccepted (l : Prepared) (newUeId : Nat) : Bool := l.any (·.newUeId == newUeId)

/-- With a DAPS handover the SN status transfer may also carry the uplink receiver status and
the downlink transmitter status of the E-RABs configured with DAPS. -/
@[req "REQ-36423-8.2.2.1-001"]
def dapsStatusMayBeSent (dapsHandover dapsErab : Bool) : Bool := dapsHandover && dapsErab

/-- An early status transfer needs a prepared DAPS or conditional handover. -/
@[req "REQ-36423-8.2.7.3-001"]
def earlyStatusAccepted (l : Prepared) (newUeId : Nat) : Bool :=
  l.any (fun p => p.newUeId == newUeId && (p.daps || p.conditional))

theorem earlyStatusAccepted_status (l : Prepared) (i : Nat)
    (h : earlyStatusAccepted l i = true) : statusAccepted l i = true := by
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hq
  exact List.any_eq_true.mpr ⟨p, hp, hq.1⟩

end FiveGLean.TS36423.Mobility
