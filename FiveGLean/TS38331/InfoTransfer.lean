/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.7.1, 5.7.2 and 5.7.5: information transfer and RLC failure

`DLInformationTransfer` and its MR-DC form, the uplink transfers, and the
`FailureInformation` for a failing RLC bearer.
-/

namespace FiveGLean.TS38331.InfoXfer

open FiveGLean.Spec

/-! ## Downlink information transfer (5.7.1.3) -/

structure DlInfo where
  nasMessages : List Nat := []
  referenceTime : Option (Nat × Option Nat) := none
  sib9Fallback : Bool := false
  rxTxDiffGnb : Option Int := none
  taPdcActivate : Bool := false
  clockQuality : Option Nat := none
  eventIdTss : Nat := 0
  f1cInfo : Option Nat := none
  deriving Repr, DecidableEq

structure Cell where
  npnOnly : Bool
  firstNpnGnb : Nat × Nat
  firstPlmnGnb : Nat × Nat
  deriving Repr, DecidableEq

structure State where
  /-- Reference time given to upper layers, with its uncertainty. -/
  upperTime : Option (Nat × Option Nat) := none
  ignoreSib9Time : Bool := false
  storedEventId : Option Nat := none
  storedGnbId : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- The global gNB identity taken from SIB1: the NPN one in an NPN-only cell
for an NPN capable UE, else the PLMN one. -/
@[req "REQ-38331-5.7.1.3-012" "REQ-38331-5.7.1.3-013"]
def gnbIdentity (npnCapable : Bool) (c : Cell) : Nat × Nat :=
  if npnCapable && c.npnOnly then c.firstNpnGnb else c.firstPlmnGnb

@[req "REQ-38331-5.7.1.3-001" "REQ-38331-5.7.1.3-003" "REQ-38331-5.7.1.3-004"
  "REQ-38331-5.7.1.3-005"]
def onReferenceTime (s : State) (m : DlInfo) : State :=
  match m.referenceTime with
  | some t => { s with upperTime := some t, ignoreSib9Time := true }
  | none => s

@[req "REQ-38331-5.7.1.3-011" "REQ-38331-5.7.1.3-014"]
def onClockQuality (npnCapable : Bool) (c : Cell) (s : State) (m : DlInfo) : State :=
  if m.clockQuality.isSome then
    { s with storedEventId := some m.eventIdTss, storedGnbId := some (gnbIdentity npnCapable c) }
  else s

def onDlInfo (npnCapable : Bool) (c : Cell) (s : State) (m : DlInfo) : State :=
  onClockQuality npnCapable c (onReferenceTime s m) m

/-- Once a dedicated reference time came, later broadcast ones are
ignored, whatever else arrives. -/
@[req "REQ-38331-5.7.1.3-006"]
theorem dedicated_time_sticks (n : Bool) (c : Cell) (s : State) (m : DlInfo)
    (h : s.ignoreSib9Time = true) : (onDlInfo n c s m).ignoreSib9Time = true := by
  unfold onDlInfo onClockQuality onReferenceTime
  split <;> split <;> simp [h]

inductive Upper where
  | nas (m : Nat)
  | sib9Time
  | propagationDelayRxTx (d : Int)
  | propagationDelayTa
  | clockQuality (q : Nat)
  | f1c (i : Nat)
  deriving Repr, DecidableEq

/-- What goes to the upper layers (and, on an IAB-MT, to the collocated
DU). -/
@[req "REQ-38331-5.7.1.3-002" "REQ-38331-5.7.1.3-007" "REQ-38331-5.7.1.3-008"
  "REQ-38331-5.7.1.3-009"]
def delivered (m : DlInfo) : List Upper :=
  m.nasMessages.map Upper.nas
    ++ (if m.sib9Fallback then [.sib9Time] else [])
    ++ (m.rxTxDiffGnb.map Upper.propagationDelayRxTx).toList

@[req "REQ-38331-5.7.1.3-010" "REQ-38331-5.7.1.3-015" "REQ-38331-5.7.1.3-016"
  "REQ-38331-5.7.1.3-017"]
def deliveredMore (iabMt : Bool) (m : DlInfo) : List Upper :=
  (if m.taPdcActivate then [.propagationDelayTa] else [])
    ++ (m.clockQuality.map Upper.clockQuality).toList
    ++ (if iabMt then (m.f1cInfo.map Upper.f1c).toList else [])

theorem only_iab_gets_f1c (m : DlInfo) (i : Nat) : Upper.f1c i ∉ deliveredMore false m := by
  unfold deliveredMore
  cases m.taPdcActivate <;> cases m.clockQuality <;> simp

/-! ## The MR-DC downlink transfer (5.7.1a) -/

inductive Embedded where
  | nrReconfiguration
  | nrRelease
  | mobilityFromNr
  | eutraReconfiguration
  | eutraRelease
  | mobilityFromEutra
  deriving Repr, DecidableEq

/-- The procedure a message embedded in `DLInformationTransferMRDC`
starts. -/
@[req "REQ-38331-5.7.1.3-019" "REQ-38331-5.7.1.3-020" "REQ-38331-5.7.1.3-021"
  "REQ-38331-5.7.1.3-022"]
def procedureOf : Embedded → String
  | .nrReconfiguration => "38.331 5.3.5.3"
  | .nrRelease => "38.331 5.3.8"
  | .mobilityFromNr => "38.331 5.4.3.3"
  | .eutraReconfiguration => "36.331 5.3.5.4"
  | .eutraRelease => "36.331 5.3.8"
  | .mobilityFromEutra => "36.331 5.4.3.3"

@[req "REQ-38331-5.7.1.3-023" "REQ-38331-5.7.1.3-024"]
theorem eutra_release_and_mobility :
    procedureOf .eutraRelease = "36.331 5.3.8" ∧
      procedureOf .mobilityFromEutra = "36.331 5.4.3.3" := ⟨rfl, rfl⟩

/-- The NR message, if any, takes precedence over the E-UTRA one. -/
@[req "REQ-38331-5.7.1.3-018"]
def dispatch (nr eutra : Option Embedded) : Option Embedded := nr.or eutra

/-! ## Uplink information transfer (5.7.2) -/

/-- The uplink transfer is started in connected state, or in inactive state
during SDT. -/
@[req "REQ-38331-5.7.2.2-001"]
def mayInitiateUl (connected inactive sdt : Bool) : Bool := connected || (inactive && sdt)

structure UlInfo where
  nas : Option Nat := none
  f1c : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.2.3-001" "REQ-38331-5.7.2.3-002" "REQ-38331-5.7.2.3-003"
  "REQ-38331-5.7.2.3-004"]
def ulMessage (nasFromUpper f1cFromIab : Option Nat) : UlInfo := ⟨nasFromUpper, f1cFromIab⟩

/-- A lost message is reported to the upper layers unless it only carried
F1-C information. -/
@[req "REQ-38331-5.7.2.4-001" "REQ-38331-5.7.2.4-002"]
def reportsFailure (lost : UlInfo) : Bool := lost.nas.isSome

theorem f1c_only_not_reported (i : Option Nat) : reportsFailure ⟨none, i⟩ = false := rfl

/-- The containers of the MR-DC uplink transfers: NR dedicated information,
E-UTRA dedicated information, and the V2X sidelink one towards E-UTRA. -/
@[req "REQ-38331-5.7.2.4-003" "REQ-38331-5.7.2.4-004" "REQ-38331-5.7.2.4-005"
  "REQ-38331-5.7.2.4-006"]
def mrdcContainers (nr eutra : Option Nat) : List (String × Nat) :=
  (nr.map (("ul-DCCH-MessageNR", ·))).toList
    ++ (eutra.map (("ul-DCCH-MessageEUTRA", ·))).toList

@[req "REQ-38331-5.7.2.4-007" "REQ-38331-5.7.2.4-008" "REQ-38331-5.7.2.4-009"]
def iratContainer (v2x : Nat) : List (String × Nat) := [("ul-DCCH-MessageEUTRA", v2x)]

/-! ## Failure information for RLC bearers (5.7.5) -/

structure RlcFailure where
  logicalChannel : Nat
  cellGroup : Nat
  daps : Bool := false
  deriving Repr, DecidableEq

inductive FailureType where
  | rlc
  | daps
  deriving Repr, DecidableEq

structure FailureInfo where
  logicalChannel : Nat
  cellGroup : Nat
  failureType : FailureType
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.5.3-001" "REQ-38331-5.7.5.3-002" "REQ-38331-5.7.5.3-003"
  "REQ-38331-5.7.5.3-004"]
def failureMessage (f : RlcFailure) : FailureInfo :=
  ⟨f.logicalChannel, f.cellGroup, if f.daps then .daps else .rlc⟩

@[req "REQ-38331-5.7.5.3-005"]
theorem daps_type_iff (f : RlcFailure) : (failureMessage f).failureType = .daps ↔ f.daps = true := by
  cases h : f.daps <;> simp [failureMessage, h]

inductive Path where
  | srb1
  | srb3
  | embeddedEutra
  | embeddedNr
  deriving Repr, DecidableEq

inductive Dc where
  | none
  | enDc
  | nrDc
  deriving Repr, DecidableEq

/-- How the message goes out: over SRB1 for the MCG, and for the SCG over
SRB3 if set up, else embedded in the MCG's transfer. -/
@[req "REQ-38331-5.7.5.3-006" "REQ-38331-5.7.5.3-007" "REQ-38331-5.7.5.3-008"
  "REQ-38331-5.7.5.3-009"]
def path (scgBearer srb3 : Bool) (dc : Dc) : Path :=
  if !scgBearer then .srb1
  else if srb3 then .srb3
  else match dc with
    | .enDc => .embeddedEutra
    | _ => .embeddedNr

theorem mcg_failure_over_srb1 (s : Bool) (d : Dc) : path false s d = .srb1 := rfl

@[req "REQ-38331-5.7.5.2-001" "REQ-38331-5.7.5.2-002"]
def onRlcFailure (f : Option RlcFailure) : Option FailureInfo := f.map failureMessage

end FiveGLean.TS38331.InfoXfer
