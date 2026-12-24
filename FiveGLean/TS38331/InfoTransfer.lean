/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.MobilityFromNr
import FiveGLean.TS38331.Reception
import FiveGLean.TS38331.UE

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

/-- The first entry of an identity list of SIB1: its cell identity (36 bits)
and first PLMN identity. -/
structure IdentityInfo where
  cellIdentity : Nat
  plmn : Nat
  deriving Repr, DecidableEq

structure Cell where
  npnOnly : Bool
  firstNpnInfo : IdentityInfo
  firstPlmnInfo : IdentityInfo
  gnbIdLength : Nat
  deriving Repr, DecidableEq

structure State where
  /-- Reference time given to upper layers, with its uncertainty. -/
  upperTime : Option (Nat × Option Nat) := none
  ignoreSib9Time : Bool := false
  storedEventId : Option Nat := none
  storedGnbId : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- The PLMN identity and the gNB identity, the leading `gNB-ID-Length` bits of
the cell identity, taken from SIB1: from the NPN list in an NPN-only cell for an
NPN capable UE, else from the PLMN list. -/
def gnbIdentity (npnCapable : Bool) (c : Cell) : Nat × Nat :=
  let info := if npnCapable && c.npnOnly then c.firstNpnInfo else c.firstPlmnInfo
  (info.plmn, info.cellIdentity / 2 ^ (36 - c.gnbIdLength))

/-- A dedicated reference time goes to the upper layers with its uncertainty,
and ends the use of SIB9. -/
@[req "REQ-38331-5.7.1.3-005"]
def onReferenceTime (s : State) (m : DlInfo) : State :=
  match m.referenceTime with
  | some t => { s with upperTime := some t, ignoreSib9Time := true }
  | none => s

/-- The reference time of a broadcast SIB9. -/
def onSib9Time (s : State) (t : Nat × Option Nat) : State :=
  if s.ignoreSib9Time then s else { s with upperTime := some t }

/-- With `sib9Fallback` the reference time of SIB9 is applied. -/
@[req "REQ-38331-5.7.1.3-007"]
def onSib9Fallback (sib9 : Option (Nat × Option Nat)) (s : State) (m : DlInfo) : State :=
  if m.sib9Fallback then { s with upperTime := sib9.or s.upperTime } else s

/-- With `clockQualityDetailsLevel`: the `eventID-TSS` and the global gNB
identity of SIB1 are stored in `VarTSS-Info`. -/
@[req "REQ-38331-5.7.1.3-011" "REQ-38331-5.7.1.3-012" "REQ-38331-5.7.1.3-013"
  "REQ-38331-5.7.1.3-014"]
def onClockQuality (npnCapable : Bool) (c : Cell) (s : State) (m : DlInfo) : State :=
  if m.clockQuality.isSome then
    { s with storedEventId := some m.eventIdTss, storedGnbId := some (gnbIdentity npnCapable c) }
  else s

def onDlInfo (npnCapable : Bool) (c : Cell) (sib9 : Option (Nat × Option Nat)) (s : State)
    (m : DlInfo) : State :=
  onClockQuality npnCapable c (onSib9Fallback sib9 (onReferenceTime s m) m) m

/-- Once a dedicated reference time was received, those of SIB9 are
ignored. -/
@[req "REQ-38331-5.7.1.3-006"]
theorem broadcast_time_ignored_after_dedicated (s : State) (m : DlInfo) (u : Nat × Option Nat)
    (h : m.referenceTime.isSome) :
    onSib9Time (onReferenceTime s m) u = onReferenceTime s m := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  simp [onReferenceTime, onSib9Time, ht]

inductive Upper where
  | nas (m : Nat)
  | propagationDelay (d : Int)
  | clockQuality (q : Nat)
  | f1c (i : Nat)
  deriving Repr, DecidableEq

/-- What goes to the upper layers: the NAS messages, and the propagation delay
calculated from the UE and gNB Rx-Tx time differences. -/
@[req "REQ-38331-5.7.1.3-002" "REQ-38331-5.7.1.3-008" "REQ-38331-5.7.1.3-009"]
def delivered (calculate : Int → Int → Int) (ueRxTxDiff : Int) (m : DlInfo) : List Upper :=
  m.nasMessages.map Upper.nas
    ++ (m.rxTxDiffGnb.map fun d => Upper.propagationDelay (calculate ueRxTxDiff d)).toList

/-- The delay of the accumulated Timing Advance commands when activated, the
clock quality level, and, on an IAB-MT, the F1-C information for its DU. -/
@[req "REQ-38331-5.7.1.3-010" "REQ-38331-5.7.1.3-015" "REQ-38331-5.7.1.3-016"
  "REQ-38331-5.7.1.3-017"]
def deliveredMore (iabMt : Bool) (timingAdvances : List Int) (m : DlInfo) : List Upper :=
  (if m.taPdcActivate then [.propagationDelay timingAdvances.sum] else [])
    ++ (m.clockQuality.map Upper.clockQuality).toList
    ++ (if iabMt then (m.f1cInfo.map Upper.f1c).toList else [])

theorem only_iab_gets_f1c (ta : List Int) (m : DlInfo) (i : Nat) :
    Upper.f1c i ∉ deliveredMore false ta m := by
  simp [deliveredMore]

/-! ## The MR-DC downlink transfer (5.7.1a) -/

/-- The message of `dl-DCCH-MessageNR`. -/
inductive NrDlDcch where
  | reconfiguration (m : Reception.Message)
  | release (suspend : Option SuspendConfig) (waitTime : Option (Fin 16))
  | mobilityFromNr (c : MobNr.Command)

/-- What the procedures act on. -/
structure MrdcState where
  reception : Reception.Config
  ue : UE
  mobility : MobNr.State
  timers : FiveGLean.Core.TCtx TS38331.T

inductive Performed where
  | reconfigured (r : Reception.Config × List Reception.Out)
  | released (r : Reaction)
  | left (r : MobNr.State × List MobNr.Out)

/-- The NR message is processed by its own procedure: 5.3.5.3, 5.3.8 or
5.4.3.3. -/
@[req "REQ-38331-5.7.1.3-019" "REQ-38331-5.7.1.3-020" "REQ-38331-5.7.1.3-021"]
def performNr (c : Reception.Ctx) (s : MrdcState) : NrDlDcch → Performed
  | .reconfiguration m => .reconfigured (Reception.receive c m s.reception)
  | .release suspend waitTime => .released (onRrcRelease s.timers s.ue suspend waitTime)
  | .mobilityFromNr cmd => .left (MobNr.onCommand s.mobility cmd)

/-! ## Uplink information transfer (5.7.2) -/

/-- An IAB-MT in connected state starts the transfer of F1-C information only
with SRB2 or split SRB2. -/
@[req "REQ-38331-5.7.2.2-001"]
def mayTransferF1c (iabMt connected srb2OrSplit : Bool) : Bool := iabMt && connected && srb2OrSplit

structure UlInfo where
  nas : Option Nat := none
  f1c : Option Nat := none
  deriving Repr, DecidableEq

/-- The NAS message of the upper layers and, from an IAB-MT, F1-C
information. -/
@[req "REQ-38331-5.7.2.3-002" "REQ-38331-5.7.2.3-003"]
def ulMessage (iabMt : Bool) (nasFromUpper f1cToTransfer : Option Nat) : UlInfo :=
  ⟨nasFromUpper, if iabMt then f1cToTransfer else none⟩

/-- Messages whose delivery was not confirmed are reported to the upper layers
after a radio link failure without AS security, or a PDCP reset of their SRB,
unless they only carried F1-C information. -/
@[req "REQ-38331-5.7.2.4-002"]
def reportsFailure (securityStarted radioLinkFailure pdcpReset confirmed : Bool) (lost : UlInfo) :
    Bool :=
  !confirmed && ((!securityStarted && radioLinkFailure) || pdcpReset)
    && !(lost.nas.isNone && lost.f1c.isSome)

theorem f1c_only_not_reported (a b c d : Bool) (i : Nat) :
    reportsFailure a b c d ⟨none, some i⟩ = false := by
  simp [reportsFailure]

/-- The container of an MR-DC uplink transfer. -/
inductive MrdcContainer where
  | ulDcchMessageNr (m : Nat)
  | ulDcchMessageEutra (m : Nat)
  deriving Repr, DecidableEq

/-- NR information goes in the NR container; else E-UTRA information in the
E-UTRA one. -/
@[req "REQ-38331-5.7.2.4-004" "REQ-38331-5.7.2.4-005"]
def mrdcContainer (nr eutra : Option Nat) : Option MrdcContainer :=
  (nr.map .ulDcchMessageNr).or (eutra.map .ulDcchMessageEutra)

/-- The E-UTRA RRC messages that carry V2X sidelink information. -/
inductive V2xInfo where
  | measurementReport (m : Nat)
  | sidelinkUeInformation (m : Nat)
  | ueAssistanceInformation (m : Nat)
  deriving Repr, DecidableEq

structure IratTransfer where
  ulDcchMessageEutra : V2xInfo
  deriving Repr, DecidableEq

/-- V2X sidelink information for E-UTRA goes in `ul-DCCH-MessageEUTRA`. -/
@[req "REQ-38331-5.7.2.4-008"]
def iratTransfer (v2x : Option V2xInfo) : Option IratTransfer := v2x.map IratTransfer.mk

/-! ## Failure information for RLC bearers (5.7.5) -/

/-- A failure the UE detected. -/
inductive Detected where
  | rlcBearer (logicalChannel cellGroup : Nat) (scg : Bool)
  | dapsHandover
  deriving Repr, DecidableEq

inductive FailureType where
  | rlcFailure
  | dapsFailure
  deriving Repr, DecidableEq

structure FailureInfo where
  logicalChannel : Option Nat
  cellGroup : Option Nat
  failureType : FailureType
  deriving Repr, DecidableEq

/-- `FailureInfoRLC-Bearer` names the failing bearer; `FailureInfoDAPS` only
the failure. -/
@[req "REQ-38331-5.7.5.3-002" "REQ-38331-5.7.5.3-003" "REQ-38331-5.7.5.3-004"
  "REQ-38331-5.7.5.3-005"]
def failureInfo : Detected → FailureInfo
  | .rlcBearer lc cg _ => ⟨some lc, some cg, .rlcFailure⟩
  | .dapsHandover => ⟨none, none, .dapsFailure⟩

inductive Path where
  | srb1
  | srb3
  | embeddedEutra
  | embeddedNr
  deriving Repr, DecidableEq

inductive Dc where
  | enDc
  | nrDc
  deriving Repr, DecidableEq

/-- How the message goes out: over SRB1 for the MCG and DAPS, and for the SCG
over SRB3 if configured, else embedded in the MCG's uplink transfer. -/
@[req "REQ-38331-5.7.5.3-006" "REQ-38331-5.7.5.3-007" "REQ-38331-5.7.5.3-008"
  "REQ-38331-5.7.5.3-009"]
def path (f : Detected) (srb3 : Bool) (dc : Dc) : Path :=
  match f with
  | .dapsHandover => .srb1
  | .rlcBearer _ _ false => .srb1
  | .rlcBearer _ _ true =>
    if srb3 then .srb3
    else match dc with
      | .enDc => .embeddedEutra
      | .nrDc => .embeddedNr

/-- Detecting a failure initiates the transmission of the message. -/
@[req "REQ-38331-5.7.5.2-002"]
def onDetected (f : Option Detected) (srb3 : Bool) (dc : Dc) : Option (FailureInfo × Path) :=
  f.map fun d => (failureInfo d, path d srb3 dc)

end FiveGLean.TS38331.InfoXfer
