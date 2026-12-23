/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.3.4 and 5.3.3.4a: optional contents of the complete messages

The optional fields of `RRCConnectionSetupComplete` that depend on capabilities
and on what upper layers or the system information say, and the idle mode
reports of `RRCConnectionResumeComplete`.

The identities are in `SetupComplete.lean` and the availability indications in
`ConnectionSetup.lean`.
-/

namespace FiveGLean.TS36331.CompleteOptions

/-- What upper layers ask for and what the UE supports. -/
structure Upper where
  attachWithoutPdn : Bool := false
  upCiot : Bool := false
  cpCiot : Bool := false
  cpCiot5gs : Bool := false
  dcnId : Option Nat := none
  rlosAccess : Bool := false
  attachOrTau : Bool := false
  deriving Repr, DecidableEq

/-- The UE and the cell. -/
structure Ue where
  nbIot : Bool := false
  epc : Bool := true
  ciotEps : Bool := false
  ciot5gs : Bool := false
  rn : Bool := false
  bl : Bool := false
  iab : Bool := false
  ntn : Bool := false
  needsUlGaps : Bool := false
  /-- UL segmentation support with the network indication for each form. -/
  segmentation : Bool := false
  maxCapaSegmentation : Bool := false
  /-- A GNSS position fix in RRC_CONNECTED is supported. -/
  gnssFix : Bool := false
  /-- `gnss-PositionFixDurationReporting` is in SIB2. -/
  gnssFixReporting : Bool := false
  deriving Repr, DecidableEq

/-- The optional fields of the setup complete message. -/
structure SetupOptions where
  attachWithoutPdn : Bool
  upCiot : Bool
  cpCiot : Bool
  cpCiot5gs : Bool
  rnSubframeConfigReq : Bool
  dcnId : Option Nat
  lteM : Bool
  rlos : Bool
  ulGaps : Bool
  iabNode : Bool
  maxCapaSegments : Bool
  deriving Repr, DecidableEq

/-- The CIoT optimisation indications of the message. -/
structure Ciot where
  attachWithoutPdn : Bool
  upCiot : Bool
  cpCiot : Bool
  cpCiot5gs : Bool
  deriving Repr, DecidableEq

/-- Three further optional fields. -/
structure Extra where
  ulGaps : Bool
  iabNode : Bool
  maxCapaSegments : Bool
  deriving Repr, DecidableEq

/-- CIoT indications. -/
@[req "REQ-36331-5.3.3.4-059" "REQ-36331-5.3.3.4-060" "REQ-36331-5.3.3.4-061"
  "REQ-36331-5.3.3.4-062"]
def ciot (ue : Ue) (u : Upper) : Ciot :=
  { attachWithoutPdn := ue.ciotEps && u.attachWithoutPdn
    upCiot := ue.ciotEps && u.upCiot
    cpCiot := ue.ciotEps && !ue.nbIot && u.cpCiot
    cpCiot5gs := ue.ciot5gs && !ue.nbIot && u.cpCiot5gs }

/-- UL gaps, IAB and the largest segment count, the last not for NB-IoT and only
during an attach or tracking area update. -/
@[req "REQ-36331-5.3.3.4-082" "REQ-36331-5.3.3.4-145" "REQ-36331-5.3.3.4-148"]
def flags (ue : Ue) (u : Upper) : Extra :=
  { ulGaps := ue.needsUlGaps
    iabNode := ue.iab
    maxCapaSegments := ue.maxCapaSegmentation && !ue.nbIot && u.attachOrTau }

/-- Assemble the optional fields. -/
@[req "REQ-36331-5.3.3.4-063" "REQ-36331-5.3.3.4-070" "REQ-36331-5.3.3.4-071"
  "REQ-36331-5.3.3.4-081"]
def setupOptions (ue : Ue) (u : Upper) : SetupOptions :=
  let c := ciot ue u
  { attachWithoutPdn := c.attachWithoutPdn, upCiot := c.upCiot, cpCiot := c.cpCiot
    cpCiot5gs := c.cpCiot5gs
    rnSubframeConfigReq := ue.rn
    dcnId := if ue.epc then u.dcnId else none
    lteM := !ue.epc && ue.bl
    rlos := !ue.nbIot && u.rlosAccess
    ulGaps := (flags ue u).ulGaps
    iabNode := (flags ue u).iabNode
    maxCapaSegments := (flags ue u).maxCapaSegments }

/-- UL segmentation may be indicated, never for NB-IoT. -/
@[req "REQ-36331-5.3.3.4-084"]
def mayIndicateSegmentation (ue : Ue) (u : Upper) : Bool :=
  ue.segmentation && !ue.nbIot && u.attachOrTau

/-- NB-IoT never indicates control plane CIoT in these fields. -/
theorem nb_no_cp (ue : Ue) (u : Upper) (h : ue.nbIot = true) :
    (setupOptions ue u).cpCiot = false ∧ (setupOptions ue u).cpCiot5gs = false := by
  simp [setupOptions, ciot, h]

/-- The NTN fields. -/
structure Gnss where
  validityDuration : Option Nat
  positionFixDuration : Option Nat
  deriving Repr, DecidableEq

/-- The validity duration is sent on NTN; the fix duration only when supported
and requested by the system information. -/
@[req "REQ-36331-5.3.3.4-146" "REQ-36331-5.3.3.4-147" "REQ-36331-5.3.3.4-209"
  "REQ-36331-5.3.3.4-210"]
def gnss (ue : Ue) (remaining fixDuration : Nat) : Gnss :=
  if ue.ntn then
    ⟨some remaining, if ue.gnssFix && ue.gnssFixReporting then some fixDuration else none⟩
  else ⟨none, none⟩

/-- The mobility state before connecting is sent by an EPC UE other than
NB-IoT. -/
@[req "REQ-36331-5.3.3.4-067"]
def mobilityState (epc nbIot : Bool) (stateBeforeConnected : Nat) : Option Nat :=
  if epc && !nbIot then some stateBeforeConnected else none

/-- In the resume complete message it is sent when resuming from suspension. -/
@[req "REQ-36331-5.3.3.4-197"]
def resumeMobilityState (nbIot fromSuspended : Bool) (stateBeforeConnected : Nat) : Option Nat :=
  if !nbIot && fromSuspended then some stateBeforeConnected else none

/-- The stored `pur-ConfigID` is sent unless the setup answers a transmission
using that resource. -/
@[req "REQ-36331-5.3.3.4-066"]
def purConfigId (answersPur : Bool) (stored : Option Nat) : Option Nat :=
  if answersPur then none else stored

/-- The idle mode reports the UE holds. -/
structure IdleReports where
  eutraR15 : Option (List Nat) := none
  eutraR16 : Option (List Nat) := none
  nr : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- The idle mode report lists of the resume complete message. -/
structure ResumeReports where
  measResultListIdle : Option (List Nat)
  measResultListExtIdle : Option (List Nat)
  measResultListIdleNr : Option (List Nat)
  deriving Repr, DecidableEq

/-- When the resume message has `idleModeMeasurementReq` (not for NB-IoT), each
list takes the stored report of its kind. -/
@[req "REQ-36331-5.3.3.4-200" "REQ-36331-5.3.3.4-201" "REQ-36331-5.3.3.4-202"]
def resumeReports (nbIot requested : Bool) (v : IdleReports) : ResumeReports :=
  if !nbIot && requested then ⟨v.eutraR15, v.eutraR16, v.nr⟩ else ⟨none, none, none⟩

/-- The requested reports are discarded only once delivery is confirmed. -/
@[req "REQ-36331-5.3.3.4-203"]
def afterDelivery (nbIot requested confirmed : Bool) (v : IdleReports) : IdleReports :=
  if !nbIot && requested && confirmed then {} else v

theorem kept_until_confirmed (n r : Bool) (v : IdleReports) : afterDelivery n r false v = v := by
  simp [afterDelivery]

/-- The serving cell measurements are included for NB-IoT when the system
information asks and the UE supports it. -/
@[req "REQ-36331-5.3.3.4-083"]
def servingCellReport (nbIot supports requested : Bool) (value : Nat) : Option Nat :=
  if nbIot && supports && requested then some value else none

end FiveGLean.TS36331.CompleteOptions
