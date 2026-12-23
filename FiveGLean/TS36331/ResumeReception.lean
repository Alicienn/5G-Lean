/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.4a: reception of RRCConnectionResume

Which configuration is restored, which cell groups survive, the security steps
in their order and the timers that are stopped. The header compression context
and the availability indications are in `ConnectionSetup.lean`.

Not modelled: the key derivation and integrity functions, and the NR procedures
of TS 38.331 that the message can trigger.
-/

namespace FiveGLean.TS36331.ResumeReception

/-- What the UE knows when the message arrives. -/
structure Context where
  /-- The request was for early data or a preconfigured resource. -/
  edtOrPur : Bool := false
  pur : Bool := false
  /-- From RRC_INACTIVE rather than from suspension. -/
  inactive : Bool := false
  /-- Connected to 5GC. -/
  fiveGc : Bool := false
  nbIot : Bool := false
  fullConfig : Bool := false
  deriving Repr, DecidableEq

/-- How the stored configuration is used. -/
inductive Restoration
  /-- Early data: the stored context is discarded. -/
  | discardOnly
  /-- PDCP is re-established and cell groups are handled by their flags. -/
  | reestablishPdcp
  | fullConfiguration
  /-- Lower layer configurations come from the UE Inactive AS context. -/
  | fromInactive
  /-- All layers come from the stored UE AS context. -/
  | allStored
  deriving Repr, DecidableEq

/-- The branch taken on the stored context. -/
@[req "REQ-36331-5.3.3.4-090" "REQ-36331-5.3.3.4-092" "REQ-36331-5.3.3.4-104"
  "REQ-36331-5.3.3.4-117"]
def restoration (c : Context) : Restoration :=
  if c.edtOrPur then .discardOnly
  else if !c.inactive && (!c.fiveGc || (c.nbIot && !c.fullConfig)) then .reestablishPdcp
  else if c.fullConfig then .fullConfiguration
  else if c.inactive then .fromInactive
  else .allStored

/-- From RRC_INACTIVE without `fullConfig` the stored context comes from the UE
Inactive AS context. -/
theorem inactive_restores :
    restoration { inactive := true, fiveGc := true } = .fromInactive := by
  decide

/-- The lower layer configurations. -/
inductive Layer
  | mcgPhysical
  | mcgMac
  | mcgRlc
  | pdcp
  deriving Repr, DecidableEq

/-- The configurations restored from a stored context: from RRC_INACTIVE and
from a suspended connection without `fullConfig` (NB-IoT in 5GC aside) the MCG
physical layer, MAC, RLC and PDCP configurations. -/
@[req "REQ-36331-5.3.3.4-105" "REQ-36331-5.3.3.4-106" "REQ-36331-5.3.3.4-107"
  "REQ-36331-5.3.3.4-108"]
def restoredLayers : Restoration → List Layer
  | .fromInactive | .allStored => [.mcgPhysical, .mcgMac, .mcgRlc, .pdcp]
  | _ => []

/-- A preconfigured resource resume also starts the time alignment timer. -/
@[req "REQ-36331-5.3.3.4-091"]
def startsTimeAlignment (c : Context) : Bool := c.edtOrPur && c.pur

/-- The stored context is discarded in the branches that replace it. -/
@[req "REQ-36331-5.3.3.4-102" "REQ-36331-5.3.3.4-114" "REQ-36331-5.3.3.4-118"]
def discardsContext (r : Restoration) : Bool := r != .fullConfiguration

/-- The cell group decisions of the message. -/
structure Groups where
  restoreScells : Bool
  releaseScells : Bool
  restoreScg : Bool
  releaseDc : Bool
  deriving Repr, DecidableEq

/-- The MCG SCells and the secondary cell group are restored only on request;
otherwise an existing dual connectivity configuration is released, and what is
restored is deactivated. -/
@[req "REQ-36331-5.3.3.4-097" "REQ-36331-5.3.3.4-098" "REQ-36331-5.3.3.4-099"
  "REQ-36331-5.3.3.4-100"]
def groups (restoreScells restoreScg hadDc : Bool) : Groups :=
  ⟨restoreScells, !restoreScells, restoreScg, !restoreScg && hadDc⟩

/-- A group is never both restored and released. -/
theorem never_both (a b c : Bool) :
    ((groups a b c).restoreScells ∧ (groups a b c).releaseScells → False) ∧
      ((groups a b c).restoreScg ∧ (groups a b c).releaseDc → False) := by
  cases a <;> cases b <;> cases c <;> simp [groups]

/-- From RRC_INACTIVE the same decisions apply to the UE Inactive AS context,
with NGEN-DC as the dual connectivity configuration. -/
@[req "REQ-36331-5.3.3.4-109" "REQ-36331-5.3.3.4-110" "REQ-36331-5.3.3.4-111"
  "REQ-36331-5.3.3.4-112"]
def inactiveGroups (restoreScells restoreScg hadNgenDc : Bool) : Groups :=
  groups restoreScells restoreScg hadNgenDc

/-- The secondary group configuration, and the TDM patterns released with it. -/
@[req "REQ-36331-5.3.3.4-101" "REQ-36331-5.3.3.4-113"]
def releasesTdmPattern (g : Groups) : Bool := g.releaseDc

/-- Restored MCG and SCG SCells start deactivated. -/
@[req "REQ-36331-5.3.3.4-103" "REQ-36331-5.3.3.4-115"]
def deactivates (g : Groups) : Bool := g.restoreScells || g.restoreScg

/-- Steps of the security handling, in order. The arguments are the
`nextHopChainingCount` of the message and the previously configured
algorithms. -/
inductive Step
  /-- KeNB from the KASME of the current KeNB, with the message NCC. -/
  | updateKenb (ncc : Nat)
  | storeNcc (ncc : Nat)
  | deriveIntegrityKey (algorithm : Nat)
  | verifyIntegrity (algorithm : Nat)
  /-- KRRCenc and KUPenc. -/
  | deriveCipherKeys (algorithm : Nat)
  | resumeIntegrity (algorithm : Nat)
  | resumeCiphering (algorithm : Nat)
  deriving Repr, DecidableEq

/-- Once the integrity check passed, the ciphering keys are derived and
protection resumes. -/
@[req "REQ-36331-5.3.3.4-184"]
def afterCheck (integrityOk : Bool) (integrity ciphering : Nat) : List Step :=
  if integrityOk then
    [.deriveCipherKeys ciphering, .resumeIntegrity integrity, .resumeCiphering ciphering]
  else []

/-- The security steps of a resume from suspension in EPC, unless the chaining
count is ignored; the later ones only after the integrity check passes. -/
@[req "REQ-36331-5.3.3.4-179" "REQ-36331-5.3.3.4-180" "REQ-36331-5.3.3.4-181"
  "REQ-36331-5.3.3.4-182"]
def securitySteps (suspendedEpc ignoreNcc integrityOk : Bool) (ncc integrity ciphering : Nat) :
    List Step :=
  if !suspendedEpc || ignoreNcc then []
  else [Step.updateKenb ncc, .storeNcc ncc, .deriveIntegrityKey integrity,
      .verifyIntegrity integrity] ++ afterCheck integrityOk integrity ciphering

/-- The chaining count is ignored after early reactivation and from Inactive. -/
@[req "REQ-36331-5.3.3.4-178"]
def ignoresNcc (earlyReactivation inactive : Bool) : Bool := earlyReactivation || inactive

/-- What the integrity check leads to. -/
inductive Outcome
  | connected
  | leftOther
  deriving Repr, DecidableEq

/-- A failed check releases with cause `other`. -/
@[req "REQ-36331-5.3.3.4-183" "REQ-36331-5.3.3.4-185"]
def outcome (ignoreNcc integrityOk : Bool) : Outcome :=
  if !ignoreNcc && !integrityOk then .leftOther else .connected

/-- Ciphering is never resumed for a message that failed the check. -/
theorem no_ciphering_after_failure (e i : Bool) (n a c : Nat) :
    Step.resumeCiphering c ∉ securitySteps e i false n a c := by
  cases e <;> cases i <;> simp [securitySteps, afterCheck]

/-- A failed check never leads to the connected state with fresh keys. -/
theorem failure_leaves : outcome false false = .leftOther := rfl

/-- Timers stopped whenever they run. -/
def stopList : List Nat := [300, 380, 303, 305, 306, 308, 320, 350, 360, 322, 323]

/-- T300, T380, T303 and T305 are among the stopped timers. -/
@[req "REQ-36331-5.3.3.4-086" "REQ-36331-5.3.3.4-089" "REQ-36331-5.3.3.4-165"
  "REQ-36331-5.3.3.4-166"]
def stopResumeTimers (running : List Nat) : List Nat :=
  running.filter fun t => !stopList.contains t

/-- T302, T309 and T331 have follow-up actions. -/
structure TimerActions where
  running : List Nat
  /-- The actions of 5.3.16.4 for barred access categories. -/
  barringAlleviation : Bool
  /-- The idle measurement stop of 5.6.20.3. -/
  idleMeasStop : Bool
  deriving Repr, DecidableEq

/-- T331 stops and, if it ran, so does the idle mode measurement. -/
@[req "REQ-36331-5.3.3.4-176"]
def stopIdleMeasTimer (running : List Nat) : List Nat × Bool :=
  (running.filter (· != 331), running.contains 331)

/-- Stop the timers and report the follow-ups. -/
@[req "REQ-36331-5.3.3.4-087" "REQ-36331-5.3.3.4-163" "REQ-36331-5.3.3.4-164"
  "REQ-36331-5.3.3.4-177"]
def stopTimers (fiveGc : Bool) (running : List Nat) : TimerActions :=
  let r := stopIdleMeasTimer (stopResumeTimers running)
  ⟨r.1.filter fun t => !([302, 309] : List Nat).contains t,
    running.contains 309 || (running.contains 302 && fiveGc), r.2⟩

/-- On EPC a running T302 alone alleviates nothing. -/
theorem epc_t302 : (stopTimers false [302]).barringAlleviation = false := rfl

/-- SRB2 and the DRBs are resumed except for early data. -/
@[req "REQ-36331-5.3.3.4-160"]
def resumesBearers (c : Context) : Bool := !c.edtOrPur

end FiveGLean.TS36331.ResumeReception
