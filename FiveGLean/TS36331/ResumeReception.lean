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

/-- From RRC_INACTIVE without `fullConfig`, the MCG physical layer, MAC, RLC and
PDCP configurations come from the UE Inactive AS context. -/
@[req "REQ-36331-5.3.3.4-105" "REQ-36331-5.3.3.4-106" "REQ-36331-5.3.3.4-107"
  "REQ-36331-5.3.3.4-108"]
theorem inactive_restores :
    restoration { inactive := true, fiveGc := true } = .fromInactive := by
  decide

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
  deactivated : Bool
  deriving Repr, DecidableEq

/-- The MCG SCells and the secondary cell group are restored only on request;
otherwise an existing dual connectivity configuration is released, and what is
restored is deactivated. -/
@[req "REQ-36331-5.3.3.4-097" "REQ-36331-5.3.3.4-098" "REQ-36331-5.3.3.4-099"
  "REQ-36331-5.3.3.4-100"]
def groups (restoreScells restoreScg hadDc : Bool) : Groups :=
  ⟨restoreScells, !restoreScells, restoreScg, !restoreScg && hadDc,
    restoreScells || restoreScg⟩

/-- A group is never both restored and released, in either branch. -/
@[req "REQ-36331-5.3.3.4-109" "REQ-36331-5.3.3.4-110" "REQ-36331-5.3.3.4-111"
  "REQ-36331-5.3.3.4-112"]
theorem never_both (a b c : Bool) :
    ((groups a b c).restoreScells ∧ (groups a b c).releaseScells → False) ∧
      ((groups a b c).restoreScg ∧ (groups a b c).releaseDc → False) := by
  cases a <;> cases b <;> cases c <;> simp [groups]

/-- The secondary group configuration, and the TDM patterns released with it. -/
@[req "REQ-36331-5.3.3.4-101" "REQ-36331-5.3.3.4-113"]
def releasesTdmPattern (g : Groups) : Bool := g.releaseDc

/-- Restored SCells and groups start deactivated. -/
@[req "REQ-36331-5.3.3.4-103" "REQ-36331-5.3.3.4-115"]
theorem restored_deactivated (a b c : Bool) :
    (groups a b c).deactivated = ((groups a b c).restoreScells || (groups a b c).restoreScg) :=
  rfl

/-- Steps of the security handling, in order. -/
inductive Step
  | updateKenb
  | storeNcc
  | deriveIntegrityKey
  | verifyIntegrity
  | deriveCipherKeys
  | resumeIntegrity
  | resumeCiphering
  deriving Repr, DecidableEq

/-- The security steps: none when the chaining count is ignored; otherwise the
later ones only after the integrity check passes. -/
@[req "REQ-36331-5.3.3.4-179" "REQ-36331-5.3.3.4-180" "REQ-36331-5.3.3.4-181"
  "REQ-36331-5.3.3.4-182"]
def securitySteps (ignoreNcc integrityOk : Bool) : List Step :=
  if ignoreNcc then []
  else [Step.updateKenb, .storeNcc, .deriveIntegrityKey, .verifyIntegrity] ++
    if integrityOk then [.deriveCipherKeys, .resumeIntegrity, .resumeCiphering] else []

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
@[req "REQ-36331-5.3.3.4-184"]
theorem no_ciphering_after_failure (i : Bool) :
    Step.resumeCiphering ∉ securitySteps i false := by
  cases i <;> simp [securitySteps]

/-- A failed check never leads to the connected state with fresh keys. -/
theorem failure_leaves : outcome false false = .leftOther := rfl

/-- Timers stopped whenever they run. -/
@[req "REQ-36331-5.3.3.4-086" "REQ-36331-5.3.3.4-089" "REQ-36331-5.3.3.4-165"
  "REQ-36331-5.3.3.4-166"]
def stopList : List Nat := [300, 380, 303, 305, 306, 308, 320, 350, 360, 322, 323]

/-- T302, T309 and T331 have follow-up actions. -/
structure TimerActions where
  running : List Nat
  /-- The actions of 5.3.16.4 for barred access categories. -/
  barringAlleviation : Bool
  /-- The idle measurement stop of 5.6.20.3. -/
  idleMeasStop : Bool
  deriving Repr, DecidableEq

/-- Stop the timers and report the follow-ups. -/
@[req "REQ-36331-5.3.3.4-087" "REQ-36331-5.3.3.4-163" "REQ-36331-5.3.3.4-176"
  "REQ-36331-5.3.3.4-177"]
def stopTimers (fiveGc : Bool) (running : List Nat) : TimerActions :=
  ⟨running.filter fun t => !(stopList ++ [302, 309, 331]).contains t,
    running.contains 309 || (running.contains 302 && fiveGc), running.contains 331⟩

/-- On EPC a running T302 alone alleviates nothing. -/
@[req "REQ-36331-5.3.3.4-164"]
theorem epc_t302 : (stopTimers false [302]).barringAlleviation = false := rfl

/-- SRB2 and the DRBs are resumed except for early data. -/
@[req "REQ-36331-5.3.3.4-160"]
def resumesBearers (c : Context) : Bool := !c.edtOrPur

end FiveGLean.TS36331.ResumeReception
