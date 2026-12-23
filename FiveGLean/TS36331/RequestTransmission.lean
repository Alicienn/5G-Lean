/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.3.3 to 5.3.3.3c: transmission of the request messages

The establishment cause and identity of `RRCConnectionRequest`, the identity,
MAC-I and restoration of `RRCConnectionResumeRequest` for suspended and
inactive UEs, and the early data request. MAC-I inputs are the ordered list of
the fields; keys and ciphers are not computed.
-/

namespace FiveGLean.TS36331.RequestTransmission

/-- What the request reads. -/
structure Ue where
  nbIot : Bool
  epc : Bool
  mpsRedirect : Bool
  upperCause : Nat
  tmsiPart1 : Option Nat
  random : Nat
  multiTone : Bool
  multiCarrier : Bool
  cqiReporting : Bool
  cqi : Nat
  deriving Repr, DecidableEq

/-- `highPriorityAccess` for a redirection with MPS priority, else the upper
layer value. -/
@[req "REQ-36331-5.3.3.3-069" "REQ-36331-5.3.3.3-070"]
def cause (u : Ue) : Option Nat := if u.mpsRedirect then none else some u.upperCause

/-- The identity: the upper layer TMSI, or a random value below `2^40`. -/
@[req "REQ-36331-5.3.3.3-066" "REQ-36331-5.3.3.3-067" "REQ-36331-5.3.3.3-068"]
def identity (u : Ue) : Nat := u.tmsiPart1.getD (u.random % 2 ^ 40)

theorem random_identity_lt (u : Ue) (h : u.tmsiPart1 = none) : identity u < 2 ^ 40 := by
  simp only [identity, h, Option.getD_none]
  exact Nat.mod_lt _ (by omega)

/-- The extra fields and the CQI of an NB-IoT UE. -/
structure NbFields where
  multiTone : Bool
  multiCarrier : Bool
  earlyContentionResolution : Bool
  cqi : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.3-073" "REQ-36331-5.3.3.3-074" "REQ-36331-5.3.3.3-021"]
def nbFields (u : Ue) : NbFields :=
  ⟨u.epc && u.multiTone, u.epc && u.multiCarrier, u.epc,
    if u.cqiReporting then some u.cqi else none⟩

/-- The default NR PDCP configuration of SRB1 for a 5GC connection. -/
@[req "REQ-36331-5.3.3.3-071" "REQ-36331-5.3.3.3-072"]
def nrPdcpSrb1 (fiveGc nbIot : Bool) : Bool := fiveGc && !nbIot

/-- Transmission using PUR: the lower layers and the MAC entity. -/
inductive Pur
  | configureLowerLayers
  | deliverGrant
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.3-075" "REQ-36331-5.3.3.3-076"]
def purActions (pur : Bool) : List Pur :=
  if pur then [.configureLowerLayers, .deliverGrant] else []

theorem submit_after_config (p : Bool) :
    (purActions p).length = (if p then 2 else 0) := by
  cases p <;> rfl

/-! ## Resume request from a suspended connection -/

/-- The MAC-I input fields in order. -/
inductive MacInput
  | varShortResume
  | rrcIntKey
  | countBearerDirectionOnes
  deriving Repr, DecidableEq

/-- The short resume MAC-I is the 16 least significant bits of the MAC-I. -/
@[req "REQ-36331-5.3.3.3-018" "REQ-36331-5.3.3.3-019" "REQ-36331-5.3.3.3-020"]
def macInputs : List MacInput := [.varShortResume, .rrcIntKey, .countBearerDirectionOnes]

def shortMacI (macI : Nat) : Nat := macI % 2 ^ 16

theorem shortMacI_lt (m : Nat) : shortMacI m < 2 ^ 16 := Nat.mod_lt _ (by omega)

@[req "REQ-36331-5.3.3.3-008" "REQ-36331-5.3.3.3-016"]
def resumeCause (mtEdt : Bool) (upper : Nat) : Option Nat := if mtEdt then none else some upper

@[req "REQ-36331-5.3.3.3-077" "REQ-36331-5.3.3.3-078"]
def restoreSkipped (restoreScells restoreScg : Bool) : List Bool := [restoreScells, restoreScg]

/-- ANR information is flagged when available for the registered PLMN. -/
@[req "REQ-36331-5.3.3.3-079"]
def anrAvailable (upEdt nbIotEpc available rplmnListed : Bool) : Bool :=
  upEdt && nbIotEpc && available && rplmnListed

/-- The ways a resuming UE restores after early security reactivation. -/
structure Early where
  upEdtOrPur : Bool
  rohcProvided : Bool
  sameCell : Bool
  nbIotOrEpc : Bool
  fiveGc : Bool
  deriving Repr, DecidableEq

inductive Restore
  | pdcpAll
  | contextUsed (rohcContinue : Bool)
  | rohcKeep
  | rohcReset
  | resumeAll
  | pdcpSrb1
  | defaultSrb1
  | resumeSrb1
  deriving Repr, DecidableEq

/-- UP-EDT and PUR restore everything; other resumptions only SRB1. -/
@[req "REQ-36331-5.3.3.3-081" "REQ-36331-5.3.3.3-083" "REQ-36331-5.3.3.3-086"
  "REQ-36331-5.3.3.3-087"]
def earlyReactivation (e : Early) : List Restore :=
  if e.upEdtOrPur then
    let cont := e.rohcProvided && e.sameCell
    [.pdcpAll, .contextUsed cont, if cont then .rohcKeep else .rohcReset, .resumeAll]
  else
    (if e.nbIotOrEpc then [.pdcpSrb1] else []) ++
    (if e.fiveGc then [.defaultSrb1] else []) ++ [.resumeSrb1]

theorem upEdt_resumes_all (e : Early) (h : e.upEdtOrPur = true) :
    .resumeAll ∈ earlyReactivation e := by
  simp [earlyReactivation, h]

/-- The keys are derived before protection is resumed; ciphering of the user
data starts immediately. -/
inductive Sec
  | deriveKeNb
  | deriveRrcInt
  | deriveRrcEncUpEnc
  | resumeIntegrity
  | resumeCipheringRrc
  | resumeCipheringUp
  | useEdt
  | usePur
  | deliverGrant
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.3-089" "REQ-36331-5.3.3.3-090" "REQ-36331-5.3.3.3-091"
  "REQ-36331-5.3.3.3-092"]
def security (edt pur : Bool) : List Sec :=
  [.deriveKeNb, .deriveRrcInt, .deriveRrcEncUpEnc, .resumeIntegrity, .resumeCipheringRrc,
    .resumeCipheringUp] ++
  (if edt then [.useEdt] else if pur then [.usePur, .deliverGrant] else [])

@[req "REQ-36331-5.3.3.3-093" "REQ-36331-5.3.3.3-094"]
theorem ciphering_resumed (e p : Bool) :
    .resumeCipheringRrc ∈ security e p ∧ .resumeCipheringUp ∈ security e p := by
  simp [security]

@[req "REQ-36331-5.3.3.3-095" "REQ-36331-5.3.3.3-096" "REQ-36331-5.3.3.3-097"]
theorem lower_layer_configuration :
    .useEdt ∈ security true false ∧ .usePur ∈ security false true ∧
      .deliverGrant ∈ security false true := by
  decide

/-! ## Resume request from RRC_INACTIVE -/

/-- What stays out of the restored context. -/
inductive Excluded
  | mcgPhysical
  | mcgMac
  | nrPdcpConfig
  | mcgScells
  | nrSecondaryCellGroup
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.3-025" "REQ-36331-5.3.3.3-026" "REQ-36331-5.3.3.3-027"
  "REQ-36331-5.3.3.3-028"]
def excluded : List Excluded :=
  [.mcgPhysical, .mcgMac, .nrPdcpConfig, .mcgScells, .nrSecondaryCellGroup]

@[req "REQ-36331-5.3.3.3-029"]
theorem excluded_nodup : excluded.Nodup := by decide

@[req "REQ-36331-5.3.3.3-030" "REQ-36331-5.3.3.3-031" "REQ-36331-5.3.3.3-032"
  "REQ-36331-5.3.3.3-022"]
def inactiveMacInputs : List MacInput :=
  [.varShortResume, .rrcIntKey, .countBearerDirectionOnes]

@[req "REQ-36331-5.3.3.3-033" "REQ-36331-5.3.3.3-034" "REQ-36331-5.3.3.3-035"
  "REQ-36331-5.3.3.3-036"]
def inactiveKeys : List Sec := [.deriveKeNb, .deriveRrcInt, .deriveRrcEncUpEnc]

@[req "REQ-36331-5.3.3.3-037" "REQ-36331-5.3.3.3-038" "REQ-36331-5.3.3.3-039"
  "REQ-36331-5.3.3.3-040"]
def inactiveResume : List Restore := [.defaultSrb1, .resumeSrb1]

/-- An integrity check failure while T300 runs ends the attempt. -/
@[req "REQ-36331-5.3.3.3-041"]
def integrityFailure (t300Running failed : Bool) : Bool := t300Running && failed

/-! ## Early data request -/

@[req "REQ-36331-5.3.3.3-042" "REQ-36331-5.3.3.3-046" "REQ-36331-5.3.3.3-098"]
def earlyDataFields (nbIot cqiReporting : Bool) (cqi : Nat) (nas : List UInt8) :
    Option Nat × List UInt8 :=
  (if nbIot && cqiReporting then some cqi else none, nas)

inductive Edt
  | useEdt
  | usePur
  | deliverGrant
  | submit
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.3-048" "REQ-36331-5.3.3.3-049" "REQ-36331-5.3.3.3-050"
  "REQ-36331-5.3.3.3-051"]
def submitEarly (cpEdt pur : Bool) : List Edt :=
  (if cpEdt then [.useEdt] else if pur then [.usePur, .deliverGrant] else []) ++ [.submit]

theorem submit_last (a b : Bool) : (submitEarly a b).getLast? = some .submit := by
  simp [submitEarly]

/-- The actions on an EDT cancellation. -/
inductive Fallback
  | startT300
  | sendRequest
  | resumeFallbackActions
  | sendResumeRequest
  deriving Repr, DecidableEq

/-- Early data falls back to a connection request, an EPC resume for EDT to a
resume request. -/
@[req "REQ-36331-5.3.3.3-052" "REQ-36331-5.3.3.3-053" "REQ-36331-5.3.3.3-054"
  "REQ-36331-5.3.3.3-055"]
def edtCancelled (fromEarlyData : Bool) : List Fallback :=
  .startT300 ::
    (if fromEarlyData then [.sendRequest] else [.resumeFallbackActions, .sendResumeRequest])

@[req "REQ-36331-5.3.3.3-056"]
theorem resume_fallback : .sendResumeRequest ∈ edtCancelled false := by decide

/-- PUR lower layer indications: adjust the repetitions and the reference RSRP;
a successful CP transmission acts as an empty early data completion. -/
structure PurState where
  repetitions : Nat
  referenceRsrp : Int
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.3-058" "REQ-36331-5.3.3.3-059"]
def purIndication (s : PurState) (repetitions : Option Nat) (thresholdSet taAdjusted : Bool)
    (current : Int) : PurState :=
  ⟨repetitions.getD s.repetitions,
    if thresholdSet && taAdjusted then current else s.referenceRsrp⟩

@[req "REQ-36331-5.3.3.3-060" "REQ-36331-5.3.3.3-061"]
def onSuccess (transmissionSucceeded : Bool) : Option (List UInt8) :=
  if transmissionSucceeded then some [] else none

end FiveGLean.TS36331.RequestTransmission
