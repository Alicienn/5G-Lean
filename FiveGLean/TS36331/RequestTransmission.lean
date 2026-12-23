/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36331.ConnectionReception
import FiveGLean.TS36331.RequestContents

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
  /-- `ng-5G-S-TMSI-Part1`. -/
  tmsiPart1 : Option Nat
  /-- The whole 5G-S-TMSI, sent by an NB-IoT UE. -/
  ng5gSTmsi : Option Nat := none
  random : Nat
  multiTone : Bool
  multiCarrier : Bool
  /-- DL channel quality reporting in MSG3 is supported. -/
  cqiReporting : Bool
  /-- `cqi-Reporting` is present in SIB2-NB. -/
  cqiReportingPresent : Bool := true
  cqi : Nat
  deriving Repr, DecidableEq

/-- `highPriorityAccess` for a redirection with MPS priority, else the upper
layer value. -/
@[req "REQ-36331-5.3.3.3-070"]
def cause (u : Ue) : Request.Cause :=
  if u.mpsRedirect then .highPriorityAccess else .upper u.upperCause

/-- The identity: part 1 of the upper layer 5G-S-TMSI (NB-IoT the whole one),
or a random value below `2^40`. -/
@[req "REQ-36331-5.3.3.3-066" "REQ-36331-5.3.3.3-067" "REQ-36331-5.3.3.3-068"]
def identity (u : Ue) : Nat :=
  (if u.nbIot then u.ng5gSTmsi else u.tmsiPart1).getD (u.random % 2 ^ 40)

theorem random_identity_lt (u : Ue) (h : u.tmsiPart1 = none) (h' : u.ng5gSTmsi = none) :
    identity u < 2 ^ 40 := by
  simp only [identity, h, h', ite_self, Option.getD_none]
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
  ⟨u.nbIot && u.epc && u.multiTone, u.nbIot && u.epc && u.multiCarrier, u.nbIot && u.epc,
    if u.nbIot && u.cqiReporting && u.cqiReportingPresent then some u.cqi else none⟩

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

def shortMacI (macI : Nat) : Nat := macI % 2 ^ 16

theorem shortMacI_lt (m : Nat) : shortMacI m < 2 ^ 16 := Nat.mod_lt _ (by omega)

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
  "REQ-36331-5.3.3.3-088"]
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

/-- What the keys are derived from: the stored `nextHopChainingCount` of the
release and the previously configured algorithms. -/
structure Stored where
  ncc : Nat
  integrity : Nat
  ciphering : Nat
  deriving Repr, DecidableEq

/-- The keys are derived before protection is resumed; ciphering of the user
data starts immediately. -/
inductive Sec
  /-- KeNB from the KASME of the current KeNB, with the stored NCC. -/
  | deriveKeNb (ncc : Nat)
  | deriveRrcInt (algorithm : Nat)
  /-- KRRCenc and KUPenc. -/
  | deriveRrcEncUpEnc (algorithm : Nat)
  | resumeIntegrity (algorithm : Nat)
  | resumeCipheringRrc (algorithm : Nat)
  | resumeCipheringUp (algorithm : Nat)
  | useEdt
  | usePur
  | deliverGrant
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.3.3-089" "REQ-36331-5.3.3.3-090" "REQ-36331-5.3.3.3-091"
  "REQ-36331-5.3.3.3-092"]
def security (s : Stored) (edt pur : Bool) : List Sec :=
  [.deriveKeNb s.ncc, .deriveRrcInt s.integrity, .deriveRrcEncUpEnc s.ciphering,
    .resumeIntegrity s.integrity, .resumeCipheringRrc s.ciphering,
    .resumeCipheringUp s.ciphering] ++
  (if edt then [.useEdt] else if pur then [.usePur, .deliverGrant] else [])

/-! ## Resume request from RRC_INACTIVE -/

/-- What stays out of the restored context. -/
inductive Excluded
  | mcgPhysical
  | mcgMac
  | nrPdcpConfig
  | mcgScells
  | nrSecondaryCellGroup
  deriving Repr, DecidableEq

/-! ## Early data request -/

@[req "REQ-36331-5.3.3.3-046"]
def earlyDataFields (nbIot cqiReporting cqiReportingPresent : Bool) (cqi : Nat)
    (nas : List UInt8) : Option Nat × List UInt8 :=
  (if nbIot && cqiReporting && cqiReportingPresent then some cqi else none, nas)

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

/-- The CP transmissions that lower layers report as successful. -/
inductive CpSuccess
  | pur
  | cbMsg3Edt
  deriving Repr, DecidableEq

/-- Success is handled as the reception of an empty `RRCEarlyDataComplete`
(clause 5.3.3.4b). -/
@[req "REQ-36331-5.3.3.3-060" "REQ-36331-5.3.3.3-061"]
def onSuccess (indication : Option CpSuccess) (nbIot delayTolerant : Bool) :
    List ConnectionReception.Effect :=
  if indication.isSome then
    ConnectionReception.earlyEffects ⟨false, none, nbIot, none, false, delayTolerant⟩
  else []

end FiveGLean.TS36331.RequestTransmission
