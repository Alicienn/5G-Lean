/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.7.5: reception of the re-establishment

The actions on `RRCConnectionReestablishment`, for a UE with AS security and for
an NB-IoT UE without it, as a list of actions in the order of the text.
-/

namespace FiveGLean.TS36331.ReestablishmentReception

/-- The actions of the clause. -/
inductive Action
  | integrity
  | ciphering
  | reestablishRlcSrb1
  | reestablishPdcpSrb1
  | reestablishRlcSrb1bis
  | radioConfig
  | resumeSrb1
  | resumeSrb1bis
  | storeNcc
  | deriveRrcInt
  | deriveRrcEncUpEnc
  | deriveUpInt
  | drbIntegrity
  | validateDlNasMac
  | leaveRrcFailure
  | submitComplete
  | measActions
  | autonomousRemoval
  deriving Repr, DecidableEq

/-- What the UE looks at. -/
structure Ctx where
  nbIot : Bool
  asSecurity : Bool
  rn : Bool
  upIntegrityCapable : Bool
  cpCiotOnly : Bool
  dlNasMacOk : Bool
  deriving Repr, DecidableEq

/-- The path with AS security: every UE except an NB-IoT UE without it. -/
@[req "REQ-36331-5.3.7.5-006" "REQ-36331-5.3.7.5-007" "REQ-36331-5.3.7.5-008"
  "REQ-36331-5.3.7.5-009"]
def secured (c : Ctx) : List Action :=
  [.reestablishRlcSrb1, .radioConfig, .resumeSrb1, .storeNcc, .deriveRrcInt,
    .deriveRrcEncUpEnc] ++
  (if c.rn || c.upIntegrityCapable then [.deriveUpInt] else []) ++ [.integrity] ++
  (if c.rn then [.drbIntegrity] else []) ++ [.ciphering] ++
  (if c.nbIot then [] else [.measActions, .autonomousRemoval]) ++ [.submitComplete]

/-- The NB-IoT path without AS security. -/
@[req "REQ-36331-5.3.7.5-034" "REQ-36331-5.3.7.5-035" "REQ-36331-5.3.7.5-038"
  "REQ-36331-5.3.7.5-039"]
def unsecured (c : Ctx) : List Action :=
  if !c.dlNasMacOk then [.validateDlNasMac, .leaveRrcFailure]
  else .validateDlNasMac ::
    (if c.cpCiotOnly then [] else [.reestablishPdcpSrb1, .reestablishRlcSrb1]) ++
    [.reestablishRlcSrb1bis, .radioConfig] ++
    (if c.cpCiotOnly then [] else [.resumeSrb1]) ++ [.resumeSrb1bis, .submitComplete]

/-- The reception procedure. -/
@[req "REQ-36331-5.3.7.5-001" "REQ-36331-5.3.7.5-047"]
def receive (c : Ctx) : List Action :=
  if c.nbIot && !c.asSecurity then unsecured c else secured c

/-- The derived keys come before integrity protection, which comes before
ciphering, and integrity is activated before the message is submitted. -/
@[req "REQ-36331-5.3.7.5-010" "REQ-36331-5.3.7.5-011" "REQ-36331-5.3.7.5-012"
  "REQ-36331-5.3.7.5-013"]
theorem secured_order (c : Ctx) :
    ∃ a b d, secured c = a ++ .integrity :: b ++ .ciphering :: d ∧
      .deriveRrcInt ∈ a ∧ .deriveRrcEncUpEnc ∈ a ∧ .submitComplete ∈ d := by
  refine ⟨[.reestablishRlcSrb1, .radioConfig, .resumeSrb1, .storeNcc, .deriveRrcInt,
    .deriveRrcEncUpEnc] ++ (if c.rn || c.upIntegrityCapable then [.deriveUpInt] else []),
    if c.rn then [.drbIntegrity] else [],
    (if c.nbIot then [] else [.measActions, .autonomousRemoval]) ++ [.submitComplete],
    ?_, ?_, ?_, ?_⟩
  · simp [secured]
  all_goals simp

/-- A UE other than NB-IoT runs the measurement actions before submitting. -/
@[req "REQ-36331-5.3.7.5-021" "REQ-36331-5.3.7.5-022" "REQ-36331-5.3.7.5-028"]
theorem measurements_then_submit (c : Ctx) (h : c.nbIot = false) :
    ∃ a, secured c = a ++ [.measActions, .autonomousRemoval, .submitComplete] := by
  refine ⟨[.reestablishRlcSrb1, .radioConfig, .resumeSrb1, .storeNcc, .deriveRrcInt,
    .deriveRrcEncUpEnc] ++ (if c.rn || c.upIntegrityCapable then [.deriveUpInt] else []) ++
    [.integrity] ++ (if c.rn then [.drbIntegrity] else []) ++ [.ciphering], ?_⟩
  simp [secured, h]

/-- Without the control plane only restriction SRB1 is restored too. -/
@[req "REQ-36331-5.3.7.5-036" "REQ-36331-5.3.7.5-037" "REQ-36331-5.3.7.5-040" "REQ-36331-5.3.7.5-041"]
theorem unsecured_srb1 (c : Ctx) (h : c.dlNasMacOk = true) (hc : c.cpCiotOnly = false) :
    .reestablishPdcpSrb1 ∈ unsecured c ∧ .reestablishRlcSrb1 ∈ unsecured c ∧
      .resumeSrb1 ∈ unsecured c ∧ .resumeSrb1bis ∈ unsecured c := by
  simp [unsecured, h, hc]

@[req "REQ-36331-5.3.7.5-045"]
theorem unsecured_submits (c : Ctx) (h : c.dlNasMacOk = true) :
    .submitComplete ∈ unsecured c := by
  simp [unsecured, h]

/-- A failed NAS check submits nothing. -/
theorem mac_failure_silent (c : Ctx) (h : c.dlNasMacOk = false) :
    .submitComplete ∉ unsecured c := by
  simp [unsecured, h]

/-- The fields of the complete message. -/
structure Info where
  rlfHere : Bool
  mbsfnLog : Bool
  log : Bool
  logBt : Bool
  logWlan : Bool
  connEstFail : Bool
  flightPath : Bool
  deriving Repr, DecidableEq

/-- What the variables hold, already filtered by the RPLMN and T330. -/
structure Stored where
  rlf : Bool
  mbsfn : Bool
  t330 : Bool
  logged : Bool
  loggedBt : Bool
  loggedWlan : Bool
  connEstFail : Bool
  flightPath : Bool
  deriving Repr, DecidableEq

/-- The MBSFN indication takes precedence over the plain one. -/
@[req "REQ-36331-5.3.7.5-014" "REQ-36331-5.3.7.5-015" "REQ-36331-5.3.7.5-016"
  "REQ-36331-5.3.7.5-019"]
def fill (s : Stored) : Info :=
  let mbsfn := s.mbsfn && !s.t330
  let log := !mbsfn && s.logged
  { rlfHere := s.rlf, mbsfnLog := mbsfn, log := log, logBt := log && s.loggedBt,
    logWlan := log && s.loggedWlan, connEstFail := s.connEstFail, flightPath := s.flightPath }

/-- Bluetooth and WLAN indications only come with the plain log. -/
@[req "REQ-36331-5.3.7.5-017" "REQ-36331-5.3.7.5-018"]
theorem side_logs (s : Stored) (h : (fill s).logBt = true ∨ (fill s).logWlan = true) :
    (fill s).log = true ∧ (fill s).mbsfnLog = false := by
  simp only [fill, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> exact ⟨⟨h1, h2⟩, h1⟩

/-- Flight path information is indicated exactly when available. -/
@[req "REQ-36331-5.3.7.5-020"]
theorem flight_path (s : Stored) : (fill s).flightPath = s.flightPath := rfl

/-- The NTN fields. -/
@[req "REQ-36331-5.3.7.5-026" "REQ-36331-5.3.7.5-027" "REQ-36331-5.3.7.5-043"
  "REQ-36331-5.3.7.5-044"]
def ntnFields (ntn gnssCapable reporting : Bool) : Bool × Bool :=
  (ntn, ntn && gnssCapable && reporting)

theorem no_fix_outside_ntn (g r : Bool) : ntnFields false g r = (false, false) := rfl

/-- NB-IoT: the serving cell measurement and the EPC indications. -/
@[req "REQ-36331-5.3.7.5-023" "REQ-36331-5.3.7.5-024" "REQ-36331-5.3.7.5-025"
  "REQ-36331-5.3.7.5-042"]
def nbFields (servingCellMeasInfo epc rlf anr : Bool) : Bool × Bool × Bool :=
  (servingCellMeasInfo, epc && rlf, epc && anr)

/-- NB-IoT measures in connected mode when supported and configured. -/
@[req "REQ-36331-5.3.7.5-046"]
def connMeas (nbIot supported configured : Bool) : Bool := nbIot && supported && configured

/-- What the UE does after sending: MBMS and sidelink indications again. -/
inductive FollowUp
  | getSib15
  | mbmsFrequencies
  | mbmsServices
  | mbmsInterest
  | sidelinkInfo
  deriving Repr, DecidableEq

/-- MBMS and sidelink repetitions after re-establishment. -/
@[req "REQ-36331-5.3.7.5-029" "REQ-36331-5.3.7.5-030" "REQ-36331-5.3.7.5-031"
  "REQ-36331-5.3.7.5-032"]
def followUps (mbmsBroadcast sentInterestLastSecond sib15 sidelinkChanged : Bool) :
    List FollowUp :=
  (if mbmsBroadcast && sentInterestLastSecond then
    (if sib15 then [.getSib15] else []) ++ [.mbmsFrequencies, .mbmsServices, .mbmsInterest]
   else []) ++
  (if sidelinkChanged then [.sidelinkInfo] else [])

/-- Sidelink information is sent again if a change was reported. -/
@[req "REQ-36331-5.3.7.5-033"]
theorem sidelink_repeat (a b c : Bool) : .sidelinkInfo ∈ followUps a b c true := by
  simp [followUps]

end FiveGLean.TS36331.ReestablishmentReception
