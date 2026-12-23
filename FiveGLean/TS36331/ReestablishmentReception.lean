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

/-- The chaining count is stored and the keys derived, the user plane one only
for a relay or a capable UE. -/
@[req "REQ-36331-5.3.7.5-009" "REQ-36331-5.3.7.5-010" "REQ-36331-5.3.7.5-011"
  "REQ-36331-5.3.7.5-012"]
def secKeys (c : Ctx) : List Action :=
  [.storeNcc, .deriveRrcInt, .deriveRrcEncUpEnc] ++
  (if c.rn || c.upIntegrityCapable then [.deriveUpInt] else [])

/-- A relay node also protects its data bearers. -/
@[req "REQ-36331-5.3.7.5-013"]
def relayIntegrity (c : Ctx) : List Action := if c.rn then [.drbIntegrity] else []

/-- The path with AS security: every UE except an NB-IoT UE without it. -/
@[req "REQ-36331-5.3.7.5-006" "REQ-36331-5.3.7.5-007" "REQ-36331-5.3.7.5-008"
  "REQ-36331-5.3.7.5-028"]
def secured (c : Ctx) : List Action :=
  [.reestablishRlcSrb1, .radioConfig, .resumeSrb1] ++ secKeys c ++
  [.integrity] ++ relayIntegrity c ++ [.ciphering] ++
  (if c.nbIot then [] else [.measActions, .autonomousRemoval]) ++ [.submitComplete]

/-- The NB-IoT check of `dl-NAS-MAC`: on failure the UE leaves. -/
@[req "REQ-36331-5.3.7.5-034" "REQ-36331-5.3.7.5-035"]
def nbCheck (dlNasMacOk : Bool) : List Action :=
  if dlNasMacOk then [.validateDlNasMac] else [.validateDlNasMac, .leaveRrcFailure]

/-- The NB-IoT path without AS security. -/
@[req "REQ-36331-5.3.7.5-038" "REQ-36331-5.3.7.5-039" "REQ-36331-5.3.7.5-041"
  "REQ-36331-5.3.7.5-045"]
def unsecured (c : Ctx) : List Action :=
  if !c.dlNasMacOk then nbCheck false
  else nbCheck true ++
    (if c.cpCiotOnly then [] else [.reestablishPdcpSrb1, .reestablishRlcSrb1]) ++
    [.reestablishRlcSrb1bis, .radioConfig] ++
    (if c.cpCiotOnly then [] else [.resumeSrb1]) ++ [.resumeSrb1bis, .submitComplete]

/-- The reception procedure. -/
def receive (c : Ctx) : List Action :=
  if c.nbIot && !c.asSecurity then unsecured c else secured c

/-- The derived keys come before integrity protection, which comes before
ciphering, and integrity is activated before the message is submitted. -/
theorem secured_order (c : Ctx) :
    ∃ a b d, secured c = a ++ .integrity :: b ++ .ciphering :: d ∧
      .deriveRrcInt ∈ a ∧ .deriveRrcEncUpEnc ∈ a ∧ .submitComplete ∈ d := by
  refine ⟨[.reestablishRlcSrb1, .radioConfig, .resumeSrb1] ++ secKeys c,
    relayIntegrity c,
    (if c.nbIot then [] else [.measActions, .autonomousRemoval]) ++ [.submitComplete],
    ?_, ?_, ?_, ?_⟩
  · simp [secured]
  all_goals simp [secKeys]

/-- A UE other than NB-IoT runs the measurement actions before submitting. -/
@[req "REQ-36331-5.3.7.5-021" "REQ-36331-5.3.7.5-022"]
theorem measurements_then_submit (c : Ctx) (h : c.nbIot = false) :
    ∃ a, secured c = a ++ [.measActions, .autonomousRemoval, .submitComplete] := by
  refine ⟨[.reestablishRlcSrb1, .radioConfig, .resumeSrb1] ++ secKeys c ++
    [.integrity] ++ relayIntegrity c ++ [.ciphering], ?_⟩
  simp [secured, h]

/-- Without the control plane only restriction SRB1 is restored too. -/
@[req "REQ-36331-5.3.7.5-036" "REQ-36331-5.3.7.5-037" "REQ-36331-5.3.7.5-040"]
theorem unsecured_srb1 (c : Ctx) (h : c.dlNasMacOk = true) (hc : c.cpCiotOnly = false) :
    .reestablishPdcpSrb1 ∈ unsecured c ∧ .reestablishRlcSrb1 ∈ unsecured c ∧
      .resumeSrb1 ∈ unsecured c ∧ .resumeSrb1bis ∈ unsecured c := by
  simp [unsecured, nbCheck, h, hc]

theorem unsecured_submits (c : Ctx) (h : c.dlNasMacOk = true) :
    .submitComplete ∈ unsecured c := by
  simp [unsecured, nbCheck, h]

/-- A failed NAS check submits nothing. -/
theorem mac_failure_silent (c : Ctx) (h : c.dlNasMacOk = false) :
    .submitComplete ∉ unsecured c := by
  simp [unsecured, nbCheck, h]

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

/-- What the variables hold. -/
structure Stored where
  rplmn : Nat
  rlf : Bool
  /-- `plmn-IdentityList` of `VarRLF-Report`. -/
  rlfPlmns : List Nat
  mbsfn : Bool
  t330 : Bool
  logged : Bool
  /-- `plmn-IdentityList` of `VarLogMeasReport`. -/
  logPlmns : List Nat
  loggedBt : Bool
  loggedWlan : Bool
  /-- `plmn-Identity` of `VarConnEstFailReport`, when information is stored. -/
  connEstFailPlmn : Option Nat
  flightPath : Bool

/-- The MBSFN indication takes precedence over the plain one. -/
@[req "REQ-36331-5.3.7.5-014" "REQ-36331-5.3.7.5-015" "REQ-36331-5.3.7.5-016"
  "REQ-36331-5.3.7.5-019"]
def fill (s : Stored) : Info :=
  let mbsfn := s.mbsfn && s.logPlmns.contains s.rplmn && !s.t330
  let log := !mbsfn && s.logged && s.logPlmns.contains s.rplmn
  { rlfHere := s.rlf && s.rlfPlmns.contains s.rplmn, mbsfnLog := mbsfn, log := log,
    logBt := log && s.loggedBt, logWlan := log && s.loggedWlan,
    connEstFail := s.connEstFailPlmn == some s.rplmn, flightPath := s.flightPath }

/-- Bluetooth and WLAN indications only come with the plain log. -/
theorem side_logs (s : Stored) (h : (fill s).logBt = true ∨ (fill s).logWlan = true) :
    (fill s).log = true := by
  simp only [fill, Bool.and_eq_true] at h ⊢
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

/-- Flight path information is indicated exactly when available. -/
theorem flight_path (s : Stored) : (fill s).flightPath = s.flightPath := rfl

/-- The GNSS fields of an NTN connection. -/
inductive NtnField
  | gnssValidityDuration
  | gnssPositionFixDuration
  deriving Repr, DecidableEq

/-- The NTN fields. -/
@[req "REQ-36331-5.3.7.5-026" "REQ-36331-5.3.7.5-027" "REQ-36331-5.3.7.5-043"
  "REQ-36331-5.3.7.5-044"]
def ntnFields (ntn gnssCapable reporting : Bool) : List NtnField :=
  if ntn then
    .gnssValidityDuration ::
      (if gnssCapable && reporting then [.gnssPositionFixDuration] else [])
  else []

theorem no_fix_outside_ntn (g r : Bool) : ntnFields false g r = [] := rfl

/-- The NB-IoT fields of the complete message. -/
structure NbInfo where
  measResultServCell : Bool
  rlfInfoAvailable : Bool
  anrInfoAvailable : Bool
  deriving Repr, DecidableEq

/-- NB-IoT: the serving cell measurement and, with EPC, the report indications
for the RPLMN. `rlfPlmns` and `anrPlmns` are the PLMN lists of the stored
reports, empty when there is none. -/
@[req "REQ-36331-5.3.7.5-024" "REQ-36331-5.3.7.5-025"]
def nbFields (servingCellMeasInfo epc : Bool) (rplmn : Nat) (rlfPlmns anrPlmns : List Nat) :
    NbInfo :=
  { measResultServCell := servingCellMeasInfo
    rlfInfoAvailable := epc && rlfPlmns.contains rplmn
    anrInfoAvailable := epc && anrPlmns.contains rplmn }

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

/-- What was sent in the last second before the radio link failure, and what
the PCell broadcasts. -/
structure Sent where
  /-- SIB15 or `mbms-ROM-ServiceIndication`. -/
  mbmsBroadcast : Bool
  interestLastSecond : Bool
  sib15 : Bool
  sib18 : Bool
  sib19 : Bool
  /-- SIB21 with `sl-V2X-ConfigCommon`. -/
  sib21V2x : Bool
  /-- A change of sidelink communication, discovery or V2X parameters relevant
  in the PCell was reported in that second. -/
  commChange : Bool
  discChange : Bool
  v2xChange : Bool

/-- MBMS repetitions: a valid SIB15, the frequencies and services of interest
and the indication. -/
@[req "REQ-36331-5.3.7.5-029" "REQ-36331-5.3.7.5-030" "REQ-36331-5.3.7.5-031"
  "REQ-36331-5.3.7.5-032"]
def mbmsFollowUps (s : Sent) : List FollowUp :=
  if s.mbmsBroadcast && s.interestLastSecond then
    (if s.sib15 then [.getSib15] else []) ++ [.mbmsFrequencies, .mbmsServices, .mbmsInterest]
  else []

/-- MBMS and sidelink repetitions after re-establishment. -/
@[req "REQ-36331-5.3.7.5-033"]
def followUps (s : Sent) : List FollowUp :=
  mbmsFollowUps s ++
  (if s.sib18 && s.commChange || s.sib19 && s.discChange || s.sib21V2x && s.v2xChange
    then [.sidelinkInfo] else [])

end FiveGLean.TS36331.ReestablishmentReception
