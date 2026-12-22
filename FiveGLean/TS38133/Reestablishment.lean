/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 6.2.1, 6.2.1A and 6.2.1B: RRC re-establishment delay

Time to identify the target cell (tables 6.2.1.2.1-1 to -3, 6.2.1A.2.1-1 and -2, 6.2.1B.2-1 and
-2) and the resulting re-establishment delay. Times are in ms. `none` is an `N/A` cell or a case
in which the UE is not required to identify the cell. The side conditions of clause 10.1 and
annex B are inputs.
-/

namespace FiveGLean.TS38133.Reestablishment

inductive Fr | fr1 | fr2_1 | fr2_2
  deriving DecidableEq, Repr

inductive Freq | intra | inter
  deriving DecidableEq, Repr

/-! ## Detectability -/

/-- Where the side conditions of a detectable cell are: the SS-RSRP clauses of 10.1 and the annex B
clause with the `SSB_RP` and `SSB Es/Iot` conditions. -/
structure SideConditions where
  rsrpClauses : List String
  annex : String
  deriving DecidableEq, Repr

/-- Clause 6.2.1.2.1 (carriers without CCA). -/
@[req "REQ-38133-6.2.1.2.1-002" "REQ-38133-6.2.1.2.1-003" "REQ-38133-6.2.1.2.1-004"]
def sideIntra : SideConditions := { rsrpClauses := ["10.1.2", "10.1.3"], annex := "B.2.2" }

@[req "REQ-38133-6.2.1.2.1-005" "REQ-38133-6.2.1.2.1-006" "REQ-38133-6.2.1.2.1-007"]
def sideInter : SideConditions := { rsrpClauses := ["10.1.4", "10.1.5"], annex := "B.2.3" }

/-- Clause 6.2.1A.2.1 (CCA). The annex references are as written, although annex B.2.3 is titled
for inter-frequency and B.2.2 for intra-frequency measurements (AMB-3813304). -/
@[req "REQ-38133-6.2.1A.2.1-002" "REQ-38133-6.2.1A.2.1-003" "REQ-38133-6.2.1A.2.1-004"]
def sideIntraCca : SideConditions := { rsrpClauses := ["10.1.2", "10.1.3"], annex := "B.2.3" }

@[req "REQ-38133-6.2.1A.2.1-005" "REQ-38133-6.2.1A.2.1-006" "REQ-38133-6.2.1A.2.1-007"]
def sideInterCca : SideConditions := { rsrpClauses := ["10.1.4", "10.1.5"], annex := "B.2.2" }

/-- An SMTC periodicity that is not configured may be assumed to be at most 20 ms. -/
@[req "REQ-38133-6.2.1.2.1-010" "REQ-38133-6.2.1A.2.1-010"]
def smtcOrDefault (configured : Option Nat) : Nat := configured.getD 20

/-! ## Time to identify, carriers without CCA -/

/-- The inputs of a table lookup. `goodSsb` is serving cell `SSB Es/Iot >= -8 dB`. -/
structure Cell where
  fr : Fr
  known : Bool
  goodSsb : Bool
  smtcMs : Nat
  /-- `fastRx-BSF-MeasDelayReduction-r19` factor `N`, when supported and applicable (FR2-1). -/
  fastRxN : Option Nat := none

/-- `T_proc`: 2 ms with the fast Rx beam sweeping capability. -/
def tProc (c : Cell) : Nat := if c.fastRxN.isSome then 2 else 0

/-- Common shape of tables 6.2.1.2.1-1 and -2. The known cell columns exist in FR1 only. Below
-8 dB the UE need not identify the cell when the SMTC period exceeds 20 ms. -/
def identify (c : Cell) (known1 unknown1 m1 perN unknown22 m2 m2PerN low22 : Nat) : Option Nat :=
  if c.goodSsb then
    match c.fr, c.known with
    | .fr1, true => some (max 200 (known1 * c.smtcMs))
    | .fr1, false => some (max 800 (unknown1 * c.smtcMs))
    | .fr2_1, false =>
      some (max 1000 ((c.fastRxN.map (· * perN)).getD m1 * c.smtcMs + tProc c))
    | .fr2_2, false => some (max 1000 (unknown22 * c.smtcMs))
    | _, true => none
  else if c.known || 20 < c.smtcMs then none
  else
    match c.fr with
    | .fr1 => some 800
    | .fr2_1 => some ((c.fastRxN.map (· * m2PerN)).getD m2 + tProc c)
    | .fr2_2 => some low22

/-- Table 6.2.1.2.1-1, `T_identify_intra_NR`. -/
def identifyIntra (c : Cell) : Option Nat := identify c 5 10 80 10 120 3520 440 5280

/-- Table 6.2.1.2.1-2, `T_identify_inter_NR,i`. -/
def identifyInter (c : Cell) : Option Nat := identify c 6 13 104 13 156 4000 500 6000

/-- Table 6.2.1.2.1-3, FR2 power class 6 with `highSpeedMeasFlagFR2-r17`: `N2` is 2 for `set1` and
6 for `set2`, for SMTC periods up to 40 ms. -/
def identifyIntraHighSpeed (set2 : Bool) (smtcMs : Nat) : Option Nat :=
  if smtcMs ≤ 40 then some (max 1000 (10 * (if set2 then 6 else 2) * smtcMs)) else none

/-- `T_identify_intra_NR`: zero without a configured intra-frequency carrier, otherwise at most the
table value (the high speed table for a power class 6 UE with the flag). -/
@[req "REQ-38133-6.2.1.2.1-008"]
def tIdentifyIntra (configured : Bool) (highSpeed : Option Bool) (c : Cell) : Option Nat :=
  if !configured then some 0
  else match highSpeed with
    | some set2 => identifyIntraHighSpeed set2 c.smtcMs
    | none => identifyIntra c

@[req "REQ-38133-6.2.1.2.1-009"]
def identifyInterOk (c : Cell) (measuredMs : Nat) : Bool :=
  match identifyInter c with
  | some l => measuredMs ≤ l
  | none => true

/-! ## Delay -/

/-- `50 ms + T_identify_intra + sum of T_identify_inter,i + T_SI + T_PRACH`, with `T_PRACH` up to
the SSB to PRACH occasion association period plus 10 ms. When the intra-frequency target is known
only that frequency is monitored; when an inter-frequency target is known the intra-frequency term
is zero. -/
def ueDelay (intraKnown interKnown : Bool) (intraMs : Nat) (interMs : List Nat)
    (siMs prachMs : Nat) : Nat :=
  50 + (if interKnown && !intraKnown then 0 else intraMs)
    + (if intraKnown then 0 else interMs.sum) + siMs + prachMs

def prachMax (assocMs : Nat) : Nat := assocMs + 10

/-- The UE sends PRACH within `T_UE_re-establish_delay`; no requirement when the target cell does
not hold the UE context. -/
@[req "REQ-38133-6.2.1.2.1-001"]
def ueDelayOk (hasUeContext : Bool) (limitMs measuredMs : Nat) : Bool :=
  !hasUeContext || measuredMs < limitMs

/-- `RRCReestablishmentRequest` is sent within `T_UE_re-establish_delay + T_UL_grant`. -/
@[req "REQ-38133-6.2.1.2-001" "REQ-38133-6.2.1.2-002"]
def requestOk (ueDelayMs ulGrantMs measuredMs : Nat) : Bool := measuredMs < ueDelayMs + ulGrantMs

/-! ## Carriers with CCA (6.2.1A) -/

/-- Which clause applies to a cell of FR2-2 shared spectrum: `channelAccessMode2-r17` enabled means
CCA is assumed. -/
@[req "REQ-38133-6.2.1A.1-001" "REQ-38133-6.2.1A.1-002"]
def assumesCca (channelAccessMode2 : Option Bool) : Bool := channelAccessMode2 = some true

/-- Table 6.2.1A.2.1-1: `k1` unavailable SMTC occasions (FR1), `k3` unavailable groups of 12
(FR2-2). -/
def identifyIntraCca (c : Cell) (k1 k3 : Nat) : Option Nat :=
  if c.goodSsb then
    match c.fr, c.known with
    | .fr1, true => some (max 200 ((5 + k1) * c.smtcMs))
    | .fr1, false => some (max 800 ((10 + k1) * c.smtcMs))
    | .fr2_2, false => some (max 1000 (12 * (10 + k3) * c.smtcMs))
    | _, _ => none
  else if c.known || 20 < c.smtcMs then none
  else
    match c.fr with
    | .fr1 => some (800 + 20 * k1)
    | .fr2_2 => some (12 * (440 + 20 * k3))
    | .fr2_1 => none

/-- Table 6.2.1A.2.1-2 (FR1). -/
def identifyInterCca (c : Cell) (k2 : Nat) : Option Nat :=
  if c.fr != .fr1 then none
  else if c.goodSsb then
    some (if c.known then max 200 ((6 + k2) * c.smtcMs) else max 800 ((13 + k2) * c.smtcMs))
  else if c.known || 20 < c.smtcMs then none
  else some (800 + 20 * k2)

@[req "REQ-38133-6.2.1A.2.1-008"]
def tIdentifyIntraCca (configured : Bool) (c : Cell) (k1 k3 : Nat) : Option Nat :=
  if !configured then some 0 else identifyIntraCca c k1 k3

@[req "REQ-38133-6.2.1A.2.1-009"]
def identifyInterCcaOk (c : Cell) (k2 measuredMs : Nat) : Bool :=
  match identifyInterCca c k2 with
  | some l => measuredMs ≤ l
  | none => true

/-- `T_PRACH_CCA = (1 + K3) T_SSB,RO + 10 ms`. -/
def prachCca (k3 assocMs : Nat) : Nat := (1 + k3) * assocMs + 10

@[req "REQ-38133-6.2.1A.2.1-001"]
def ueDelayCcaOk (hasUeContext : Bool) (limitMs measuredMs : Nat) : Bool :=
  ueDelayOk hasUeContext limitMs measuredMs

@[req "REQ-38133-6.2.1A.2-001" "REQ-38133-6.2.1A.2-002"]
def requestCcaOk (ueDelayMs ulGrantMs measuredMs : Nat) : Bool :=
  requestOk ueDelayMs ulGrantMs measuredMs

/-! ## RedCap (6.2.1B) -/

/-- Tables 6.2.1B.2-1 and -2 (FR1, one Rx antenna); the values 11 and 14 are bracketed in the
text. -/
def identifyRedCapOneRx (f : Freq) (c : Cell) : Option Nat :=
  let k := if f = .intra then 6 else 7
  let u := if f = .intra then 11 else 14
  if c.fr != .fr1 then none
  else if c.goodSsb then
    some (if c.known then max 200 (k * c.smtcMs) else max 800 (u * c.smtcMs))
  else if c.known || 20 < c.smtcMs then none
  else some 800

/-- A RedCap UE with 2 Rx follows clause 6.2.1; with 1 Rx it uses the tables of 6.2.1B. -/
@[req "REQ-38133-6.2.1B.2-001" "REQ-38133-6.2.1B.2-002" "REQ-38133-6.2.1B.2-003"
  "REQ-38133-6.2.1B.2-004"]
def identifyRedCap (oneRx : Bool) (f : Freq) (c : Cell) : Option Nat :=
  if oneRx then identifyRedCapOneRx f c
  else match f with
    | .intra => identifyIntra c
    | .inter => identifyInter c

/-- With a RedCap specific initial BWP for random access the delay is 6 ms longer. -/
def redCapDelay (specificInitialBwp : Bool) (ms : Nat) : Nat :=
  if specificInitialBwp then ms + 6 else ms

/-! ## Checks -/

#guard identifyIntra { fr := .fr1, known := true, goodSsb := true, smtcMs := 20 } = some 200
#guard identifyIntra { fr := .fr2_1, known := false, goodSsb := true, smtcMs := 20 } = some 1600
#guard identifyInter { fr := .fr1, known := false, goodSsb := false, smtcMs := 40 } = none

/-- A known FR1 cell is never slower to identify than an unknown one. -/
theorem identifyIntra_known_le (s : Nat) :
    ∀ a b, identifyIntra { fr := .fr1, known := true, goodSsb := true, smtcMs := s } = some a →
      identifyIntra { fr := .fr1, known := false, goodSsb := true, smtcMs := s } = some b →
      a ≤ b := by
  intro a b ha hb
  simp [identifyIntra, identify] at ha hb
  omega

end FiveGLean.TS38133.Reestablishment
