/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 6.2C, 6.2D and 6.2E: re-establishment and redirection variants

RRC re-establishment (6.2x.1) and release with redirection (6.2x.3) for satellite (6.2C),
air-to-ground (6.2D) and RedCap (6.2E) access. Times are in ms. Identification tables are
functions returning `none` when there is no requirement.
-/

namespace FiveGLean.TS38133.MobilityVariants

/-! ## Common -/

/-- Delay of `RRCRelease` with redirection: RRC, identification, system information, RACH. -/
def redirectDelay (tRrc tIdentify tSi tRach : Nat) : Nat := tRrc + tIdentify + tSi + tRach

/-- `T_PRACH` / `T_RACH`: association period plus 10 ms. -/
def rachMax (assocMs : Nat) : Nat := assocMs + 10

/-- Total re-establishment delay: UE delay plus the time to get the uplink grant. -/
def reestablishDelay (tUe tUlGrant : Nat) : Nat := tUe + tUlGrant

/-- `50 ms + T_identify_intra + Σ T_identify_inter,i + T_SI + T_PRACH`. -/
def ueDelay (intraMs : Nat) (interMs : List Nat) (tSi tPrach : Nat) : Nat :=
  50 + intraMs + interMs.sum + tSi + tPrach

theorem ueDelay_ge (i : Nat) (l : List Nat) (s p : Nat) : 50 + i ≤ ueDelay i l s p := by
  unfold ueDelay; omega

/-- Where the side conditions of a detectable cell are given. -/
structure SideConditions where
  rsrpClause : String
  annex : String
  deriving DecidableEq, Repr

/-- The SSB periodicity assumed without SMTC is at most 20 ms. -/
def smtcOrDefault (configured : Option Nat) : Nat := configured.getD 20

/-! ## Satellite access (clause 6.2C) -/

/-- `k`: 1 for GEO, `N + 1` for LEO with `N` satellites in the neighbour cell lists. -/
def kSatellites (leo : Bool) (n : Nat) : Nat := if leo then n + 1 else 1

/-- Status of the target cell and serving cell quality. -/
structure NtnCell where
  known : Bool
  /-- Serving cell `SSB Es/Iot ≥ -8 dB`. -/
  highSnr : Bool
  periodicityAddition : Bool
  tSmtc : Nat
  tSearch : Nat
  kMulti : Nat
  k : Nat
  deriving DecidableEq, Repr

/-- Table 6.2C.1.2.1-1 and -1a: intra-frequency identification. -/
def identifyIntraNtn (c : NtnCell) : Option Nat :=
  if c.highSnr then
    some (if c.known then max 200 (5 * c.tSmtc) else c.kMulti * max 800 (10 * c.tSmtc))
  else if c.known then none
  else some (c.k * if c.periodicityAddition then max 800 (22 * c.tSearch) else 800)

/-- Table 6.2C.1.2.1-2 and -2a: inter-frequency identification (`kMulti` is `K_satellite`). -/
def identifyInterNtn (smtcConfigured : Bool) (c : NtnCell) : Option Nat :=
  if c.highSnr && smtcConfigured then
    some (if c.known then max 200 (6 * c.tSmtc) else c.kMulti * max 800 (13 * c.tSmtc))
  else if c.known then none
  else some (c.k * if c.periodicityAddition then max 800 (22 * c.tSearch) else 800)

/-- No intra-frequency carrier configured for re-establishment: 0. -/
@[req "REQ-38133-6.2C.1.2.1-008"]
def tIdentifyIntraNtn (configured : Bool) (c : NtnCell) : Option Nat :=
  if configured then identifyIntraNtn c else some 0

@[req "REQ-38133-6.2C.1.2.1-009"]
def identifyInterNtnOk (smtcConfigured : Bool) (c : NtnCell) (measured : Nat) : Bool :=
  match identifyInterNtn smtcConfigured c with
  | some bound => measured ≤ bound
  | none => true

@[req "REQ-38133-6.2C.1.2.1-010"]
def smtcNtn : Option Nat → Nat := smtcOrDefault

@[req "REQ-38133-6.2C.1.2-001" "REQ-38133-6.2C.1.2-002"]
def requestOkNtn (tUe tUlGrant measured : Nat) : Bool := measured < reestablishDelay tUe tUlGrant

@[req "REQ-38133-6.2C.1.2.1-001"]
def ueDelayNtn : Nat → List Nat → Nat → Nat → Nat := ueDelay

def sideIntraNtn : SideConditions := ⟨"10.1.2C", "B.2.17"⟩
def sideInterNtn : SideConditions := ⟨"10.1.4C", "B.2.18"⟩

@[req "REQ-38133-6.2C.1.2.1-002" "REQ-38133-6.2C.1.2.1-003" "REQ-38133-6.2C.1.2.1-004"]
theorem sideIntraNtn_annex : sideIntraNtn.annex = "B.2.17" := rfl

@[req "REQ-38133-6.2C.1.2.1-005" "REQ-38133-6.2C.1.2.1-006" "REQ-38133-6.2C.1.2.1-007"]
theorem sideInterNtn_annex : sideInterNtn.annex = "B.2.18" := rfl

/-- Clause 6.2C.1.2.2: same satellite and no other satellite to measure: clause 6.2C.1.2.1
applies. -/
@[req "REQ-38133-6.2C.1.2.2-001"]
def sameSatelliteClause (sameSatellite otherSatelliteConfigured : Bool) : Option String :=
  if sameSatellite && !otherSatelliteConfigured then some "6.2C.1.2.1" else none

/-- Table 6.2C.3.2.1-1: `K_satellite · max(680 ms, 11 T_rs)`. -/
@[req "REQ-38133-6.2C.3.2.1-006" "REQ-38133-6.2C.3.2.1-007" "REQ-38133-6.2C.3.2.1-008"]
def identifyRedirectNtn (kSat trs : Nat) : Nat := kSat * max 680 (11 * trs)

@[req "REQ-38133-6.2C.3.2.1-001" "REQ-38133-6.2C.3.2.1-002" "REQ-38133-6.2C.3.2.1-005"
  "REQ-38133-6.2C.3.2.1-009"]
def redirectDelayNtn (tRrc kSat trs tSi tRach : Nat) : Nat :=
  redirectDelay tRrc (identifyRedirectNtn kSat trs) tSi tRach

/-- System information time is zero when the old cell provided it. -/
@[req "REQ-38133-6.2C.3.2.1-010"]
def siTime (provided : Bool) (acquisition : Nat) : Nat := if provided then 0 else acquisition

@[req "REQ-38133-6.2C.3.2.1-011" "REQ-38133-6.2C.3.2.1-012" "REQ-38133-6.2C.3.2.1-013"]
def rachTimeOk (assocMs measured : Nat) : Bool := measured ≤ rachMax assocMs

@[req "REQ-38133-6.2C.3.2.1-003" "REQ-38133-6.2C.3.2.1-004"]
def sideRedirectNtn : SideConditions := ⟨"10.1.2C", "B.2.20"⟩

/-- `T_rs`: the SMTC of the redirection command, else that of `measObjectNR`. -/
@[req "REQ-38133-6.2C.3.2.1-014"]
def trsRedirect (fromCommand measObject : Option Nat) : Option Nat := fromCommand.or measObject

/-- Without SMTC: 20 ms if the SSB periodicity is at most 20 ms, else no requirement. -/
@[req "REQ-38133-6.2C.3.2.1-015" "REQ-38133-6.2C.3.2.1-016"]
def trsDefault (ssbPeriodMs : Nat) : Option Nat := if ssbPeriodMs ≤ 20 then some 20 else none

/-! ## Air-to-ground (clause 6.2D) -/

/-- `N1`: 1 unless the UE has `antennaArrayType-r18`, then 3 with network assistance on the
reference locations and 4 without. -/
def atgN1 (arrayUe assisted : Bool) : Nat := if arrayUe then (if assisted then 3 else 4) else 1

/-- Table 6.2D.1.2.1-1. -/
def identifyIntraAtg (known highSnr : Bool) (n1 tSmtc : Nat) : Option Nat :=
  if highSnr then some (if known then max 200 (5 * tSmtc) else max 800 (10 * n1 * tSmtc))
  else if known then none else some 800

/-- Table 6.2D.1.2.1-2. -/
def identifyInterAtg (known highSnr : Bool) (n1 tSmtc : Nat) : Option Nat :=
  if highSnr then some (if known then max 200 (6 * tSmtc) else max 800 (13 * n1 * tSmtc))
  else if known then none else some 800

@[req "REQ-38133-6.2D.1.2-001" "REQ-38133-6.2D.1.2-002"]
def requestOkAtg (tUe tUlGrant measured : Nat) : Bool := measured < reestablishDelay tUe tUlGrant

@[req "REQ-38133-6.2D.1.2.1-001"]
def ueDelayAtg : Nat → List Nat → Nat → Nat → Nat := ueDelay

@[req "REQ-38133-6.2D.1.2.1-008"]
def tIdentifyIntraAtg (configured known highSnr : Bool) (n1 tSmtc : Nat) : Option Nat :=
  if configured then identifyIntraAtg known highSnr n1 tSmtc else some 0

@[req "REQ-38133-6.2D.1.2.1-009"]
def identifyInterAtgOk (known highSnr : Bool) (n1 tSmtc measured : Nat) : Bool :=
  match identifyInterAtg known highSnr n1 tSmtc with
  | some bound => measured ≤ bound
  | none => true

@[req "REQ-38133-6.2D.1.2.1-010"]
def smtcAtg : Option Nat → Nat := smtcOrDefault

def sideIntraAtg : SideConditions := ⟨"10.1.2", "B.2.2"⟩
def sideInterAtg : SideConditions := ⟨"10.1.4", "B.2.3"⟩

@[req "REQ-38133-6.2D.1.2.1-002" "REQ-38133-6.2D.1.2.1-003" "REQ-38133-6.2D.1.2.1-004"]
theorem sideIntraAtg_annex : sideIntraAtg.annex = "B.2.2" := rfl

@[req "REQ-38133-6.2D.1.2.1-005" "REQ-38133-6.2D.1.2.1-006" "REQ-38133-6.2D.1.2.1-007"]
theorem sideInterAtg_annex : sideInterAtg.annex = "B.2.3" := rfl

/-- Table 6.2D.3.2.1-1: `max(680 ms, 11 N1 T_rs)`. -/
def identifyRedirectAtg (n1 trs : Nat) : Nat := max 680 (11 * n1 * trs)

@[req "REQ-38133-6.2D.3.2.1-001" "REQ-38133-6.2D.3.2.1-002"]
def redirectDelayAtg (tRrc n1 trs tSi tRach : Nat) : Nat :=
  redirectDelay tRrc (identifyRedirectAtg n1 trs) tSi tRach

@[req "REQ-38133-6.2D.3.2.1-003" "REQ-38133-6.2D.3.2.1-004"]
def sideRedirectAtg : SideConditions := ⟨"10.1.2", "B.2.5"⟩

/-! ## RedCap (clause 6.2E) -/

/-- Table 6.2E.1.2-1 (1 Rx); below -8 dB there is no requirement. -/
def identifyIntraOneRx (known highSnr : Bool) (tSmtc : Nat) : Option Nat :=
  if highSnr then some (if known then max 200 (6 * tSmtc) else max 800 (11 * tSmtc)) else none

/-- Table 6.2E.1.2-2 (1 Rx). -/
def identifyInterOneRx (known highSnr : Bool) (tSmtc : Nat) : Option Nat :=
  if highSnr then some (if known then max 200 (7 * tSmtc) else max 800 (14 * tSmtc)) else none

/-- 2 Rx RedCap UEs follow clause 6.2C.1.2. -/
@[req "REQ-38133-6.2E.1.2-001" "REQ-38133-6.2E.1.2-002"]
def redCapReestablishClause (oneRx : Bool) : String := if oneRx then "6.2E.1.2" else "6.2C.1.2"

@[req "REQ-38133-6.2E.1.2-003"]
def identifyIntraRedCap (oneRx : Bool) (c : NtnCell) : Option Nat :=
  if oneRx then identifyIntraOneRx c.known c.highSnr c.tSmtc else identifyIntraNtn c

@[req "REQ-38133-6.2E.1.2-004"]
def identifyInterRedCap (oneRx smtcConfigured : Bool) (c : NtnCell) : Option Nat :=
  if oneRx then identifyInterOneRx c.known c.highSnr c.tSmtc else identifyInterNtn smtcConfigured c

@[req "REQ-38133-6.2E.3.2.1-001" "REQ-38133-6.2E.3.2.1-002"]
def redCapRedirectClause (oneRx : Bool) : String := if oneRx then "6.2E.3.2.1" else "6.2C.3.2.1"

/-- Table 6.2E.3.2.1-1 (1 Rx): `max(680 ms, 12 T_rs)`. -/
@[req "REQ-38133-6.2E.3.2.1-003"]
def identifyRedirectRedCap (oneRx : Bool) (kSat trs : Nat) : Nat :=
  if oneRx then max 680 (12 * trs) else identifyRedirectNtn kSat trs

/-- HD-FDD UEs meet the redirection requirements too. -/
@[req "REQ-38133-6.2E.3.2.1-004"]
def redirectRequirementApplies (_hdFdd : Bool) : Bool := true

/-! ## Examples -/

example : identifyRedirectAtg 4 20 = 880 := by decide
example : identifyIntraNtn ⟨false, false, true, 20, 40, 1, 3⟩ = some 2640 := by decide

end FiveGLean.TS38133.MobilityVariants
