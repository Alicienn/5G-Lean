/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.IntraFrequency

/-!
# TS 38.133 clauses 9.11 to 9.12: CGI reading and UE Rx-Tx time difference

CGI identification delays (ordinary, RedCap 9.11A and air-to-ground 9.11D UEs) and the
propagation delay compensation measurement of clause 9.12. Times are in milliseconds.
-/

namespace FiveGLean.TS38133.CgiAndRxTx

open IntraFrequency (ceilDiv)

/-! ## CGI reading (9.11, 9.11A, 9.11D) -/

/-- Clause 9.11D: FR1 only, without carrier aggregation, dual connectivity or inter-RAT. -/
@[req "REQ-38133-9.11D-001"]
def atgCgiApplies (fr1 caOrDc interRat : Bool) : Bool := fr1 && !caOrDc && !interRat

@[req "REQ-38133-9.11.2-001" "REQ-38133-9.11A.2-001"
  "REQ-38133-9.11D.2-001"]
def identifiesCgi (requested targetKnown : Bool) : Bool := requested && targetKnown

@[req "REQ-38133-9.11.2-002" "REQ-38133-9.11A.2-002"
  "REQ-38133-9.11D.2-002"]
def mayUseAutonomousGaps (useAutonomousGaps : Bool) : Bool := useAutonomousGaps

/-- `T_identify_CGI = T_MIB + T_SIB1`. `T_MIB` is 6 SMTC periods in FR1 and 25 in FR2. -/

@[req "REQ-38133-9.11.2-003"]
def identifyCgiMs (fr2 : Bool) (smtcMs sib1PeriodMs : Nat) (pattern1 : Bool) : Nat :=
  (if fr2 then 25 else 6) * smtcMs + 6 * max sib1PeriodMs (if pattern1 then 20 else smtcMs)

@[req "REQ-38133-9.11A.2-003"]
def redCapIdentifyCgiMs (oneRx fr2 : Bool) (smtcMs sib1PeriodMs : Nat) (pattern1 : Bool) : Nat :=
  (if fr2 && !oneRx then 25 else 6) * smtcMs +
    (if oneRx then 12 else 6) * (if pattern1 then sib1PeriodMs else max sib1PeriodMs smtcMs)

@[req "REQ-38133-9.11D.2-003"]
def atgIdentifyCgiMs (smtcMs sib1PeriodMs : Nat) : Nat :=
  6 * smtcMs + 6 * max sib1PeriodMs 20

@[req "REQ-38133-9.11.2-004"]
def interruptionClause (mode : String) : Option String :=
  match mode with
  | "EN-DC" => some "8.2.1.2.16"
  | "SA" => some "8.2.2.2.14"
  | "NE-DC" => some "8.2.3.2.14"
  | "NR-DC" => some "8.2.4.2.11"
  | _ => none

@[req "REQ-38133-9.11A.2-004"]
def redCapInterruptionClause (sa : Bool) : Option String :=
  if sa then some "9.11A.4" else none

@[req "REQ-38133-9.11D.2-004"]
def atgInterruptionClause : String := "8.2.2.2.14"

@[req "REQ-38133-9.11.3-001" "REQ-38133-9.11A.3-001"]
def reportingDelayBoundMs (identifyMs rrcMs : Nat) (targetFr2 : Bool) : Nat :=
  identifyMs + rrcMs + (if targetFr2 then 20 else 0)

@[req "REQ-38133-9.11D.3-001"]
def atgReportingDelayBoundMs (identifyMs rrcMs : Nat) : Nat := identifyMs + rrcMs

/-! ## UE Rx-Tx time difference for propagation delay compensation (9.12) -/

@[req "REQ-38133-9.12.2-001"]
def appliesWithAnyDrx (_drxCycleMs : Option Nat) : Bool := true

/-- `T_UERxTx,PRS = ceil(N_PRS^slot / N') * 4 * K_layer3 * LCM(T_PRS, T_DRX)`, with
`T_DRX = 1 ms` without DRX and `K_layer3 = nTotal / nAvailable`. -/
@[req "REQ-38133-9.12.4.1-001"]
def rxTxPrsPeriodMs (prsPerSlot processedPerSlot nTotal nAvailable tPrsMs : Nat)
    (drxMs : Option Nat) : Nat :=
  ceilDiv (ceilDiv prsPerSlot processedPerSlot * 4 * nTotal * Nat.lcm tPrsMs (drxMs.getD 1))
    nAvailable

@[req "REQ-38133-9.12.4.2-001"]
def rxTxTrsPeriodMs (nTotal nAvailable tTrsMs : Nat) (drxMs : Option Nat) : Nat :=
  ceilDiv (4 * nTotal * Nat.lcm tTrsMs (drxMs.getD 1)) nAvailable

@[req "REQ-38133-9.12.4.1-002" "REQ-38133-9.12.4.2-002"]
def requirementsApply (nAvailable : Nat) : Bool := decide (0 < nAvailable)

@[req "REQ-38133-9.12.5-001"]
def reportsRxTx (supportsGnbSidePdc : Bool) : Bool := supportsGnbSidePdc

@[req "REQ-38133-9.12.5-002"]
def reportMapping : String × Nat := ("10.1.25.3", 5)

@[req "REQ-38133-9.12.5-003"]
def accuracyClause (trs : Bool) : String := if trs then "10.1.39.3" else "10.1.39.2"

end FiveGLean.TS38133.CgiAndRxTx
