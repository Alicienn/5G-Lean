/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 6.2.3 and 6.2.3A: RRC connection release with redirection

Delay from the end of the last slot carrying `RRCRelease` to the start of random access towards
the NR, E-UTRAN or shared spectrum NR target cell. Times are in ms. The RRC procedure delay
(TS 38.331 clause 6.2.2), system information acquisition and the side conditions are inputs.
-/

namespace FiveGLean.TS38133.Redirection

inductive Fr | fr1 | fr2_1 | fr2_2
  deriving DecidableEq, Repr

/-! ## Common -/

/-- Which clause applies on FR2-2 shared spectrum. -/
@[req "REQ-38133-6.2.3.1-001" "REQ-38133-6.2.3.1-002"]
def assumesCca (channelAccessMode2 : Option Bool) : Bool := channelAccessMode2 = some true

/-- `T_RRC_procedure_delay + T_identify + T_SI + T_RACH`. -/
def delay (rrcMs identifyMs siMs rachMs : Nat) : Nat := rrcMs + identifyMs + siMs + rachMs

/-- The annex B clause with the `SSB_RP` and `SSB Es/Iot` conditions of a detectable NR cell. -/
@[req "REQ-38133-6.2.3.2.1-003" "REQ-38133-6.2.3.2.1-004" "REQ-38133-6.2.3.2.3-003"
  "REQ-38133-6.2.3.2.3-004"]
def detectionAnnex : String := "B.2.5"

/-! ## Redirection to NR without CCA (6.2.3.2.1) -/

/-- `T_rs`: SMTC of the redirection command, else of the `measObjectNR`, else 20 ms when the SSB
periodicity is at most 20 ms. -/
def trs (commandSmtc measObjectSmtc : Option Nat) (ssbPeriodMs : Nat) : Option Nat :=
  match commandSmtc, measObjectSmtc with
  | some p, _ => some p
  | none, some p => some p
  | none, none => if ssbPeriodMs ≤ 20 then some 20 else none

/-- Table 6.2.3.2.1-1. `fastRxN` is the reported factor when the fast beam sweeping capability
applies (FR2-1): then `T_proc` is 2 ms, otherwise `N = 8` and `T_proc = 0`. -/
def identifyNr (fr : Fr) (trsMs : Nat) (fastRxN : Option Nat) : Nat :=
  match fr with
  | .fr1 => max 680 (11 * trsMs)
  | .fr2_1 => max 880 (fastRxN.getD 8 * 11 * trsMs + (if fastRxN.isSome then 2 else 0))
  | .fr2_2 => max 880 (12 * 11 * trsMs)

def rachMax (assocMs : Nat) : Nat := assocMs + 10

/-- The delay towards an NR cell stays below `T_connection_release_redirect_NR`. -/
@[req "REQ-38133-6.2.3.2.1-001" "REQ-38133-6.2.3.2.1-002"]
def nrOk (rrcMs identifyMs siMs rachMs measuredMs : Nat) : Bool :=
  measuredMs < delay rrcMs identifyMs siMs rachMs

/-! ## Redirection to E-UTRAN (6.2.3.2.2) -/

/-- The E-UTRA inter-frequency RSRP, RSRQ and SCH conditions of TS 36.133 annex B.1.2 must all
hold for the target to be detectable. -/
@[req "REQ-38133-6.2.3.2.2-003" "REQ-38133-6.2.3.2.2-004" "REQ-38133-6.2.3.2.2-005"
  "REQ-38133-6.2.3.2.2-006"]
def eutraDetectable (rsrpCond rsrqCond schCond : Bool) : Bool := rsrpCond && rsrqCond && schCond

/-- `T_identify-E-UTRA` is below 320 ms. -/
@[req "REQ-38133-6.2.3.2.2-007"]
def eutraIdentifyOk (identifyMs : Nat) : Bool := identifyMs < 320

@[req "REQ-38133-6.2.3.2.2-001" "REQ-38133-6.2.3.2.2-002"]
def eutraOk (rrcMs siMs rachMs measuredMs : Nat) : Bool :=
  measuredMs < delay rrcMs 320 siMs rachMs

/-! ## Redirection to NR with CCA (6.2.3.2.3) -/

/-- Table 6.2.3.2.3-1: most SMTC occasions that may be missed during identification. -/
def l1Max (trsMs : Nat) : Nat := if trsMs ≤ 40 then 8 else 4

/-- An SMTC occasion group is `N = 12` consecutive occasions, and is unavailable when at least one
of them is not transmitted. -/
@[req "REQ-38133-6.2.3.2.3-008" "REQ-38133-6.2.3.2.3-009" "REQ-38133-6.2.3.2.3-010"]
def unavailableGroups (transmitted : List Bool) : Nat :=
  (List.range ((transmitted.length + 11) / 12)).countP fun g =>
    !((transmitted.drop (12 * g)).take 12).all id

/-- `T_identify-NR_CCA = T_PSS/SSS-sync + T_meas`: `max(680, (L1 + 11) T_rs)` in FR1 and
`max(880, N (L1' + 11) T_rs)` in FR2-2; `lost` is `L1` or `L1'`. FR2-1 has no CCA
requirement. -/
@[req "REQ-38133-6.2.3.2.3-006" "REQ-38133-6.2.3.2.3-007"]
def identifyNrCca (fr : Fr) (trsMs lost : Nat) : Option Nat :=
  match fr with
  | .fr1 => some (max 680 ((lost + 11) * trsMs))
  | .fr2_2 => some (max 880 (12 * (lost + 11) * trsMs))
  | .fr2_1 => none

inductive Outcome
  | continueRedirection
  /-- Cell selection for the selected PLMN, as in TS 38.304. -/
  | cellSelection
  deriving DecidableEq, Repr

@[req "REQ-38133-6.2.3.2.3-011"]
def onLostOccasions (trsMs lost : Nat) : Outcome :=
  if l1Max trsMs < lost then .cellSelection else .continueRedirection

/-- `L2` counts consecutive association periods without a usable PRACH occasion because of UL CCA
failure; it is zero for channel access Type 2C, and in FR2-2 without `ra-ChannelAccess-r17`. -/
@[req "REQ-38133-6.2.3.2.3-014" "REQ-38133-6.2.3.2.3-015" "REQ-38133-6.2.3.2.3-016"]
def effectiveL2 (type2C fr2_2 raChannelAccess : Bool) (consecutiveLost : Nat) : Nat :=
  if type2C || (fr2_2 && !raChannelAccess) then 0 else consecutiveLost

/-- `T_RACH_CCA = (1 + L2) T_SSB,RO + 10 ms`. -/
@[req "REQ-38133-6.2.3.2.3-017"]
def rachCca (l2 assocMs : Nat) : Nat := (1 + l2) * assocMs + 10

/-- `L2` is bounded by `PREAMBLE_TRANSMISSION_COUNTER`, which the MAC increments on each occasion
lost to UL CCA and checks against `preambleTransMax` (TS 38.321). -/
@[req "REQ-38133-6.2.3.2.3-018" "REQ-38133-6.2.3.2.3-019"]
def l2Possible (l2 preambleTransMax : Nat) : Bool := l2 ≤ preambleTransMax

/-- `T_rs` with CCA: the same sources and the 20 ms default. -/
@[req "REQ-38133-6.2.3.2.3-020" "REQ-38133-6.2.3.2.3-021"]
def trsCca (commandSmtc measObjectSmtc : Option Nat) (ssbPeriodMs : Nat) : Option Nat :=
  trs commandSmtc measObjectSmtc ssbPeriodMs

/-- System information acquisition time: needed only for what the old cell did not provide. -/
@[req "REQ-38133-6.2.3.2.3-012" "REQ-38133-6.2.3.2.3-013"]
def siCca (providedByOldCell : Bool) (acquisitionMs : Nat) : Nat :=
  if providedByOldCell then 0 else acquisitionMs

@[req "REQ-38133-6.2.3.2.3-001" "REQ-38133-6.2.3.2.3-002" "REQ-38133-6.2.3.2.3-005"]
def ccaOk (rrcMs identifyMs siMs rachMs measuredMs : Nat) : Bool :=
  measuredMs < delay rrcMs identifyMs siMs rachMs

/-! ## RedCap (6.2.3A) -/

/-- A 2 Rx RedCap UE follows 6.2.3.2.1; with 1 Rx `T_identify-NR` in FR1 is
`max(680, [12] T_rs)`. -/
@[req "REQ-38133-6.2.3A.2.1-001" "REQ-38133-6.2.3A.2.1-002" "REQ-38133-6.2.3A.2.1-003"]
def identifyRedCap (oneRx : Bool) (fr : Fr) (trsMs : Nat) (fastRxN : Option Nat) : Nat :=
  if oneRx && fr = .fr1 then max 680 (12 * trsMs) else identifyNr fr trsMs fastRxN

/-- A half duplex FDD UE meets the requirement provided an SSB is available once every SMTC period
during the search. -/
@[req "REQ-38133-6.2.3A.2.1-004"]
def hdFddApplies (halfDuplex ssbEverySmtc : Bool) : Bool := !halfDuplex || ssbEverySmtc

/-- E-UTRAN redirection of a RedCap UE: the requirement of 6.2.3.2.2. -/
@[req "REQ-38133-6.2.3A.2.2-001"]
def redCapEutraOk := eutraOk

/-! ## Checks -/

#guard identifyNr .fr1 20 none = 680
#guard identifyNr .fr2_1 20 none = 1760
#guard onLostOccasions 40 9 = .cellSelection
#guard unavailableGroups (List.replicate 12 true ++ [false]) = 1

/-- A one Rx RedCap UE is never given less time. -/
theorem identifyRedCap_ge (fr : Fr) (t : Nat) (n : Option Nat) :
    identifyNr fr t n ≤ identifyRedCap true fr t n := by
  cases fr <;> simp [identifyRedCap, identifyNr] <;> omega

end FiveGLean.TS38133.Redirection
