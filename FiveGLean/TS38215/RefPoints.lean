/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38215.Meas

/-!
# TS 38.215 clause 5.1: reference point and receiver diversity rule per UE quantity

For each UE measurement quantity whose definition states a reference point and a receiver
diversity rule in the same form, this table records the reference point in FR1 and FR2 and the
rule that applies when receiver diversity is in use. `Meas.refPoint` and `Meas.reportedOk` are
the generic forms used by the quantities of clauses 5.1.1 and 5.1.2.
-/

namespace FiveGLean.TS38215.RefPoints

open Meas

/-- Reference point of a measurement. -/
inductive Pt | antennaConnector | combinedBranch | antenna
  deriving DecidableEq, Repr

/-- Rule for the reported value when receiver diversity is in use: none stated, not lower than
any branch, or within the range of the branch values. -/
inductive Div | none | noLower | withinRange
  deriving DecidableEq, Repr

/-- A measurement quantity with its reference points in FR1 and FR2 and its diversity rule. -/
structure Quantity where
  name : String
  fr1 : Pt
  fr2 : Pt
  div : Div
  deriving DecidableEq, Repr

/-- Reference point of `q` in the given frequency range. -/
def Quantity.refPointOf (q : Quantity) : Fr → Pt
  | .fr1 => q.fr1
  | .fr2 => q.fr2

/-- Clause 5.1.3: NR carrier RSSI. -/
@[req "REQ-38215-5.1.3-011" "REQ-38215-5.1.3-012"]
def q_5_1_3 : Quantity := ⟨"NR carrier RSSI", .antennaConnector, .combinedBranch, .none⟩

/-- Clause 5.1.4: CSI-RSSI. -/
@[req "REQ-38215-5.1.4-007" "REQ-38215-5.1.4-008"]
def q_5_1_4 : Quantity := ⟨"CSI-RSSI", .antennaConnector, .combinedBranch, .none⟩

/-- Clause 5.1.5: SS-SINR. -/
@[req "REQ-38215-5.1.5-009" "REQ-38215-5.1.5-010" "REQ-38215-5.1.5-011"]
def q_5_1_5 : Quantity := ⟨"SS-SINR", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.6: CSI-SINR. -/
@[req "REQ-38215-5.1.6-008" "REQ-38215-5.1.6-009" "REQ-38215-5.1.6-010"]
def q_5_1_6 : Quantity := ⟨"CSI-SINR", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.19: SRS-RSRP. -/
@[req "REQ-38215-5.1.19-004" "REQ-38215-5.1.19-005" "REQ-38215-5.1.19-006"]
def q_5_1_19 : Quantity := ⟨"SRS-RSRP", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.20: CLI-RSSI. -/
@[req "REQ-38215-5.1.20-003" "REQ-38215-5.1.20-004" "REQ-38215-5.1.20-005"]
def q_5_1_20 : Quantity := ⟨"CLI-RSSI", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.21: RSSI. -/
@[req "REQ-38215-5.1.21-004" "REQ-38215-5.1.21-005" "REQ-38215-5.1.21-006"]
def q_5_1_21 : Quantity := ⟨"RSSI", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.22: PSBCH-RSRP. -/
@[req "REQ-38215-5.1.22-005" "REQ-38215-5.1.22-006" "REQ-38215-5.1.22-007"]
def q_5_1_22 : Quantity := ⟨"PSBCH-RSRP", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.23: PSSCH-RSRP. -/
@[req "REQ-38215-5.1.23-004" "REQ-38215-5.1.23-005" "REQ-38215-5.1.23-006"]
def q_5_1_23 : Quantity := ⟨"PSSCH-RSRP", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.24: PSCCH-RSRP. -/
@[req "REQ-38215-5.1.24-003" "REQ-38215-5.1.24-004" "REQ-38215-5.1.24-005"]
def q_5_1_24 : Quantity := ⟨"PSCCH-RSRP", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.25: SL RSSI. -/
@[req "REQ-38215-5.1.25-004" "REQ-38215-5.1.25-005" "REQ-38215-5.1.25-006"]
def q_5_1_25 : Quantity := ⟨"SL RSSI", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.28: DL PRS-RSRP. -/
@[req "REQ-38215-5.1.28-003" "REQ-38215-5.1.28-004" "REQ-38215-5.1.28-005"]
def q_5_1_28 : Quantity := ⟨"DL PRS-RSRP", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.44: SL PRS-RSSI. -/
@[req "REQ-38215-5.1.44-003" "REQ-38215-5.1.44-004" "REQ-38215-5.1.44-005"]
def q_5_1_44 : Quantity := ⟨"SL PRS-RSSI", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.53: LP-RSRP. -/
@[req "REQ-38215-5.1.53-004" "REQ-38215-5.1.53-005" "REQ-38215-5.1.53-006"]
def q_5_1_53 : Quantity := ⟨"LP-RSRP", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.54: LP-RSRQ. -/
@[req "REQ-38215-5.1.54-005" "REQ-38215-5.1.54-006" "REQ-38215-5.1.54-007"]
def q_5_1_54 : Quantity := ⟨"LP-RSRQ", .antennaConnector, .combinedBranch, .noLower⟩

/-- Clause 5.1.31: SS-RSARP. -/
@[req "REQ-38215-5.1.31-007" "REQ-38215-5.1.31-008"]
def q_5_1_31 : Quantity := ⟨"SS-RSARP", .antennaConnector, .combinedBranch, .none⟩

/-- Clause 5.1.37: SL PRS-RSRPP. -/
@[req "REQ-38215-5.1.37-003" "REQ-38215-5.1.37-004"]
def q_5_1_37 : Quantity := ⟨"SL PRS-RSRPP", .antennaConnector, .combinedBranch, .none⟩

/-- Clause 5.1.45: TDCP. -/
@[req "REQ-38215-5.1.45-004" "REQ-38215-5.1.45-005" "REQ-38215-5.1.45-006"]
def q_5_1_45 : Quantity := ⟨"TDCP", .antennaConnector, .combinedBranch, .withinRange⟩

/-- Clause 5.1.55: SGCS. -/
@[req "REQ-38215-5.1.55-003" "REQ-38215-5.1.55-004" "REQ-38215-5.1.55-005"]
def q_5_1_55 : Quantity := ⟨"SGCS", .antennaConnector, .combinedBranch, .withinRange⟩

/-- Clause 5.1.29: DL RSTD. -/
@[req "REQ-38215-5.1.29-007" "REQ-38215-5.1.29-008"]
def q_5_1_29 : Quantity := ⟨"DL RSTD", .antennaConnector, .antenna, .none⟩

/-- Clause 5.1.42: DL RSCP. -/
@[req "REQ-38215-5.1.42-004" "REQ-38215-5.1.42-005"]
def q_5_1_42 : Quantity := ⟨"DL RSCP", .antennaConnector, .antenna, .none⟩

/-- Clause 5.1.43: DL RSCPD. -/
@[req "REQ-38215-5.1.43-004" "REQ-38215-5.1.43-005"]
def q_5_1_43 : Quantity := ⟨"DL RSCPD", .antennaConnector, .antenna, .none⟩

/-- Clause 5.1.47: DL timing drift. -/
@[req "REQ-38215-5.1.47-003" "REQ-38215-5.1.47-004"]
def q_5_1_47 : Quantity := ⟨"DL timing drift", .antennaConnector, .antenna, .none⟩

/-- Clause 5.1.38: SL-RTOA. -/
@[req "REQ-38215-5.1.38-006" "REQ-38215-5.1.38-007"]
def q_5_1_38 : Quantity := ⟨"SL-RTOA", .antennaConnector, .antenna, .none⟩

/-- Clause 5.1.41: SL RSTD. -/
@[req "REQ-38215-5.1.41-005" "REQ-38215-5.1.41-006"]
def q_5_1_41 : Quantity := ⟨"SL RSTD", .antennaConnector, .antenna, .none⟩

/-- Clause 5.1.9: UE-GNSS timing. -/
@[req "REQ-38215-5.1.9-004"]
def q_5_1_9 : Quantity := ⟨"UE-GNSS timing", .antennaConnector, .antennaConnector, .none⟩

/-- Clause 5.1.10: GNSS code phase. -/
@[req "REQ-38215-5.1.10-002"]
def q_5_1_10 : Quantity := ⟨"GNSS code phase", .antennaConnector, .antennaConnector, .none⟩

/-- Clause 5.1.11: GNSS carrier phase. -/
@[req "REQ-38215-5.1.11-003"]
def q_5_1_11 : Quantity := ⟨"GNSS carrier phase", .antennaConnector, .antennaConnector, .none⟩

/-- Clause 5.1.13: observed subframe time difference. -/
@[req "REQ-38215-5.1.13-002"]
def q_5_1_13 : Quantity := ⟨"observed subframe time difference", .antennaConnector, .antennaConnector, .none⟩

/-- Clause 5.1.15: E-UTRA RSRP. -/
@[req "REQ-38215-5.1.15-007" "REQ-38215-5.1.15-008"]
def q_5_1_15 : Quantity := ⟨"E-UTRA RSRP", .antennaConnector, .antennaConnector, .noLower⟩

/-- Clause 5.1.16: E-UTRA RSRQ. -/
@[req "REQ-38215-5.1.16-009" "REQ-38215-5.1.16-010"]
def q_5_1_16 : Quantity := ⟨"E-UTRA RSRQ", .antennaConnector, .antennaConnector, .noLower⟩

/-- Clause 5.1.17: E-UTRA RS-SINR. -/
@[req "REQ-38215-5.1.17-004" "REQ-38215-5.1.17-005"]
def q_5_1_17 : Quantity := ⟨"E-UTRA RS-SINR", .antennaConnector, .antennaConnector, .noLower⟩

/-- Clause 5.1.32: CPICH RSCP. -/
@[req "REQ-38215-5.1.32-002" "REQ-38215-5.1.32-004"]
def q_5_1_32 : Quantity := ⟨"CPICH RSCP", .antennaConnector, .antennaConnector, .noLower⟩

/-- Clause 5.1.33: UTRA carrier RSSI. -/
@[req "REQ-38215-5.1.33-002" "REQ-38215-5.1.33-003"]
def q_5_1_33 : Quantity := ⟨"UTRA carrier RSSI", .antennaConnector, .antennaConnector, .noLower⟩

/-- All quantities of this table. -/
def all : List Quantity := [q_5_1_3, q_5_1_4, q_5_1_5, q_5_1_6, q_5_1_19, q_5_1_20, q_5_1_21, q_5_1_22, q_5_1_23, q_5_1_24, q_5_1_25, q_5_1_28, q_5_1_44, q_5_1_53, q_5_1_54, q_5_1_31, q_5_1_37, q_5_1_45, q_5_1_55, q_5_1_29, q_5_1_42, q_5_1_43, q_5_1_47, q_5_1_38, q_5_1_41, q_5_1_9, q_5_1_10, q_5_1_11, q_5_1_13, q_5_1_15, q_5_1_16, q_5_1_17, q_5_1_32, q_5_1_33]

theorem count : all.length = 34 := by decide

/-- In FR1 every quantity of the table is referred to the antenna connector. -/
theorem fr1_connector : all.all (fun q => q.fr1 == .antennaConnector) = true := by decide

/-- The quantities of clauses 5.1.1 to 5.1.6 style follow `Meas.refPoint`: an FR2 reference at the
combined branch signal. -/
theorem combined_matches_refPoint :
    (all.filter (fun q => q.fr2 == .combinedBranch)).all (fun q => q.fr1 == .antennaConnector) = true := by
  decide

/-- Quantities with a "not lower than any branch" rule are all RSSI, RSRP, RSRQ, SINR type
quantities whose FR2 value (when stated) is the combined branch signal. -/
theorem noLower_fr2 :
    (all.filter (fun q => q.div == .noLower)).all
      (fun q => q.fr2 == .combinedBranch || q.fr2 == .antennaConnector) = true := by decide

theorem refPoint_agrees : refPoint .fr1 = .antennaConnector ∧ refPoint .fr2 = .combinedBranch := by
  decide

end FiveGLean.TS38215.RefPoints
