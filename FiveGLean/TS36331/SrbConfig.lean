/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.10.1 and 5.3.10.1a: signalling radio bearers

The actions on the RLC, logical channel and PDCP entities of SRB1, SRB2 and, for
NB-IoT, SRB1bis, on the MCG and SCG, including duplication.

The entity parameters themselves are abstract.
-/

namespace FiveGLean.TS36331.SrbConfig

/-- One action of the clause. -/
inductive Action
  | applySpecified
  | establishRlc
  | establishDcch
  | establishPdcp
  | associatePdcp
  | releaseNrPdcp
  | reconfigureRlc
  | reconfigureDcch
  | reestablishScgRlc
  | establishSecondary
  | releaseSecondary
  | reconfigureSecondary
  | activateDuplication
  deriving Repr, DecidableEq

/-- The secondary RLC bearer field. -/
inductive Secondary
  | setup
  | release
  deriving Repr, DecidableEq

/-- An SRB to add or modify. -/
structure Request where
  /-- The same identity is in the NR `srb-ToAddModList`. -/
  inNrList : Bool := false
  /-- `pdcp-verChange`: from NR PDCP to E-UTRA PDCP. -/
  pdcpVersionChange : Bool := false
  secondary : Option Secondary := none
  deriving Repr, DecidableEq

/-- Establishment of a secondary bearer activates duplication. -/
@[req "REQ-36331-5.3.10.1-007" "REQ-36331-5.3.10.1-008"]
def addSecondary : List Action := [.establishSecondary, .activateDuplication]

/-- Establishment of an SRB that is new, for a UE that uses RRC bearers. -/
@[req "REQ-36331-5.3.10.1-005"]
def establish (nbIot : Bool) (r : Request) : List Action :=
  if nbIot then [.applySpecified, .establishRlc, .establishDcch]
  else [.applySpecified, .establishRlc, .establishDcch] ++
    (if r.inNrList then [.associatePdcp] else [.establishPdcp]) ++
    (if r.secondary = some .setup then addSecondary else [])

/-- NB-IoT establishes SRB1bis without a PDCP entity. -/
@[req "REQ-36331-5.3.10.1-009" "REQ-36331-5.3.10.1-010" "REQ-36331-5.3.10.1-011"]
theorem nb_no_pdcp (r : Request) : Action.establishPdcp ∉ establish true r := by
  simp [establish]

/-- Reconfiguration of a current SRB. -/
@[req "REQ-36331-5.3.10.1-012" "REQ-36331-5.3.10.1-023" "REQ-36331-5.3.10.1-024"
  "REQ-36331-5.3.10.1-025"]
def reconfigure (hasSecondary : Bool) (r : Request) : List Action :=
  (if r.pdcpVersionChange then [.establishPdcp, .associatePdcp, .releaseNrPdcp] else []) ++
  [.reconfigureRlc, .reconfigureDcch] ++
  match r.secondary with
  | some .release => [.releaseSecondary]
  | some .setup => if hasSecondary then [.reconfigureSecondary] else addSecondary
  | none => []

/-- An existing secondary bearer is never established twice. -/
@[req "REQ-36331-5.3.10.1-026" "REQ-36331-5.3.10.1-027" "REQ-36331-5.3.10.1-028"
  "REQ-36331-5.3.10.1-030"]
theorem no_double_establish (r : Request) :
    Action.establishSecondary ∉ reconfigure true r := by
  cases r with
  | mk _ v s => cases v <;> rcases s with _ | (_ | _) <;> simp [reconfigure]

/-- Where an SCG RLC bearer of an SRB is associated. -/
inductive Pdcp
  | eutra
  | nr
  deriving Repr, DecidableEq

/-- A new SCG RLC bearer: E-UTRA PDCP with duplication under DC, the NR PDCP
entity under NE-DC. -/
@[req "REQ-36331-5.3.10.1-014" "REQ-36331-5.3.10.1-015" "REQ-36331-5.3.10.1-016"
  "REQ-36331-5.3.10.1-017"]
def scgEstablish (dc : Bool) : List Action × Pdcp :=
  ([.applySpecified, .establishRlc, .establishDcch, .associatePdcp] ++
    (if dc then [.activateDuplication] else []), if dc then .eutra else .nr)

/-- Under NE-DC no duplication is activated. -/
@[req "REQ-36331-5.3.10.1-018" "REQ-36331-5.3.10.1-019"]
theorem nedc_no_duplication :
    Action.activateDuplication ∉ (scgEstablish false).1 ∧ (scgEstablish false).2 = .nr := by
  decide

/-- A current SCG RLC bearer is re-established if asked and reconfigured. -/
@[req "REQ-36331-5.3.10.1-020" "REQ-36331-5.3.10.1-021" "REQ-36331-5.3.10.1-022"]
def scgReconfigure (reestablish : Bool) : List Action :=
  (if reestablish then [.reestablishScgRlc] else []) ++ [.reconfigureRlc, .reconfigureDcch]

end FiveGLean.TS36331.SrbConfig
