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
  | applySpecifiedSrb1bis
  | establishRlcSrb1bis
  | establishDcchSrb1bis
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

/-- Establishment of the secondary MCG RLC bearer with its DCCH, associated with
the E-UTRA PDCP entity, which activates duplication with `t-Reordering` set to
infinity. -/
@[req "REQ-36331-5.3.10.1-007" "REQ-36331-5.3.10.1-008"]
def addSecondary : List Action := [.establishSecondary, .activateDuplication]

/-- The PDCP of a new SRB: the NR one that already exists, else a new E-UTRA
one. -/
@[req "REQ-36331-5.3.10.1-005" "REQ-36331-5.3.10.1-006"]
def srbPdcpSteps (inNrList : Bool) : List Action :=
  if inNrList then [.associatePdcp] else [.establishPdcp]

/-- An NB-IoT UE establishes SRB1bis. -/
@[req "REQ-36331-5.3.10.1-009" "REQ-36331-5.3.10.1-010" "REQ-36331-5.3.10.1-011"]
def srb1bisSteps (nbIot : Bool) : List Action :=
  if nbIot then [.applySpecifiedSrb1bis, .establishRlcSrb1bis, .establishDcchSrb1bis] else []

/-- Establishment of an SRB that is new (or of SRB1 for an NB-IoT UE that has
none). `cpOnly`: the UE only supports the Control Plane CIoT optimisations; such
an NB-IoT UE establishes SRB1bis only, another NB-IoT UE both. -/
@[req "REQ-36331-5.3.10.1-002" "REQ-36331-5.3.10.1-003" "REQ-36331-5.3.10.1-004"]
def establish (nbIot cpOnly : Bool) (r : Request) : List Action :=
  (if nbIot && cpOnly then []
   else [.applySpecified, .establishRlc, .establishDcch] ++ srbPdcpSteps r.inNrList ++
     (if r.secondary = some .setup then addSecondary else [])) ++
  srb1bisSteps nbIot

/-- An NB-IoT UE that only uses the control plane gets no PDCP entity. -/
theorem cp_only_no_pdcp (r : Request) : Action.establishPdcp ∉ establish true true r := by
  simp [establish, srb1bisSteps]

/-- The change from NR PDCP back to E-UTRA PDCP. -/
@[req "REQ-36331-5.3.10.1-012" "REQ-36331-5.3.10.1-023" "REQ-36331-5.3.10.1-024"]
def pdcpChangeSteps (change : Bool) : List Action :=
  if change then [.establishPdcp, .associatePdcp, .releaseNrPdcp] else []

/-- The secondary MCG RLC bearer: released, reconfigured or established. -/
@[req "REQ-36331-5.3.10.1-027" "REQ-36331-5.3.10.1-028" "REQ-36331-5.3.10.1-030"]
def secondarySteps (hasSecondary : Bool) : Option Secondary → List Action
  | some .release => [.releaseSecondary]
  | some .setup => if hasSecondary then [.reconfigureSecondary] else addSecondary
  | none => []

/-- Reconfiguration of a current SRB. -/
@[req "REQ-36331-5.3.10.1-025" "REQ-36331-5.3.10.1-026"]
def reconfigure (hasSecondary : Bool) (r : Request) : List Action :=
  pdcpChangeSteps r.pdcpVersionChange ++ [.reconfigureRlc, .reconfigureDcch] ++
    secondarySteps hasSecondary r.secondary

/-- An existing secondary bearer is never established twice. -/
theorem no_double_establish (r : Request) :
    Action.establishSecondary ∉ reconfigure true r := by
  cases r with
  | mk _ v s =>
    cases v <;> rcases s with _ | (_ | _) <;>
      simp [reconfigure, pdcpChangeSteps, secondarySteps]

/-- Where an SCG RLC bearer of an SRB is associated. -/
inductive Pdcp
  | eutra
  | nr
  deriving Repr, DecidableEq

/-- Where the new SCG bearer is associated: E-UTRA PDCP with duplication under
DC, the NR PDCP entity under NE-DC. -/
@[req "REQ-36331-5.3.10.1-017" "REQ-36331-5.3.10.1-018" "REQ-36331-5.3.10.1-019"]
def scgAssociation (dc : Bool) : List Action × Pdcp :=
  ([.associatePdcp] ++ (if dc then [.activateDuplication] else []), if dc then .eutra else .nr)

/-- A new SCG RLC bearer. -/
@[req "REQ-36331-5.3.10.1-014" "REQ-36331-5.3.10.1-015" "REQ-36331-5.3.10.1-016"]
def scgEstablish (dc : Bool) : List Action × Pdcp :=
  ([.applySpecified, .establishRlc, .establishDcch] ++ (scgAssociation dc).1,
    (scgAssociation dc).2)

/-- Under NE-DC no duplication is activated. -/
theorem nedc_no_duplication :
    Action.activateDuplication ∉ (scgEstablish false).1 ∧ (scgEstablish false).2 = .nr := by
  decide

/-- A current SCG RLC bearer is re-established if asked and reconfigured. -/
@[req "REQ-36331-5.3.10.1-020" "REQ-36331-5.3.10.1-021" "REQ-36331-5.3.10.1-022"]
def scgReconfigure (reestablish : Bool) : List Action :=
  (if reestablish then [.reestablishScgRlc] else []) ++ [.reconfigureRlc, .reconfigureDcch]

end FiveGLean.TS36331.SrbConfig
