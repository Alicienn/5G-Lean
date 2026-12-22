/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# NG-RAN functions in the split architecture (TS 38.401 clauses 7 and 8.5)
-/

namespace FiveGLean.TS38401

/-! ## Cross-link interference and SBFD (7.3) -/

/-- State of a gNB-DU regarding cross-link interference. -/
structure CliDu where
  sbfd : Bool
  cliDetected : Bool
  ueToUeCliDetected : Bool
  deriving DecidableEq, Repr

/-- What a gNB-DU reports or offers to its gNB-CU. -/
inductive CliReport where
  | tddPattern | gnbToGnbCli | srsResourceConfig | neighbourSrsNeeded
  deriving DecidableEq, Repr

/-- Reports the DU sends; the optional ones are selected by the implementation
(`offerSrs`, `askSrs`). -/
@[req "REQ-38401-7.3-001" "REQ-38401-7.3-003" "REQ-38401-7.3-004"]
def cliReports (du : CliDu) (offerSrs askSrs : Bool) : List CliReport :=
  (if du.cliDetected then [.tddPattern] ++ (if du.sbfd then [.gnbToGnbCli] else []) else []) ++
  (if du.sbfd && du.ueToUeCliDetected && offerSrs then [.srsResourceConfig] else []) ++
  (if askSrs then [.neighbourSrsNeeded] else [])

/-- A DU that detected nothing and asks for nothing reports nothing. -/
theorem cliReports_quiet : cliReports ⟨true, false, false⟩ true false = [] := rfl

/-- On the information forwarded by the gNB-CU the DU evaluates it and, if
necessary, mitigates. -/
@[req "REQ-38401-7.3-002" "REQ-38401-7.3-005"]
def cliReaction (mitigationNeeded : Bool) : List String :=
  "evaluate" :: (if mitigationNeeded then ["mitigate"] else [])

/-- L1 and L3 inter-UE CLI measurements of SBFD are never configured together. -/
structure CliMeasurements where
  l1 : Bool
  l3 : Bool
  deriving DecidableEq, Repr

@[req "REQ-38401-7.3-006"]
def CliMeasurements.valid (m : CliMeasurements) : Bool := !(m.l1 && m.l3)

/-! ## RACH optimisation (7.5) -/

/-- PRACH configurations the gNB-CU may forward to a DU: a subset of those
learnt from neighbours and other DUs. -/
@[req "REQ-38401-7.5-001"]
def forwardPrach {κ : Type} (select : κ → Bool) (known : List κ) : List κ := known.filter select

theorem forwardPrach_subset {κ : Type} (select : κ → Bool) (known : List κ) :
    ∀ c ∈ forwardPrach select known, c ∈ known := fun _ h => (List.mem_filter.1 h).1

/-- Successful random access known only to the DU. -/
inductive DuOnlyRach where
  | beamFailureRecovery | ulSynchronisation | schedulingRequestFailure | noPucch
  deriving DecidableEq, Repr

/-- A RACH indication may be sent by the DU, after which the CU may retrieve the
RA report. -/
@[req "REQ-38401-7.5-002" "REQ-38401-7.5-003"]
def raReportRetrieval (indicate retrieve : Bool) (_ : DuOnlyRach) : List String :=
  if indicate then "RACH indication" :: (if retrieve then ["retrieve RA report"] else [])
  else []

/-! ## Recovery of a shared F1-U failure (7.7.4) -/

/-- The F1-U resources of a broadcast MBS session, seen by the gNB-CU. -/
structure SharedF1U where
  cuUpUl : Option Nat
  duDl : Option Nat
  deriving DecidableEq, Repr

/-- Actions of the gNB-CU-CP after the DU reported a shared F1-U failure. -/
inductive RecoveryAction where
  | releaseCuUpUl
  | establishCuUpUl (address : Nat)
  | provideDlToCuUp (address : Nat)
  | modifyBroadcastContext (cuUpAddress : Nat)
  deriving DecidableEq, Repr

/-- The DU may report the failure, optionally with a new DL address. The CU-CP
considers the previous resources released, renews the CU-UP UL resources
(passing on the new DL address if any) and tells the DU the new UL address. -/
@[req "REQ-38401-7.7.4-001" "REQ-38401-7.7.4-002" "REQ-38401-7.7.4-003"]
def recoverSharedF1U (s : SharedF1U) (newDl : Option Nat) (newUl : Nat) :
    SharedF1U × List RecoveryAction :=
  ({ cuUpUl := some newUl, duDl := newDl },
   actions newDl newUl s.cuUpUl.isSome)
where
  @[req "REQ-38401-7.7.4-004" "REQ-38401-7.7.4-005"]
  actions (newDl : Option Nat) (newUl : Nat) (hadUl : Bool) : List RecoveryAction :=
    (if hadUl then [.releaseCuUpUl] else []) ++
    [.establishCuUpUl newUl] ++
    (match newDl with | some a => [.provideDlToCuUp a] | none => []) ++
    [.modifyBroadcastContext newUl]

/-- The address given to the DU is the one just established in the CU-UP. -/
theorem recoverSharedF1U_consistent (s : SharedF1U) (d : Option Nat) (u : Nat) :
    .modifyBroadcastContext u ∈ (recoverSharedF1U s d u).2 ∧
      (recoverSharedF1U s d u).1.cuUpUl = some u := by
  simp [recoverSharedF1U, recoverSharedF1U.actions]

/-! ## PCI optimisation (7.8) -/

/-- Distributed PCI assignment: on a conflict the gNB-CU may pick another value
of the list configured by OAM. -/
@[req "REQ-38401-7.8-001"]
def selectPci (configured : List Nat) (inUse : List Nat) : Option Nat :=
  configured.find? (!inUse.contains ·)

theorem selectPci_sound {c u : List Nat} {p : Nat} (h : selectPci c u = some p) :
    p ∈ c ∧ p ∉ u :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ## Coverage and capacity optimisation (7.9) -/

/-- An alternative coverage configuration, with the allowed range of a
parameter if OAM gave one. -/
@[req "REQ-38401-7.9.2-001" "REQ-38401-7.9.2-002"]
structure CoverageConfig where
  index : Nat
  parameters : List (String × Nat)
  ranges : List (String × Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The DU resolves a CCO issue by choosing one of the configurations allowed by
OAM; information on other cells may influence the choice. -/
@[req "REQ-38401-7.9.3-001"]
def resolveCco (allowed : List CoverageConfig) (prefer : CoverageConfig → Bool) :
    Option CoverageConfig :=
  (allowed.find? prefer).or allowed.head?

theorem resolveCco_within_limits {l : List CoverageConfig} {p : CoverageConfig → Bool}
    {c : CoverageConfig} (h : resolveCco l p = some c) : c ∈ l := by
  unfold resolveCco at h
  cases e : l.find? p with
  | none => rw [e] at h; exact List.mem_of_head? h
  | some d => rw [e] at h; cases h; exact List.mem_of_find?_eq_some e

/-! ## RAN visible QoE (7.10) -/

structure RanVisibleQoe where
  results : List Nat
  drbIds : List Nat
  deriving DecidableEq, Repr

/-- The gNB-CU may forward a QoE report to the DU, unless the DU deactivated the
transfer. -/
@[req "REQ-38401-7.10-001" "REQ-38401-7.10-002" "REQ-38401-7.10-003"]
def forwardQoe (deactivatedByDu forward : Bool) (q : RanVisibleQoe) : Option RanVisibleQoe :=
  if deactivatedByDu then none else if forward then some q else none

theorem forwardQoe_deactivated (f : Bool) (q : RanVisibleQoe) : forwardQoe true f q = none := rfl

/-! ## AI/ML (7.11 to 7.13) -/

inductive MlHost where
  | oam | gnbCu | gnbCuCp
  deriving DecidableEq, Repr

/-- (training location, inference location) pairs supported for NG-RAN AI/ML. -/
@[req "REQ-38401-7.11.1-001" "REQ-38401-7.11.1-002" "REQ-38401-7.11.1-003"]
def cuDuDeployments : List (MlHost × MlHost) := [(.oam, .gnbCu), (.gnbCu, .gnbCu)]

@[req "REQ-38401-7.11.1-004" "REQ-38401-7.11.1-005" "REQ-38401-7.11.1-006"]
def cpUpDeployments : List (MlHost × MlHost) := [(.oam, .gnbCuCp), (.gnbCuCp, .gnbCuCp)]

/-- AI/ML for the air interface (positioning) with a CU-DU split. -/
@[req "REQ-38401-7.13-001" "REQ-38401-7.13-002"]
def airInterfaceDeployments : List (MlHost × MlHost) := [(.gnbCu, .gnbCu)]

#guard (cuDuDeployments ++ cpUpDeployments ++ airInterfaceDeployments).all (·.2 != .oam)

/-- The Energy Cost of a split gNB is the sum over its gNB-DUs. -/
def energyCost (perDu : List Nat) : Nat := perDu.sum

/-- Predicted CCO exchanges between gNB-CU and gNB-DU, carried in the
configuration update messages. -/
structure PredictedCco where
  issue : Nat
  cells : List Nat
  time : Nat
  deriving DecidableEq, Repr

structure CcoDu where
  predicted : List PredictedCco := []
  /-- Cells for which a coverage change was announced and not yet applied. -/
  announced : List Nat := []

/-- The DU receives a prediction and may announce a future coverage
configuration for its cells. -/
@[req "REQ-38401-7.11.3-001" "REQ-38401-7.11.3-002" "REQ-38401-7.11.3-003"]
def CcoDu.receive (d : CcoDu) (p : PredictedCco) (announce : List Nat) : CcoDu :=
  { predicted := p :: d.predicted, announced := announce ++ d.announced }

/-- On cancellation the DU drops the prediction and may notify that the
announced change is cancelled too. -/
@[req "REQ-38401-7.11.3-004" "REQ-38401-7.11.3-005"]
def CcoDu.cancel (d : CcoDu) (p : PredictedCco) : CcoDu × List Nat :=
  ({ predicted := d.predicted.filter (· != p),
     announced := d.announced.filter (!p.cells.contains ·) },
   d.announced.filter (p.cells.contains ·))

/-- After cancellation no announced change remains on the cancelled cells. -/
theorem CcoDu.cancel_clears (d : CcoDu) (p : PredictedCco) :
    ∀ c ∈ (d.cancel p).1.announced, c ∉ p.cells := by
  intro c hc
  simp only [CcoDu.cancel, List.mem_filter] at hc
  simpa using hc.2

/-- MRO for LTM: where the gNB-CU forwards a failure. -/
inductive LtmFailure where
  | tooLate | tooEarly | wrongCell
  deriving DecidableEq, Repr

inductive LtmDu where
  | lastServing | source
  deriving DecidableEq, Repr

/-- The gNB-CU may send the failure report, even without an RLF report, to the
DU responsible for the cell switch decision. -/
@[req "REQ-38401-7.12-001"]
def ltmFailureTarget : LtmFailure → LtmDu
  | .tooLate => .lastServing
  | .tooEarly | .wrongCell => .source

/-! ## F1 cell states (8.5) -/

inductive CellState where
  | inactive | active
  deriving DecidableEq, Repr

inductive ServiceStatus where
  | inService | outOfService
  deriving DecidableEq, Repr

/-- A cell known to both gNB-CU and gNB-DU. -/
structure F1Cell where
  id : Nat
  state : CellState := .inactive
  /-- Reported by the DU, meaningful while active. -/
  service : ServiceStatus := .outOfService
  deriving DecidableEq, Repr

/-- An inactive cell shall not serve UEs; an active cell serves when the DU has
made it operational. -/
@[req "REQ-38401-8.5-005" "REQ-38401-8.5-006"]
def F1Cell.serves (c : F1Cell) : Bool := c.state == .active && c.service == .inService

theorem F1Cell.inactive_never_serves (c : F1Cell) (h : c.state = .inactive) :
    c.serves = false := by simp [F1Cell.serves, h]

/-- Events on the cell list. The state is decided by the gNB-CU (F1 Setup
Response, gNB-DU Configuration Update Acknowledge or gNB-CU Configuration
Update), the service status by the gNB-DU. -/
inductive F1CellEvent where
  | cuActivate (ids : List Nat)
  | cuDeactivate (ids : List Nat)
  | duService (ids : List Nat) (s : ServiceStatus)
  | duDelete (ids : List Nat)
  deriving DecidableEq, Repr

@[req "REQ-38401-8.5-002" "REQ-38401-8.5-003" "REQ-38401-8.5-007"]
def f1CellStep (cells : List F1Cell) : F1CellEvent → List F1Cell
  | .cuActivate ids => cells.map fun c =>
      if ids.contains c.id && c.state == .inactive then
        { c with state := .active, service := .outOfService } else c
  | .cuDeactivate ids => cells.map fun c =>
      if ids.contains c.id then { c with state := .inactive, service := .outOfService } else c
  | .duService ids s => cells.map fun c =>
      if ids.contains c.id && c.state == .active then { c with service := s } else c
  | .duDelete ids => cells.filter (!ids.contains ·.id)

/-- A newly activated cell does not serve until the DU reports it In-Service. -/
example : (f1CellStep [{ id := 1 }] (.cuActivate [1])).all (!·.serves) := by decide

example : (f1CellStep (f1CellStep [{ id := 1 }] (.cuActivate [1]))
    (.duService [1] .inService)).all (·.serves) := by decide

/-- After any event, an In-Service cell is an active one, provided this held
before. -/
theorem f1CellStep_service_active (cells : List F1Cell) (e : F1CellEvent)
    (h : ∀ c ∈ cells, c.service = .inService → c.state = .active) :
    ∀ c ∈ f1CellStep cells e, c.service = .inService → c.state = .active := by
  intro c hc hs
  cases e with
  | duDelete ids => exact h c (List.mem_filter.1 hc).1 hs
  | cuActivate ids =>
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    split at hs <;> split <;> simp_all
  | cuDeactivate ids =>
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    split at hs <;> split <;> simp_all
  | duService ids s =>
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    split at hs <;> split <;> simp_all

/-- Connectivity set-up the gNB-CU may initiate around F1 Setup. -/
@[req "REQ-38401-8.5-001" "REQ-38401-8.5-004"]
def cuConnectivitySetup (ngAlreadyUp : Bool) (neighbourGnb neighbourEnb : Bool) : List String :=
  (if ngAlreadyUp then ["gNBConfigurationUpdate"] else ["NGSetup"]) ++
  (if neighbourGnb then ["XnSetup"] else []) ++
  (if neighbourEnb then ["ENDCX2Setup"] else [])

/-! ## Antenna interface (10.5) -/

inductive AntennaControl where
  | iuant | otherStandard (name : String)
  deriving DecidableEq, Repr

/-- No standardised antenna interface technique is excluded. -/
@[req "REQ-38401-10.5-001"]
def antennaSupported (_ : AntennaControl) : Bool := true

end FiveGLean.TS38401
