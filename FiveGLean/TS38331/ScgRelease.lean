/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.CellGroup

/-!
# TS 38.331 clauses 5.3.5.4 and 5.3.5.10: SCG release and MR-DC release

The release of the secondary cell group reuses the RLC and BH RLC channel
releases of `CellGroup` on every bearer of the SCG, then removes the SCG
configuration, its application layer measurements and its conditional
reconfiguration entries. The MR-DC release wraps it with SRB3, SRB5 and the
SCG `measConfig`, `otherConfig`, timers, BAP and LTM configurations.
-/

namespace FiveGLean.TS38331.ScgRelease

open FiveGLean.Spec

/-- A conditional reconfiguration entry of the MCG `VarConditionalReconfig`. -/
structure CondEntry where
  id : Nat
  subsequentCond : Bool
  reconfigWithSync : Bool
  scgCondition : Bool := false
  deriving Repr, DecidableEq

/-- The SCG and the related MCG variables. -/
structure State where
  scg : CellGroup.Group := {}
  scgConfigured : Bool := true
  appLayerMeas : List Nat := []
  srb5Reports : Nat := 0
  scgCondEntries : List Nat := []
  mcgCondEntries : List CondEntry := []
  servingSecurityCellSetId : Option Nat := none
  /-- The timers of the SpCell that are running. -/
  t310 : Bool := false
  t312 : Bool := false
  t304 : Bool := false
  deriving Repr, DecidableEq

/-- Who triggered the release: E-UTRA ((NG)EN-DC) or NR (NR-DC). -/
inductive Trigger where
  | eutra
  | nr
  deriving Repr, DecidableEq

/-- Instructions of the release. -/
inductive Action where
  | resetScgMac
  | group (a : CellGroup.Action)
  | releaseScgConfiguration
  | forwardAppLayerRelease (id : Nat)
  | releaseAppLayer (id : Nat)
  | discardAppLayerReports (id : Nat)
  | notConfiguredForReports (id : Nat)
  | discardSrb5Reports
  | removeScgConditionals
  | cpcRemoval
  | stopT310
  | stopT312
  | stopT304
  deriving Repr, DecidableEq

/-- The SCG MAC reset and the release of every RLC and BH RLC bearer of the
SCG. -/
@[req "REQ-38331-5.3.5.4-002" "REQ-38331-5.3.5.4-003" "REQ-38331-5.3.5.4-004"]
def releaseBearers (s : State) : State × List Action :=
  let r1 := CellGroup.releaseRlcBearers (s.scg.bearers.map (·.lcid)) s.scg
  let r2 := CellGroup.releaseBhChannels r1.1.bhChannels r1.1
  ({ s with scg := r2.1 },
    (if s.scg.hasMac then [.resetScgMac] else []) ++ (r1.2 ++ r2.2).map .group)

/-- The application layer measurement configurations of the SCG. -/
@[req "REQ-38331-5.3.5.4-006" "REQ-38331-5.3.5.4-007" "REQ-38331-5.3.5.4-008"
  "REQ-38331-5.3.5.4-009"]
def appLayerActions (id : Nat) : List Action :=
  [.forwardAppLayerRelease id, .releaseAppLayer id, .discardAppLayerReports id,
    .notConfiguredForReports id]

/-- Release the SCG configuration with its reports and SCG conditional
entries. -/
@[req "REQ-38331-5.3.5.4-005" "REQ-38331-5.3.5.4-010" "REQ-38331-5.3.5.4-011"]
def releaseConfiguration (s : State) : State × List Action :=
  ({ s with scgConfigured := false, appLayerMeas := [], srb5Reports := 0, scgCondEntries := [],
            scg := { s.scg with hasMac := false } },
    [.releaseScgConfiguration] ++ s.appLayerMeas.flatMap appLayerActions ++
      [.discardSrb5Reports, .removeScgConditionals])

/-- The MCG conditional entries after an NR-DC release: entries without
`subsequentCondReconfig` whose reconfiguration has no reconfiguration with sync
are removed, the SCG execution condition of the subsequent ones is removed. -/
def nrCondCleanup (l : List CondEntry) : List CondEntry :=
  (l.filter (fun e => e.subsequentCond || e.reconfigWithSync)).map
    (fun e => if e.subsequentCond then { e with scgCondition := false } else e)

/-- The NR-DC case. -/
@[req "REQ-38331-5.3.5.4-012" "REQ-38331-5.3.5.4-013" "REQ-38331-5.3.5.4-014"]
def nrDcCleanup (s : State) : State :=
  { s with mcgCondEntries := nrCondCleanup s.mcgCondEntries, servingSecurityCellSetId := none }

/-- The EN-DC case: CPC removal and the timers of the SpCell. -/
@[req "REQ-38331-5.3.5.4-015" "REQ-38331-5.3.5.4-016" "REQ-38331-5.3.5.4-017"
  "REQ-38331-5.3.5.4-018"]
def enDcCleanup (s : State) : List Action :=
  .cpcRemoval :: (if s.t310 then [.stopT310] else []) ++ (if s.t312 then [.stopT312] else [])
    ++ (if s.t304 then [.stopT304] else [])

/-- SCG release (5.3.5.4). -/
def releaseScg (t : Trigger) (s : State) : State × List Action :=
  let r1 := releaseBearers s
  let r2 := releaseConfiguration r1.1
  match t with
  | .nr => (nrDcCleanup r2.1, r1.2 ++ r2.2)
  | .eutra => (r2.1, r1.2 ++ r2.2 ++ enDcCleanup s)

/-- After an SCG release no RLC bearer, BH channel, application layer
measurement or SCG conditional entry remains. -/
theorem releaseScg_empties (t : Trigger) (s : State) :
    (releaseScg t s).1.scg.bearers = [] ∧ (releaseScg t s).1.scg.bhChannels = [] ∧
    (releaseScg t s).1.appLayerMeas = [] ∧ (releaseScg t s).1.scgCondEntries = [] := by
  have hb : (releaseBearers s).1.scg.bearers = [] := by
    simp only [releaseBearers, CellGroup.releaseBhChannels, CellGroup.releaseRlcBearers,
      List.filter_eq_nil_iff]
    intro b hb
    simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have hc : (releaseBearers s).1.scg.bhChannels = [] := by
    simp only [releaseBearers, CellGroup.releaseBhChannels, List.filter_eq_nil_iff]
    intro c hc
    simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]
    exact hc
  cases t <;>
    exact ⟨by simpa [releaseScg, releaseConfiguration, nrDcCleanup] using hb,
      by simpa [releaseScg, releaseConfiguration, nrDcCleanup] using hc,
      by simp [releaseScg, releaseConfiguration, nrDcCleanup],
      by simp [releaseScg, releaseConfiguration, nrDcCleanup]⟩

/-! ## MR-DC release (5.3.5.10) -/

/-- Instructions of the MR-DC release. -/
inductive MrdcAction where
  | releaseSrb3
  | releaseSrb5
  | releaseScgMeasConfig
  | scg (a : Action)
  | releaseOtherConfigKeepingSuccessPscell
  | releaseOtherConfig
  | releaseSuccessPscellConfig
  | stopScgPreferenceTimers
  | releaseBapConfig
  | releaseBapEntity
  | releaseIabIpAddresses
  | releaseScgLtm
  | releaseEutraScg
  deriving Repr, DecidableEq

/-- The context of an MR-DC release. -/
structure MrdcCtx where
  trigger : Trigger
  srb3 : Bool
  srb5 : Bool
  /-- The UE is configured with an NR SCG (otherwise an E-UTRA SCG). -/
  nrScg : Bool
  releaseAndAdd : Bool
  /-- The release comes with `mrdc-ReleaseAndAdd` inside an MCG LTM candidate. -/
  withinLtmCandidate : Bool
  bapConfigured : Bool
  /-- A `bap-Config` remains for another cell group. -/
  otherBapConfig : Bool
  successPscellFromPcell : Bool
  /-- An `otherConfig` of the SCG is configured. -/
  scgOtherConfig : Bool := false
  /-- One of the preference timers of the SCG is running. -/
  preferenceTimers : Bool := false
  /-- `iab-IP-AddressConfigurationList` of the SCG is configured. -/
  scgIabAddresses : Bool := false
  deriving Repr, DecidableEq

/-- SRB3, SRB5 and the SCG measurement configuration. -/
@[req "REQ-38331-5.3.5.10-002" "REQ-38331-5.3.5.10-003" "REQ-38331-5.3.5.10-004"]
def mrdcBearers (c : MrdcCtx) : List MrdcAction :=
  (if c.srb3 then [.releaseSrb3] else []) ++ (if c.srb5 then [.releaseSrb5] else []) ++
    [.releaseScgMeasConfig]

/-- The `otherConfig` of the SCG: kept success PSCell configuration with
`mrdc-ReleaseAndAdd`, otherwise everything. -/
@[req "REQ-38331-5.3.5.10-006" "REQ-38331-5.3.5.10-007" "REQ-38331-5.3.5.10-008"]
def mrdcOtherConfig (c : MrdcCtx) : List MrdcAction :=
  if c.releaseAndAdd then [.releaseOtherConfigKeepingSuccessPscell]
  else (if c.scgOtherConfig then [.releaseOtherConfig] else []) ++
    (if c.successPscellFromPcell then [.releaseSuccessPscellConfig] else [])

/-- Timers, BAP and IAB addresses, and the LTM configuration of the SCG. -/
@[req "REQ-38331-5.3.5.10-009" "REQ-38331-5.3.5.10-010" "REQ-38331-5.3.5.10-011"
  "REQ-38331-5.3.5.10-012"]
def mrdcTimersAndBap (c : MrdcCtx) : List MrdcAction :=
  (if c.preferenceTimers then [.stopScgPreferenceTimers] else []) ++
  (if c.bapConfigured then [.releaseBapConfig] else []) ++
  (if c.otherBapConfig then [] else [.releaseBapEntity]) ++
  (if c.scgIabAddresses then [.releaseIabIpAddresses] else [])

/-- The LTM configuration of the SCG is released, except when the release is
part of an MCG LTM candidate configuration. -/
@[req "REQ-38331-5.3.5.10-013"]
def mrdcLtm (c : MrdcCtx) : List MrdcAction :=
  if c.withinLtmCandidate then [] else [.releaseScgLtm]

/-- MR-DC release (5.3.5.10): for an NR SCG, the SCG release of 5.3.5.4 and the
related configurations; for an E-UTRA SCG, its release. -/
@[req "REQ-38331-5.3.5.10-005" "REQ-38331-5.3.5.10-014"]
def mrdcRelease (c : MrdcCtx) (s : State) : State × List MrdcAction :=
  if c.nrScg then
    let r := releaseScg c.trigger s
    (r.1, mrdcBearers c ++ r.2.map .scg ++ mrdcOtherConfig c ++ mrdcTimersAndBap c ++ mrdcLtm c)
  else (s, mrdcBearers c ++ [.releaseEutraScg])

#guard (releaseScg .eutra { scg := { bearers := [⟨4, .drb 0, false⟩] } }).1.scg.bearers = []
#guard Action.stopT304 ∈ (releaseScg .eutra { t304 := true }).2
#guard Action.stopT304 ∉ (releaseScg .nr { t304 := true }).2

end FiveGLean.TS38331.ScgRelease
