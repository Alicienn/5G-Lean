/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.13.8: subsequent CPAC execution

When the UE executes a subsequent conditional PSCell change it keeps the bearers
and most entities, releases the rest of the dedicated configuration, renews the
secondary key with the next `sk-Counter` value of the list of the selected
security cell set, and reconfigures the DRBs and the SN terminated SRBs. What
differs between an entry stored in the MCG and in the SCG variable is what is
kept.
-/

namespace FiveGLean.TS38331.SubsequentCpac

open FiveGLean.Spec

/-- The variable that stores the selected candidate configuration. -/
inductive Stored where
  | mcg
  | scg
  deriving Repr, DecidableEq

/-- What the UE keeps and releases when the execution starts. -/
inductive Item where
  | rlcPdcpSdap
  | pdcpSdap
  | bearerFields
  | dedicatedConfig
  | mcgCrnti
  | masterAndSecondarySecurity
  | secondarySecurity
  | logicalChannelIds
  | bhLogicalChannelIds
  | conditionalVariables
  | loggedMeasurementConfig
  | successPscellConfig
  | scgDedicatedConfig
  | commonExceptPcell
  | scgCommonConfig
  deriving Repr, DecidableEq

/-- Instructions of the execution. -/
inductive Action where
  | keep (i : Item)
  | release (i : Item)
  | releaseBearerFields
  | defaultMacBothGroups
  | defaultTimersBothGroups
  | defaultL1BothGroups
  | defaultMacScg
  | defaultT310Scg
  | defaultL1Scg
  | selectSkCounter (value : Nat)
  | keyUpdate
  | storeServingSet (id : Nat)
  | dataRecovery (drb : Nat)
  | reestablishRlc (drb : Nat)
  | reestablishPdcp (drb : Nat)
  | setCiphering (drb : Nat)
  | setIntegrity (drb : Nat)
  | continueRohc (drb : Nat)
  | continueEhcDl (drb : Nat)
  | continueEhcUl (drb : Nat)
  | continueUdc (drb : Nat)
  | reestablishSrbRlc (srb : Nat)
  | setSrbKeys (srb : Nat)
  | reestablishSrbPdcp (srb : Nat)
  | discardSrbSdus (srb : Nat)
  | useReferenceConfiguration (stored : Stored)
  | applyStoredReconfiguration
  | releaseBearerNotInCandidate (drb : Nat)
  deriving Repr, DecidableEq

/-- MCG variable: every entity of the bearers is kept, the other dedicated
configuration released except the listed items. -/
@[req "REQ-38331-5.3.5.13.8-001" "REQ-38331-5.3.5.13.8-002" "REQ-38331-5.3.5.13.8-003"
  "REQ-38331-5.3.5.13.8-004"]
def mcgBearers : List Action :=
  [.keep .rlcPdcpSdap, .releaseBearerFields, .release .dedicatedConfig, .keep .mcgCrnti]

/-- The items of the dedicated configuration that survive the release. -/
@[req "REQ-38331-5.3.5.13.8-005" "REQ-38331-5.3.5.13.8-006" "REQ-38331-5.3.5.13.8-007"
  "REQ-38331-5.3.5.13.8-008"]
def mcgKeptItems : List Action :=
  [.keep .masterAndSecondarySecurity, .keep .logicalChannelIds, .keep .bhLogicalChannelIds,
    .keep .conditionalVariables]

/-- The remaining common configuration and the default values of both cell
groups. -/
@[req "REQ-38331-5.3.5.13.8-009" "REQ-38331-5.3.5.13.8-010" "REQ-38331-5.3.5.13.8-011"
  "REQ-38331-5.3.5.13.8-012"]
def mcgCommonAndDefaults : List Action :=
  [.keep .loggedMeasurementConfig, .keep .successPscellConfig, .release .commonExceptPcell,
    .defaultMacBothGroups]

/-- Default values of timers and L1 parameters of both groups. -/
@[req "REQ-38331-5.3.5.13.8-013" "REQ-38331-5.3.5.13.8-014"]
def mcgTimers : List Action := [.defaultTimersBothGroups, .defaultL1BothGroups]

/-- SCG variable: the PDCP and SDAP entities are kept and only the SCG
configuration is released. -/
@[req "REQ-38331-5.3.5.13.8-015" "REQ-38331-5.3.5.13.8-016" "REQ-38331-5.3.5.13.8-017"
  "REQ-38331-5.3.5.13.8-018"]
def scgBearers : List Action :=
  [.keep .pdcpSdap, .releaseBearerFields, .release .scgDedicatedConfig, .keep .secondarySecurity,
    .keep .conditionalVariables]

/-- The SCG common configuration and default values. -/
@[req "REQ-38331-5.3.5.13.8-019" "REQ-38331-5.3.5.13.8-020" "REQ-38331-5.3.5.13.8-021"
  "REQ-38331-5.3.5.13.8-022"]
def scgCommonAndDefaults : List Action :=
  [.keep .successPscellConfig, .release .scgCommonConfig, .defaultMacScg, .defaultT310Scg]

/-- The SCG L1 parameters take their default values. -/
@[req "REQ-38331-5.3.5.13.8-023"]
def scgL1 : List Action := [.defaultL1Scg]

/-- The configuration release of the execution. -/
def releasePhase : Stored → List Action
  | .mcg => mcgBearers ++ mcgKeptItems ++ mcgCommonAndDefaults ++ mcgTimers
  | .scg => scgBearers ++ scgCommonAndDefaults ++ scgL1

/-! ## The secondary key -/

/-- The `sk-Counter` state: the lists per security cell set and the serving
set. -/
structure SkState where
  lists : List (Nat × List Nat) := []
  serving : Option Nat := none
  deriving Repr, DecidableEq

/-- Take the first `sk-Counter` value of the set's list, remove it from the list
and record the set as the serving one. -/
@[req "REQ-38331-5.3.5.13.8-024" "REQ-38331-5.3.5.13.8-025" "REQ-38331-5.3.5.13.8-026"
  "REQ-38331-5.3.5.13.8-027"]
def useSkCounter (set v : Nat) (s : SkState) : SkState × List Action :=
  ({ lists := s.lists.map (fun c => if c.1 = set then (c.1, c.2.filter (· ≠ v)) else c),
     serving := some set },
    [.selectSkCounter v, .keyUpdate, .storeServingSet set])

/-- A change of security cell set selects its first counter; no change selects
none. -/
def skStep (set : Option Nat) (s : SkState) : SkState × List Action :=
  match set with
  | none => (s, [])
  | some set =>
    if s.serving = some set then (s, [])
    else
      match (s.lists.find? (fun c => c.1 = set)).bind (·.2.head?) with
      | some v => useSkCounter set v s
      | none => (s, [])

/-- A selected `sk-Counter` value is no longer in the list of its set, so it is
never selected again. -/
theorem sk_value_consumed (set v : Nat) (s : SkState) :
    ∀ c ∈ (useSkCounter set v s).1.lists, c.1 = set → v ∉ c.2 := by
  intro c hc h
  simp only [useSkCounter, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  by_cases hd : d.1 = set
  · simp [hd, List.mem_filter]
  · simp [hd] at h

/-- Staying in the serving cell set does not update the key. -/
theorem same_set_no_key_update (set : Nat) (s : SkState) (h : s.serving = some set) :
    skStep (some set) s = (s, []) := by
  simp [skStep, h]

/-! ## Bearers after the execution -/

/-- A DRB of the selected candidate that is part of the current configuration. -/
structure Drb where
  id : Nat
  am : Bool
  /-- `keyToUse` changes, or a new `sk-Counter` was selected for a DRB of the
  secondary key. -/
  keyChanged : Bool
  cipheringDisabled : Bool := false
  integrity : Bool := false
  rohc : Bool := false
  ehcDl : Bool := false
  ehcUl : Bool := false
  udc : Bool := false
  scgRlc : Bool := false
  rlcReestablished : Bool := false
  rlcReleased : Bool := false
  deriving Repr, DecidableEq

/-- MCG variable: data recovery for AM DRBs and re-establishment of the RLC
entity. -/
@[req "REQ-38331-5.3.5.13.8-028" "REQ-38331-5.3.5.13.8-029" "REQ-38331-5.3.5.13.8-030"]
def mcgDrb (d : Drb) : List Action :=
  (if d.am then [.dataRecovery d.id] else []) ++ [.reestablishRlc d.id]

/-- SCG variable, key change: new security and PDCP re-establishment. -/
@[req "REQ-38331-5.3.5.13.8-031" "REQ-38331-5.3.5.13.8-032" "REQ-38331-5.3.5.13.8-033"]
def rekeyDrb (d : Drb) : List Action :=
  (if d.cipheringDisabled then [] else [.setCiphering d.id]) ++
  (if d.integrity then [.setIntegrity d.id] else [])

/-- The continuation indications and the re-establishments of a rekeyed DRB. -/
@[req "REQ-38331-5.3.5.13.8-034" "REQ-38331-5.3.5.13.8-035" "REQ-38331-5.3.5.13.8-036"
  "REQ-38331-5.3.5.13.8-037"]
def rekeyIndications (d : Drb) : List Action :=
  (if d.rohc then [.continueRohc d.id] else []) ++ (if d.ehcDl then [.continueEhcDl d.id] else []) ++
  (if d.ehcUl then [.continueEhcUl d.id] else []) ++ (if d.udc then [.continueUdc d.id] else [])

/-- A DRB whose key does not change keeps its PDCP configuration and only
recovers data after an RLC change. -/
@[req "REQ-38331-5.3.5.13.8-038" "REQ-38331-5.3.5.13.8-039" "REQ-38331-5.3.5.13.8-040"
  "REQ-38331-5.3.5.13.8-041"]
def scgDrb (d : Drb) : List Action :=
  if d.keyChanged then
    rekeyDrb d ++ rekeyIndications d ++ [.reestablishRlc d.id, .reestablishPdcp d.id]
  else
    (if d.scgRlc then [.reestablishRlc d.id] else []) ++
    (if ((d.scgRlc || d.rlcReestablished) || d.rlcReleased) && d.am then [.dataRecovery d.id]
     else [])

/-- A DRB whose key is unchanged is never re-keyed and its PDCP entity is not
re-established. -/
theorem unchanged_key_keeps_pdcp (d : Drb) (h : d.keyChanged = false) :
    Action.reestablishPdcp d.id ∉ scgDrb d ∧ Action.setCiphering d.id ∉ scgDrb d := by
  cases hs : d.scgRlc <;> cases hr : d.rlcReestablished <;> cases hl : d.rlcReleased <;>
    cases ha : d.am <;> simp [scgDrb, h, hs, hr, hl, ha]

/-- SRB3 and SRB5: rekey and re-establish PDCP with a new counter, otherwise
discard; the RLC entity is re-established in both cases. -/
@[req "REQ-38331-5.3.5.13.8-042" "REQ-38331-5.3.5.13.8-043" "REQ-38331-5.3.5.13.8-044"
  "REQ-38331-5.3.5.13.8-045"]
def snSrb (newCounter : Bool) (srb : Nat) : List Action :=
  (if newCounter then [.setSrbKeys srb, .reestablishSrbPdcp srb] else [.discardSrbSdus srb]) ++
    [.reestablishSrbRlc srb]

/-- Without a new counter the SRB discards its SDUs. -/
@[req "REQ-38331-5.3.5.13.8-046" "REQ-38331-5.3.5.13.8-047"]
def snSrbNoCounter (srb : Nat) : List Action := [.discardSrbSdus srb, .reestablishSrbRlc srb]

theorem snSrb_without_counter (srb : Nat) : snSrb false srb = snSrbNoCounter srb := rfl

/-- A candidate without `scpac-ConfigComplete` is a delta on the reference
configuration of its variable. -/
@[req "REQ-38331-5.3.5.13.8-048" "REQ-38331-5.3.5.13.8-049"]
def baseConfiguration (complete : Bool) (st : Stored) : List Action :=
  if complete then [] else [.useReferenceConfiguration st]

/-- The inputs of an execution. -/
structure Candidate where
  stored : Stored
  securitySet : Option Nat := none
  drbs : List Drb := []
  snSrbs : List Nat := []
  complete : Bool := true
  /-- Current DRBs that the candidate (or the reference) does not contain. -/
  dropped : List Nat := []
  deriving Repr, DecidableEq

/-- The execution of a subsequent CPAC candidate (5.3.5.13.8). -/
def execute (c : Candidate) (s : SkState) : SkState × List Action :=
  let k := skStep c.securitySet s
  let newCounter := !k.2.isEmpty
  (k.1,
    releasePhase c.stored ++ k.2 ++
    c.drbs.flatMap (fun d => match c.stored with | .mcg => mcgDrb d | .scg => scgDrb d) ++
    c.snSrbs.flatMap (snSrb newCounter) ++
    baseConfiguration c.complete c.stored ++ [.applyStoredReconfiguration] ++
    c.dropped.map .releaseBearerNotInCandidate)

#guard (execute { stored := .scg, securitySet := some 2 } { lists := [(2, [7, 8])] }).1 =
  { lists := [(2, [8])], serving := some 2 }
#guard Action.selectSkCounter 7 ∈
  (execute { stored := .scg, securitySet := some 2 } { lists := [(2, [7, 8])] }).2

end FiveGLean.TS38331.SubsequentCpac
