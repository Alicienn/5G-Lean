/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.LtmSwitch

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

open FiveGLean.Spec FiveGLean.TS38331

/-- The variable that stores the selected candidate configuration. -/
inductive Stored where
  | mcg
  | scg
  deriving Repr, DecidableEq

/-! ## The configuration that survives -/

inductive Kind where
  | mcgCRnti
  | masterSecurity
  | secondarySecurity
  | rlcBearer
  | bhRlcChannel
  | varConditionalReconfig
  | varServingSecurityCellSet
  | loggedMeasurement
  | successPscell
  | pcellCommon
  | other
  deriving Repr, DecidableEq

structure Item where
  id : Nat
  kind : Kind
  /-- A common radio configuration, else a dedicated one. -/
  common : Bool := false
  /-- Associated with the SCG. -/
  scg : Bool := false
  deriving Repr, DecidableEq

/-- For an MCG entry: the MCG C-RNTI and the security configurations of the
master and secondary keys are kept. -/
@[req "REQ-38331-5.3.5.13.8-004" "REQ-38331-5.3.5.13.8-005"]
def keptIdentityAndSecurity (st : Stored) (k : Kind) : Bool :=
  decide (st = .mcg) && (match k with
    | .mcgCRnti | .masterSecurity | .secondarySecurity => true
    | _ => false)

/-- For an MCG entry: the RLC bearers and BH RLC channels with their entities,
and the two conditional reconfiguration variables are kept. -/
@[req "REQ-38331-5.3.5.13.8-006" "REQ-38331-5.3.5.13.8-007" "REQ-38331-5.3.5.13.8-008"]
def keptChannelsAndVariables (st : Stored) (k : Kind) : Bool :=
  decide (st = .mcg) && (match k with
    | .rlcBearer | .bhRlcChannel | .varConditionalReconfig | .varServingSecurityCellSet => true
    | _ => false)

/-- For an MCG entry: the logged measurement and successful PSCell change
configurations are kept. -/
@[req "REQ-38331-5.3.5.13.8-009" "REQ-38331-5.3.5.13.8-010"]
def keptReporting (st : Stored) (k : Kind) : Bool :=
  decide (st = .mcg) && (match k with
    | .loggedMeasurement | .successPscell => true
    | _ => false)

/-- For an SCG entry: the secondary key configurations,
`VarConditionalReconfig` and `successPSCell-Config` are kept. -/
@[req "REQ-38331-5.3.5.13.8-017" "REQ-38331-5.3.5.13.8-018" "REQ-38331-5.3.5.13.8-019"]
def keptForScg (st : Stored) (k : Kind) : Bool :=
  decide (st = .scg) && (match k with
    | .secondarySecurity | .varConditionalReconfig | .successPscell => true
    | _ => false)

/-- An MCG entry releases all but the listed items, keeping of the common
configuration the PCell's `ServingCellConfigCommon`; an SCG entry releases only
what is associated with the SCG, all of its common configuration included. -/
@[req "REQ-38331-5.3.5.13.8-011" "REQ-38331-5.3.5.13.8-020"]
def survives (st : Stored) (i : Item) : Bool :=
  match st with
  | .mcg =>
    if i.common then i.kind == .pcellCommon
    else keptIdentityAndSecurity st i.kind || keptChannelsAndVariables st i.kind
      || keptReporting st i.kind
  | .scg => !i.scg || (!i.common && keptForScg st i.kind)

theorem scg_entry_leaves_the_mcg (i : Item) (h : i.scg = false) : survives .scg i = true := by
  simp [survives, h]

structure Bearer where
  id : Nat
  securityConfig : Nat := 0
  rlc : Option Nat := none
  pdcp : Nat := 0
  sdap : Nat := 0
  otherFields : List Nat := []
  deriving Repr, DecidableEq

/-- Each bearer keeps its entities (the RLC one only for an MCG entry) and, of
its configuration, the identity and `securityConfig`. -/
@[req "REQ-38331-5.3.5.13.8-002" "REQ-38331-5.3.5.13.8-003" "REQ-38331-5.3.5.13.8-015"
  "REQ-38331-5.3.5.13.8-016"]
def strip (st : Stored) (b : Bearer) : Bearer :=
  { id := b.id, securityConfig := b.securityConfig, pdcp := b.pdcp, sdap := b.sdap,
    rlc := match st with | .mcg => b.rlc | .scg => none }

/-- The cell groups that take default MAC, timer and L1 values. -/
structure Defaults where
  mac : List LtmSwitch.Group
  timers : List LtmSwitch.TimerDefaults
  layerOne : List LtmSwitch.Group
  deriving Repr, DecidableEq

/-- For an MCG entry: default MAC and layer 1 values for both cell groups,
default T310, N310, N311 for both, and T311 only for the MCG. -/
@[req "REQ-38331-5.3.5.13.8-012" "REQ-38331-5.3.5.13.8-013" "REQ-38331-5.3.5.13.8-014"]
def mcgDefaults (st : Stored) : Defaults :=
  if st = .mcg then
    { mac := [.mcg, .scg], timers := [LtmSwitch.timerDefaults .mcg, LtmSwitch.timerDefaults .scg],
      layerOne := [.mcg, .scg] }
  else { mac := [], timers := [], layerOne := [] }

/-- For an SCG entry: the defaults of the SCG only. -/
@[req "REQ-38331-5.3.5.13.8-021" "REQ-38331-5.3.5.13.8-022" "REQ-38331-5.3.5.13.8-023"]
def scgDefaults (st : Stored) : Defaults :=
  if st = .scg then
    { mac := [.scg], timers := [LtmSwitch.timerDefaults .scg], layerOne := [.scg] }
  else { mac := [], timers := [], layerOne := [] }

/-! ## The secondary key -/

/-- The `sk-Counter` state: the lists per security cell set and the serving
set. -/
structure SkState where
  lists : List (Nat × List Nat) := []
  serving : Option Nat := none
  deriving Repr, DecidableEq

inductive Action where
  | selectSkCounter (value : Nat)
  | keyUpdate
  | storeServingSet (id : Nat)
  | dataRecovery (drb : Nat)
  | reestablishRlc (drb : Nat)
  | reestablishPdcp (drb : Nat)
  | setCiphering (drb : Nat)
  | setIntegrity (drb : Nat)
  | indicate (drb : Nat) (what : LtmSwitch.Continue)
  | setSrbKeys (srb : Nat)
  | reestablishSrbPdcp (srb : Nat)
  | discardSrbSdus (srb : Nat)
  | reestablishSrbRlc (srb : Nat)
  | useReferenceConfiguration (stored : Stored)
  | applyStoredReconfiguration
  | releaseBearerNotInCandidate (drb : Nat)
  deriving Repr, DecidableEq

/-- Take the first `sk-Counter` value of the set's list, remove it from the list
and record the set as the serving one. -/
def useSkCounter (set v : Nat) (s : SkState) : SkState × List Action :=
  ({ lists := s.lists.map (fun c => if c.1 = set then (c.1, c.2.filter (· ≠ v)) else c),
     serving := some set },
    [.selectSkCounter v, .keyUpdate, .storeServingSet set])

/-- When the entry has a `securityCellSetId` other than the serving one, the
first counter of its list is selected, the key is updated, the value is removed
and the set becomes the serving one. -/
@[req "REQ-38331-5.3.5.13.8-024" "REQ-38331-5.3.5.13.8-025" "REQ-38331-5.3.5.13.8-026"
  "REQ-38331-5.3.5.13.8-027"]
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
  intro c hc hs
  simp only [useSkCounter, List.mem_map] at hc
  obtain ⟨d, _, hd⟩ := hc
  split at hd
  · subst hd
    simp
  · next h => exact absurd (hd ▸ hs) h

/-- Staying in the serving cell set does not update the key. -/
theorem same_set_no_key_update (set : Nat) (s : SkState) (h : s.serving = some set) :
    skStep (some set) s = (s, []) := by
  simp [skStep, h]

/-! ## Bearers after the execution -/

/-- A DRB of the selected candidate that is part of the current configuration. -/
structure Drb where
  id : Nat
  am : Bool
  /-- `keyToUse` differs from the current one. -/
  keyToUseChanged : Bool := false
  secondaryKey : Bool := false
  cipheringDisabled : Bool := false
  integrity : Bool := false
  continued : List LtmSwitch.Continue := []
  scgRlc : Bool := false
  rlcReestablished : Bool := false
  rlcReleased : Bool := false
  deriving Repr, DecidableEq

/-- An SCG entry: data recovery for AM DRBs and re-establishment of the RLC
entity. -/
@[req "REQ-38331-5.3.5.13.8-029" "REQ-38331-5.3.5.13.8-030"]
def scgEntryDrb (st : Stored) (d : Drb) : List Action :=
  if st = .scg then
    (if d.am then [.dataRecovery d.id] else []) ++ [.reestablishRlc d.id]
  else []

def newKey (newCounter : Bool) (d : Drb) : Bool :=
  d.keyToUseChanged || (d.secondaryKey && newCounter)

/-- A DRB of an MCG entry with a new key takes the ciphering and integrity
protection of the key named by `keyToUse`. -/
@[req "REQ-38331-5.3.5.13.8-032" "REQ-38331-5.3.5.13.8-033"]
def rekeyDrb (st : Stored) (newCounter : Bool) (d : Drb) : List Action :=
  if st = .mcg && newKey newCounter d then
    (if d.cipheringDisabled then [] else [.setCiphering d.id]) ++
    (if d.integrity then [.setIntegrity d.id] else [])
  else []

/-- The same DRB indicates its configured header compression continuations. -/
@[req "REQ-38331-5.3.5.13.8-034" "REQ-38331-5.3.5.13.8-035" "REQ-38331-5.3.5.13.8-036"
  "REQ-38331-5.3.5.13.8-037"]
def rekeyIndications (st : Stored) (newCounter : Bool) (d : Drb) : List Action :=
  if st = .mcg && newKey newCounter d then d.continued.map (.indicate d.id) else []

/-- An MCG entry: a DRB with a new key is reconfigured and re-established;
otherwise only its SCG RLC is re-established and an AM DRB recovers data after
an RLC change. -/
@[req "REQ-38331-5.3.5.13.8-038" "REQ-38331-5.3.5.13.8-039" "REQ-38331-5.3.5.13.8-040"
  "REQ-38331-5.3.5.13.8-041"]
def mcgEntryDrb (st : Stored) (newCounter : Bool) (d : Drb) : List Action :=
  if st ≠ .mcg then []
  else if newKey newCounter d then
    rekeyDrb st newCounter d ++ rekeyIndications st newCounter d
      ++ [.reestablishRlc d.id, .reestablishPdcp d.id]
  else
    (if d.scgRlc then [.reestablishRlc d.id] else []) ++
    (if ((d.scgRlc || d.rlcReestablished) || d.rlcReleased) && d.am then [.dataRecovery d.id]
     else [])

/-- A DRB whose key is unchanged is not re-keyed and its PDCP entity is not
re-established. -/
theorem unchanged_key_keeps_pdcp (st : Stored) (n : Bool) (d : Drb) (h : newKey n d = false) :
    Action.reestablishPdcp d.id ∉ mcgEntryDrb st n d
      ∧ Action.setCiphering d.id ∉ mcgEntryDrb st n d := by
  cases st <;> constructor <;> simp [mcgEntryDrb, h]

/-- The SRBs concerned are SRB3 and SRB5 of an MCG entry. -/
@[req "REQ-38331-5.3.5.13.8-042"]
def snSrbs (st : Stored) (srbs : List Nat) : List Nat :=
  if st = .mcg then srbs.filter fun i => i == 3 || i == 5 else []

/-- With a new counter the SRB takes the keys of the secondary key and its PDCP
entity is re-established. -/
@[req "REQ-38331-5.3.5.13.8-043" "REQ-38331-5.3.5.13.8-044" "REQ-38331-5.3.5.13.8-045"]
def snSrbRekey (newCounter : Bool) (srb : Nat) : List Action :=
  if newCounter then [.setSrbKeys srb, .reestablishSrbPdcp srb] else []

/-- With a new counter the SRB is re-keyed, else it discards its SDUs; its RLC
entity is re-established in both cases. -/
@[req "REQ-38331-5.3.5.13.8-046" "REQ-38331-5.3.5.13.8-047"]
def snSrb (newCounter : Bool) (srb : Nat) : List Action :=
  (if newCounter then snSrbRekey newCounter srb else [.discardSrbSdus srb])
    ++ [.reestablishSrbRlc srb]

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
  srbs : List Nat := []
  complete : Bool := true
  /-- Current DRBs that the candidate (or the reference) does not contain. -/
  dropped : List Nat := []
  deriving Repr, DecidableEq

/-- The key update, the bearer actions for the variable of the entry, and the
application of the stored reconfiguration. -/
def execute (c : Candidate) (s : SkState) : SkState × List Action :=
  let k := skStep c.securitySet s
  let newCounter := !k.2.isEmpty
  (k.1,
    k.2 ++
    c.drbs.flatMap (scgEntryDrb c.stored) ++ c.drbs.flatMap (mcgEntryDrb c.stored newCounter) ++
    (snSrbs c.stored c.srbs).flatMap (snSrb newCounter) ++
    baseConfiguration c.complete c.stored ++ [.applyStoredReconfiguration] ++
    c.dropped.map .releaseBearerNotInCandidate)

#guard (execute { stored := .scg, securitySet := some 2 } { lists := [(2, [7, 8])] }).1 =
  { lists := [(2, [8])], serving := some 2 }
#guard Action.selectSkCounter 7 ∈
  (execute { stored := .scg, securitySet := some 2 } { lists := [(2, [7, 8])] }).2
#guard Action.reestablishSrbPdcp 3 ∈
  (execute { stored := .mcg, securitySet := some 2, srbs := [1, 3] } { lists := [(2, [7])] }).2

end FiveGLean.TS38331.SubsequentCpac
