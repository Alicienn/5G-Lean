/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.ConnectionMisc

/-!
# TS 38.331 clause 5.3.5.18.6: LTM cell switch execution

How the target is selected, what survives the clearing of the current
configuration, how bearers are re-keyed or reset, and how the candidate
configuration is applied.
-/

namespace FiveGLean.TS38331.LtmSwitch

open FiveGLean.Spec FiveGLean.TS38331

inductive Group where
  | mcg
  | scg
  deriving Repr, DecidableEq

/-! ## Target selection -/

/-- With several triggered candidates the UE may take any of them; this model
takes the first. -/
@[req "REQ-38331-5.3.5.18.6-005" "REQ-38331-5.3.5.18.6-006"]
def selectCandidate (triggered : List Nat) : Option Nat := triggered.head?

theorem selected_was_triggered (t : List Nat) (c : Nat) (h : selectCandidate t = some c) :
    c ∈ t := List.mem_of_mem_head? h

@[req "REQ-38331-5.3.5.18.6-007"]
def reportL3Event (triggeredByL3 : Bool) (selected : Nat) : Option Nat :=
  if triggeredByL3 then some selected else none

/-! ## Clearing the current configuration -/

inductive Kind where
  | radioBearerConfig
  | rlcBearer
  | bhRlcChannel
  /-- `VarLTM-ServingCellNoResetID` or `VarLTM-ServingCellUE-MeasuredTA-ID`
  for LTM on the given group. -/
  | noResetOrTaId (group : Group)
  /-- `VarLTM-ServingCellNoSecurityChange` for LTM on the given group. -/
  | noSecurityChange (group : Group)
  | ltmConfig
  | ltmConfigNrdc
  | mcgCRnti
  | masterSecurity
  | secondarySecurity
  | loggedMeasurement
  | successHo
  | pcellCommon
  | other
  deriving Repr, DecidableEq

structure Item where
  id : Nat
  kind : Kind
  /-- Received through `mrdc-SecondaryCellGroup` on SRB1, or through SRB3. -/
  viaSecondary : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.18.6-008" "REQ-38331-5.3.5.18.6-009" "REQ-38331-5.3.5.18.6-010"
  "REQ-38331-5.3.5.18.6-011"]
def keptRadio : Kind → Bool
  | .radioBearerConfig | .rlcBearer | .bhRlcChannel | .noResetOrTaId .mcg => true
  | _ => false

@[req "REQ-38331-5.3.5.18.6-012" "REQ-38331-5.3.5.18.6-013" "REQ-38331-5.3.5.18.6-014"
  "REQ-38331-5.3.5.18.6-015"]
def keptIdentityAndSecurity : Kind → Bool
  | .noSecurityChange .mcg | .ltmConfig | .ltmConfigNrdc | .mcgCRnti | .masterSecurity => true
  | _ => false

@[req "REQ-38331-5.3.5.18.6-016" "REQ-38331-5.3.5.18.6-017" "REQ-38331-5.3.5.18.6-018"]
def keptReporting (scgViaNrdc : Bool) : Kind → Bool
  | .loggedMeasurement | .successHo => true
  | .pcellCommon => scgViaNrdc
  | _ => false

@[req "REQ-38331-5.3.5.18.6-019" "REQ-38331-5.3.5.18.6-020" "REQ-38331-5.3.5.18.6-021"
  "REQ-38331-5.3.5.18.6-022"]
def keptScgRadio : Kind → Bool
  | .radioBearerConfig | .rlcBearer | .bhRlcChannel | .noResetOrTaId .scg => true
  | _ => false

@[req "REQ-38331-5.3.5.18.6-023" "REQ-38331-5.3.5.18.6-024" "REQ-38331-5.3.5.18.6-025"]
def keptScgSecurity : Kind → Bool
  | .noSecurityChange .scg | .ltmConfig | .secondarySecurity => true
  | _ => false

/-- A switch on the MCG, or on an SCG candidate of `ltm-ConfigNRDC`, clears what
did not come through the secondary node; a switch on the SCG clears what did. -/
def survives (g : Group) (viaNrdc : Bool) (i : Item) : Bool :=
  let scgViaNrdc := g == .scg && viaNrdc
  (if (g == .mcg || scgViaNrdc) && !i.viaSecondary then
      keptRadio i.kind || keptIdentityAndSecurity i.kind || keptReporting scgViaNrdc i.kind
    else true)
  && (if g == .scg && i.viaSecondary then keptScgRadio i.kind || keptScgSecurity i.kind
    else true)

def clear (g : Group) (viaNrdc : Bool) (items : List Item) : List Item :=
  items.filter (survives g viaNrdc)

/-- The kept RLC entities only reset `RETX_COUNT`. -/
@[req "REQ-38331-5.3.5.18.6-009" "REQ-38331-5.3.5.18.6-010" "REQ-38331-5.3.5.18.6-020"
  "REQ-38331-5.3.5.18.6-021"]
def retxCountResets (kept : List Item) : List Nat :=
  (kept.filter fun i => i.kind == .rlcBearer || i.kind == .bhRlcChannel).map (·.id)

/-- Radio bearer configurations survive every switch. -/
theorem bearers_always_kept (g : Group) (v : Bool) (i : Item)
    (h : i.kind = .radioBearerConfig) : survives g v i = true := by
  unfold survives
  cases g <;> cases v <;> cases hs : i.viaSecondary <;> simp [h, keptRadio, keptScgRadio]

/-! ## Bearers of the switched key -/

inductive Continue where
  | rohc
  | ehcDownlink
  | ehcUplink
  | udc
  deriving Repr, DecidableEq

structure Bearer where
  id : Nat
  secondaryKey : Bool := false
  /-- `keyToUse` of the candidate differs from the current one. -/
  keyChanged : Bool := false
  srb : Bool := false
  am : Bool := false
  /-- An RLC bearer of this DRB is re-established or released by the switch. -/
  rlcReestablished : Bool := false
  ciphering : Bool := true
  integrity : Bool := false
  continued : List Continue := []
  /-- PDCP and SDAP entities with their state. -/
  pdcpState : Nat := 0
  otherFields : List Nat := []
  defaultSrbConfig : Bool := false
  deriving Repr, DecidableEq

/-- The bearers using the key of the group being switched. -/
def usesKey (g : Group) (b : Bearer) : Bool :=
  match g with
  | .mcg => !b.secondaryKey
  | .scg => b.secondaryKey

/-- Before the candidate is applied, those bearers keep their PDCP and SDAP
entities, lose every other field than the identity, and SRBs take their default
configuration. -/
@[req "REQ-38331-5.3.5.18.6-026" "REQ-38331-5.3.5.18.6-027" "REQ-38331-5.3.5.18.6-028"]
def strip (g : Group) (b : Bearer) : Bearer :=
  if usesKey g b then
    { id := b.id, secondaryKey := b.secondaryKey, srb := b.srb, pdcpState := b.pdcpState,
      defaultSrbConfig := b.srb }
  else b

theorem stripping_keeps_identity_and_state (g : Group) (b : Bearer) :
    (strip g b).id = b.id ∧ (strip g b).pdcpState = b.pdcpState := by
  unfold strip
  split <;> exact ⟨rfl, rfl⟩

/-! ## The defaults before the candidate -/

/-- Timers and constants of clause 9.2.3, in milliseconds. -/
structure TimerDefaults where
  t310 : Nat
  n310 : Nat
  n311 : Nat
  /-- Only for the MCG. -/
  t311 : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.18.6-030"]
def timerDefaults (g : Group) : TimerDefaults :=
  { t310 := 1000, n310 := 1, n311 := 1, t311 := if g = .mcg then some 30000 else none }

structure Defaults where
  layerOne : List (Nat × Nat)
  timers : TimerDefaults
  mac : ConnMisc.DefaultMac
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.18.6-029" "REQ-38331-5.3.5.18.6-031"]
def defaults (g : Group) (sib1Values l1Defaults : List (Nat × Nat)) : Defaults :=
  { layerOne := ConnMisc.layerOneValues sib1Values l1Defaults, timers := timerDefaults g,
    mac := {} }

/-! ## Security change -/

structure Security where
  /-- The stored and the candidate `ltm-NoSecurityChangeID`. -/
  stored : Option Nat := none
  candidate : Option Nat := none
  skCounters : List Nat := []
  deriving Repr, DecidableEq

def keysChange (s : Security) : Bool := s.stored.isSome && s.candidate != s.stored

inductive Step where
  | releaseRlcBearers
  | updateMasterKey
  | updateSecondaryKey (skCounter : Nat)
  deriving Repr, DecidableEq

/-- A change of security identity releases the RLC bearers and updates the key
of the group; the SCG takes the first `sk-Counter`, which is then used up. -/
@[req "REQ-38331-5.3.5.18.6-032" "REQ-38331-5.3.5.18.6-033" "REQ-38331-5.3.5.18.6-034"
  "REQ-38331-5.3.5.18.6-035"]
def securityChange (g : Group) (s : Security) : List Step × Security :=
  if keysChange s then
    match g with
    | .mcg => ([.releaseRlcBearers, .updateMasterKey], s)
    | .scg =>
      match s.skCounters with
      | c :: rest =>
        ([.releaseRlcBearers, .updateSecondaryKey c], { s with skCounters := rest })
      | [] => ([.releaseRlcBearers], s)
  else ([], s)

theorem sk_counter_used_once (s : Security) (c : Nat) (rest : List Nat) (k : keysChange s = true)
    (h : s.skCounters = c :: rest) : (securityChange .scg s).2.skCounters = rest := by
  simp [securityChange, k, h]

theorem same_identity_keeps_keys (g : Group) (s : Security) (h : s.candidate = s.stored) :
    (securityChange g s).1 = [] := by
  have : keysChange s = false := by simp [keysChange, h]
  simp [securityChange, this]

inductive BearerStep where
  | cipheringKey
  | integrityKey
  | indicate (what : Continue)
  | reestablishPdcp
  | dataRecovery
  deriving Repr, DecidableEq

/-- The new ciphering key of a DRB, unless ciphering is disabled. -/
@[req "REQ-38331-5.3.5.18.6-002"]
def drbCiphering (b : Bearer) : List BearerStep := if b.ciphering then [.cipheringKey] else []

/-- The new integrity key of a DRB configured with integrity protection. -/
@[req "REQ-38331-5.3.5.18.6-036"]
def drbIntegrity (b : Bearer) : List BearerStep := if b.integrity then [.integrityKey] else []

/-- A re-keyed DRB: new keys, the continuation indications, and PDCP
re-established. -/
@[req "REQ-38331-5.3.5.18.6-037" "REQ-38331-5.3.5.18.6-038" "REQ-38331-5.3.5.18.6-039" "REQ-38331-5.3.5.18.6-040"]
def rekeyDrb (b : Bearer) : List BearerStep :=
  drbCiphering b ++ drbIntegrity b ++ b.continued.map .indicate ++ [.reestablishPdcp]

/-- After a change of security identity: every DRB on the MCG, and on the SCG
those of the secondary key or whose key changes, are re-keyed; an SCG switch
recovers an AM DRB of the master key whose RLC is re-established. -/
@[req "REQ-38331-5.3.5.18.6-041" "REQ-38331-5.3.5.18.6-042"]
def drbAtEnd (g : Group) (b : Bearer) : List BearerStep :=
  if g == .mcg || b.secondaryKey || b.keyChanged then rekeyDrb b
  else if b.rlcReestablished && b.am then [.dataRecovery] else []

/-- Every SRB on the MCG, and on the SCG those of the secondary key, take the
new keys before the completion message is sent. -/
@[req "REQ-38331-5.3.5.18.6-003" "REQ-38331-5.3.5.18.6-004" "REQ-38331-5.3.5.18.6-043"]
def srbAtEnd (g : Group) (b : Bearer) : List BearerStep :=
  if g == .mcg || b.secondaryKey then [.integrityKey, .cipheringKey, .reestablishPdcp] else []

theorem mcg_switch_rekeys_every_bearer (b : Bearer) :
    .reestablishPdcp ∈ drbAtEnd .mcg b ∧ .reestablishPdcp ∈ srbAtEnd .mcg b := by
  simp [drbAtEnd, srbAtEnd, rekeyDrb]

@[req "REQ-38331-5.3.5.18.6-044"]
def storeSecurityId (s : Security) : Security := { s with stored := s.candidate }

theorem no_change_after_store (s : Security) : keysChange (storeSecurityId s) = false := by
  simp [keysChange, storeSecurityId]

/-! ## Reset of RLC without a key change -/

/-- RLC is re-established when neither a candidate nor a stored no-reset
identity exists, or the candidate has another one than stored. -/
def needsReset (candidate stored : Option Nat) : Bool :=
  (candidate.isNone && stored.isNone) || (candidate.isSome && candidate != stored)

structure RlcChannel where
  lcid : Nat
  /-- The served DRB and whether it is an AM one, when it serves a DRB. -/
  drb : Option (Nat × Bool) := none
  deriving Repr, DecidableEq

inductive AtEnd where
  | reestablishRlc (lcid : Nat)
  | reestablishBhRlc (channel : Nat)
  | dataRecovery (drb : Nat)
  deriving Repr, DecidableEq

/-- Without a security change and with a reset needed: the RLC of the DRB and BH
channels is re-established and the AM DRBs concerned recover their data. -/
@[req "REQ-38331-5.3.5.18.6-045" "REQ-38331-5.3.5.18.6-046" "REQ-38331-5.3.5.18.6-047"]
def resetAtEnd (s : Security) (candidate stored : Option Nat) (channels : List RlcChannel)
    (bhChannels : List Nat) : List AtEnd :=
  if !keysChange s && needsReset candidate stored then
    (channels.filter (·.drb.isSome)).map (fun c => .reestablishRlc c.lcid)
      ++ bhChannels.map .reestablishBhRlc
      ++ ((channels.filterMap (·.drb)).filter (·.2)).map (fun d => .dataRecovery d.1)
  else []

theorem same_no_reset_id_keeps_rlc (s : Security) (i : Nat) (c : List RlcChannel)
    (b : List Nat) : resetAtEnd s (some i) (some i) c b = [] := by
  simp [resetAtEnd, needsReset]

/-- A candidate identity replaces the stored one. -/
@[req "REQ-38331-5.3.5.18.6-048"]
def storeNoResetId (candidate stored : Option Nat) : Option Nat :=
  candidate.or stored

theorem no_reset_needed_after_store (c : Nat) (s : Option Nat) :
    needsReset (some c) (storeNoResetId (some c) s) = false := by
  simp [needsReset, storeNoResetId]

/-! ## UE-measured timing advance and applying the candidate -/

/-- A new `ltm-UE-MeasuredTA-ID` is stored, and the lower layers learn for every
candidate whether it has UE-based TA measurements. -/
@[req "REQ-38331-5.3.5.18.6-049" "REQ-38331-5.3.5.18.6-050" "REQ-38331-5.3.5.18.6-051"]
def updateTaId (received stored : Option Nat) (candidates : List (Nat × Option Nat)) :
    Option Nat × List (Nat × Bool) :=
  match received with
  | some v =>
    if some v == stored then (stored, [])
    else (some v, candidates.map fun (c, id) => (c, id == some v))
  | none => (stored, [])

/-- Without `ltm-ConfigComplete` the reference configuration counts as the
current one. -/
@[req "REQ-38331-5.3.5.18.6-052"]
def currentConfig {α : Type} (complete : Bool) (current reference : α) : α :=
  if complete then current else reference

/-- The candidate applied by clause 5.3.5.3: the one lower layers indicate, or
the one of the selected cell. -/
@[req "REQ-38331-5.3.5.18.6-053" "REQ-38331-5.3.5.18.6-054"]
def applyCandidate (byLowerLayers : Bool) (indicated selected : Nat)
    (messages : Nat → Option Reception.Message) (c : Reception.Ctx) (d : Reception.Config) :
    Option (Reception.Config × List Reception.Out) :=
  (messages (if byLowerLayers then indicated else selected)).map fun m => Reception.receive c m d

structure Candidate where
  complete : Bool := false
  drbs : List Nat := []
  logicalChannels : List Nat := []
  /-- What the reference configuration has. -/
  referenceDrbs : List Nat := []
  referenceChannels : List Nat := []
  deriving Repr, DecidableEq

/-- The bearers of the switched key and the logical channels of the group that
neither the candidate nor, when it is incomplete, the reference has. -/
@[req "REQ-38331-5.3.5.18.6-055" "REQ-38331-5.3.5.18.6-056"]
def released (g : Group) (current : List Bearer) (channels : List Nat) (c : Candidate) :
    List Nat × List Nat :=
  let drbs := c.drbs ++ (if c.complete then [] else c.referenceDrbs)
  let lcs := c.logicalChannels ++ (if c.complete then [] else c.referenceChannels)
  (((current.filter fun b => !b.srb && usesKey g b).filter fun b => !drbs.contains b.id).map
      (·.id),
    channels.filter fun l => !lcs.contains l)

theorem released_not_in_candidate (g : Group) (cur : List Bearer) (l : List Nat)
    (c : Candidate) : ∀ i ∈ (released g cur l c).1, i ∉ c.drbs := by
  intro i hi
  simp only [released, List.mem_map, List.mem_filter] at hi
  obtain ⟨b, ⟨_, hb⟩, rfl⟩ := hi
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem, List.mem_append,
    decide_eq_false_iff_not, not_or] at hb
  exact hb.1

/-! ## Examples -/

#guard (securityChange .scg { stored := some 1, candidate := some 2, skCounters := [7, 8] }).1 =
  [.releaseRlcBearers, .updateSecondaryKey 7]
#guard needsReset none none = true
#guard needsReset none (some 3) = false
#guard (updateTaId (some 3) none [(1, some 3), (2, none)]).2 = [(1, true), (2, false)]
#guard (released .mcg [{ id := 1 }, { id := 2, secondaryKey := true }] [] {}).1 = [1]

end FiveGLean.TS38331.LtmSwitch
