/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.CellGroup
import FiveGLean.TS38331.ConnectionMisc
import FiveGLean.TS38331.KeyUpdate

/-!
# TS 38.331 clause 5.3.5.18.6: LTM cell switch execution

`execute` is the procedure: the target is selected, the current configuration
is cleared, the candidate is applied by clause 5.3.5.3 and the security, RLC and
PDCP actions follow at the end. Every other function here is one of its steps.
-/

namespace FiveGLean.TS38331.LtmSwitch

open FiveGLean.Spec FiveGLean.TS38331

inductive Group where
  | mcg
  | scg
  deriving Repr, DecidableEq

/-! ## Instructions -/

inductive Continue where
  | rohc
  | ehcDownlink
  | ehcUplink
  | udc
  deriving Repr, DecidableEq

inductive BearerStep where
  /-- The ciphering key of the master or secondary key. -/
  | cipheringKey (secondary : Bool)
  /-- The integrity key of the master or secondary key. -/
  | integrityKey (secondary : Bool)
  | indicate (what : Continue)
  | reestablishPdcp
  | dataRecovery
  deriving Repr, DecidableEq

inductive AtEnd where
  | reestablishRlc (lcid : Nat)
  | reestablishBhRlc (channel : Nat)
  | dataRecovery (drb : Nat)
  deriving Repr, DecidableEq

inductive Step where
  /-- Lower layers learn that the L3 event of the selected target is fulfilled. -/
  | informL3Event (candidate : Nat)
  | radio (a : CellGroup.Action)
  | taMeasurement (candidate : Nat) (configured : Bool)
  | apply (o : Reception.Out)
  | condition (a : Ltm.Action)
  | releaseBearers (drbs srbs logicalChannels : List Nat)
  | key (a : KeyUpdate.Action)
  | drb (id : Nat) (s : BearerStep)
  | srb (id : Nat) (s : BearerStep)
  | atEnd (a : AtEnd)
  | submitComplete

/-! ## Target selection -/

inductive Trigger where
  /-- Lower layers indicate an LTM cell switch to a candidate. -/
  | lowerLayers (id : Nat)
  /-- Execution conditions are fulfilled for `triggered`; `choice` is the one
  the UE takes when there are several, `byL3` says that an L3 event did it. -/
  | conditions (triggered : List Nat) (choice : Nat) (byL3 : Bool)
  /-- Cell selection while T311 was running (5.3.7.3). -/
  | cellSelection (id : Nat)
  deriving Repr, DecidableEq

/-- The selected cell: of several triggered candidates the UE takes any one. -/
@[req "REQ-38331-5.3.5.18.6-005" "REQ-38331-5.3.5.18.6-006"]
def selectCandidate : Trigger → Option Nat
  | .lowerLayers id => some id
  | .conditions triggered choice _ =>
    if 1 < triggered.length then triggered[choice % triggered.length]? else triggered.head?
  | .cellSelection id => some id

theorem selected_was_triggered (t : List Nat) (n c : Nat) (l3 : Bool)
    (h : selectCandidate (.conditions t n l3) = some c) : c ∈ t := by
  simp only [selectCandidate] at h
  split at h
  · exact List.mem_of_getElem? h
  · exact List.mem_of_mem_head? h

@[req "REQ-38331-5.3.5.18.6-007"]
def reportL3Event (t : Trigger) (selected : Nat) : List Step :=
  match t with
  | .conditions _ _ true => [.informL3Event selected]
  | _ => []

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

def keptRadio : Kind → Bool
  | .radioBearerConfig | .rlcBearer | .bhRlcChannel | .noResetOrTaId .mcg => true
  | _ => false

def keptIdentityAndSecurity : Kind → Bool
  | .noSecurityChange .mcg | .ltmConfig | .ltmConfigNrdc | .mcgCRnti | .masterSecurity => true
  | _ => false

def keptReporting (scgViaNrdc : Bool) : Kind → Bool
  | .loggedMeasurement | .successHo => true
  | .pcellCommon => scgViaNrdc
  | _ => false

def keptScgRadio : Kind → Bool
  | .radioBearerConfig | .rlcBearer | .bhRlcChannel | .noResetOrTaId .scg => true
  | _ => false

def keptScgSecurity : Kind → Bool
  | .noSecurityChange .scg | .ltmConfig | .secondarySecurity => true
  | _ => false

/-- A switch on the MCG, or on an SCG candidate of `ltm-ConfigNRDC`, clears what
did not come through the secondary node. -/
def clearsPrimary (g : Group) (viaNrdc : Bool) : Bool := g == .mcg || (g == .scg && viaNrdc)

/-- A switch on the SCG clears what came through the secondary node. -/
def survives (g : Group) (viaNrdc : Bool) (i : Item) : Bool :=
  (if clearsPrimary g viaNrdc && !i.viaSecondary then
      keptRadio i.kind || keptIdentityAndSecurity i.kind ||
        keptReporting (g == .scg && viaNrdc) i.kind
    else true)
  && (if g == .scg && i.viaSecondary then keptScgRadio i.kind || keptScgSecurity i.kind
    else true)

def clear (g : Group) (viaNrdc : Bool) (items : List Item) : List Item :=
  items.filter (survives g viaNrdc)

/-- The kept RLC entities of a cleared part reset `RETX_COUNT`. -/
def retxCountResets (g : Group) (viaNrdc : Bool) (items : List Item) : List Nat :=
  (items.filter fun i =>
    ((clearsPrimary g viaNrdc && !i.viaSecondary) || (g == .scg && i.viaSecondary)) &&
      (i.kind == .rlcBearer || i.kind == .bhRlcChannel)).map (·.id)

@[req "REQ-38331-5.3.5.18.6-008" "REQ-38331-5.3.5.18.6-011"]
theorem primary_clearing_keeps_bearers (g : Group) (v : Bool) (i : Item)
    (h : clearsPrimary g v = true) (hv : i.viaSecondary = false)
    (k : i.kind = .radioBearerConfig ∨ i.kind = .noResetOrTaId .mcg) : survives g v i = true := by
  rcases k with k | k <;> simp [survives, h, hv, k, keptRadio]

@[req "REQ-38331-5.3.5.18.6-009" "REQ-38331-5.3.5.18.6-010"]
theorem primary_clearing_keeps_rlc (g : Group) (v : Bool) (items : List Item) (i : Item)
    (hi : i ∈ items) (h : clearsPrimary g v = true) (hv : i.viaSecondary = false)
    (k : i.kind = .rlcBearer ∨ i.kind = .bhRlcChannel) :
    i ∈ clear g v items ∧ i.id ∈ retxCountResets g v items := by
  refine ⟨List.mem_filter.mpr ⟨hi, ?_⟩,
    List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩⟩
  · rcases k with k | k <;> simp [survives, h, hv, k, keptRadio]
  · rcases k with k | k <;> simp [h, hv, k]

@[req "REQ-38331-5.3.5.18.6-012" "REQ-38331-5.3.5.18.6-013" "REQ-38331-5.3.5.18.6-014"
  "REQ-38331-5.3.5.18.6-015"]
theorem primary_clearing_keeps_security (g : Group) (v : Bool) (i : Item)
    (h : clearsPrimary g v = true) (hv : i.viaSecondary = false)
    (k : i.kind = .noSecurityChange .mcg ∨ i.kind = .ltmConfig ∨ i.kind = .ltmConfigNrdc ∨
      i.kind = .mcgCRnti ∨ i.kind = .masterSecurity) : survives g v i = true := by
  rcases k with k | k | k | k | k <;> simp [survives, h, hv, k, keptIdentityAndSecurity]

@[req "REQ-38331-5.3.5.18.6-016" "REQ-38331-5.3.5.18.6-017" "REQ-38331-5.3.5.18.6-018"]
theorem primary_clearing_keeps_reporting (g : Group) (v : Bool) (i : Item)
    (h : clearsPrimary g v = true) (hv : i.viaSecondary = false)
    (k : i.kind = .loggedMeasurement ∨ i.kind = .successHo ∨
      (i.kind = .pcellCommon ∧ g = .scg ∧ v = true)) : survives g v i = true := by
  rcases k with k | k | ⟨k, rfl, rfl⟩ <;> simp [survives, hv, k, keptReporting, clearsPrimary]

@[req "REQ-38331-5.3.5.18.6-019" "REQ-38331-5.3.5.18.6-022"]
theorem scg_clearing_keeps_bearers (v : Bool) (i : Item) (hv : i.viaSecondary = true)
    (k : i.kind = .radioBearerConfig ∨ i.kind = .noResetOrTaId .scg) :
    survives .scg v i = true := by
  rcases k with k | k <;> simp [survives, hv, k, keptScgRadio]

@[req "REQ-38331-5.3.5.18.6-020" "REQ-38331-5.3.5.18.6-021"]
theorem scg_clearing_keeps_rlc (v : Bool) (items : List Item) (i : Item) (hi : i ∈ items)
    (hv : i.viaSecondary = true) (k : i.kind = .rlcBearer ∨ i.kind = .bhRlcChannel) :
    i ∈ clear .scg v items ∧ i.id ∈ retxCountResets .scg v items := by
  refine ⟨List.mem_filter.mpr ⟨hi, ?_⟩,
    List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩⟩
  · rcases k with k | k <;> simp [survives, hv, k, keptScgRadio]
  · rcases k with k | k <;> simp [hv, k]

@[req "REQ-38331-5.3.5.18.6-023" "REQ-38331-5.3.5.18.6-024" "REQ-38331-5.3.5.18.6-025"]
theorem scg_clearing_keeps_security (v : Bool) (i : Item) (hv : i.viaSecondary = true)
    (k : i.kind = .noSecurityChange .scg ∨ i.kind = .ltmConfig ∨ i.kind = .secondarySecurity) :
    survives .scg v i = true := by
  rcases k with k | k | k <;> simp [survives, hv, k, keptScgSecurity]

/-! ## Bearers of the switched key -/

/-- The default SRB configuration of clause 9.2.1; `none` stands for
`infinity`. -/
structure DefaultSrb where
  logicalChannelId : Nat
  priority : Nat
  snFieldLength : Nat := 12
  tPollRetransmitMs : Nat := 45
  pollPdu : Option Nat := none
  pollByte : Option Nat := none
  maxRetxThreshold : Nat := 8
  tReassemblyMs : Nat := 35
  tStatusProhibitMs : Nat := 0
  tReorderingMs : Option Nat := none
  prioritisedBitRate : Option Nat := none
  logicalChannelGroup : Nat := 0
  deriving Repr, DecidableEq

/-- The defaults of SRB1, SRB2 and SRB3. -/
def defaultSrb (id : Nat) : DefaultSrb :=
  { logicalChannelId := id, priority := if id = 2 then 3 else 1 }

structure Bearer where
  id : Nat
  secondaryKey : Bool := false
  /-- `keyToUse` of the candidate differs from the current one. -/
  keyChanged : Bool := false
  srb : Bool := false
  am : Bool := false
  ciphering : Bool := true
  integrity : Bool := false
  continued : List Continue := []
  /-- PDCP and SDAP entities with their state. -/
  pdcpState : Nat := 0
  otherFields : List Nat := []
  defaultConfig : Option DefaultSrb := none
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
      defaultConfig := if b.srb then some (defaultSrb b.id) else none }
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

/-- The candidate has another `ltm-NoSecurityChangeID` than the stored one. -/
def keysChange (stored candidate : Option Nat) : Bool := stored.isSome && candidate != stored

/-- The first `sk-Counter` of the list of the candidate's identity. -/
def selectSkCounter (candidate : Option Nat) (lists : List (Nat × List Nat)) : Option Nat :=
  candidate.bind fun id => (lists.find? (·.1 == id)).bind (·.2.head?)

structure SecurityResult where
  cellGroup : CellGroup.Step
  keys : List KeyUpdate.Action
  skLists : List (Nat × List Nat)

/-- A change of security identity releases every RLC bearer of the cell group
and updates the key: the master key, or the secondary key with the first
`sk-Counter` of the candidate's list, which is then removed. -/
@[req "REQ-38331-5.3.5.18.6-032" "REQ-38331-5.3.5.18.6-035"]
def securityChange (g : Group) (stored candidate : Option Nat) (lists : List (Nat × List Nat))
    (ncc : Nat) (cg : CellGroup.Group) : SecurityResult :=
  if keysChange stored candidate then
    let released := CellGroup.releaseRlcBearers (cg.bearers.map (·.lcid)) cg
    match g with
    | .mcg => ⟨released, KeyUpdate.ltmMasterUpdate ncc, lists⟩
    | .scg =>
      match selectSkCounter candidate lists with
      | some sk =>
        ⟨released, KeyUpdate.secondaryUpdate sk,
          lists.map fun e => if some e.1 = candidate then (e.1, e.2.tail) else e⟩
      | none => ⟨released, [], lists⟩
  else ⟨(cg, []), [], lists⟩

theorem same_identity_keeps_keys (g : Group) (i : Option Nat) (l : List (Nat × List Nat))
    (ncc : Nat) (cg : CellGroup.Group) : (securityChange g i i l ncc cg).keys = [] := by
  have : keysChange i i = false := by simp [keysChange]
  simp [securityChange, this]

/-- `keyToUse` of the candidate: the secondary key or the master key. -/
def keyToUse (b : Bearer) : Bool := b.secondaryKey != b.keyChanged

/-- A re-keyed DRB: new keys, the continuation indications, and PDCP
re-established. -/
def rekeyDrb (b : Bearer) : List BearerStep :=
  (if b.ciphering then [.cipheringKey (keyToUse b)] else []) ++
    (if b.integrity then [.integrityKey (keyToUse b)] else []) ++
    b.continued.map .indicate ++ [.reestablishPdcp]

/-- At the end, after a change of security identity: every DRB on the MCG, and
on the SCG those of the secondary key or whose key changes, are re-keyed; an SCG
switch recovers an AM DRB of the master key whose RLC was released. -/
@[req "REQ-38331-5.3.5.18.6-041" "REQ-38331-5.3.5.18.6-042"]
def drbAtEnd (g : Group) (stored candidate : Option Nat) (b : Bearer) (rlcTouched : Bool) :
    List BearerStep :=
  if !keysChange stored candidate then []
  else if g == .mcg || b.secondaryKey || b.keyChanged then rekeyDrb b
  else if rlcTouched && b.am then [.dataRecovery] else []

@[req "REQ-38331-5.3.5.18.6-002"]
theorem drb_ciphering (g : Group) (s c : Option Nat) (b : Bearer) (t : Bool)
    (k : keysChange s c = true) (h : (g == .mcg || b.secondaryKey || b.keyChanged) = true) :
    BearerStep.cipheringKey (keyToUse b) ∈ drbAtEnd g s c b t ↔ b.ciphering = true := by
  cases hc : b.ciphering <;> simp [drbAtEnd, k, h, rekeyDrb, hc]

@[req "REQ-38331-5.3.5.18.6-036"]
theorem drb_integrity (g : Group) (s c : Option Nat) (b : Bearer) (t : Bool)
    (k : keysChange s c = true) (h : (g == .mcg || b.secondaryKey || b.keyChanged) = true) :
    BearerStep.integrityKey (keyToUse b) ∈ drbAtEnd g s c b t ↔ b.integrity = true := by
  cases hc : b.integrity <;> simp [drbAtEnd, k, h, rekeyDrb, hc]

@[req "REQ-38331-5.3.5.18.6-037" "REQ-38331-5.3.5.18.6-038" "REQ-38331-5.3.5.18.6-039"
  "REQ-38331-5.3.5.18.6-040"]
theorem drb_continue (g : Group) (s c : Option Nat) (b : Bearer) (t : Bool) (w : Continue)
    (k : keysChange s c = true) (h : (g == .mcg || b.secondaryKey || b.keyChanged) = true) :
    BearerStep.indicate w ∈ drbAtEnd g s c b t ↔ w ∈ b.continued := by
  simp [drbAtEnd, k, h, rekeyDrb]

/-- At the end, after a change of security identity, every SRB on the MCG, and
on the SCG those of the secondary key, takes the new keys. -/
def srbAtEnd (g : Group) (stored candidate : Option Nat) (b : Bearer) : List BearerStep :=
  if keysChange stored candidate && (g == .mcg || b.secondaryKey) then
    [.integrityKey (keyToUse b), .cipheringKey (keyToUse b), .reestablishPdcp]
  else []

/-- The SRBs are done before the completion message is submitted, so the new keys
also protect it. -/
@[req "REQ-38331-5.3.5.18.6-003" "REQ-38331-5.3.5.18.6-004" "REQ-38331-5.3.5.18.6-043"]
def srbsAtEnd (g : Group) (stored candidate : Option Nat) (bearers : List Bearer) : List Step :=
  (bearers.filter (·.srb)).flatMap (fun b => (srbAtEnd g stored candidate b).map (.srb b.id))
    ++ [.submitComplete]

@[req "REQ-38331-5.3.5.18.6-044"]
def storeSecurityId (stored candidate : Option Nat) : Option Nat :=
  if keysChange stored candidate then candidate else stored

theorem no_change_after_store (s c : Option Nat) : keysChange (storeSecurityId s c) c = false := by
  unfold storeSecurityId
  split
  · simp [keysChange]
  · rename_i h
    simpa using h

/-! ## Reset of RLC without a key change -/

/-- RLC is re-established when neither a candidate nor a stored no-reset
identity exists, or the candidate has another one than stored. -/
def needsReset (candidate stored : Option Nat) : Bool :=
  (candidate.isNone && stored.isNone) || (candidate.isSome && candidate != stored)

/-- The `logicalChannelIdentity` and DRB of the RLC bearers that serve a DRB. -/
def drbChannels (cg : CellGroup.Group) : List (Nat × Nat) :=
  cg.bearers.filterMap fun b =>
    match b.served with
    | .drb d => some (b.lcid, d.val)
    | _ => none

/-- Without a security change and with a reset needed: the RLC of the DRB and BH
channels is re-established and the AM DRBs concerned recover their data. -/
@[req "REQ-38331-5.3.5.18.6-045" "REQ-38331-5.3.5.18.6-046" "REQ-38331-5.3.5.18.6-047"]
def resetAtEnd (stored candidate noResetCandidate noResetStored : Option Nat)
    (cg : CellGroup.Group) (bearers : List Bearer) : List AtEnd :=
  if !keysChange stored candidate && needsReset noResetCandidate noResetStored then
    (drbChannels cg).map (fun c => .reestablishRlc c.1)
      ++ cg.bhChannels.map .reestablishBhRlc
      ++ (bearers.filter fun b => !b.srb && b.am && (drbChannels cg).any (·.2 == b.id)).map
          (fun b => .dataRecovery b.id)
  else []

theorem same_no_reset_id_keeps_rlc (s c : Option Nat) (i : Nat) (cg : CellGroup.Group)
    (b : List Bearer) : resetAtEnd s c (some i) (some i) cg b = [] := by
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
current one for what is released. -/
@[req "REQ-38331-5.3.5.18.6-052"]
def currentConfig (complete : Bool) (current reference : List Item) : List Item :=
  if complete then current else reference

/-- The candidate applied by clause 5.3.5.3: the one lower layers indicate, or
the one of the selected cell. -/
@[req "REQ-38331-5.3.5.18.6-053" "REQ-38331-5.3.5.18.6-054"]
def applyCandidate (byLowerLayers : Bool) (indicated selected : Nat)
    (messages : Nat → Option Reception.Message) (c : Reception.Ctx) (d : Reception.Config) :
    Option (Reception.Config × List Reception.Out) :=
  (messages (if byLowerLayers then indicated else selected)).map fun m => Reception.receive c m d

/-- The radio bearers and logical channels of the selected candidate and of the
reference configuration. -/
structure Contents where
  drbs : List Nat := []
  srbs : List Nat := []
  logicalChannels : List Nat := []
  referenceDrbs : List Nat := []
  referenceSrbs : List Nat := []
  referenceChannels : List Nat := []
  deriving Repr, DecidableEq

/-- The radio bearers of the switched key and the logical channels of the group
that neither the candidate nor, when it is incomplete, the reference has. -/
@[req "REQ-38331-5.3.5.18.6-055" "REQ-38331-5.3.5.18.6-056"]
def released (g : Group) (current : List Bearer) (channels : List Nat) (complete : Bool)
    (c : Contents) : List Nat × List Nat × List Nat :=
  let drbs := c.drbs ++ (if complete then [] else c.referenceDrbs)
  let srbs := c.srbs ++ (if complete then [] else c.referenceSrbs)
  let lcs := c.logicalChannels ++ (if complete then [] else c.referenceChannels)
  let keyed := current.filter (usesKey g)
  ((keyed.filter fun b => !b.srb && !drbs.contains b.id).map (·.id),
    (keyed.filter fun b => b.srb && !srbs.contains b.id).map (·.id),
    channels.filter fun l => !lcs.contains l)

/-! ## The procedure -/

/-- What the switch works on, for the cell group being switched. -/
structure Ue where
  ltm : Ltm.State
  /-- The dedicated and common configurations. -/
  items : List Item := []
  radioBearers : List Bearer := []
  cellGroup : CellGroup.Group := {}
  config : Reception.Config := {}
  defaults : Option Defaults := none

structure Env where
  trigger : Trigger
  group : Group := .mcg
  /-- The candidate is configured by `ltm-ConfigNRDC`. -/
  viaNrdc : Bool := false
  /-- The NCC that lower layers give for a master key update. -/
  ncc : Nat := 0
  sib1Values : List (Nat × Nat) := []
  l1Defaults : List (Nat × Nat) := []
  referenceItems : List Item := []
  referenceMeas : Option Reception.MeasIe := none
  contents : Contents := {}
  /-- The radio bearers once the candidate is applied. -/
  configured : List Bearer := []
  /-- The `RRCReconfiguration` in `ltm-CandidateConfig`, per candidate. -/
  messages : Nat → Option Reception.Message
  ctx : Reception.Ctx

/-- Lower layers gave the target. -/
def byLowerLayers : Trigger → Bool
  | .lowerLayers _ => true
  | _ => false

def securityOf (e : Env) (u : Ue) (c : Ltm.Candidate) : SecurityResult :=
  securityChange e.group u.ltm.noSecurityChangeId c.noSecurityChangeId u.ltm.skLists e.ncc
    u.cellGroup

def taOf (u : Ue) (c : Ltm.Candidate) : Option Nat × List (Nat × Bool) :=
  updateTaId c.taId u.ltm.taId (u.ltm.candidates.map fun d => (d.id, d.taId))

/-- The LTM variables after the switch, before the execution conditions. -/
def variablesAfter (e : Env) (u : Ue) (c : Ltm.Candidate) : Ltm.State :=
  { u.ltm with
    noSecurityChangeId := storeSecurityId u.ltm.noSecurityChangeId c.noSecurityChangeId
    noResetId := storeNoResetId c.noResetId u.ltm.noResetId
    taId := (taOf u c).1
    skLists := (securityOf e u c).skLists }

/-- The configuration the candidate is applied to: an incomplete candidate first
takes the measurement configuration of the reference. -/
def baseConfig (e : Env) (u : Ue) (c : Ltm.Candidate) : Reception.Config :=
  match c.complete, e.referenceMeas with
  | false, some m => (Reception.measConfig e.ctx m u.config).1
  | _, _ => u.config

def beforeApplication (e : Env) (u : Ue) (selected : Nat) (c : Ltm.Candidate) : List Step :=
  reportL3Event e.trigger selected ++ (securityOf e u c).cellGroup.2.map .radio ++
    (taOf u c).2.map (fun t => .taMeasurement t.1 t.2)

def afterApplication (e : Env) (u : Ue) (c : Ltm.Candidate) : List Step :=
  let stored := u.ltm.noSecurityChangeId
  let new := c.noSecurityChangeId
  let r := released e.group u.radioBearers (u.cellGroup.bearers.map (·.lcid)) c.complete
    e.contents
  (Ltm.modifyExecutionConditions (.cellSwitch c) (variablesAfter e u c)).2.map .condition ++
    [.releaseBearers r.1 r.2.1 r.2.2] ++
    (securityOf e u c).keys.map .key ++
    (e.configured.filter fun b => !b.srb).flatMap (fun b =>
      (drbAtEnd e.group stored new b ((drbChannels u.cellGroup).any (·.2 == b.id))).map
        (.drb b.id)) ++
    (resetAtEnd stored new c.noResetId u.ltm.noResetId u.cellGroup e.configured).map .atEnd ++
    srbsAtEnd e.group stored new e.configured

/-- The LTM cell switch execution (5.3.5.18.6). -/
def execute (e : Env) (u : Ue) : Option (Ue × List Step) :=
  (selectCandidate e.trigger).bind fun selected =>
  (u.ltm.candidates.find? (·.id == selected)).bind fun c =>
  (applyCandidate (byLowerLayers e.trigger) selected selected e.messages e.ctx
    (baseConfig e u c)).map fun applied =>
  ({ ltm := (Ltm.modifyExecutionConditions (.cellSwitch c) (variablesAfter e u c)).1
     items := clear e.group e.viaNrdc (currentConfig c.complete u.items e.referenceItems)
     radioBearers := u.radioBearers.map (strip e.group)
     cellGroup := (securityOf e u c).cellGroup.1
     config := applied.1
     defaults := some (defaults e.group e.sib1Values e.l1Defaults) },
    beforeApplication e u selected c ++ applied.2.map .apply ++ afterApplication e u c)

/-- What a successful execution emits, around the application of the
candidate. -/
theorem execute_order (e : Env) (u u' : Ue) (o : List Step) (selected : Nat) (c : Ltm.Candidate)
    (h : execute e u = some (u', o)) (hs : selectCandidate e.trigger = some selected)
    (hc : u.ltm.candidates.find? (·.id == selected) = some c) :
    ∃ applied : List Reception.Out,
      o = beforeApplication e u selected c ++ applied.map .apply ++ afterApplication e u c := by
  simp only [execute, hs, hc, Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨a, _, ha⟩ := h
  exact ⟨a.2, (Prod.mk.inj ha).2.symm⟩

private theorem key_after (e : Env) (u : Ue) (c : Ltm.Candidate) (a : KeyUpdate.Action)
    (h : a ∈ (securityOf e u c).keys) : Step.key a ∈ afterApplication e u c := by
  simp only [afterApplication, List.mem_append, List.mem_map]
  exact .inl (.inl (.inl (.inr ⟨a, h, rfl⟩)))

/-- On the MCG the master key is updated at the end, after the candidate is
applied. -/
@[req "REQ-38331-5.3.5.18.6-033"]
theorem master_key_updated_after_application (e : Env) (u u' : Ue) (o : List Step)
    (selected : Nat) (c : Ltm.Candidate) (h : execute e u = some (u', o))
    (hs : selectCandidate e.trigger = some selected)
    (hc : u.ltm.candidates.find? (·.id == selected) = some c) (hg : e.group = .mcg)
    (hk : keysChange u.ltm.noSecurityChangeId c.noSecurityChangeId = true) :
    ∃ (pre post : List Step) (applied : List Reception.Out),
      o = pre ++ applied.map .apply ++ post ∧
      ∀ a ∈ KeyUpdate.ltmMasterUpdate e.ncc, Step.key a ∈ post := by
  obtain ⟨applied, ho⟩ := execute_order e u u' o selected c h hs hc
  refine ⟨_, _, applied, ho, fun a ha => key_after e u c a ?_⟩
  simpa [securityOf, securityChange, hk, hg] using ha

/-- On the SCG the secondary key is updated at the end, after the candidate is
applied, with the first `sk-Counter` of the candidate's security identity. -/
@[req "REQ-38331-5.3.5.18.6-034"]
theorem secondary_key_updated_after_application (e : Env) (u u' : Ue) (o : List Step)
    (selected sk : Nat) (c : Ltm.Candidate) (h : execute e u = some (u', o))
    (hs : selectCandidate e.trigger = some selected)
    (hc : u.ltm.candidates.find? (·.id == selected) = some c) (hg : e.group = .scg)
    (hk : keysChange u.ltm.noSecurityChangeId c.noSecurityChangeId = true)
    (hsk : selectSkCounter c.noSecurityChangeId u.ltm.skLists = some sk) :
    ∃ (pre post : List Step) (applied : List Reception.Out),
      o = pre ++ applied.map .apply ++ post ∧
      ∀ a ∈ KeyUpdate.secondaryUpdate sk, Step.key a ∈ post := by
  obtain ⟨applied, ho⟩ := execute_order e u u' o selected c h hs hc
  refine ⟨_, _, applied, ho, fun a ha => key_after e u c a ?_⟩
  simpa [securityOf, securityChange, hk, hg, hsk] using ha

/-- When the L3 events of all `measId`s of a candidate are fulfilled, the cell
switch is performed for it. -/
@[req "REQ-38331-5.3.5.18.8-004"]
def onL3Conditions (candidate : Nat) (e : Env) (u : Ue) : Option (Ue × List Step) :=
  (Ltm.evaluateCandidate candidate u.ltm).bind fun _ =>
    execute { e with trigger := .conditions [candidate] 0 true } u

/-! ## Examples -/

#guard (securityChange .scg (some 1) (some 2) [(2, [7, 8])] 0 {}).keys =
  KeyUpdate.secondaryUpdate 7
#guard (securityChange .scg (some 1) (some 2) [(2, [7, 8])] 0 {}).skLists = [(2, [8])]
#guard needsReset none none = true
#guard needsReset none (some 3) = false
#guard (updateTaId (some 3) none [(1, some 3), (2, none)]).2 = [(1, true), (2, false)]
#guard (released .mcg [{ id := 1 }, { id := 2, secondaryKey := true }, { id := 1, srb := true }]
  [] true {}) = ([1], [1], [])

end FiveGLean.TS38331.LtmSwitch
