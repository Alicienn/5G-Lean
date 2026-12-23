/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.18.6: LTM cell switch execution

How the target is selected, what survives the clearing of the current
configuration, how bearers are re-keyed or reset, and how the candidate
configuration is applied.
-/

namespace FiveGLean.TS38331.LtmSwitch

open FiveGLean.Spec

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

inductive Kept where
  | radioBearerConfig
  | rlcChannels
  | bapChannels
  | noResetAndTaIds
  | noSecurityChange
  | ltmConfig
  | cRnti
  | asSecurity
  | loggedMeasurement
  | successHo
  | pcellCommon
  deriving Repr, DecidableEq

/-- Kept when the switch clears the whole dedicated configuration (on the MCG,
or on an SCG candidate of `ltm-ConfigNRDC`). -/
@[req "REQ-38331-5.3.5.18.6-008" "REQ-38331-5.3.5.18.6-009" "REQ-38331-5.3.5.18.6-010"
  "REQ-38331-5.3.5.18.6-011"]
def keptRadio : List Kept :=
  [.radioBearerConfig, .rlcChannels, .bapChannels, .noResetAndTaIds]

@[req "REQ-38331-5.3.5.18.6-012" "REQ-38331-5.3.5.18.6-013" "REQ-38331-5.3.5.18.6-014"
  "REQ-38331-5.3.5.18.6-015"]
def keptIdentityAndSecurity : List Kept :=
  [.noSecurityChange, .ltmConfig, .cRnti, .asSecurity]

@[req "REQ-38331-5.3.5.18.6-016" "REQ-38331-5.3.5.18.6-017" "REQ-38331-5.3.5.18.6-018"]
def keptReporting (scgViaNrdc : Bool) : List Kept :=
  [.loggedMeasurement, .successHo] ++ if scgViaNrdc then [.pcellCommon] else []

/-- Kept by an SCG switch that only clears the SCG configuration. -/
@[req "REQ-38331-5.3.5.18.6-019" "REQ-38331-5.3.5.18.6-020" "REQ-38331-5.3.5.18.6-021"
  "REQ-38331-5.3.5.18.6-022"]
def keptScgRadio : List Kept :=
  [.radioBearerConfig, .rlcChannels, .bapChannels, .noResetAndTaIds]

@[req "REQ-38331-5.3.5.18.6-023" "REQ-38331-5.3.5.18.6-024" "REQ-38331-5.3.5.18.6-025"]
def keptScgSecurity : List Kept := [.noSecurityChange, .ltmConfig, .asSecurity]

def kept (g : Group) (viaNrdc : Bool) : List Kept :=
  if g = .mcg ∨ viaNrdc = true then
    keptRadio ++ keptIdentityAndSecurity ++ keptReporting (g = .scg && viaNrdc)
  else keptScgRadio ++ keptScgSecurity

/-- The bearer and channel configuration always survives a switch. -/
theorem bearers_always_kept (g : Group) (v : Bool) : .radioBearerConfig ∈ kept g v := by
  cases g <;> cases v <;> decide

theorem pcell_common_kept_only_for_nrdc_scg (g : Group) (v : Bool) :
    .pcellCommon ∈ kept g v ↔ g = .scg ∧ v = true := by
  cases g <;> cases v <;> decide

/-! ## Bearers of the switched key -/

structure Bearer where
  id : Nat
  secondaryKey : Bool := false
  keyChanged : Bool := false
  srb : Bool := false
  am : Bool := false
  rlcReset : Bool := false
  ciphering : Bool := true
  integrity : Bool := false
  continued : List String := []
  deriving Repr, DecidableEq

/-- The bearers using the key of the group being switched. -/
def usesKey (g : Group) (b : Bearer) : Bool :=
  match g with
  | .mcg => !b.secondaryKey
  | .scg => b.secondaryKey

/-- Before the candidate is applied, those bearers keep PDCP and SDAP but lose
every other field than the identity, and SRBs take their default
configuration. -/
@[req "REQ-38331-5.3.5.18.6-026" "REQ-38331-5.3.5.18.6-027" "REQ-38331-5.3.5.18.6-028"]
def strip (g : Group) (b : Bearer) : Bearer × Bool :=
  if usesKey g b then ({ id := b.id, secondaryKey := b.secondaryKey, srb := b.srb }, b.srb)
  else (b, false)

theorem stripping_keeps_identity (g : Group) (b : Bearer) : (strip g b).1.id = b.id := by
  unfold strip
  split <;> rfl

@[req "REQ-38331-5.3.5.18.6-029" "REQ-38331-5.3.5.18.6-030" "REQ-38331-5.3.5.18.6-031"]
def defaults : List String :=
  ["default L1 parameters not given by SIB1", "default T310, T311, N310 and N311",
    "default MAC cell group configuration"]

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
of the group; the SCG takes the next `sk-Counter`, which is then used up. -/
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
  simp [securityChange, keysChange, h]

inductive BearerStep where
  | cipheringKey
  | integrityKey
  | indicate (what : String)
  | reestablishPdcp
  | dataRecovery
  deriving Repr, DecidableEq

/-- A DRB of the switched key is re-keyed and its PDCP re-established. -/
@[req "REQ-38331-5.3.5.18.6-036" "REQ-38331-5.3.5.18.6-037" "REQ-38331-5.3.5.18.6-038"
  "REQ-38331-5.3.5.18.6-039"]
def rekeyDrb (b : Bearer) : List BearerStep :=
  (if b.ciphering then [.cipheringKey] else [])
    ++ (if b.integrity then [.integrityKey] else [])
    ++ b.continued.map .indicate ++ [.reestablishPdcp]

@[req "REQ-38331-5.3.5.18.6-040" "REQ-38331-5.3.5.18.6-041" "REQ-38331-5.3.5.18.6-042"]
def drbAtEnd (g : Group) (b : Bearer) : List BearerStep :=
  if usesKey g b || (g == .scg && b.keyChanged) then rekeyDrb b
  else if g == .scg && b.am && b.rlcReset then [.dataRecovery] else []

/-- An SRB of the switched key is protected with the new keys before the
completion message is sent. -/
@[req "REQ-38331-5.3.5.18.6-043"]
def srbAtEnd (g : Group) (b : Bearer) : List BearerStep :=
  if usesKey g b then [.integrityKey, .cipheringKey, .reestablishPdcp] else []

theorem mcg_switch_leaves_secondary_bearers (b : Bearer) (h : b.secondaryKey = true) :
    drbAtEnd .mcg b = [] := by
  simp [drbAtEnd, usesKey, h]

@[req "REQ-38331-5.3.5.18.6-044"]
def storeSecurityId (s : Security) : Security := { s with stored := s.candidate }

theorem no_change_after_store (s : Security) : keysChange (storeSecurityId s) = false := by
  simp [keysChange, storeSecurityId]

/-! ## Reset of RLC without a key change -/

/-- RLC is re-established unless the candidate has the same no-reset identity as
the current one. -/
def needsReset (candidate stored : Option Nat) : Bool :=
  (candidate.isNone && stored.isNone) || candidate != stored

@[req "REQ-38331-5.3.5.18.6-045" "REQ-38331-5.3.5.18.6-046" "REQ-38331-5.3.5.18.6-047"]
def resetAtEnd (candidate stored : Option Nat) (drbChannels bapChannels : List Nat)
    (amDrbs : List Nat) : List (String × Nat) :=
  if needsReset candidate stored then
    drbChannels.map (("re-establish RLC", ·)) ++ bapChannels.map (("re-establish BH RLC", ·))
      ++ amDrbs.map (("PDCP data recovery", ·))
  else []

theorem same_no_reset_id_keeps_rlc (i : Nat) (d b a : List Nat) :
    resetAtEnd (some i) (some i) d b a = [] := by
  simp [resetAtEnd, needsReset]

@[req "REQ-38331-5.3.5.18.6-048"]
def storeNoResetId (candidate stored : Option Nat) : Option Nat :=
  if candidate != stored then candidate else stored

theorem stored_no_reset_id (c s : Option Nat) : storeNoResetId c s = c := by
  unfold storeNoResetId
  split
  · rfl
  · rename_i h
    simp at h
    exact h.symm

/-! ## UE-measured timing advance and applying the candidate -/

@[req "REQ-38331-5.3.5.18.6-049" "REQ-38331-5.3.5.18.6-050" "REQ-38331-5.3.5.18.6-051"]
def taConfigured (target : Nat) (candidates : List (Nat × Option Nat)) : List (Nat × Bool) :=
  candidates.map fun (c, id) => (c, id == some target)

structure Candidate where
  id : Nat
  complete : Bool := false
  referenceMeasConfig : Bool := false
  drbs : List Nat := []
  deriving Repr, DecidableEq

/-- Without a complete candidate the reference configuration is the current one,
including its measurement configuration. -/
@[req "REQ-38331-5.3.5.18.6-052"]
def useReference (c : Candidate) : List String :=
  if c.complete then []
  else "reference configuration as current"
    :: (if c.referenceMeasConfig then ["measurement configuration (5.5.2)"] else [])

@[req "REQ-38331-5.3.5.18.6-053" "REQ-38331-5.3.5.18.6-054"]
def apply_ (byLowerLayers : Bool) (indicated selected : Nat) : Nat :=
  if byLowerLayers then indicated else selected

/-- Bearers of the switched key that the candidate does not have are
released. -/
@[req "REQ-38331-5.3.5.18.6-055" "REQ-38331-5.3.5.18.6-056"]
def released (g : Group) (current : List Bearer) (c : Candidate) : List Nat :=
  ((current.filter (usesKey g)).filter fun b => !c.drbs.contains b.id).map (·.id)

theorem released_not_in_candidate (g : Group) (cur : List Bearer) (c : Candidate) :
    ∀ i ∈ released g cur c, i ∉ c.drbs := by
  intro i h
  simp only [released, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨b, ⟨_, k⟩, rfl⟩ := h
  exact k

/-! ## Examples -/

#guard (securityChange .scg { stored := some 1, candidate := some 2, skCounters := [7, 8] }).1 =
  [.releaseRlcBearers, .updateSecondaryKey 7]
#guard needsReset none none = true
#guard taConfigured 3 [(1, some 3), (2, none)] = [(1, true), (2, false)]
#guard released .mcg [{ id := 1 }, { id := 2, secondaryKey := true }] { id := 4 } = [1]

end FiveGLean.TS38331.LtmSwitch
