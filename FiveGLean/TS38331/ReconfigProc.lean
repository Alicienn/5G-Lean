/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.3: reception of `RRCReconfiguration`

The order in which the UE applies the parts of an `RRCReconfiguration`, as a
list of calls to the sub-procedures of clause 5.3.5 and of other clauses, ending
with the submission of the completion message. The sub-procedures are modelled in
their own modules (`CellGroup`, `KeyUpdate`, `RadioBearer`, `ScgRelease`,
`OtherConfig`, `Bap`); here their order matters: the security keys are renewed
before the radio bearers that use them are configured, and a full configuration
precedes every other part.
-/

namespace FiveGLean.TS38331.ReconfigProc

open FiveGLean.Spec

/-- `mrdc-SecondaryCellGroupConfig`. -/
inductive Mrdc where
  | release
  | setupNr (releaseAndAdd : Bool)
  | setupEutra (releaseAndAdd : Bool)
  deriving Repr, DecidableEq

/-- The content of an `RRCReconfiguration` and the context that the procedure
reads. -/
structure Message where
  /-- Applied by conditional reconfiguration execution upon cell selection while
  T311 was running. -/
  condExecAfterSelection : Bool := false
  dapsSourceRelease : Bool := false
  /-- LCIDs of the DAPS bearers and SRB identities, for the DAPS release. -/
  dapsBearers : List Nat := []
  srbs : List Nat := []
  /-- T348 is running and the configuration stays within the restriction the UE
  indicated. -/
  t348WithinRestriction : Bool := false
  /-- Received through another RAT (handover to NR). -/
  interRat : Bool := false
  fullConfig : Bool := false
  connected5gc : Bool := false
  masterCellGroup : Bool := false
  masterKeyUpdate : Bool := false
  skCounter : Bool := false
  /-- Applied by an LTM cell switch that updates the master key. -/
  ltmKeyUpdate : Bool := false
  /-- Applied by an LTM cell switch execution at all. -/
  ltmExecution : Bool := false
  secondaryCellGroup : Bool := false
  mrdc : Option Mrdc := none
  radioBearerConfig : Bool := false
  radioBearerConfig2 : Bool := false
  deriving Repr, DecidableEq

/-- One call of the reception procedure. -/
inductive Call where
  | removeConditionalEntries
  | resetSourceMac
  | releaseDapsRlc (lcid : Nat)
  | releaseDapsPdcp (lcid : Nat)
  | releaseSourceSrbPdcp (srb : Nat)
  | releaseSourceSrbRlc (srb : Nat)
  | releaseSourcePhysical
  | discardSourceKeys
  | stopT348
  | reuseSourceSdapPdcp
  | fullConfiguration
  | masterCellGroupConfig
  | masterKeyUpdate
  | skCounterUpdate
  | secondaryCellGroupConfig
  | mrdcRelease
  | reconfigureNrScg
  | reconfigureEutraScg
  | radioBearer (second : Bool)
  | sendComplete
  deriving Repr, DecidableEq

/-- Conditional reconfiguration executed during re-establishment: drop the
stored conditional entries (except the subsequent ones). -/
@[req "REQ-38331-5.3.5.3-002"]
def conditionalCleanup (m : Message) : List Call :=
  if m.condExecAfterSelection then [.removeConditionalEntries] else []

/-- `daps-SourceRelease`: release the source cell group. -/
@[req "REQ-38331-5.3.5.3-003" "REQ-38331-5.3.5.3-004" "REQ-38331-5.3.5.3-005"]
def dapsReleaseBearers (m : Message) : List Call :=
  .resetSourceMac :: m.dapsBearers.flatMap (fun l => [.releaseDapsRlc l, .releaseDapsPdcp l])

/-- The source SRBs, physical channels and keys are released too. -/
@[req "REQ-38331-5.3.5.3-006" "REQ-38331-5.3.5.3-007" "REQ-38331-5.3.5.3-008"
  "REQ-38331-5.3.5.3-009"]
def dapsReleaseRest (m : Message) : List Call :=
  m.srbs.flatMap (fun s => [.releaseSourceSrbPdcp s, .releaseSourceSrbRlc s]) ++
    [.releaseSourcePhysical, .discardSourceKeys]

/-- Start of the procedure: conditional entries, DAPS source release, T348, and
the source RAT configuration or the full configuration. -/
@[req "REQ-38331-5.3.5.3-010" "REQ-38331-5.3.5.3-011" "REQ-38331-5.3.5.3-012"
  "REQ-38331-5.3.5.3-001"]
def preamble (m : Message) : List Call :=
  conditionalCleanup m ++
  (if m.dapsSourceRelease then dapsReleaseBearers m ++ dapsReleaseRest m else []) ++
  (if m.t348WithinRestriction then [.stopT348] else []) ++
  (if m.interRat then
     if !m.fullConfig && m.connected5gc then [.reuseSourceSdapPdcp] else []
   else if m.fullConfig then [.fullConfiguration] else [])

/-- The cell group and security parts, in this order: the MCG cell group, then
the master key, the secondary key and the SCG cell group. -/
@[req "REQ-38331-5.3.5.3-013" "REQ-38331-5.3.5.3-014" "REQ-38331-5.3.5.3-015"
  "REQ-38331-5.3.5.3-016"]
def cellGroupAndKeys (m : Message) : List Call :=
  (if m.masterCellGroup then [.masterCellGroupConfig] else []) ++
  (if m.masterKeyUpdate then [.masterKeyUpdate] else []) ++
  (if m.skCounter && (m.ltmKeyUpdate || !m.ltmExecution) then [.skCounterUpdate] else [])

/-- The SCG part: the SCG cell group and the MR-DC secondary cell group. -/
@[req "REQ-38331-5.3.5.3-017" "REQ-38331-5.3.5.3-018" "REQ-38331-5.3.5.3-019"
  "REQ-38331-5.3.5.3-020"]
def secondaryPart (m : Message) : List Call :=
  (if m.secondaryCellGroup then [.secondaryCellGroupConfig] else []) ++
  (match m.mrdc with
   | some (.setupNr r) => (if r then [.mrdcRelease] else []) ++ [.reconfigureNrScg]
   | some (.setupEutra r) => (if r then [.mrdcRelease] else []) ++ [.reconfigureEutraScg]
   | some .release => [.mrdcRelease]
   | none => [])

/-- The radio bearer configurations, then the completion message. -/
@[req "REQ-38331-5.3.5.3-021"]
def bearerPart (m : Message) : List Call :=
  (if m.radioBearerConfig then [.radioBearer false] else []) ++
  (if m.radioBearerConfig2 then [.radioBearer true] else []) ++ [.sendComplete]

/-- The reception procedure (5.3.5.3) for the parts above. -/
def receive (m : Message) : List Call :=
  preamble m ++ cellGroupAndKeys m ++ secondaryPart m ++ bearerPart m

/-! ## Order -/

private theorem radioBearer_not_mem_early (m : Message) (b : Bool) :
    Call.radioBearer b ∉ preamble m ++ cellGroupAndKeys m ++ secondaryPart m := by
  unfold preamble cellGroupAndKeys secondaryPart conditionalCleanup dapsReleaseBearers
    dapsReleaseRest
  simp only [List.mem_append, not_or]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (repeat' split) <;> simp [List.mem_flatMap]

/-- The radio bearers are configured after the key updates: every radio bearer
call is in the part that follows the cell group and security parts. -/
theorem bearers_after_keys (m : Message) (b : Bool) (h : Call.radioBearer b ∈ receive m) :
    Call.radioBearer b ∈ bearerPart m ∧
    Call.masterKeyUpdate ∉ bearerPart m ∧ Call.skCounterUpdate ∉ bearerPart m := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [receive, List.mem_append] at h
    have := radioBearer_not_mem_early m b
    simp only [List.mem_append, not_or] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    rcases h with ((h | h) | h) | h
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · exact h
  · cases h1 : m.radioBearerConfig <;> cases h2 : m.radioBearerConfig2 <;>
      simp [bearerPart, h1, h2]
  · cases h1 : m.radioBearerConfig <;> cases h2 : m.radioBearerConfig2 <;>
      simp [bearerPart, h1, h2]

/-- The completion message is the last call. -/
theorem complete_is_last (m : Message) : (receive m).getLast? = some .sendComplete := by
  simp only [receive, bearerPart, ← List.append_assoc, List.getLast?_concat]

/-- Splitting a concatenation at an element that the first list does not hold
splits the second one. -/
private theorem split_second {x : Call} {l r a c : List Call} (h : l ++ r = a ++ x :: c)
    (hx : x ∉ l) : ∃ a', r = a' ++ x :: c := by
  rcases List.append_eq_append_iff.mp h with ⟨a', _, k⟩ | ⟨l', k1, k2⟩
  · exact ⟨a', k⟩
  · cases l' with
    | nil => exact ⟨[], k2.symm⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at k2
      refine absurd ?_ hx
      rw [k1, k2.1]
      exact List.mem_append_right _ List.mem_cons_self

/-- No security key is renewed once a radio bearer has been configured. -/
theorem no_key_update_after_bearer (m : Message) (b : Bool) (a c : List Call)
    (h : receive m = a ++ .radioBearer b :: c) :
    Call.masterKeyUpdate ∉ c ∧ Call.skCounterUpdate ∉ c := by
  obtain ⟨a', k⟩ := split_second h (radioBearer_not_mem_early m b)
  have hc : ∀ x ∈ c, x ∈ bearerPart m := fun x hx => by
    rw [k]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have hb := bearers_after_keys m b (by
    unfold receive
    rw [k]
    simp)
  exact ⟨fun x => hb.2.1 (hc _ x), fun x => hb.2.2 (hc _ x)⟩

/-- The completion message is submitted exactly once. -/
theorem complete_once (m : Message) : (receive m).count .sendComplete = 1 := by
  have early : Call.sendComplete ∉ preamble m ++ cellGroupAndKeys m ++ secondaryPart m := by
    unfold preamble cellGroupAndKeys secondaryPart conditionalCleanup dapsReleaseBearers
      dapsReleaseRest
    simp only [List.mem_append, not_or]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (repeat' split) <;> simp [List.mem_flatMap]
  rw [receive, List.count_append, List.count_eq_zero.mpr early]
  cases h1 : m.radioBearerConfig <;> cases h2 : m.radioBearerConfig2 <;>
    simp [bearerPart, h1, h2]

/-- A full configuration comes before the cell group, the key and the radio
bearer parts. -/
theorem full_configuration_first (m : Message) (a c : List Call)
    (h : receive m = a ++ .fullConfiguration :: c) :
    Call.masterCellGroupConfig ∉ a ∧ Call.masterKeyUpdate ∉ a ∧ ∀ b, Call.radioBearer b ∉ a := by
  have late : Call.fullConfiguration ∉ cellGroupAndKeys m ++ secondaryPart m ++ bearerPart m := by
    unfold cellGroupAndKeys secondaryPart bearerPart
    simp only [List.mem_append, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (repeat' split) <;> simp
  have pre : ∀ x ∈ a, x ∈ preamble m := by
    unfold receive at h
    rw [List.append_assoc (preamble m), List.append_assoc (preamble m)] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', _, k⟩ | ⟨l', k, _⟩
    · refine absurd ?_ late
      rw [k]
      exact List.mem_append_right _ List.mem_cons_self
    · intro x hx
      rw [k]
      exact List.mem_append_left _ hx
  have none : Call.masterCellGroupConfig ∉ preamble m ∧ Call.masterKeyUpdate ∉ preamble m ∧
      ∀ b, Call.radioBearer b ∉ preamble m := by
    unfold preamble conditionalCleanup dapsReleaseBearers dapsReleaseRest
    simp only [List.mem_append, not_or]
    refine ⟨?_, ?_, fun b => ?_⟩ <;> refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (repeat' split) <;>
      simp [List.mem_flatMap]
  exact ⟨fun x => none.1 (pre _ x), fun x => none.2.1 (pre _ x), fun b x => none.2.2 b (pre _ x)⟩

#guard receive { masterCellGroup := true, masterKeyUpdate := true, radioBearerConfig := true } =
  [.masterCellGroupConfig, .masterKeyUpdate, .radioBearer false, .sendComplete]
#guard receive { mrdc := some (.setupNr true), skCounter := true } =
  [.skCounterUpdate, .mrdcRelease, .reconfigureNrScg, .sendComplete]

end FiveGLean.TS38331.ReconfigProc
