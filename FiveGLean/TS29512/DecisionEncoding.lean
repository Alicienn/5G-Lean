/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 clause 4.2.6.1: encoding of policy decisions and of their changes

A response to Create carries the full description of the policy decisions; the
later messages carry changes. Map entries with the value "NULL" are removals,
and an attribute is replaced, created or deleted as a whole.
-/

namespace FiveGLean.TS29512

/-! ## What a policy decision may hold -/

/-- The kinds of content of the "SmPolicyDecision" data structure. -/
inductive DecisionKind where
  | sessRules | pccRules | qosDecs | chgDecs | traffContDecs | umDecs | qosMonDecs | conds
  | qosChars | reflectiveQosTimer | policyCtrlReqTriggers | lastReqRuleData
  | lastReqUsageData | defaultChargingMethod | offlineOnly | chargingInfo
  | pcscfRestIndication | ipIndex | praInfos | tsnBridgeManCont | tsnPortManContDstt
  | tsnPortManContNwtts | relCause | qosFlowUsage | redundantPduSession
  | vplmnOffloadPolicy | localOffloadPolicy | sliceUsageCtrl
  deriving DecidableEq, Repr

/-- The kinds available in a decision, the slice usage information needing
"NetSliceUsageCtrl". -/
@[req "REQ-29512-4.2.6.1-001" "REQ-29512-4.2.6.1-002" "REQ-29512-4.2.6.1-030"]
def DecisionKind.available (f : Features) : DecisionKind → Bool
  | .sliceUsageCtrl => f.has "NetSliceUsageCtrl"
  | _ => true

/-- The kinds referable from PCC rules. -/
@[req "REQ-29512-4.2.6.1-003" "REQ-29512-4.2.6.1-004" "REQ-29512-4.2.6.1-005"
  "REQ-29512-4.2.6.1-006"]
def DecisionKind.referableByPccRule : DecisionKind → Bool
  | .qosDecs | .chgDecs | .traffContDecs | .umDecs | .qosMonDecs | .conds => true
  | _ => false

/-- The kinds referable from session rules. -/
@[req "REQ-29512-4.2.6.1-008" "REQ-29512-4.2.6.1-010"]
def DecisionKind.referableBySessRule : DecisionKind → Bool
  | .umDecs | .conds => true
  | _ => false

/-- Names of the map attributes that hold rules, decisions and condition data. -/
@[req "REQ-29512-4.2.6.1-007" "REQ-29512-4.2.6.1-009" "REQ-29512-4.2.6.1-011"]
def DecisionKind.mapAttribute : DecisionKind → Option String
  | .sessRules => some "sessRules"
  | .pccRules => some "pccRules"
  | .qosDecs => some "qosDecs"
  | .chgDecs => some "chgDecs"
  | .traffContDecs => some "traffContDecs"
  | .umDecs => some "umDecs"
  | .qosMonDecs => some "qosMonDecs"
  | .conds => some "conds"
  | .qosChars => some "qosChars"
  | _ => none

/-- Items that the PCF never changes after the creation of the association. -/
@[req "REQ-29512-4.2.6.1-033"]
def DecisionKind.updatable : DecisionKind → Bool
  | .redundantPduSession | .defaultChargingMethod | .offlineOnly | .chargingInfo
  | .reflectiveQosTimer | .ipIndex => false
  | _ => true

/-- An update carries only updatable kinds. -/
@[req "REQ-29512-4.2.6.1-033"]
def updateKinds (changed : List DecisionKind) : List DecisionKind :=
  changed.filter DecisionKind.updatable

/-- The reflective QoS timer, the triggers and the last requested data. -/
@[req "REQ-29512-4.2.6.1-012" "REQ-29512-4.2.6.1-013" "REQ-29512-4.2.6.1-014" "REQ-29512-4.2.6.1-015"]
def timerAndTriggerKinds : List DecisionKind :=
  [.reflectiveQosTimer, .policyCtrlReqTriggers, .lastReqRuleData, .lastReqUsageData]

/-- Charging related content and the P-CSCF restoration indication. -/
@[req "REQ-29512-4.2.6.1-016" "REQ-29512-4.2.6.1-017" "REQ-29512-4.2.6.1-018" "REQ-29512-4.2.6.1-019"]
def chargingKinds : List DecisionKind :=
  [.defaultChargingMethod, .offlineOnly, .chargingInfo, .pcscfRestIndication]

/-- Presence reporting and TSC management information. -/
@[req "REQ-29512-4.2.6.1-021" "REQ-29512-4.2.6.1-022" "REQ-29512-4.2.6.1-023" "REQ-29512-4.2.6.1-024"]
def tscKinds : List DecisionKind :=
  [.praInfos, .tsnBridgeManCont, .tsnPortManContDstt, .tsnPortManContNwtts]

/-- The IP index, termination request, QoS flow usage and redundancy indication. -/
@[req "REQ-29512-4.2.6.1-020" "REQ-29512-4.2.6.1-025" "REQ-29512-4.2.6.1-026" "REQ-29512-4.2.6.1-027"]
def sessionKinds : List DecisionKind :=
  [.ipIndex, .relCause, .qosFlowUsage, .redundantPduSession]

/-- The offloading policies. -/
@[req "REQ-29512-4.2.6.1-028" "REQ-29512-4.2.6.1-029"]
def offloadKinds : List DecisionKind :=
  [.vplmnOffloadPolicy, .localOffloadPolicy]

/-- These are available without any particular feature. -/
theorem sessionLevelKinds_available (f : Features) :
    ∀ k ∈ timerAndTriggerKinds ++ chargingKinds ++ tscKinds ++ sessionKinds ++ offloadKinds,
      k.available f = true := by
  intro k hk
  simp only [timerAndTriggerKinds, chargingKinds, tscKinds, sessionKinds, offloadKinds,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Changes of attributes -/

/-- A change of an attribute: absent (keep), "NULL" (delete) or a new value. -/
abbrev AttrChange (α : Type) := Option (Option α)

/-- Apply a change: an absent attribute stays, "NULL" deletes, a value replaces
or creates. -/
@[req "REQ-29512-4.2.6.1-040" "REQ-29512-4.2.6.1-041" "REQ-29512-4.2.6.1-042"
  "REQ-29512-4.2.6.2.1-028"]
def applyAttr {α : Type} (old : Option α) : AttrChange α → Option α
  | none => old
  | some new => new

theorem applyAttr_absent {α} (old : Option α) : applyAttr old none = old := rfl

theorem applyAttr_delete {α} (old : Option α) : applyAttr old (some none) = none := rfl

theorem applyAttr_replace {α} (old : Option α) (v : α) :
    applyAttr old (some (some v)) = some v := rfl

/-! ## Changes of maps -/

/-- A change of a map: identifiers with a new value or "NULL". -/
abbrev MapChange (α : Type) := List (String × Option α)

/-- Apply the changes of a map: a new identifier adds an entry, an existing one
is replaced, "NULL" deletes, the others stay. -/
@[req "REQ-29512-4.2.6.1-034" "REQ-29512-4.2.6.1-035" "REQ-29512-4.2.6.1-036"]
def applyMap {α : Type} (old : String → Option α) (d : MapChange α) : String → Option α :=
  fun k =>
    match d.lookup k with
    | some v => v
    | none => old k

/-- When the value of a modified entry describes only the changes, they are merged
into the stored instance, which keeps the attributes left out. -/
@[req "REQ-29512-4.2.6.1-037"]
def applyMapMerge {α : Type} (merge : α → α → α) (old : String → Option α)
    (d : MapChange α) : String → Option α :=
  fun k =>
    match d.lookup k with
    | some (some v) => some (match old k with | some o => merge o v | none => v)
    | some none => none
    | none => old k

@[req "REQ-29512-4.2.6.1-038"]
theorem applyMap_delete {α} (old : String → Option α) (d : MapChange α) (k : String)
    (h : d.lookup k = some none) : applyMap old d k = none := by
  simp [applyMap, h]

theorem applyMap_untouched {α} (old : String → Option α) (d : MapChange α) (k : String)
    (h : d.lookup k = none) : applyMap old d k = old k := by
  simp [applyMap, h]

/-- The changes that turn the last provided decisions into the new ones, over the
identifiers involved. -/
@[req "REQ-29512-4.2.6.1-032"]
def encodeChanges {α : Type} [DecidableEq α] (old new : String → Option α)
    (ids : List String) : MapChange α :=
  (ids.filter fun k => decide (old k ≠ new k)).map fun k => (k, new k)

theorem lookup_map_key {α : Type} (g : String → α) (l : List String) (k : String) :
    (l.map fun i => (i, g i)).lookup k = if k ∈ l then some (g k) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : k = a
    · subst h; simp
    · have : (k == a) = false := by simpa using h
      rw [List.map_cons, List.lookup_cons, this]
      simp [ih, h]

/-- Applying the encoded changes to the last decisions yields the new ones. -/
@[req "REQ-29512-4.2.6.1-032" "REQ-29512-4.2.6.1-039"]
theorem applyMap_encodeChanges {α : Type} [DecidableEq α] (old new : String → Option α)
    (ids : List String) (h : ∀ k, k ∉ ids → old k = new k) :
    applyMap old (encodeChanges old new ids) = new := by
  funext k
  unfold applyMap encodeChanges
  rw [lookup_map_key]
  simp only [List.mem_filter, decide_eq_true_eq]
  by_cases e : old k = new k
  · simp [e]
  · have hi : k ∈ ids := Classical.byContradiction fun hi => e (h k hi)
    simp [hi, e]

/-- A creation response describes every decision. -/
@[req "REQ-29512-4.2.6.1-031"]
def fullDescription {α : Type} (new : String → Option α) (ids : List String) : MapChange α :=
  ids.map fun k => (k, new k)

theorem applyMap_fullDescription {α} (new : String → Option α) (ids : List String)
    (h : ∀ k, k ∉ ids → new k = none) :
    applyMap (fun _ => none) (fullDescription new ids) = new := by
  funext k
  unfold applyMap fullDescription
  rw [lookup_map_key]
  by_cases hk : k ∈ ids
  · simp [hk]
  · simp [hk, h k hk]

/-! ## Lifetime of decisions and condition data -/

/-- A reference from a rule to a decision or condition data. -/
structure DataRef where
  kind : DecisionKind
  id : String
  deriving DecidableEq, Repr

/-- The data removed with rules: those nobody refers to any more, unless the PCF
keeps them for future rules. -/
@[req "REQ-29512-4.2.6.1-043" "REQ-29512-4.2.6.1-044"]
def removedData (provisioned referenced : List DataRef) (keep : DataRef → Bool) :
    List DataRef :=
  provisioned.filter fun d => !referenced.contains d && !keep d

/-- Data still referred to is never removed. -/
@[req "REQ-29512-4.2.6.1-043"]
theorem removedData_referenced (p r : List DataRef) (keep) (d : DataRef) (h : d ∈ r) :
    d ∉ removedData p r keep := by
  simp [removedData, h]

/-- After a failed installation, the data of the failed rules stay at the SMF
until the PCF removes them, which it does at once unless it keeps them. -/
@[req "REQ-29512-4.2.6.1-045" "REQ-29512-4.2.6.1-046"]
def afterFailedInstall (atSmf failedRefs stillReferenced : List DataRef)
    (keep : DataRef → Bool) : List DataRef × List DataRef :=
  (atSmf, removedData failedRefs stillReferenced keep)

end FiveGLean.TS29512
