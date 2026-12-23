/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Bearer
import FiveGLean.TS36413.Basic

/-!
# E-RAB management (clauses 8.2.1 to 8.2.3)

The eNB holds the table of the active E-RABs of one UE. `setup`, `modify` and `release` are its
answers to the E-RAB SETUP REQUEST, E-RAB MODIFY REQUEST and E-RAB RELEASE COMMAND; the same
admission is used by the INITIAL CONTEXT SETUP and HANDOVER REQUEST. Radio resources and other
implementation choices are the parameter `Policy`. The allocation and retention priority is the
one of TS 23.401 (`FiveGLean.TS23401.Arp`): level 1 is the highest priority, 15 is
"no priority".
-/

namespace FiveGLean.TS36413

open FiveGLean.TS23401 (Arp)

/-- The `Integrity Protection Indication` of the `Security Indication`. -/
inductive Integrity where
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr

/-- The `GBR QoS Information` IE (bit rates as received). -/
structure GbrInfo where
  mbrDl : Nat
  mbrUl : Nat
  gbrDl : Nat
  gbrUl : Nat
  deriving DecidableEq, Repr

/-- The `E-RAB Level QoS Parameters` IE. -/
structure ErabQos where
  qci : Nat
  arp : Arp
  gbrInfo : Option GbrInfo := none
  deriving DecidableEq, Repr

/-- An item of the list of E-RABs to be set up. -/
structure SetupItem where
  id : ErabId
  qos : ErabQos
  tunnel : Nat := 0
  nasPdu : Option Nat := none
  correlationId : Option Nat := none
  siptoCorrelationId : Option Nat := none
  nonIp : Bool := false
  ethernet : Bool := false
  integrity : Option Integrity := none
  deriving DecidableEq, Repr

/-- An active E-RAB of the UE at the eNB. -/
structure Erab where
  id : ErabId
  qos : ErabQos
  /-- S1 uplink endpoint (transport layer address and GTP-TEID). -/
  tunnel : Nat := 0
  headerCompression : Bool := true
  ethernetHeaderCompression : Bool := false
  integrityProtected : Bool := false
  lipa : Option Nat := none
  sipto : Option Nat := none
  deriving DecidableEq, Repr

/-- The eNB choices that the specification leaves open. -/
structure Policy where
  /-- Which QCI values are GBR (TS 23.203). -/
  gbrQci : Nat → Bool
  /-- Radio and transport resources for a requested configuration. -/
  resources : ErabId → ErabQos → Bool := fun _ _ => true
  /-- UP integrity protection is supported by the eNB and the UE. -/
  integritySupported : Bool := true
  /-- The eNB performs integrity protection when it is only "preferred". -/
  protectsPreferred : Bool := true
  ethernetSupported : Bool := true

/-! ## Security indication (clause 8.2.1.2) -/

/-- Whether user plane integrity protection is performed for an E-RAB. -/
@[req "REQ-36413-8.2.1.2-011" "REQ-36413-8.2.1.2-012" "REQ-36413-9.2.1.163-001"]
def performsIntegrity (p : Policy) : Option Integrity → Bool
  | some .required => p.integritySupported
  | some .preferred => p.integritySupported && p.protectsPreferred
  | some .notNeeded => false
  | none => false

/-- "Required" protection that cannot be performed fails the E-RAB. -/
@[req "REQ-36413-8.2.1.2-010"]
def integrityRefusal (p : Policy) (s : Option Integrity) : Option Cause :=
  if s = some .required ∧ p.integritySupported = false then
    some .upIntegrityProtectionNotPossible
  else none

theorem not_needed_never_protected (p : Policy) : performsIntegrity p (some .notNeeded) = false :=
  rfl

theorem required_accepted_is_protected (p : Policy) (h : integrityRefusal p (some .required) = none) :
    performsIntegrity p (some .required) = true := by
  simpa [integrityRefusal, performsIntegrity] using h

/-! ## Checks on one item -/

/-- Several items with the same E-RAB ID. -/
@[req "REQ-36413-8.2.1.4-002" "REQ-36413-8.3.1.4-002" "REQ-36413-8.4.2.4-002"]
def duplicateRefusal (ids : List ErabId) (i : ErabId) : Option Cause :=
  if 1 < ids.count i then some .multipleErabIdInstances else none

/-- The E-RAB ID identifies an E-RAB that was already active. -/
@[req "REQ-36413-8.2.1.4-003"]
def activeRefusal (active : List Erab) (i : ErabId) : Option Cause :=
  if active.any (·.id == i) then some .multipleErabIdInstances else none

/-- A GBR QCI without the `GBR QoS Information` IE. -/
@[req "REQ-36413-8.2.1.4-001" "REQ-36413-8.3.1.4-001" "REQ-36413-8.4.2.4-001"]
def qosRefusal (p : Policy) (q : ErabQos) : Option Cause :=
  if p.gbrQci q.qci && q.gbrInfo.isNone then some .invalidQosCombination else none

/-- Both a Correlation ID and a SIPTO Correlation ID for one E-RAB: the two IEs contradict each
other, a semantic error. -/
@[req "REQ-36413-8.2.1.4-004" "REQ-36413-8.3.1.4-006"]
def correlationRefusal (c s : Option Nat) : Option Cause :=
  if c.isSome && s.isSome then some .semanticError else none

/-- The E-RAB built for an admitted item: Data Radio Bearer and S1 resources. No IP header
compression for a non-IP bearer, Ethernet header compression if supported, LIPA and SIPTO@LN
correlation used. -/
@[req "REQ-36413-8.2.1.2-006" "REQ-36413-8.2.1.2-007"
  "REQ-36413-8.2.1.2-008" "REQ-36413-8.2.1.2-009"]
def build (p : Policy) (it : SetupItem) : Erab :=
  { id := it.id, qos := it.qos, tunnel := it.tunnel, headerCompression := !it.nonIp,
    ethernetHeaderCompression := it.ethernet && p.ethernetSupported,
    integrityProtected := performsIntegrity p it.integrity, lipa := it.correlationId,
    sipto := it.siptoCorrelationId }

/-- The checks of an item, in order. -/
def admitItem (p : Policy) (active : List Erab) (ids : List ErabId) (it : SetupItem) :
    Except Cause Erab :=
  match (duplicateRefusal ids it.id).orElse fun _ =>
      (activeRefusal active it.id).orElse fun _ =>
      (qosRefusal p it.qos).orElse fun _ =>
      (correlationRefusal it.correlationId it.siptoCorrelationId).orElse fun _ =>
      integrityRefusal p it.integrity with
  | some c => .error c
  | none =>
    if p.resources it.id it.qos then .ok (build p it) else .error .radioResourcesNotAvailable

theorem admitItem_id {p : Policy} {active ids it e} (h : admitItem p active ids it = .ok e) :
    e.id = it.id := by
  unfold admitItem at h
  split at h
  · simp at h
  · split at h
    · cases h; rfl
    · simp at h

theorem admitItem_ok {p : Policy} {active ids it e} (h : admitItem p active ids it = .ok e) :
    ids.count it.id ≤ 1 ∧ (∀ a ∈ active, a.id ≠ it.id) ∧
      (p.gbrQci it.qos.qci = true → it.qos.gbrInfo.isSome) ∧
      (it.integrity = some .required → p.integritySupported = true) := by
  unfold admitItem at h
  split at h
  · simp at h
  · rename_i hn
    have key : ∀ (a b : Option Cause), (a.orElse fun _ => b) = none → a = none ∧ b = none := by
      intro a b hab
      cases a <;> simp_all [Option.orElse]
    obtain ⟨h1, hr1⟩ := key _ _ hn
    obtain ⟨h2, hr2⟩ := key _ _ hr1
    obtain ⟨h3, hr3⟩ := key _ _ hr2
    obtain ⟨_, h5⟩ := key _ _ hr3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [duplicateRefusal, ite_eq_right_iff, reduceCtorEq, imp_false] at h1
      omega
    · intro a ha
      simp only [activeRefusal, ite_eq_right_iff, reduceCtorEq, imp_false, List.any_eq_true,
        beq_iff_eq, not_exists, not_and] at h2
      exact h2 a ha
    · intro hg
      simp only [qosRefusal, ite_eq_right_iff, reduceCtorEq, imp_false, hg, Bool.true_and] at h3
      cases hq : it.qos.gbrInfo <;> simp_all
    · intro hr
      simp only [integrityRefusal, hr, true_and, ite_eq_right_iff, reduceCtorEq, imp_false,
        Bool.not_eq_false] at h5
      exact h5

/-! ## Set-up of a list of E-RABs -/

/-- The result for all requested E-RABs: the established ones and the failed ones with their
cause, and the NAS PDUs passed to the UE. -/
structure SetupResult where
  setup : List ErabId
  failed : List (ErabId × Cause)
  nasToUe : List (ErabId × Nat)
  table : List Erab

/-- The answer for one requested E-RAB ID (the first item carrying it). -/
def outcome (p : Policy) (active : List Erab) (items : List SetupItem) (i : ErabId) :
    Except Cause Erab :=
  match items.find? (·.id == i) with
  | some it => admitItem p active (items.map (·.id)) it
  | none => .error .unspecified

/-- Executes an E-RAB SETUP REQUEST: one Data Radio Bearer and S1 bearer per admitted E-RAB,
the NAS PDUs of the established ones passed to the UE, and a result for every requested ID. -/
@[req "REQ-36413-8.2.1.2-002" "REQ-36413-8.2.1.2-003"
  "REQ-36413-8.2.1.2-004" "REQ-36413-8.2.1.2-005"]
def setup (p : Policy) (active : List Erab) (items : List SetupItem) : SetupResult :=
  let ids := dedup (items.map (·.id))
  let ok := ids.filterMap fun i => (outcome p active items i).toOption
  { setup := ids.filter fun i => (outcome p active items i).toOption.isSome,
    failed := ids.filterMap fun i =>
      match outcome p active items i with
      | .error c => some (i, c)
      | .ok _ => none,
    nasToUe := items.filterMap fun it =>
      match it.nasPdu, (outcome p active items it.id).toOption with
      | some n, some _ => some (it.id, n)
      | _, _ => none,
    table := active ++ ok }

/-- The response reports a result for every requested E-RAB. -/
@[req "REQ-36413-8.2.1.2-031" "REQ-36413-8.2.1.2-032" "REQ-36413-8.2.1.2-033"]
theorem setup_reports_all (p : Policy) (active : List Erab) (items : List SetupItem) (i : ErabId) :
    i ∈ items.map (·.id) ↔
      i ∈ (setup p active items).setup ∨ i ∈ (setup p active items).failed.map (·.1) := by
  simp only [setup, List.mem_filter, mem_dedup, List.mem_map, List.mem_filterMap]
  constructor
  · intro h
    cases ho : outcome p active items i with
    | ok e => exact Or.inl ⟨h, by simp [Except.toOption]⟩
    | error c => exact Or.inr ⟨(i, c), ⟨i, h, by simp [ho]⟩, rfl⟩
  · rintro (⟨h, _⟩ | ⟨x, ⟨j, hj, hx⟩, rfl⟩)
    · exact h
    · cases ho : outcome p active items j <;> simp [ho] at hx
      subst hx; exact hj

theorem failed_ids_eq (p : Policy) (active : List Erab) (items : List SetupItem) :
    (setup p active items).failed.map (·.1) =
      (dedup (items.map (·.id))).filter fun i => !(outcome p active items i).toOption.isSome := by
  simp only [setup]
  induction dedup (items.map (·.id)) with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases ho : outcome p active items a <;> simp [Except.toOption, ih]

/-- An E-RAB ID appears once in the two lists of the response together. -/
@[req "REQ-36413-9.1.3.2-001" "REQ-36413-9.1.4.3-001"]
theorem setup_lists_nodup (p : Policy) (active : List Erab) (items : List SetupItem) :
    ((setup p active items).setup ++ (setup p active items).failed.map (·.1)).Nodup := by
  rw [failed_ids_eq]
  have h := nodup_dedup (items.map (·.id))
  rw [List.nodup_append]
  refine ⟨h.filter _, h.filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [setup, List.mem_filter] at ha
  rw [List.mem_filter] at hb
  simp [ha.2] at hb

/-- The E-RABs active before the request stay as they were. -/
theorem setup_keeps (p : Policy) (active : List Erab) (items : List SetupItem) (e : Erab)
    (h : e ∈ active) : e ∈ (setup p active items).table := by
  simp [setup, h]

/-- NAS PDUs of failed E-RABs are not sent to the UE. -/
@[req "REQ-36413-8.3.1.2-022"]
theorem nas_only_for_established (p : Policy) (active : List Erab) (items : List SetupItem)
    (i : ErabId) (n : Nat) (h : (i, n) ∈ (setup p active items).nasToUe) :
    i ∈ (setup p active items).setup := by
  simp only [setup, List.mem_filterMap] at h
  obtain ⟨it, hit, hx⟩ := h
  simp only [setup, List.mem_filter, mem_dedup]
  cases hn : it.nasPdu with
  | none => simp [hn] at hx
  | some n' =>
    cases ho : (outcome p active items it.id).toOption with
    | none => simp [hn, ho] at hx
    | some e =>
      simp only [hn, ho, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, _⟩ := hx
      exact ⟨List.mem_map.mpr ⟨it, hit, rfl⟩, by simp [ho]⟩

/-! ## Modification (clause 8.2.2) -/

/-- An item of the list of E-RABs to be modified. -/
structure ModifyItem where
  id : ErabId
  qos : ErabQos
  nasPdu : Option Nat := none
  /-- The `Transport Information` IE: a new S-GW address and uplink TEID. -/
  transport : Option Nat := none
  deriving DecidableEq, Repr

/-- A GBR QoS without `GBR QoS Information` for a bearer that was non-GBR. -/
@[req "REQ-36413-8.2.2.4-001"]
def modifyQosRefusal (p : Policy) (old new : ErabQos) : Option Cause :=
  if !p.gbrQci old.qci && p.gbrQci new.qci && new.gbrInfo.isNone then some .invalidQosCombination
  else none

/-- The QoS parameters after a modification. The message carries only what changes, so a bearer
that stays GBR keeps its `GBR QoS Information` when the message has none. -/
def mergeQos (p : Policy) (old new : ErabQos) : ErabQos :=
  { new with
    gbrInfo := if p.gbrQci new.qci then new.gbrInfo.orElse fun _ => old.gbrInfo else new.gbrInfo }

/-- A GBR bearer modified without `GBR QoS Information` keeps its bit rates. -/
theorem mergeQos_keeps_gbr (p : Policy) (old new : ErabQos) (h : p.gbrQci new.qci = true)
    (hn : new.gbrInfo = none) : (mergeQos p old new).gbrInfo = old.gbrInfo := by
  simp [mergeQos, h, hn, Option.orElse]

/-- The new configuration of one E-RAB. With `Transport Information` only the S1 endpoint
changes and the QoS parameters and NAS PDU are ignored; otherwise the Data Radio Bearer and the
S1 resources follow the new QoS. -/
@[req "REQ-36413-8.2.2.2-004" "REQ-36413-8.2.2.2-006" "REQ-36413-8.2.2.2-012"]
def modifyOne (p : Policy) (ids : List ErabId) (table : List Erab) (it : ModifyItem) :
    Except Cause Erab :=
  if 1 < ids.count it.id then .error .multipleErabIdInstances
  else match table.find? (·.id == it.id) with
    | none => .error .unknownErabId
    | some e =>
      match it.transport with
      | some t => .ok { e with tunnel := t }
      | none =>
        match modifyQosRefusal p e.qos it.qos with
        | some c => .error c
        | none =>
          if p.resources it.id it.qos then .ok { e with qos := mergeQos p e.qos it.qos }
          else .error .radioResourcesNotAvailable

/-- Duplicated and unrecognised E-RAB IDs are reported as failed. -/
@[req "REQ-36413-8.2.2.4-002" "REQ-36413-8.2.2.4-003"]
theorem modify_refuses (p : Policy) (ids : List ErabId) (table : List Erab) (it : ModifyItem) :
    (1 < ids.count it.id → modifyOne p ids table it = .error .multipleErabIdInstances) ∧
    (ids.count it.id ≤ 1 → table.find? (·.id == it.id) = none →
      modifyOne p ids table it = .error .unknownErabId) := by
  constructor
  · intro h
    simp [modifyOne, h]
  · intro h hn
    have : ¬ 1 < ids.count it.id := by omega
    simp [modifyOne, this, hn]

/-- The E-RAB table after a modification: a failed modification keeps the configuration that
was there before the request. -/
@[req "REQ-36413-8.2.2.2-003" "REQ-36413-8.2.2.2-007" "REQ-36413-8.2.2.2-011"]
def modifyTable (p : Policy) (table : List Erab) (items : List ModifyItem) : List Erab :=
  table.map fun e =>
    match items.find? (·.id == e.id) with
    | none => e
    | some it => (modifyOne p (items.map (·.id)) table it).toOption.getD e

theorem modify_failed_keeps (p : Policy) (table : List Erab) (items : List ModifyItem)
    (e : Erab) (it : ModifyItem) (c : Cause) (he : e ∈ table)
    (hf : items.find? (·.id == e.id) = some it)
    (h : modifyOne p (items.map (·.id)) table it = .error c) :
    e ∈ modifyTable p table items := by
  refine List.mem_map.mpr ⟨e, he, ?_⟩
  simp [hf, h, Except.toOption]

/-- The NAS PDU of a modified E-RAB is passed to the UE, not the one of a transport-only
change. -/
@[req "REQ-36413-8.2.2.2-005"]
def modifyNas (p : Policy) (table : List Erab) (items : List ModifyItem) : List (ErabId × Nat) :=
  items.filterMap fun it =>
    match it.transport, it.nasPdu, (modifyOne p (items.map (·.id)) table it).toOption with
    | none, some n, some _ => some (it.id, n)
    | _, _, _ => none

/-- The response lists: modified and failed E-RABs, one entry per requested ID. -/
@[req "REQ-36413-8.2.2.2-013" "REQ-36413-8.2.2.2-014"
  "REQ-36413-8.2.2.2-015" "REQ-36413-9.1.3.4-001"]
def modifyResult (p : Policy) (table : List Erab) (items : List ModifyItem) :
    List ErabId × List (ErabId × Cause) :=
  let ids := items.map (·.id)
  let out (i : ErabId) : Except Cause Erab :=
    match items.find? (·.id == i) with
    | some it => modifyOne p ids table it
    | none => .error .unspecified
  ((dedup ids).filter fun i => (out i).toOption.isSome,
    (dedup ids).filterMap fun i =>
      match out i with
      | .error c => some (i, c)
      | .ok _ => none)

/-- The Secondary RAT Usage Report List is included when it was requested, the eNB supports
dual connectivity or LAA, LWA or LWIP, and it has usage data. -/
@[req "REQ-36413-8.2.2.2-017"]
def includesSecondaryRatReport (requested supportsSecondary hasData : Bool) : Bool :=
  requested && supportsSecondary && hasData

/-! ## Release (clauses 8.2.3.2.1 and 8.2.3.3) -/

/-- The answer to an E-RAB RELEASE COMMAND: the released IDs, the unknown ones, and the
remaining E-RABs. -/
structure ReleaseResult where
  released : List ErabId
  failed : List (ErabId × Cause)
  table : List Erab

/-- Releases the listed E-RABs: Data Radio Bearers and S1 resources. Duplicated IDs release
one E-RAB and the other instances are ignored; unrecognised IDs are reported as failed. -/
@[req "REQ-36413-8.2.3.2.1-003" "REQ-36413-8.2.3.2.1-004"
  "REQ-36413-8.2.3.2.1-006" "REQ-36413-8.2.3.3-001"]
def release (table : List Erab) (ids : List ErabId) : ReleaseResult :=
  let req := dedup ids
  { released := req.filter fun i => table.any (·.id == i),
    failed := (req.filter fun i => !table.any (·.id == i)).map (·, .unknownErabId),
    table := table.filter fun e => !req.contains e.id }

/-- Unknown E-RAB IDs are reported as failed with "Unknown E-RAB ID". -/
@[req "REQ-36413-8.2.3.3-003"]
theorem release_unknown (table : List Erab) (ids : List ErabId) (i : ErabId) (h : i ∈ ids)
    (hu : ∀ e ∈ table, e.id ≠ i) : (i, Cause.unknownErabId) ∈ (release table ids).failed := by
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  rw [List.mem_filter, mem_dedup]
  refine ⟨h, ?_⟩
  simpa using hu

/-- Every requested E-RAB ID is reported exactly once, as released or as failed. -/
@[req "REQ-36413-8.2.3.2.1-011" "REQ-36413-8.2.3.2.1-012"
  "REQ-36413-8.2.3.2.1-013" "REQ-36413-9.1.3.6-001"]
theorem release_reports_once (table : List Erab) (ids : List ErabId) :
    ((release table ids).released ++ (release table ids).failed.map (·.1)).Nodup ∧
    ∀ i, i ∈ ids ↔ i ∈ (release table ids).released ∨
      i ∈ (release table ids).failed.map (·.1) := by
  have hmap : (release table ids).failed.map (·.1) =
      (dedup ids).filter fun i => !table.any (·.id == i) := by
    simp [release, List.map_map, Function.comp_def]
  rw [hmap]
  simp only [release]
  have h := nodup_dedup ids
  constructor
  · rw [List.nodup_append]
    refine ⟨h.filter _, h.filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_filter] at ha hb
    simp [ha.2] at hb
  · intro i
    simp only [List.mem_filter, mem_dedup]
    cases table.any (·.id == i) <;> simp

/-- After the release, a listed E-RAB is gone, so that the eNB accepts a new set-up with the
same E-RAB ID. -/
@[req "REQ-36413-8.2.3.2.1-016"]
theorem release_then_free (table : List Erab) (ids : List ErabId) (i : ErabId) (h : i ∈ ids) :
    activeRefusal (release table ids).table i = none := by
  have hn : ¬ (release table ids).table.any (·.id == i) = true := by
    simp only [release, List.any_eq_true, List.mem_filter, beq_iff_eq, not_exists, not_and,
      and_imp]
    intro e _ hc he
    rw [he] at hc
    simp [mem_dedup, h] at hc
  simp [activeRefusal, hn]

/-- The NAS PDU of the E-RAB RELEASE COMMAND is passed to the UE, and each released Data Radio
Bearer is identified on the radio by its E-RAB ID. -/
@[req "REQ-36413-8.2.3.2.1-002" "REQ-36413-8.2.3.2.1-005"]
def releaseToUe (table : List Erab) (ids : List ErabId) (nas : Option Nat) :
    Option Nat × List ErabId :=
  (nas, (release table ids).released)

/-! ## UE Aggregate Maximum Bit Rate -/

/-- A received UE-AMBR replaces the stored one; without it the stored one is used. -/
@[req "REQ-36413-8.2.1.2-014" "REQ-36413-8.2.1.2-015"
  "REQ-36413-8.2.2.2-009" "REQ-36413-8.2.2.2-010"]
def ambrAfter (stored received : Option (Nat × Nat)) : Option (Nat × Nat) :=
  received.orElse fun _ => stored

/-- The same rule for the release command, the context modification and the path switch. -/
@[req "REQ-36413-8.2.3.2.1-008" "REQ-36413-8.2.3.2.1-009"
  "REQ-36413-8.2.3.2.1-010" "REQ-36413-8.3.4.2-011"]
theorem ambr_absent_keeps (stored : Option (Nat × Nat)) : ambrAfter stored none = stored := rfl

@[req "REQ-36413-8.3.4.2-003" "REQ-36413-8.3.4.2-004"
  "REQ-36413-8.3.4.2-005" "REQ-36413-8.4.4.2-015"]
theorem ambr_present_replaces (stored : Option (Nat × Nat)) (v : Nat × Nat) :
    ambrAfter stored (some v) = some v := rfl

@[req "REQ-36413-8.4.4.2-013" "REQ-36413-8.4.4.2-014"]
theorem ambr_path_switch (stored received : Option (Nat × Nat)) (h : received.isSome) :
    ambrAfter stored received = received := by
  cases received <;> simp_all [ambrAfter]

/-! ## Handover during an E-RAB management procedure -/

/-- When a handover becomes necessary the eNB may interrupt the procedure: the response fails
every E-RAB with a handover cause, then the Handover Preparation is started. -/
@[req "REQ-36413-8.2.1.2-037" "REQ-36413-8.2.1.2-038"
  "REQ-36413-8.2.1.2-039" "REQ-36413-8.2.1.2-040"]
def interruptForHandover (ids : List ErabId) (cause : Cause) : List (ErabId × Cause) × Bool :=
  ((dedup ids).map (·, cause), true)

@[req "REQ-36413-8.2.2.2-020" "REQ-36413-8.2.2.2-021"
  "REQ-36413-8.2.2.2-022" "REQ-36413-8.2.2.2-023"]
theorem interrupt_fails_all (ids : List ErabId) (c : Cause) (i : ErabId) (h : i ∈ ids) :
    (i, c) ∈ (interruptForHandover ids c).1 ∧ (interruptForHandover ids c).2 = true :=
  ⟨List.mem_map.mpr ⟨i, (mem_dedup i ids).mpr h, rfl⟩, rfl⟩

end FiveGLean.TS36413
