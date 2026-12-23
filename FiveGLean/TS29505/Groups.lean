/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29505.Common

/-!
# TS 29.505: groups, identity data and the other operations with rules of their own

The 5G VN groups and 5G MBS groups (clauses 5.2.33, 5.2.35 and 5.2.55), the AF specific UE
identifier (5.2.23), the PEI information (5.2.52) and the subscriptions that the UDM places at
the AMF, SMF and HSS for the event exposure (5.2.17A, 5.2.19C to E and 5.2.31 to 31B).
-/

namespace FiveGLean.TS29505

/-! ## Groups of UEs -/

/-- A group: external and internal identifier, and members. -/
structure Group where
  extGroupId : String
  intGroupId : String
  members : List String
  deriving DecidableEq

/-- The answer of a group creation. -/
inductive CreateAnswer where
  | created
  | alreadyExists
  | internalIdNotUnique
  deriving DecidableEq, Repr

/-- `201 Created` or `403 Forbidden`. -/
def CreateAnswer.status : CreateAnswer → Nat
  | .created => 201
  | .alreadyExists => 403
  | .internalIdNotUnique => 403

/-- The application error of the refusal. -/
def CreateAnswer.cause : CreateAnswer → Option String
  | .internalIdNotUnique => some "INTERNAL_GROUP_ID_NOT_UNIQUE"
  | _ => none

/-- `PUT` of an individual 5G VN group. -/
@[req "REQ-29505-5.2.35.3.1-003" "REQ-29505-5.2.35.3.1-004" "REQ-29505-5.2.35.3.1-005"]
def createVnGroup (g : Group) (l : List Group) : List Group × CreateAnswer :=
  if l.any (·.extGroupId == g.extGroupId) then (l, .alreadyExists)
  else if l.any (·.intGroupId == g.intGroupId) then (l, .internalIdNotUnique)
  else (g :: l, .created)

/-- `PUT` of an individual 5G MBS group. -/
@[req "REQ-29505-5.2.55.3.1-003" "REQ-29505-5.2.55.3.1-004"]
def createMbsGroup (g : Group) (l : List Group) : List Group × CreateAnswer :=
  if l.any (·.extGroupId == g.extGroupId) then (l, .alreadyExists) else (g :: l, .created)

/-- Neither identifier appears twice. -/
def Group.Distinct (l : List Group) : Prop :=
  l.Pairwise fun a b => a.extGroupId ≠ b.extGroupId ∧ a.intGroupId ≠ b.intGroupId

/-- Creating groups never produces two groups with the same external or internal identifier. -/
theorem createVnGroup_distinct (g : Group) (l : List Group) (h : Group.Distinct l) :
    Group.Distinct (createVnGroup g l).1 := by
  unfold createVnGroup
  split
  · exact h
  · split
    · exact h
    · rename_i h1 h2
      simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h1 h2
      exact List.pairwise_cons.2
        ⟨fun x hx => ⟨fun e => h1 x hx e.symm, fun e => h2 x hx e.symm⟩, h⟩

/-- An answer other than `201` changes nothing. -/
theorem createVnGroup_refused (g : Group) (l : List Group)
    (h : (createVnGroup g l).2 ≠ .created) : (createVnGroup g l).1 = l := by
  unfold createVnGroup at h ⊢
  split at h
  · simp [*]
  · split at h
    · simp [*]
    · simp at h

/-- The group data of a member can be retrieved once the group exists. -/
@[req "REQ-29505-5.2.35.3.1-006"]
def groupsOfMember (ue : String) (l : List Group) : List Group :=
  l.filter fun g => g.members.contains ue

theorem mem_groupsOfMember_created (g : Group) (l : List Group) (u : String)
    (hu : u ∈ g.members) (h : (createVnGroup g l).2 = .created) :
    g ∈ groupsOfMember u (createVnGroup g l).1 := by
  have : (createVnGroup g l).1 = g :: l := by
    unfold createVnGroup at h ⊢
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp [*]
  rw [this]
  simp [groupsOfMember, hu]

/-! ## Group identifiers (clause 5.2.33) -/

/-- The query of the group identifiers. -/
structure GroupQuery where
  extGroupId : Option String := none
  intGroupId : Option String := none
  ueIdInd : Option Bool := none
  deriving DecidableEq

/-- One of the two identifiers is present. -/
@[req "REQ-29505-5.2.33.3.1-003"]
def GroupQuery.valid (q : GroupQuery) : Bool := q.extGroupId.isSome || q.intGroupId.isSome

/-- UE identifiers are asked for only when the indication is `true`; `false` by default. -/
@[req "REQ-29505-5.2.33.3.1-002" "REQ-29505-5.2.33.3.1-008" "REQ-29505-5.2.33.3.1-009"]
def GroupQuery.wantsUes (q : GroupQuery) : Bool := q.ueIdInd.getD false

/-- `GroupIdentifiers`. -/
structure GroupIdentifiers where
  extGroupId : Option String := none
  intGroupId : Option String := none
  ueIdList : List String := []
  deriving DecidableEq

/-- The answer: the other identifier of the group, and its members when asked. A group that does
not exist gives `404`. -/
@[req "REQ-29505-5.4.2.35-001" "REQ-29505-5.4.2.35-002" "REQ-29505-5.4.2.35-003"
  "REQ-29505-5.2.35.3.1-007"]
def lookupGroupIdentifiers (q : GroupQuery) (l : List Group) : Except Nat GroupIdentifiers :=
  match l.find? fun g => q.extGroupId.all (g.extGroupId == ·) && q.intGroupId.all (g.intGroupId == ·)
    with
  | none => .error 404
  | some g => .ok
    { extGroupId := some g.extGroupId
      intGroupId := some g.intGroupId
      ueIdList := if q.wantsUes then g.members else [] }

/-- The identifiers of the answer are the ones asked for. -/
theorem lookupGroupIdentifiers_match (q : GroupQuery) (l : List Group) (r : GroupIdentifiers)
    (h : lookupGroupIdentifiers q l = .ok r) :
    (∀ e, q.extGroupId = some e → r.extGroupId = some e) ∧
      (∀ i, q.intGroupId = some i → r.intGroupId = some i) := by
  unfold lookupGroupIdentifiers at h
  split at h
  · simp at h
  · rename_i g hg
    obtain rfl := Except.ok.inj h
    have := List.find?_some hg
    simp only [Bool.and_eq_true] at this
    constructor
    · intro e he
      simpa [he] using this.1
    · intro i hi
      simpa [hi] using this.2

/-! ## Modification of a group (clauses 5.2.35.3.3 and 5.2.55.3.3) -/

/-- The outcome of a modification of an existing group. -/
inductive ModifyAnswer where
  | noContent
  | notFound
  | notAllowed (invalidParams : List String)
  deriving DecidableEq, Repr

/-- The status and the application error of the answer. -/
def ModifyAnswer.problem : ModifyAnswer → Nat × Option String
  | .noContent => (204, none)
  | .notFound => (404, some "GROUP_IDENTIFIER_NOT_FOUND")
  | .notAllowed _ => (403, some "MODIFICATION_NOT_ALLOWED")

/-- `PATCH` of a 5G VN group. -/
@[req "REQ-29505-5.2.35.3.3-003" "REQ-29505-5.2.35.3.3-004" "REQ-29505-5.2.35.3.3-005"]
def modifyVnGroup (allowed : String → Bool) (ext : String) (items : List PatchItem)
    (l : List Group) (doc : Doc) : ModifyAnswer × Doc :=
  if !l.any (·.extGroupId == ext) then (.notFound, doc)
  else
    match patchDoc allowed doc items with
    | (d, .applied) => (.noContent, d)
    | (d, .rejected names) => (.notAllowed names, d)

/-- `PATCH` of a 5G MBS group. -/
@[req "REQ-29505-5.2.55.3.3-003" "REQ-29505-5.2.55.3.3-004" "REQ-29505-5.2.55.3.3-005"]
def modifyMbsGroup (allowed : String → Bool) (ext : String) (items : List PatchItem)
    (l : List Group) (doc : Doc) : ModifyAnswer × Doc :=
  modifyVnGroup allowed ext items l doc

/-- A refused modification of a group changes nothing and names the protected attributes. -/
theorem modifyVnGroup_refused (allowed : String → Bool) (ext : String) (items : List PatchItem)
    (l : List Group) (doc : Doc) (hg : l.any (·.extGroupId == ext) = true)
    (h : ¬ ∀ i ∈ items, allowed i.path = true) :
    modifyVnGroup allowed ext items l doc = (.notAllowed (refused allowed items), doc) := by
  unfold modifyVnGroup
  rw [patchDoc_refused allowed doc items h]
  simp [hg]

/-! ## AF specific UE identifier (clause 5.2.23.3.2) -/

/-- The only modifiable part of the identity data: the AF specific UE identifiers, a map with the
AF identifier as key (see AMB-2950503). -/
def afUeIdPointer (pointer : String) : Bool :=
  pointer == "/afIdGpsis" || "/afIdGpsis/".toList.isPrefixOf pointer.toList

/-- `PATCH` of the identity data: the UDR refuses to store, change or delete anything else. -/
@[req "REQ-29505-5.2.23.3.2-001"]
def patchIdentityData (doc : Doc) (items : List PatchItem) : Doc × PatchOutcome :=
  patchDoc afUeIdPointer doc items

theorem patchIdentityData_refuses (doc : Doc) (items : List PatchItem) (i : PatchItem)
    (hi : i ∈ items) (h : afUeIdPointer i.path = false) :
    patchIdentityData doc items = (doc, .rejected (refused afUeIdPointer items)) := by
  apply patchDoc_refused
  intro hall
  rw [hall i hi] at h
  exact Bool.false_ne_true h.symm

/-! ## PEI information (clause 5.2.52) -/

/-- Where the UDM learns a PEI. -/
inductive PeiSource where
  | amf3gpp | amfNon3gpp | hss
  deriving DecidableEq, Repr

/-- The UDM creates the PEI information of the UE, or updates it: `201` or `204`. -/
@[req "REQ-29505-5.2.52.3.1-003"]
def peiReport (_ : PeiSource) (pei : String) (stored : Option String) : Option String × Nat :=
  (some pei, if stored.isSome then 204 else 201)

/-- After a report from any source the stored PEI is the reported one. -/
theorem peiReport_stored (s : PeiSource) (p : String) (old : Option String) :
    (peiReport s p old).1 = some p := rfl

/-! ## Subscriptions of the UDM at the serving nodes (clauses 5.2.19C to E) -/

/-- The network function that detects an event type (given by TS 29.503). -/
inductive Detector where
  | udm | amf | smf | hss
  deriving DecidableEq, Repr

/-- Whether the UDM places a subscription at `node` for the event types of a subscription. -/
def consumes {E : Type} (detectedAt : E → Detector) (node : Detector) (events : List E) : Bool :=
  events.any fun e => detectedAt e == node

/-- For a group or a UE, the UDM subscribes at the AMF when an event is detected there. -/
@[req "REQ-29505-5.2.19C.1-001" "REQ-29505-5.2.31.1-001"]
def needsAmfSubscription {E : Type} (detectedAt : E → Detector) (events : List E) : Bool :=
  consumes detectedAt .amf events

/-- The same at the SMF. -/
@[req "REQ-29505-5.2.19D.1-001" "REQ-29505-5.2.31A.1-001"]
def needsSmfSubscription {E : Type} (detectedAt : E → Detector) (events : List E) : Bool :=
  consumes detectedAt .smf events

/-- The same at the HSS, for event exposure. -/
@[req "REQ-29505-5.2.19E.1-001" "REQ-29505-5.2.31B.1-001"]
def needsHssSubscription {E : Type} (detectedAt : E → Detector) (events : List E) : Bool :=
  consumes detectedAt .hss events

/-- The UDM subscribes to the data at the HSS when a monitored resource is served by the HSS. -/
@[req "REQ-29505-5.2.17A.1-001"]
def needsHssSdmSubscription (servedByHss : String → Bool) (monitored : List String) : Bool :=
  monitored.any servedByHss

/-- A subscription for events all detected in the UDM places nothing at the serving nodes. -/
theorem udm_events_only {E : Type} (d : E → Detector) (l : List E) (h : ∀ e ∈ l, d e = .udm) :
    needsAmfSubscription d l = false ∧ needsSmfSubscription d l = false ∧
      needsHssSubscription d l = false := by
  have : ∀ n, n ≠ Detector.udm → consumes d n l = false := by
    intro n hn
    unfold consumes
    rw [List.any_eq_false]
    intro e he
    simp [h e he, Ne.symm hn]
  exact ⟨this _ (by decide), this _ (by decide), this _ (by decide)⟩

end FiveGLean.TS29505
