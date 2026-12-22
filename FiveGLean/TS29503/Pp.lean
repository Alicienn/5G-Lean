/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29503.Sdm
import FiveGLean.TS29503.OpsPp

/-!
# TS 29.503 clause 5.6: the `Nudm_ParameterProvision` service

An executable model of the provisioning data that the UDM keeps: the parameter
provisioning data of a UE, the entry of each AF, and the 5G VN and MBS groups.
Every operation checks the authorization of the AF or MTC provider first, then
the existence of the resource.
-/

namespace FiveGLean.TS29503.Pp

open FiveGLean.Spec
open FiveGLean.TS29503.Ueau (Failure Reply ErrorBody errorBody)

/-! ## Authorization -/

/-- What the operator configured and what the sender may do. -/
structure Policy where
  afCheck : Bool := true
  mtcCheck : Bool := true
  afAllowed : Bool := true
  mtcAllowed : Bool := true
  sliceUsageAllowed : Bool := true
  deriving Repr

structure Sender where
  afId : Option String := none
  mtcProvider : Option String := none
  /-- The request configures slice usage control information. -/
  sliceUsage : Bool := false
  deriving Repr

/-- A check is skipped when its information is not received or not configured. -/
@[req "REQ-29503-5.6.2.2.2-002" "REQ-29503-5.6.2.2.2-003" "REQ-29503-5.6.2.2.2-004"
  "REQ-29503-5.6.2.2.3-001"]
def authorized (p : Policy) (s : Sender) : Bool :=
  (!(p.afCheck && s.afId.isSome) || p.afAllowed) &&
  (!(p.mtcCheck && s.mtcProvider.isSome) || p.mtcAllowed) &&
  (!s.sliceUsage || p.sliceUsageAllowed)

theorem authorized_skipped (p : Policy) : authorized p {} = true := by
  simp [authorized]

@[req "REQ-29503-5.6.2.2.5-005" "REQ-29503-5.6.2.2.5-006" "REQ-29503-5.6.2.2.5-007"
  "REQ-29503-5.6.2.3.2-001"]
theorem authorized_mtc (p : Policy) (m : String) (h : p.mtcCheck = true)
    (hm : p.mtcAllowed = false) : authorized p { mtcProvider := some m } = false := by
  simp [authorized, h, hm]

@[req "REQ-29503-5.6.2.3.3-005" "REQ-29503-5.6.2.3.3-006" "REQ-29503-5.6.2.3.3-007"
  "REQ-29503-5.6.2.3.4-001"]
theorem authorized_af (p : Policy) (a : String) (h : p.afCheck = true) (ha : p.afAllowed = false) :
    authorized p { afId := some a } = false := by
  simp [authorized, h, ha]

@[req "REQ-29503-5.6.2.4.2-001" "REQ-29503-5.6.2.4.3-004" "REQ-29503-5.6.2.4.3-005"
  "REQ-29503-5.6.2.4.3-006"]
theorem authorized_disabled (p : Policy) (s : Sender) (h₁ : p.afCheck = false)
    (h₂ : p.mtcCheck = false) (h₃ : s.sliceUsage = false) : authorized p s = true := by
  simp [authorized, h₁, h₂, h₃]

/-- The same checks apply to reading an AF entry and to group operations. -/
@[req "REQ-29503-5.6.2.2.6-001" "REQ-29503-5.6.2.4.4-001" "REQ-29503-5.6.2.5.3-004"
  "REQ-29503-5.6.2.5.3-005"]
def authorizedAf (p : Policy) (s : Sender) : Bool := authorized p { s with mtcProvider := none }

@[req "REQ-29503-5.6.2.5.3-006"]
theorem read_skips_mtc (p : Policy) (s : Sender) (h : s.mtcProvider = none) :
    authorizedAf p s = authorized p s := by
  unfold authorizedAf
  cases s
  simp_all

def notAllowed : Failure := ⟨403, "AF_NOT_AUTHORIZED"⟩
def userNotFound : Failure := ⟨404, "USER_NOT_FOUND"⟩
def groupNotFound : Failure := ⟨404, "GROUP_IDENTIFIER_NOT_FOUND"⟩
def dataNotFound : Failure := ⟨404, "DATA_NOT_FOUND"⟩
def modificationNotAllowed : Failure := ⟨403, "MODIFICATION_NOT_ALLOWED"⟩

/-! ## Parameter provisioning data of a UE (clause 5.6.2.2.2) -/

structure UeState where
  exists_ : Bool := true
  registered : Bool := true
  mpsSubscribed : Bool := false
  /-- The provisioned parameters. -/
  ppData : Option String := none
  deriving DecidableEq, Repr

structure ExpectedBehaviour where
  confidence : Nat
  accuracy : Nat
  deriving DecidableEq, Repr

/-- Thresholds that received expected UE behaviour data must reach. -/
structure Thresholds where
  confidence : Nat := 0
  accuracy : Nat := 0
  deriving DecidableEq, Repr

inductive Answer where
  | ok
  | created
  | noContent
  /-- Partial success with a cause, such as an insufficient confidence level. -/
  | partialSuccess (cause : String)
  deriving DecidableEq, Repr

/-- The threshold criteria of expected UE behaviour data. -/
@[req "REQ-29503-5.6.2.2.2-005" "REQ-29503-5.6.2.2.2-007"]
def thresholdCheck (t : Thresholds) (b : ExpectedBehaviour) : Option String :=
  if b.confidence < t.confidence then some "confidence level not sufficient"
  else if b.accuracy < t.accuracy then some "accuracy level not sufficient"
  else none

structure UePatch where
  data : String
  mpsMessaging : Bool := false
  behaviour : Option ExpectedBehaviour := none
  deriving DecidableEq, Repr

/-- A PATCH of the parameter provisioning data of a UE. -/
@[req "REQ-29503-5.6.2.2.2-001" "REQ-29503-5.6.2.2.2-006" "REQ-29503-5.6.2.2.2-008"
  "REQ-29503-5.6.2.2.2-009"]
def patchUe (p : Policy) (t : Thresholds) (s : Sender) (u : UeState) (q : UePatch) :
    Reply (UeState × Answer) :=
  if !u.exists_ then .error userNotFound
  else if !authorized p s then .error notAllowed
  else if q.mpsMessaging && !u.mpsSubscribed then .error modificationNotAllowed
  else
    match q.behaviour.bind (thresholdCheck t) with
    | some cause => .ok (u, .partialSuccess cause)
    | none => .ok ({ u with ppData := some q.data }, .noContent)

theorem patchUe_unauthorized (p : Policy) (t : Thresholds) (s : Sender) (u : UeState) (q : UePatch)
    (hu : u.exists_ = true) (ha : authorized p s = false) :
    patchUe p t s u q = .error notAllowed := by
  simp [patchUe, hu, ha]

theorem patchUe_below_threshold (p : Policy) (t : Thresholds) (s : Sender) (u : UeState)
    (q : UePatch) (c : String) (hu : u.exists_ = true) (ha : authorized p s = true)
    (hm : q.mpsMessaging = false) (hc : q.behaviour.bind (thresholdCheck t) = some c) :
    patchUe p t s u q = .ok (u, .partialSuccess c) := by
  simp [patchUe, hu, ha, hm, hc]

/-! ## Steering of roaming information (clause 5.6.2.2.4) -/

structure SorState where
  /-- SoR information waiting to be sent: the integrity protected payload. -/
  pending : Option String := none
  amfSubscribed : Bool := false
  deriving DecidableEq, Repr

inductive SorAction where
  | ausfProtect (info : String)
  | notifyAmf (protected_ : String)
  deriving DecidableEq, Repr

/-- The UDM protects the information with the AUSF and conveys it to the AMF that
subscribed; then, or when no AMF subscribed, it deletes the information. -/
@[req "REQ-29503-5.6.2.2.4-001" "REQ-29503-5.6.2.2.4-002"]
def provideSor (protect : String → String) (info : String) (s : SorState) :
    SorState × List SorAction :=
  ({ s with pending := none },
    .ausfProtect info :: (if s.amfSubscribed then [.notifyAmf (protect info)] else []))

theorem sor_deleted (f : String → String) (i : String) (s : SorState) :
    (provideSor f i s).1.pending = none := rfl

theorem sor_to_amf (f : String → String) (i : String) (s : SorState) (h : s.amfSubscribed = true) :
    .notifyAmf (f i) ∈ (provideSor f i s).2 := by
  simp [provideSor, h]

@[req "REQ-29503-5.6.2.2.4-003" "REQ-29503-5.6.2.2.4-004"]
def sorCheck (u : UeState) : Reply Unit :=
  if !u.exists_ then .error userNotFound
  else if !u.registered then .error ⟨403, "UE_NOT_REGISTERED"⟩
  else .ok ()

/-! ## AF entries (clauses 5.6.2.2.5, 5.6.2.3.3, 5.6.2.4.3 and 5.6.2.5.3) -/

/-- The UE, group of UEs or any UE that an entry applies to (the `ueId` variable).
For slice usage control it names the UEs that the slice serves. -/
structure Key where
  ueId : String
  afInstanceId : String
  deriving DecidableEq, Repr

abbrev Entries := List (Key × String)

def Entries.find (e : Entries) (k : Key) : Option String := (e.lookup k)

@[req "REQ-29503-5.6.2.2.5-001" "REQ-29503-5.6.2.2.5-002" "REQ-29503-5.6.2.3.3-001"
  "REQ-29503-5.6.2.3.3-002"]
def keyOf (ueId afInstanceId : String) : Key := ⟨ueId, afInstanceId⟩

/-- The entry stored for slice usage control is keyed by the UEs served. -/
@[req "REQ-29503-5.6.2.2.5-004" "REQ-29503-5.6.2.3.3-004" "REQ-29503-5.6.2.4.3-003"
  "REQ-29503-5.6.2.5.3-003"]
def sliceKey (servedUes afInstanceId : String) : Key := keyOf servedUes afInstanceId

/-- A PUT: `201` with the new entry, or `204` when it replaces one. -/
@[req "REQ-29503-5.6.2.2.5-003" "REQ-29503-5.6.2.2.5-008" "REQ-29503-5.6.2.3.3-003"
  "REQ-29503-5.6.2.3.3-008"]
def putEntry (p : Policy) (s : Sender) (k : Key) (v : String) (e : Entries) :
    Reply (Entries × Answer) :=
  if !authorized p s then .error notAllowed
  else .ok ((k, v) :: e.filter (·.1 != k), if (e.find k).isSome then .noContent else .created)

theorem putEntry_stored (p : Policy) (s : Sender) (k : Key) (v : String) (e e' : Entries)
    (a : Answer) (h : putEntry p s k v e = .ok (e', a)) : e'.find k = some v := by
  unfold putEntry at h
  split at h
  · cases h
  injection h with h
  obtain ⟨rfl, _⟩ := Prod.mk.inj h
  simp [Entries.find, List.lookup]

@[req "REQ-29503-5.6.2.3.3-009" "REQ-29503-5.6.2.4.3-008" "REQ-29503-5.6.2.5.3-008"]
theorem putEntry_refused (p : Policy) (s : Sender) (k : Key) (v : String) (e : Entries)
    (h : authorized p s = false) : putEntry p s k v e = .error notAllowed := by
  simp [putEntry, h]

@[req "REQ-29503-5.6.2.4.3-001" "REQ-29503-5.6.2.4.3-002" "REQ-29503-5.6.2.4.3-007"
  "REQ-29503-5.6.2.4.3-009"]
def deleteEntry (p : Policy) (s : Sender) (k : Key) (e : Entries) : Reply Entries :=
  if !authorized p s then .error notAllowed
  else if (e.find k).isNone then .error dataNotFound
  else .ok (e.filter (·.1 != k))

theorem deleteEntry_removes (p : Policy) (s : Sender) (k : Key) (e e' : Entries)
    (h : deleteEntry p s k e = .ok e') : ∀ x ∈ e', x.1 ≠ k := by
  unfold deleteEntry at h
  split at h
  · cases h
  split at h
  · cases h
  injection h with h
  subst h
  intro x hx
  simp only [List.mem_filter] at hx
  simpa using hx.2

@[req "REQ-29503-5.6.2.5.3-001" "REQ-29503-5.6.2.5.3-002" "REQ-29503-5.6.2.5.3-007"
  "REQ-29503-5.6.2.5.3-009"]
def getEntry (p : Policy) (s : Sender) (k : Key) (e : Entries) : Reply String :=
  if !authorizedAf p s then .error notAllowed
  else match e.find k with
    | some v => .ok v
    | none => .error dataNotFound

/-- A failed request on an entry returns the status with a `ProblemDetails` body. -/
@[req "REQ-29503-5.6.2.2.5-009" "REQ-29503-5.6.2.3.3-010" "REQ-29503-5.6.2.2.2-010"]
def failureBody : Failure → ErrorBody := errorBody

/-! ## Parameter provisioning data (clause 5.6.2.5.5) -/

@[req "REQ-29503-5.6.2.5.5-001" "REQ-29503-5.6.2.5.5-002" "REQ-29503-5.6.2.5.5-003"
  "REQ-29503-5.6.2.5.5-004"]
def getPpData (u : UeState) : Reply String :=
  match u.ppData with
  | some d => .ok d
  | none => .error dataNotFound

theorem getPpData_patched (p : Policy) (t : Thresholds) (s : Sender) (u u' : UeState) (q : UePatch)
    (h : patchUe p t s u q = .ok (u', .noContent)) : getPpData u' = .ok q.data := by
  unfold patchUe at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · injection h with h
    cases (Prod.mk.inj h).2
  · injection h with h
    obtain ⟨rfl, _⟩ := Prod.mk.inj h
    rfl

/-! ## 5G VN and MBS groups (clauses 5.6.2.2.3, 5.6.2.2.6, 5.6.2.3 to 5.6.2.5) -/

structure Group where
  extGroupId : String
  /-- The AF that created the group. -/
  owner : String
  config : String
  deriving DecidableEq, Repr

abbrev Groups := List Group

def Groups.find (g : Groups) (id : String) : Option Group := List.find? (·.extGroupId == id) g

@[req "REQ-29503-5.6.2.3.2-002" "REQ-29503-5.6.2.3.4-002"]
def createGroup (p : Policy) (s : Sender) (id config : String) (g : Groups) :
    Reply (Groups × Answer) :=
  if !authorized p s then .error notAllowed
  else .ok ({ extGroupId := id, owner := s.afId.getD "", config } ::
    g.filter (·.extGroupId != id), .created)

@[req "REQ-29503-5.6.2.2.3-002" "REQ-29503-5.6.2.2.3-003" "REQ-29503-5.6.2.2.6-002"
  "REQ-29503-5.6.2.2.6-003"]
def patchGroup (p : Policy) (s : Sender) (id config : String) (g : Groups) : Reply Groups :=
  match g.find id with
  | none => .error groupNotFound
  | some _ =>
    if !authorized p s then .error notAllowed
    else .ok (g.map fun x => if x.extGroupId == id then { x with config } else x)

@[req "REQ-29503-5.6.2.4.2-002" "REQ-29503-5.6.2.4.2-003" "REQ-29503-5.6.2.4.4-002"
  "REQ-29503-5.6.2.4.4-003"]
def deleteGroup (p : Policy) (s : Sender) (id : String) (g : Groups) : Reply Groups :=
  match g.find id with
  | none => .error groupNotFound
  | some _ =>
    if !authorized p s then .error notAllowed
    else .ok (g.filter (·.extGroupId != id))

/-- Only the AF that created a group may read it. -/
@[req "REQ-29503-5.6.2.5.2-001" "REQ-29503-5.6.2.5.2-002" "REQ-29503-5.6.2.5.4-001"
  "REQ-29503-5.6.2.5.4-002"]
def getGroup (s : Sender) (id : String) (g : Groups) : Reply Group :=
  match g.find id with
  | none => .error groupNotFound
  | some x => if s.afId == some x.owner then .ok x else .error notAllowed

theorem getGroup_owner (s : Sender) (id : String) (g : Groups) (x : Group)
    (h : getGroup s id g = .ok x) : s.afId = some x.owner := by
  unfold getGroup at h
  split at h
  · cases h
  split at h
  · rename_i hb
    injection h with h
    subst h
    simpa using hb
  · cases h

theorem createGroup_then_get (p : Policy) (s : Sender) (a id config : String) (g g' : Groups)
    (r : Answer) (hs : s.afId = some a) (h : createGroup p s id config g = .ok (g', r)) :
    getGroup s id g' = .ok { extGroupId := id, owner := a, config } := by
  unfold createGroup at h
  split at h
  · cases h
  injection h with h
  obtain ⟨rfl, _⟩ := Prod.mk.inj h
  simp [getGroup, Groups.find, hs]

/-- Failed group requests return the status with a `ProblemDetails` body. -/
@[req "REQ-29503-5.6.2.2.3-004" "REQ-29503-5.6.2.2.4-005" "REQ-29503-5.6.2.2.6-004"
  "REQ-29503-5.6.2.3.2-003"]
def failureBodyGroups := failureBody

@[req "REQ-29503-5.6.2.3.4-003" "REQ-29503-5.6.2.4.2-004" "REQ-29503-5.6.2.4.4-004"
  "REQ-29503-5.6.2.5.2-003"]
def failureBodyDeletion := failureBody

@[req "REQ-29503-5.6.2.5.4-003"]
def failureBodyRead := failureBody

end FiveGLean.TS29503.Pp
