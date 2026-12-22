/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Selection

/-!
# TS 29.531: `Nnssf_NSSAIAvailability`, availability information

The AMF replaces (PUT), updates (PATCH) and deletes the S-NSSAIs it supports per
TA, and the NSSF answers with the availability it authorizes (clauses 5.3.2.2,
5.3.2.6, 5.3.2.7, 6.2.3.2 and 6.2.6). The JSON Patch document is modelled by the
operations it can express on the availability data.
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec
open FiveGLean.TS29571.Part2 (ExtSnssai)
open FiveGLean.TS29571.Part2.Sub2Deps (Snssai PlmnId Tai)

/-! ## Data types (clause 6.2.6.2) -/

structure RestrictedSnssai where
  homePlmnId : PlmnId
  sNssaiList : List ExtSnssai
  homePlmnIdList : List PlmnId := []
  roamingRestriction : Bool := false
  deriving DecidableEq, Repr

structure SupportedData where
  tai : Tai
  supportedSnssaiList : List ExtSnssai
  taiList : List Tai := []
  taiRangeList : List TaiRange := []
  nsagInfos : List NsagInfo := []
  deriving DecidableEq, Repr

structure AuthorizedData where
  tai : Tai
  supportedSnssaiList : List ExtSnssai
  restrictedSnssaiList : List RestrictedSnssai := []
  taiList : List Tai := []
  taiRangeList : List TaiRange := []
  nsagInfos : List NsagInfo := []
  deriving DecidableEq, Repr

structure AvailabilityInfo where
  data : List SupportedData
  supportedFeatures : Option (List AvFeature) := none
  amfSetId : Option String := none
  deriving DecidableEq, Repr

structure AuthorizedInfo where
  data : List AuthorizedData
  supportedFeatures : Option (List AvFeature) := none
  deriving DecidableEq, Repr

/-- The S-NSSAIs an information element says the consumer (and the 5G-AN)
supports, per TA. -/
@[req "REQ-29531-6.2.6.2.2-001"]
def AvailabilityInfo.perTai (i : AvailabilityInfo) : List (Tai × List ExtSnssai) :=
  i.data.map fun d => (d.tai, d.supportedSnssaiList)

/-- `taiList` never repeats the TAI of `tai`; a range may contain it. -/
def SupportedData.wellFormed (d : SupportedData) : Bool :=
  !d.supportedSnssaiList.isEmpty && !d.taiList.contains d.tai

/-- The data carries the identifier of the tracking area and its S-NSSAIs. -/
@[req "REQ-29531-6.2.6.2.3-001" "REQ-29531-6.2.6.2.3-002"]
theorem SupportedData.wellFormed_nonempty (d : SupportedData) (h : d.wellFormed = true) :
    d.supportedSnssaiList ≠ [] ∧ d.tai ∉ d.taiList := by
  simpa [SupportedData.wellFormed] using h

/-- The TAs an entry stands for: its TAI, the listed ones and those of the
ranges. -/
@[req "REQ-29531-6.2.6.2.3-003" "REQ-29531-6.2.6.2.3-004"]
def SupportedData.covers (d : SupportedData) (t : Tai) : Bool :=
  decide (d.tai = t) || d.taiList.contains t || d.taiRangeList.any (·.contains t)

/-- NSAG associations are carried per entry. -/
@[req "REQ-29531-6.2.6.2.3-005"]
def SupportedData.nsagOf (d : SupportedData) (s : Snssai) : List Nat :=
  (d.nsagInfos.filter (·.snssaiList.contains s)).flatMap (·.nsagIds)

/-- The additional TAIs and ranges of an authorized entry. -/
@[req "REQ-29531-6.2.6.2.4-005" "REQ-29531-6.2.6.2.4-006"]
def AuthorizedData.covers (d : AuthorizedData) (t : Tai) : Bool :=
  decide (d.tai = t) || d.taiList.contains t || d.taiRangeList.any (·.contains t)

/-- Whether restricted S-NSSAIs apply to a home PLMN. With `roamingRestriction`
they apply to all roaming partners and `homePlmnId` is ignored. -/
@[req "REQ-29531-6.2.6.2.5-001" "REQ-29531-6.2.6.2.5-002"]
def RestrictedSnssai.appliesTo (r : RestrictedSnssai) (p : PlmnId) : Bool :=
  r.roamingRestriction || decide (r.homePlmnId = p) || r.homePlmnIdList.contains p

@[req "REQ-29531-6.2.6.2.5-003" "REQ-29531-6.2.6.2.5-004" "REQ-29531-6.2.6.2.5-005"]
theorem RestrictedSnssai.appliesTo_all (r : RestrictedSnssai) (p : PlmnId)
    (h : r.roamingRestriction = true) : r.appliesTo p = true := by
  simp [RestrictedSnssai.appliesTo, h]

/-- Sending `supportedFeatures` in the info when some feature is supported. -/
@[req "REQ-29531-6.2.6.2.2-002" "REQ-29531-6.2.6.2.6-001" "REQ-29531-6.2.6.2.8-011"]
def featuresAttribute (supported : List AvFeature) : Option (List AvFeature) :=
  if supported.isEmpty then none else some supported

@[req "REQ-29531-6.2.6.2.2-003" "REQ-29531-6.2.6.2.2-004"]
def AvailabilityInfo.amfSetOk (i : AvailabilityInfo) : Bool := i.amfSetId.all amfSetIdOk

/-! ## The NSSF side -/

/-- NSSF policy and stored availability. `restrictions` gives the restricted
S-NSSAIs per TA. -/
structure AvState where
  plmnSupported : List Snssai := []
  restrictions : List (Tai × RestrictedSnssai) := []
  unauthorized : List NfInstanceId := []
  features : List AvFeature := [.onssai, .sumod, .eanan, .es3xx, .satas, .nsiun, .nsrp]
  store : List (NfInstanceId × AvailabilityInfo) := []
  deriving Repr

def AvState.lookup (st : AvState) (nf : NfInstanceId) : Option AvailabilityInfo :=
  (st.store.find? (·.1 == nf)).map (·.2)

def AvState.put (st : AvState) (nf : NfInstanceId) (i : AvailabilityInfo) : AvState :=
  { st with store := (nf, i) :: st.store.filter (·.1 != nf) }

def AvState.erase (st : AvState) (nf : NfInstanceId) : AvState :=
  { st with store := st.store.filter (·.1 != nf) }

/-- Authorized availability of one entry: the supported S-NSSAIs of the PLMN and
the restrictions of the TA; `none` when no S-NSSAI is authorized. -/
def authorizeEntry (st : AvState) (d : SupportedData) : Option AuthorizedData :=
  let sup := d.supportedSnssaiList.filter fun s => st.plmnSupported.contains s.snssai
  if sup.isEmpty then none
  else some
    { tai := d.tai, supportedSnssaiList := sup,
      restrictedSnssaiList := (st.restrictions.filter (decide <| ·.1 = d.tai)).map (·.2),
      taiList := d.taiList, taiRangeList := d.taiRangeList, nsagInfos := d.nsagInfos }

def authorize (st : AvState) (l : List SupportedData) : List AuthorizedData :=
  l.filterMap (authorizeEntry st)

/-- A TA with no authorized S-NSSAI is absent from the response. -/
@[req "REQ-29531-5.3.2.2.1-010"]
theorem authorize_nonempty (st : AvState) (l : List SupportedData) (a : AuthorizedData)
    (h : a ∈ authorize st l) : a.supportedSnssaiList ≠ [] := by
  simp only [authorize, List.mem_filterMap] at h
  obtain ⟨d, -, hd⟩ := h
  unfold authorizeEntry at hd
  dsimp only at hd
  split at hd
  · cases hd
  · rename_i hne
    injection hd with hd
    subst hd
    simpa using hne

/-- The authorized S-NSSAIs are among those the AMF supports and the PLMN. -/
@[req "REQ-29531-6.2.6.2.4-001" "REQ-29531-6.2.6.2.4-002"]
theorem authorize_sound (st : AvState) (l : List SupportedData) (a : AuthorizedData)
    (h : a ∈ authorize st l) : ∃ d ∈ l, a.tai = d.tai ∧ ∀ s ∈ a.supportedSnssaiList,
      s ∈ d.supportedSnssaiList ∧ st.plmnSupported.contains s.snssai = true := by
  simp only [authorize, List.mem_filterMap] at h
  obtain ⟨d, hm, hd⟩ := h
  unfold authorizeEntry at hd
  dsimp only at hd
  split at hd
  · cases hd
  · injection hd with hd
    subst hd
    exact ⟨d, hm, rfl, fun s hs => by simpa [List.mem_filter] using hs⟩

/-- Restricted S-NSSAIs, set by the NSSF only; without them nothing is
restricted. -/
@[req "REQ-29531-6.2.6.2.4-003" "REQ-29531-6.2.6.2.4-004" "REQ-29531-6.2.6.2.4-007"]
theorem authorizeEntry_restrictions (st : AvState) (d : SupportedData) (a : AuthorizedData)
    (h : authorizeEntry st d = some a) :
    a.restrictedSnssaiList = (st.restrictions.filter (decide <| ·.1 = d.tai)).map (·.2) ∧
      a.nsagInfos = d.nsagInfos := by
  unfold authorizeEntry at h
  dsimp only at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact ⟨rfl, rfl⟩

/-! ## Replies and operations -/

inductive AvReply where
  | ok (info : AuthorizedInfo)
  | noContent
  | accepted (acceptEncoding : String)
  | problem (status : Nat) (cause : String)
  deriving DecidableEq, Repr

/-- `204` when nothing is authorized, else `200` with the whole authorized
availability. -/
def answerAvailability (st : AvState) (i : AvailabilityInfo) : AvReply :=
  let a := authorize st i.data
  if a.isEmpty then .noContent
  else .ok { data := a, supportedFeatures := availabilitySupported i.supportedFeatures st.features }

def unsupportedProvided (st : AvState) (i : AvailabilityInfo) : Bool :=
  i.data.any fun d => d.supportedSnssaiList.any fun s => !st.plmnSupported.contains s.snssai

/-- `PUT /nssai-availability/{nfId}`: replace or create. -/
@[req "REQ-29531-5.3.2.2.1-003" "REQ-29531-5.3.2.2.1-004" "REQ-29531-5.3.2.2.1-005"]
def avPut (st : AvState) (nf : NfInstanceId) (i : AvailabilityInfo) : AvState × AvReply :=
  if st.unauthorized.contains nf then (st, .problem 403 "NOT_AUTHORIZED")
  else if unsupportedProvided st i then (st, .problem 403 "SNSSAI_NOT_SUPPORTED")
  else if i.data.isEmpty || !i.data.all (·.wellFormed) then
    (st, .problem 400 "MANDATORY_IE_INCORRECT")
  else (st.put nf i, answerAvailability st i)

/-- One instruction of a `PatchDocument` on the availability information. -/
inductive PatchOp where
  | addEntry (d : SupportedData)
  | removeEntry (tai : Tai)
  | addSnssai (tai : Tai) (s : ExtSnssai)
  | removeSnssai (tai : Tai) (s : ExtSnssai)
  | replaceNsag (tai : Tai) (nsag : List NsagInfo)
  deriving DecidableEq, Repr

def onTai (t : Tai) (f : SupportedData → SupportedData) (l : List SupportedData) :
    List SupportedData :=
  l.map fun d => if d.tai = t then f d else d

/-- Applies one instruction; entries left without S-NSSAI disappear. -/
@[req "REQ-29531-5.3.2.2.1-007" "REQ-29531-5.3.2.2.1-008"]
def PatchOp.apply (l : List SupportedData) : PatchOp → List SupportedData
  | .addEntry d => l.filter (decide <| ·.tai ≠ d.tai) ++ [d]
  | .removeEntry t => l.filter (decide <| ·.tai ≠ t)
  | .addSnssai t s => onTai t (fun d => { d with
      supportedSnssaiList := d.supportedSnssaiList ++ [s] }) l
  | .removeSnssai t s => (onTai t (fun d => { d with
      supportedSnssaiList := d.supportedSnssaiList.filter (decide <| · ≠ s) }) l).filter
        (!·.supportedSnssaiList.isEmpty)
  | .replaceNsag t n => onTai t (fun d => { d with nsagInfos := n }) l

def applyPatch (i : AvailabilityInfo) (ops : List PatchOp) : AvailabilityInfo :=
  { i with data := ops.foldl PatchOp.apply i.data }

/-- `PATCH /nssai-availability/{nfId}`. -/
@[req "REQ-29531-5.3.2.2.1-006"]
def avPatch (st : AvState) (nf : NfInstanceId) (ops : List PatchOp) : AvState × AvReply :=
  if st.unauthorized.contains nf then (st, .problem 403 "NOT_AUTHORIZED")
  else match st.lookup nf with
    | none => (st, .problem 404 "RESOURCE_NOT_FOUND")
    | some i =>
      let i' := applyPatch i ops
      if unsupportedProvided st i' then (st, .problem 403 "SNSSAI_NOT_SUPPORTED")
      else (st.put nf i', answerAvailability st i')

/-- `DELETE /nssai-availability/{nfId}` removes what the NF stored. -/
@[req "REQ-29531-5.3.2.6.1-001" "REQ-29531-5.3.2.6.1-002" "REQ-29531-5.3.2.6.1-003"]
def avDelete (st : AvState) (nf : NfInstanceId) : AvState × AvReply :=
  match st.lookup nf with
  | none => (st, .problem 404 "RESOURCE_NOT_FOUND")
  | some _ => (st.erase nf, .noContent)

/-- `OPTIONS` on the resource: `200` with `Accept-Encoding`. -/
@[req "REQ-29531-5.3.2.7.1-001" "REQ-29531-5.3.2.7.1-002"]
def avOptions : Nat × AvReply := (200, .accepted acceptEncoding)

/-! ## Properties -/

theorem AvState.lookup_erase (st : AvState) (nf : NfInstanceId) : (st.erase nf).lookup nf = none := by
  have : (st.store.filter (·.1 != nf)).find? (·.1 == nf) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  simp [AvState.lookup, AvState.erase, this]

/-- After a deletion the resource is gone. -/
theorem avDelete_twice (st : AvState) (nf : NfInstanceId) (i : AvailabilityInfo)
    (h : st.lookup nf = some i) :
    (avDelete (avDelete st nf).1 nf).2 = .problem 404 "RESOURCE_NOT_FOUND" := by
  simp [avDelete, h, AvState.lookup_erase]

theorem AvState.lookup_put (st : AvState) (nf : NfInstanceId) (i : AvailabilityInfo) :
    (st.put nf i).lookup nf = some i := by
  simp [AvState.lookup, AvState.put]

/-- A successful PUT stores the information it answers about. -/
@[req "REQ-29531-5.3.2.2.1-001" "REQ-29531-5.3.2.2.1-002"]
theorem avPut_stores (st : AvState) (nf : NfInstanceId) (i : AvailabilityInfo)
    (a : AuthorizedInfo) (h : (avPut st nf i).2 = .ok a) :
    (avPut st nf i).1.lookup nf = some i ∧ a.data = authorize st i.data := by
  unfold avPut answerAvailability at h ⊢
  dsimp only at h ⊢
  by_cases h1 : st.unauthorized.contains nf = true
  · rw [ite_eq_left h1] at h; cases h
  by_cases h2 : unsupportedProvided st i = true
  · rw [ite_eq_right h1, ite_eq_left h2] at h; cases h
  by_cases h3 : (i.data.isEmpty || !i.data.all (·.wellFormed)) = true
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h; cases h
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h ⊢
  refine ⟨AvState.lookup_put _ _ _, ?_⟩
  dsimp only at h
  split at h
  · cases h
  · injection h with h
    subst h
    rfl

/-- `204 No content` exactly when the authorized availability is empty; `200`
carries all of it. -/
@[req "REQ-29531-5.3.2.2.1-009" "REQ-29531-6.2.3.2.3.1-002"]
theorem answerAvailability_noContent (st : AvState) (i : AvailabilityInfo) :
    answerAvailability st i = .noContent ↔ authorize st i.data = [] := by
  unfold answerAvailability
  dsimp only
  split
  · rename_i h; exact ⟨fun _ => by simpa using h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun e => by (cases e), fun e => by simp [e] at h⟩

/-- A PATCH that changes the authorized availability returns it. -/
@[req "REQ-29531-6.2.3.2.3.2-002"]
theorem avPatch_returns (st : AvState) (nf : NfInstanceId) (ops : List PatchOp)
    (i : AvailabilityInfo) (hu : st.unauthorized.contains nf = false) (h : st.lookup nf = some i)
    (hs : unsupportedProvided st (applyPatch i ops) = false) :
    (avPatch st nf ops).2 = answerAvailability st (applyPatch i ops) := by
  have hu' : nf ∉ st.unauthorized := by simpa using hu
  simp [avPatch, hu', h, hs]

/-- The answers of the three methods are the statuses of their tables. -/
def AvReply.status : AvReply → Nat
  | .ok _ => 200
  | .noContent => 204
  | .accepted _ => 200
  | .problem s _ => s

/-- Response codes of PUT (Table 6.2.3.2.3.1-2). -/
@[req "REQ-29531-6.2.3.2.3.1-001"]
theorem avPut_status (st : AvState) (nf : NfInstanceId) (i : AvailabilityInfo) :
    (avPut st nf i).2.status = 200 ∨ (avPut st nf i).2.status = 204 ∨
      (avPut st nf i).2.status = 400 ∨ (avPut st nf i).2.status = 403 := by
  unfold avPut answerAvailability
  dsimp only
  repeat' split
  all_goals simp [AvReply.status]

@[req "REQ-29531-6.2.3.2.3.2-001"]
theorem avPatch_status (st : AvState) (nf : NfInstanceId) (ops : List PatchOp) :
    (avPatch st nf ops).2.status ∈ [200, 204, 403, 404] := by
  unfold avPatch answerAvailability
  dsimp only
  repeat' split
  all_goals simp [AvReply.status]

@[req "REQ-29531-6.2.3.2.3.3-001"]
theorem avDelete_status (st : AvState) (nf : NfInstanceId) :
    (avDelete st nf).2.status ∈ [204, 404] := by
  unfold avDelete
  split <;> simp [AvReply.status]

/-- The causes of the 403 of PUT and PATCH, and of the 404 of PATCH and DELETE,
are in the error table. -/
@[req "REQ-29531-6.2.3.2.3.1-003" "REQ-29531-6.2.3.2.3.2-003"]
theorem forbidden_availability_causes :
    availabilityCauseOk 403 "SNSSAI_NOT_SUPPORTED" = true ∧
      availabilityCauseOk 403 "NOT_AUTHORIZED" = true := by decide

@[req "REQ-29531-6.2.3.2.3.2-004" "REQ-29531-6.2.3.2.3.3-002"]
theorem resourceNotFound_cause : availabilityCauseOk 404 "RESOURCE_NOT_FOUND" = true := by decide

/-- The resource of one NF and its URI variables. -/
@[req "REQ-29531-6.2.3.2.2-001"]
def availabilityResource : String × List String :=
  ("/nssai-availability/{nfId}", ["apiRoot", "apiVersion", "nfId"])

/-- `OPTIONS` answers 200, may be redirected, and otherwise returns 405 or 501.
The clause cites wrong table numbers, see AMB-2953101. -/
@[req "REQ-29531-6.2.3.5.3.1-001" "REQ-29531-6.2.3.5.3.1-002"]
def optionsStatusOk (status : Nat) : Bool := [200, 307, 308, 405, 501].contains status

@[req "REQ-29531-6.2.3.5.2-001"]
def optionsResource : String × List String := ("/nssai-availability", ["apiRoot", "apiVersion"])

/-- Failures and redirections of the availability operations. -/
@[req "REQ-29531-5.3.2.2.1-011" "REQ-29531-5.3.2.6.1-004" "REQ-29531-5.3.2.7.1-003"]
def availabilityFailureOk (status : Nat) : Bool :=
  [307, 308, 403, 404].contains status || errorOk .put status

end FiveGLean.TS29531
