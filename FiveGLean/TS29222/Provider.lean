/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Core
import FiveGLean.TS29222.Http

/-!
# TS 29.222 clause 5.11: registration of API provider domain functions

`CAPIF_API_Provider_Management_API` with the constraints of clause 8.9.4.

## Main results

* `register_assigns_identifiers`: every function of an accepted registration gets an identifier
  and the requested role.
* `deregister_removes_roles`: after deregistration the functions of the domain have no role.
* `deregister_keeps_published`: the published APIs of the domain stay in the registry: no
  clause removes them.
-/

namespace FiveGLean.TS29222

/-! ## Requests -/

/-- Registration is a POST of the enrolment details by the API management function. -/
@[req "REQ-29222-5.11.2.2.2-001" "REQ-29222-5.11.2.2.2-002"]
def registerRequest : Request :=
  { method := .post, uri := "{apiRoot}/api-provider-management/v1/registrations",
    body := some "APIProviderEnrolmentDetails" }

/-- Updates replace all properties with a PUT on the registration resource; a PATCH modifies it
when `PatchUpdate` is supported. -/
@[req "REQ-29222-5.11.2.3.2-001" "REQ-29222-5.11.2.3.2-003" "REQ-29222-5.11.2.3.2-004"
  "REQ-29222-5.11.2.3.2-005"]
def providerUpdateRequests (patchUpdate : Bool) : List Request :=
  { method := .put, uri := "{apiRoot}/api-provider-management/v1/registrations/{registrationId}",
    body := some "APIProviderEnrolmentDetails" } ::
  if patchUpdate then
    [{ method := .patch,
       uri := "{apiRoot}/api-provider-management/v1/registrations/{registrationId}",
       body := some "APIProviderEnrolmentDetailsPatch" }]
  else []

/-- Deregistration is a DELETE of the registration resource. -/
@[req "REQ-29222-5.11.2.4.2-001"]
def deregisterRequest : Request :=
  { method := .delete,
    uri := "{apiRoot}/api-provider-management/v1/registrations/{registrationId}" }

/-! ## Constraints on the data types -/

/-- The registration request: no domain identifier, the security information, every function
with its public key, role and no identifier. -/
@[req "REQ-29222-8.9.4.2.2-002" "REQ-29222-8.9.4.2.2-004" "REQ-29222-8.9.4.2.3-005"]
def APIProviderEnrolmentDetails.validRequest (d : APIProviderEnrolmentDetails) : Bool :=
  d.apiProvDomId.isNone && !d.regSec.isEmpty && !d.apiProvFuncs.isEmpty &&
    d.apiProvFuncs.all (·.apiProvFuncId.isNone)

/-- Every other message carries the identifiers. -/
@[req "REQ-29222-8.9.4.2.2-003" "REQ-29222-8.9.4.2.3-006"]
def APIProviderEnrolmentDetails.identified (d : APIProviderEnrolmentDetails) : Bool :=
  d.apiProvDomId.isSome && d.apiProvFuncs.all (·.apiProvFuncId.isSome)

/-- A function can be registered when it brings its public key in the registration
information. -/
@[req "REQ-29222-8.9.4.2.3-001"]
def APIProviderFunctionDetails.registrable (f : APIProviderFunctionDetails) : Bool :=
  !f.regInfo.isEmpty

/-! ## Registration -/

/-- Assigns consecutive identifiers. -/
def assignFrom (n : Id) : List APIProviderFunctionDetails → List APIProviderFunctionDetails
  | [] => []
  | f :: fs => { f with apiProvFuncId := some n } :: assignFrom (n + 1) fs

theorem assignFrom_roles (n : Id) (l : List APIProviderFunctionDetails) :
    (assignFrom n l).map (·.apiProvFuncRole) = l.map (·.apiProvFuncRole) := by
  induction l generalizing n with
  | nil => rfl
  | cons f fs ih => simp [assignFrom, ih]

theorem assignFrom_identified (n : Id) (l : List APIProviderFunctionDetails) :
    ∀ f ∈ assignFrom n l, f.apiProvFuncId.isSome = true := by
  induction l generalizing n with
  | nil => intro f hf; simp [assignFrom] at hf
  | cons x xs ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · exact ih _ f hf

/-- The identifiers and roles that the CCF registers. -/
@[req "REQ-29222-8.9.4.2.3-004"]
def rolesOf (l : List APIProviderFunctionDetails) : List (Id × ApiProviderFuncRole) :=
  l.filterMap fun f => f.apiProvFuncId.map fun i => (i, f.apiProvFuncRole)

/-- The reason reported when some functions cannot be registered. -/
@[req "REQ-29222-8.9.4.2.2-005"]
def failReasonOf (refused : List APIProviderFunctionDetails) : Option String :=
  if refused.isEmpty then none else some (toString refused.length)

/-- The registration response: the domain profile with the assigned identifiers, and the failure
information. -/
@[req "REQ-29222-8.9.4.2.3-002"]
def registrationAnswer (n : Id) (d : APIProviderEnrolmentDetails) : APIProviderEnrolmentDetails :=
  { d with apiProvDomId := some n,
           apiProvFuncs := assignFrom (n + 1) (d.apiProvFuncs.filter (·.registrable)),
           failReason := failReasonOf (d.apiProvFuncs.filter (!·.registrable)) }

/-- `RegisterAPIProvider`: `201` with the profile; `403` when the security information does not
authorize the request; `400` for an ill formed request. -/
@[req "REQ-29222-5.11.2.2.2-004" "REQ-29222-5.11.2.2.2-006" "REQ-29222-5.11.2.2.2-007"
  "REQ-29222-5.11.2.2.2-005"]
def Ccf.registerProvider (s : Ccf) (authorized : String → Bool)
    (d : APIProviderEnrolmentDetails) : Ccf × Except Err APIProviderEnrolmentDetails :=
  if !authorized d.regSec then (s, .error ⟨403, none⟩)
  else if !d.validRequest then (s, .error ⟨400, none⟩)
  else
    let a := registrationAnswer s.next d
    ({ s with next := s.next + 1 + a.apiProvFuncs.length,
              providers := { apiProvDomId := s.next, funcs := rolesOf a.apiProvFuncs } ::
                s.providers }, .ok a)

/-- Errors of the registration leave the state unchanged. -/
theorem registerProvider_error (s : Ccf) (auth : String → Bool) (d : APIProviderEnrolmentDetails)
    (e : Err) (h : (s.registerProvider auth d).2 = .error e) :
    (s.registerProvider auth d).1 = s := by
  revert h
  unfold Ccf.registerProvider
  split
  · intro _; rfl
  · split
    · intro _; rfl
    · intro h; simp at h

/-- Every function of an accepted registration has an identifier and keeps the requested role. -/
theorem register_assigns_identifiers (s : Ccf) (auth : String → Bool)
    (d a : APIProviderEnrolmentDetails) (h : (s.registerProvider auth d).2 = .ok a) :
    (∀ f ∈ a.apiProvFuncs, f.apiProvFuncId.isSome = true) ∧
      a.apiProvFuncs.map (·.apiProvFuncRole) =
        (d.apiProvFuncs.filter (·.registrable)).map (·.apiProvFuncRole) := by
  unfold Ccf.registerProvider at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · obtain rfl := Except.ok.inj h
      exact ⟨assignFrom_identified _ _, assignFrom_roles _ _⟩

/-! ## Update -/

/-- The domain identifier and the features stay as provided before. -/
@[req "REQ-29222-5.11.2.3.2-002" "REQ-29222-8.9.2.3.3.1-001"]
def validProviderUpdate (old new : APIProviderEnrolmentDetails) : Bool :=
  new.apiProvDomId == old.apiProvDomId && new.suppFeat == old.suppFeat

/-- Gives new identifiers to the functions of the request that do not exist yet. -/
@[req "REQ-29222-5.11.2.3.2-008"]
def assignMissing (n : Id) : List APIProviderFunctionDetails → List APIProviderFunctionDetails
  | [] => []
  | f :: fs =>
    match f.apiProvFuncId with
    | some _ => f :: assignMissing n fs
    | none => { f with apiProvFuncId := some n } :: assignMissing (n + 1) fs

theorem assignMissing_identified (n : Id) (l : List APIProviderFunctionDetails) :
    ∀ f ∈ assignMissing n l, f.apiProvFuncId.isSome = true := by
  induction l generalizing n with
  | nil => intro f hf; simp [assignMissing] at hf
  | cons x xs ih =>
    intro f hf
    unfold assignMissing at hf
    split at hf <;> rcases List.mem_cons.mp hf with rfl | hf
    · simp [*]
    · exact ih _ f hf
    · rfl
    · exact ih _ f hf

/-- `UpdateAPIProvider`: the resource and the function profiles are replaced by those of the
request (`200` or `204`). -/
@[req "REQ-29222-5.11.2.3.2-006" "REQ-29222-5.11.2.3.2-010" "REQ-29222-5.11.2.3.2-011"
  "REQ-29222-5.11.2.3.2-009"]
def Ccf.updateProvider (s : Ccf) (authorized : String → Bool) (domain : Id)
    (old new : APIProviderEnrolmentDetails) : Ccf × Except Err APIProviderEnrolmentDetails :=
  match s.providers.find? (·.apiProvDomId == domain) with
  | none => (s, .error ⟨404, none⟩)
  | some p =>
    if !authorized new.regSec then (s, .error ⟨403, none⟩)
    else if !validProviderUpdate old new then (s, .error ⟨400, none⟩)
    else
      let funcs := assignMissing s.next new.apiProvFuncs
      ({ s with next := s.next + new.apiProvFuncs.length,
                providers := s.providers.map fun (x : Provider) =>
                  if x.apiProvDomId = domain then { p with funcs := rolesOf funcs } else x },
        .ok { new with apiProvFuncs := funcs })

/-- The status of a successful update. -/
@[req "REQ-29222-5.11.2.3.2-012"]
def providerUpdateStatus (withBody : Bool) : Nat := if withBody then 200 else 204

/-- Errors of the update leave the state unchanged. -/
theorem updateProvider_error (s : Ccf) (auth : String → Bool) (dom : Id)
    (o n : APIProviderEnrolmentDetails) (e : Err)
    (h : (s.updateProvider auth dom o n).2 = .error e) : (s.updateProvider auth dom o n).1 = s := by
  revert h
  unfold Ccf.updateProvider
  split
  · intro _; rfl
  · split
    · intro _; rfl
    · split
      · intro _; rfl
      · intro h; simp at h

/-! ## Deregistration -/

/-- `DeregisterAPIProvider`: deletes the resource and the domain profile (`204`). -/
@[req "REQ-29222-5.11.2.4.2-003" "REQ-29222-5.11.2.4.2-006" "REQ-29222-5.11.2.4.2-005"]
def Ccf.deregisterProvider (s : Ccf) (authorized : Bool) (domain : Id) : Ccf × Except Err Unit :=
  if !authorized then (s, .error ⟨403, none⟩)
  else if !s.providers.any (·.apiProvDomId == domain) then (s, .error ⟨404, none⟩)
  else ({ s with providers := s.providers.filter (·.apiProvDomId != domain) }, .ok ())

/-- The domain profile is gone. -/
@[req "REQ-29222-5.11.2.4.2-007"]
theorem deregister_removes_profile (s : Ccf) (auth : Bool) (dom : Id)
    (h : (s.deregisterProvider auth dom).2 = .ok ()) :
    ∀ p ∈ (s.deregisterProvider auth dom).1.providers, p.apiProvDomId ≠ dom := by
  revert h
  unfold Ccf.deregisterProvider
  split
  · intro h; simp at h
  · split
    · intro h; simp at h
    · intro _ p hp
      simpa using (List.mem_filter.mp hp).2

/-- Deregistration does not touch the registry of published APIs. -/
theorem deregister_keeps_published (s : Ccf) (auth : Bool) (dom : Id) :
    (s.deregisterProvider auth dom).1.published = s.published := by
  unfold Ccf.deregisterProvider
  split
  · rfl
  · split <;> rfl

end FiveGLean.TS29222
