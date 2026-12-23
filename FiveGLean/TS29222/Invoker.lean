/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Core
import FiveGLean.TS29222.Http

/-!
# TS 29.222 clause 5.5: the API invoker life cycle

Onboarding (automatic or after validation by the CAPIF administrator), the notification of its
completion, updates and off-boarding, with the constraints of clause 8.4.4 on the data types.
Off-boarding also deletes the security context and the tokens of the invoker, as step 3 of the
procedure of TS 33.122 clause 6.8 requires.

## Main results

* `manual_onboarding_creates_nothing`: without an automatic decision no profile exists until the
  administrator confirms.
* `update_keeps_credentials`: an update changes neither the identifier nor the public key,
  certificate or secret.
* `offboard_removes`: after off-boarding the invoker has no profile, context or token.
-/

namespace FiveGLean.TS29222

/-! ## Requests -/

/-- Onboarding is a POST of the enrolment details to the collection of invokers. -/
@[req "REQ-29222-5.5.2.2.2-001" "REQ-29222-5.5.2.2.2-002"]
def onboardRequest : Request :=
  { method := .post, uri := "{apiRoot}/api-invoker-management/v1/onboardedInvokers",
    body := some "APIInvokerEnrolmentDetails" }

/-- Off-boarding is a DELETE of the individual resource. -/
@[req "REQ-29222-5.5.2.3.2-001"]
def offboardRequest : Request :=
  { method := .delete,
    uri := "{apiRoot}/api-invoker-management/v1/onboardedInvokers/{onboardingId}" }

/-- The details are replaced by PUT or, with `PatchUpdate`, modified by PATCH. -/
@[req "REQ-29222-5.5.2.5.2-001" "REQ-29222-5.5.2.5.2-002"]
def invokerUpdateRequests (patchUpdate : Bool) : List Request :=
  { method := .put,
    uri := "{apiRoot}/api-invoker-management/v1/onboardedInvokers/{onboardingId}",
    body := some "APIInvokerEnrolmentDetails" } ::
  if patchUpdate then
    [{ method := .patch,
       uri := "{apiRoot}/api-invoker-management/v1/onboardedInvokers/{onboardingId}",
       body := some "APIInvokerEnrolmentDetailsPatch" }]
  else []

/-! ## Constraints on the data types -/

/-- `apiInvokerId` is absent from an onboarding request and present afterwards. -/
@[req "REQ-29222-8.4.4.2.2-001"]
def APIInvokerEnrolmentDetails.validRequest (d : APIInvokerEnrolmentDetails) : Bool :=
  d.apiInvokerId.isNone && !d.onboardingInformation.apiInvokerPublicKey.isEmpty

/-- In every other message the identifier is present. -/
@[req "REQ-29222-8.4.4.2.2-002"]
def APIInvokerEnrolmentDetails.identified (d : APIInvokerEnrolmentDetails) : Bool :=
  d.apiInvokerId.isSome

/-- Whether the onboarding has expired: never without `expTime`. -/
@[req "REQ-29222-8.4.4.2.2-004"]
def APIInvokerEnrolmentDetails.expired (d : APIInvokerEnrolmentDetails) (now : Time) : Bool :=
  d.expTime.any (· ≤ now)

theorem no_expiry_without_expTime (d : APIInvokerEnrolmentDetails) (h : d.expTime = none)
    (now : Time) : d.expired now = false := by
  simp [APIInvokerEnrolmentDetails.expired, h]

/-- The subject of the invoker certificate: the common name is the API invoker identifier. -/
@[req "REQ-29222-8.4.4.2.5-001"]
def certificateCommonName (apiInvokerId : Id) : String := toString apiInvokerId

/-- The resource, the details and the API list appear only in a successful notification. -/
@[req "REQ-29222-8.4.4.2.7-001" "REQ-29222-8.4.4.2.7-002" "REQ-29222-8.4.4.2.7-003"
  "REQ-29222-8.4.4.2.7-004"]
def OnboardingNotification.validResource (n : OnboardingNotification) : Bool :=
  n.result || (n.resourceLocation.isNone && n.apiInvokerEnrolmentDetails.isNone)

/-- The API list appears only in a successful notification. -/
@[req "REQ-29222-8.4.4.2.7-005" "REQ-29222-8.4.4.2.7-006"]
def OnboardingNotification.validList (n : OnboardingNotification) : Bool :=
  n.result || n.apiList.isNone

theorem notification_of_valid (location : String) (a : Option APIInvokerEnrolmentDetails) :
    (OnboardingNotification.of location a).validResource = true ∧
      (OnboardingNotification.of location a).validList = true := by
  cases a <;> simp [OnboardingNotification.of, OnboardingNotification.validResource,
    OnboardingNotification.validList]

/-! ## Onboarding -/

/-- The allowed API list: the requested APIs that the invoker may use. -/
@[req "REQ-29222-5.5.2.2.2-011"]
def allowedApis (cfg : Cfg) (invoker : Id) (requested : Option APIList) : List String :=
  ((requested.map (·.serviceAPIDescriptions)).getD []).filterMap fun d =>
    if cfg.allows invoker d.apiName then some d.apiName else none

/-- The invoker is allowed nothing that the policy refuses. -/
theorem allowedApis_permitted (cfg : Cfg) (invoker : Id) (requested : Option APIList) :
    ∀ n ∈ allowedApis cfg invoker requested, cfg.allows invoker n = true := by
  intro n h
  obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp h
  split at hd
  · rename_i ha
    obtain rfl := Option.some.inj hd
    exact ha
  · simp at hd

/-- The resource URI of an on-boarded API invoker. -/
def invokerLocation (i : Id) : String :=
  "{apiRoot}/api-invoker-management/v1/onboardedInvokers/" ++ toString i

/-- The profile as it is returned: the API list holds the APIs that the invoker is allowed. -/
def Invoker.profile (v : Invoker) : APIInvokerEnrolmentDetails :=
  let requested := ((v.details.apiList.map (·.serviceAPIDescriptions)).getD [])
  { v.details with
    apiList := v.details.apiList.map fun l =>
      ⟨l.serviceAPIDescriptions.filter fun d => v.allowed.contains d.apiName⟩,
    failureReasons := (requested.filter fun d => !v.allowed.contains d.apiName).map fun d =>
      { apiName := d.apiName, failureCode := "AUTHORIZATION_ISSUE" } }

/-- Creates the profile and the resource under a new identifier. -/
@[req "REQ-29222-5.5.2.2.2-010" "REQ-29222-5.5.2.2.2-012" "REQ-29222-5.5.2.2.2-014"
  "REQ-29222-5.5.2.2.2-015"]
def Ccf.createInvoker (s : Ccf) (cfg : Cfg) (d : APIInvokerEnrolmentDetails) : Ccf × Invoker :=
  let i := s.next
  let inv : Invoker :=
    { apiInvokerId := i, details := { d with apiInvokerId := some i },
      allowed := allowedApis cfg i d.apiList }
  (({ s with next := s.next + 1, invokers := inv :: s.invokers }).emit .apiInvokerOnboarded
    { apiInvokerIds := [i] }, inv)

/-- Outcome of an onboarding request. -/
inductive OnboardResult
  /-- `201 Created` with the profile and the allowed APIs. -/
  | created (invoker : Invoker)
  /-- `202 Accepted`: the administrator has to validate the request. -/
  | accepted (handle : Id)
  deriving DecidableEq, Repr

/-- The status of an onboarding outcome. -/
@[req "REQ-29222-5.5.2.2.2-006" "REQ-29222-5.5.2.2.2-013" "REQ-29222-5.5.2.4.2-001"]
def OnboardResult.status : OnboardResult → Nat
  | .created _ => 201
  | .accepted _ => 202

/-- `OnboardAPIInvoker`. -/
@[req "REQ-29222-5.5.2.2.2-003" "REQ-29222-5.5.2.2.2-004" "REQ-29222-5.5.2.2.2-009"
  "REQ-29222-5.5.2.2.2-007"]
def Ccf.onboard (s : Ccf) (cfg : Cfg) (d : APIInvokerEnrolmentDetails) :
    Ccf × Except Err OnboardResult :=
  if !d.validRequest then (s, .error ⟨400, none⟩)
  else if cfg.automatic d then
    if cfg.mayOnboard d then
      let x := s.createInvoker cfg d
      (x.1, .ok (.created x.2))
    else (s, .error ⟨403, some "API_INVOKER_NOT_ALLOWED"⟩)
  else
    ({ s with next := s.next + 1,
                pending := { handle := s.next, target := none, details := d } :: s.pending },
      .ok (.accepted s.next))

/-- A request that needs the administrator creates no profile. -/
theorem manual_onboarding_creates_nothing (s : Ccf) (cfg : Cfg) (d : APIInvokerEnrolmentDetails)
    (hv : d.validRequest = true) (h : cfg.automatic d = false) :
    (s.onboard cfg d).1.invokers = s.invokers ∧
      ∃ handle, (s.onboard cfg d).2 = .ok (.accepted handle) := by
  simp [Ccf.onboard, hv, h]

/-- A successful automatic onboarding was authorized. -/
theorem onboarded_was_authorized (s : Ccf) (cfg : Cfg) (d : APIInvokerEnrolmentDetails)
    (inv : Invoker) (h : (s.onboard cfg d).2 = .ok (.created inv)) :
    cfg.mayOnboard d = true ∧ cfg.automatic d = true := by
  unfold Ccf.onboard at h
  split at h
  · simp at h
  · split at h
    · rename_i ha
      split at h
      · rename_i hm
        exact ⟨hm, ha⟩
      · simp at h
    · simp at h

/-- Confirmation or refusal by the CAPIF administrator of a pending request. -/
@[req "REQ-29222-5.5.2.2.2-016" "REQ-29222-5.5.2.4.2-002" "REQ-29222-5.5.2.4.2-003"]
def Ccf.decide (s : Ccf) (cfg : Cfg) (handle : Id) (accept : Bool) : Ccf :=
  match s.pending.find? (·.handle == handle) with
  | none => s
  | some p =>
    let rest := { s with pending := s.pending.filter (·.handle != handle) }
    let dest := p.details.notificationDestination
    match p.target, accept with
    | none, true =>
      let x := rest.createInvoker cfg p.details
      { x.1 with outbox := x.1.outbox ++
          [.onboarding dest (.of (invokerLocation x.2.apiInvokerId) (some x.2.profile))] }
    | none, false => { rest with outbox := rest.outbox ++ [.onboarding dest (.of "" none)] }
    | some i, true =>
      let upd := fun (v : Invoker) =>
        if v.apiInvokerId = i then
          { v with details := p.details,
                   allowed := match p.details.apiList with
                              | some l => allowedApis cfg i (some l)
                              | none => v.allowed }
        else v
      let invokers := rest.invokers.map upd
      let body : OnboardingNotification :=
        .of (invokerLocation i) ((invokers.find? (·.apiInvokerId == i)).map Invoker.profile)
      ({ rest with invokers, outbox := rest.outbox ++ [Notification.onboarding dest body] } : Ccf).emit
        .apiInvokerUpdated { apiInvokerIds := [i] }
    | some _, false => { rest with outbox := rest.outbox ++ [.onboarding dest (.of "" none)] }

/-- On the notification the invoker stores the received information and answers `204`. -/
@[req "REQ-29222-5.5.2.4.2-004"]
def receiveOnboarding (stored : Option APIInvokerEnrolmentDetails)
    (n : OnboardingNotification) : Option APIInvokerEnrolmentDetails × Nat :=
  (n.apiInvokerEnrolmentDetails <|> stored, 204)

/-! ## Off-boarding -/

/-- Whether a request on the resource of an invoker comes from that invoker. -/
@[req "REQ-29222-5.5.2.3.2-003" "REQ-29222-5.5.2.5.2-005"]
def Ccf.ownsInvoker (s : Ccf) (caller invoker : Id) : Bool :=
  caller == invoker && s.onboarded invoker

/-- `OffboardAPIInvoker`: deletes the resource (`204`), with the security information of the
invoker, and announces it. -/
@[req "REQ-29222-5.5.2.3.2-004" "REQ-29222-5.5.2.3.2-005"]
def Ccf.offboard (s : Ccf) (caller invoker : Id) : Ccf × Except Err Unit :=
  if s.ownsInvoker caller invoker then
    (({ s with
          invokers := s.invokers.filter (·.apiInvokerId != invoker),
          security := s.security.filter (·.apiInvokerId != invoker),
          tokens := s.tokens.filter (·.apiInvokerId != invoker) }).emit .apiInvokerOffboarded
      { apiInvokerIds := [invoker] }, .ok ())
  else (s, .error ⟨403, none⟩)

/-- After off-boarding the invoker has no profile, no security context and no token. -/
theorem offboard_removes (s : Ccf) (caller invoker : Id)
    (h : (s.offboard caller invoker).2 = .ok ()) :
    (s.offboard caller invoker).1.onboarded invoker = false ∧
      (s.offboard caller invoker).1.context invoker = none ∧
      ∀ t ∈ (s.offboard caller invoker).1.tokens, t.apiInvokerId ≠ invoker := by
  by_cases hc : s.ownsInvoker caller invoker = true
  · have hs : (s.offboard caller invoker).1 =
        ({ s with
            invokers := s.invokers.filter (·.apiInvokerId != invoker),
            security := s.security.filter (·.apiInvokerId != invoker),
            tokens := s.tokens.filter (·.apiInvokerId != invoker) }).emit .apiInvokerOffboarded
          { apiInvokerIds := [invoker] } := by
      simp [Ccf.offboard, hc]
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · simp [Ccf.onboarded]
    · simp [Ccf.context, List.find?_eq_none]
    · intro t ht
      simpa using (List.mem_filter.mp ht).2
  · simp [Ccf.offboard, hc] at h

/-- Nobody else can off-board an invoker. -/
theorem offboard_needs_self (s : Ccf) (caller invoker : Id) (h : caller ≠ invoker) :
    s.offboard caller invoker = (s, .error ⟨403, none⟩) := by
  simp [Ccf.offboard, Ccf.ownsInvoker, h]

/-! ## Update -/

/-- `apiInvokerId` is the one already assigned, and the public key, certificate and onboarding
secret are those provided before. -/
@[req "REQ-29222-5.5.2.5.2-003" "REQ-29222-5.5.2.5.2-004"]
def validInvokerUpdate (old new : APIInvokerEnrolmentDetails) : Bool :=
  new.apiInvokerId == old.apiInvokerId &&
    new.onboardingInformation == old.onboardingInformation

/-- Outcome of an update request. -/
inductive InvokerUpdateResult
  /-- `200 OK` with the updated representation, or `204 No Content`. -/
  | updated (invoker : Invoker)
  /-- `202 Accepted`: the administrator has to validate the request. -/
  | accepted (handle : Id)
  deriving DecidableEq, Repr

/-- The status of an update outcome. -/
@[req "REQ-29222-5.5.2.5.2-011" "REQ-29222-5.5.2.5.2-012" "REQ-29222-5.5.2.5.2-013"]
def InvokerUpdateResult.status (withBody : Bool) : InvokerUpdateResult → Nat
  | .updated _ => if withBody then 200 else 204
  | .accepted _ => 202

/-- The record after an update: a request with an API list gives a new allowed API list. -/
@[req "REQ-29222-5.5.2.5.2-009" "REQ-29222-5.5.2.5.2-010"]
def updatedInvoker (cfg : Cfg) (v : Invoker) (d : APIInvokerEnrolmentDetails) : Invoker :=
  { v with details := d,
           allowed := match d.apiList with
                      | some l => allowedApis cfg v.apiInvokerId (some l)
                      | none => v.allowed }

/-- `UpdateAPIInvokerDetails`. -/
@[req "REQ-29222-5.5.2.5.2-008" "REQ-29222-5.5.2.5.2-014"]
def Ccf.updateInvoker (s : Ccf) (cfg : Cfg) (caller invoker : Id)
    (d : APIInvokerEnrolmentDetails) : Ccf × Except Err InvokerUpdateResult :=
  match s.invokers.find? (·.apiInvokerId == invoker) with
  | none => (s, .error ⟨404, none⟩)
  | some v =>
    if !s.ownsInvoker caller invoker then (s, .error ⟨403, none⟩)
    else if !validInvokerUpdate v.details d then (s, .error ⟨400, none⟩)
    else if cfg.automatic d then
      if cfg.mayOnboard d then
        (({ s with invokers := s.invokers.map fun (w : Invoker) =>
              if w.apiInvokerId = invoker then updatedInvoker cfg v d else w } : Ccf).emit
            .apiInvokerUpdated { apiInvokerIds := [invoker] },
          .ok (.updated (updatedInvoker cfg v d)))
      else (s, .error ⟨403, some "API_INVOKER_NOT_ALLOWED"⟩)
    else
      ({ s with next := s.next + 1,
                  pending := { handle := s.next, target := some invoker, details := d } ::
                    s.pending },
        .ok (.accepted s.next))

/-- The administrator's decision on a pending update applies it and notifies the invoker. -/
@[req "REQ-29222-5.5.2.5.2-015" "REQ-29222-5.5.2.5.2-016"]
def Ccf.decideUpdate (s : Ccf) (cfg : Cfg) (handle : Id) : Ccf := s.decide cfg handle true

/-- An applied update keeps the identifier and the credentials of the invoker. -/
theorem update_keeps_credentials (s : Ccf) (cfg : Cfg) (caller invoker : Id)
    (d : APIInvokerEnrolmentDetails) (w : Invoker)
    (h : (s.updateInvoker cfg caller invoker d).2 = .ok (.updated w)) :
    ∃ v ∈ s.invokers, v.apiInvokerId = invoker ∧
      w.details.apiInvokerId = v.details.apiInvokerId ∧
      w.details.onboardingInformation = v.details.onboardingInformation := by
  unfold Ccf.updateInvoker at h
  split at h
  · simp at h
  · rename_i v hv
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i hu
        split at h
        · split at h
          · simp only [Except.ok.injEq, InvokerUpdateResult.updated.injEq] at h
            subst h
            refine ⟨v, List.mem_of_find?_eq_some hv, ?_, ?_⟩
            · simpa using List.find?_some hv
            · simp only [validInvokerUpdate, Bool.not_eq_true, Bool.not_eq_false',
                Bool.and_eq_true, beq_iff_eq] at hu
              exact ⟨hu.1, hu.2⟩
          · simp at h
        · simp at h

end FiveGLean.TS29222
