/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Security
import FiveGLean.TS29222.Invoker

/-!
# TS 29.222 clauses 6 and 10.3: the API exposing function

The services of the API exposing function (initiation of authentication, revocation) and the
test it applies to an invocation, together with the order of the steps an API invoker takes.
Whether an invocation is admitted is decided by the token verification of TS 33.122 clause
6.5.2.3: signature of the CAPIF core function, invoker, API and expiry.

## Main results

* `revoked_never_admitted`: after a revocation the AEF admits no call to the revoked APIs.
* `forgotten_never_admitted`: an AEF that learned of the off-boarding admits nothing.
* `unnotified_aef_still_admits`: without that notification an unexpired token of an
  off-boarded invoker is still admitted. TS 29.222 does not require the notification that TS
  33.122 clause 6.8 step 7 asks for; see finding F29222-02.
-/

namespace FiveGLean.TS29222

/-- Initiation of authentication: the invoker sends its identifier to the AEF. -/
@[req "REQ-29222-6.2.2.2.2-001" "REQ-29222-10.3-002"]
def initiateAuthenticationRequest : Request :=
  { method := .post, uri := "{apiRoot}/aef-security/v1/check-authentication",
    body := some "CheckAuthenticationReq" }

/-- Revocation: the CAPIF core function sends the invoker and the service APIs. -/
@[req "REQ-29222-6.2.2.3.2-001"]
def revokeAuthorizationRequest : Request :=
  { method := .post, uri := "{apiRoot}/aef-security/v1/revoke-authorization",
    body := some "RevokeAuthorizationReq" }

/-- What an API exposing function remembers. -/
structure Aef where
  aefId : Id
  /-- Invokers whose security information the AEF holds. -/
  credentials : List Id := []
  /-- Unauthorized (invoker, API) pairs. -/
  unauthorized : List (Id × Id) := []
  deriving DecidableEq, Repr

/-! ## Services of the AEF -/

/-- `Initiate_Authentication`: the AEF fetches the security information it does not hold from the
CAPIF core function, stores it and answers `200`. -/
@[req "REQ-29222-6.2.2.2.2-002" "REQ-29222-6.2.2.2.2-003" "REQ-29222-6.2.2.2.2-004"]
def Aef.initiate (a : Aef) (s : Ccf) (invoker : Id) : Aef × Nat :=
  if a.credentials.contains invoker then (a, 200)
  else
    match s.invokerInfo a.aefId invoker with
    | .ok (_ :: _) => ({ a with credentials := invoker :: a.credentials }, 200)
    | _ => (a, 403)

/-- `Revoke_Authorization`: the indicated APIs become unauthorized for the invoker; `200`. -/
@[req "REQ-29222-6.2.2.3.2-002"]
def Aef.revoke (a : Aef) (invoker : Id) (apiIds : List Id) : Aef × Nat :=
  ({ a with unauthorized := apiIds.map (invoker, ·) ++ a.unauthorized }, 200)

/-- The event notification that an invoker is no longer valid (TS 33.122 clause 6.8 step 8):
the AEF deletes its security information. -/
def Aef.forget (a : Aef) (invoker : Id) : Aef :=
  { a with credentials := a.credentials.filter (· != invoker) }

/-- Whether the AEF lets an invoker call one of its APIs with a token at a given time: the
token obtained from the CAPIF core function is what authorizes the invocation. -/
@[req "REQ-29222-5.6.2.3.1-001"]
def Aef.admits (a : Aef) (ccfId : Id) (t : SignedToken) (invoker apiId : Id) (now : Time) : Bool :=
  t.signer == ccfId && t.claims.iss == invoker && t.claims.scope.contains (a.aefId, apiId) &&
    decide (now < t.claims.exp) && a.credentials.contains invoker &&
    !a.unauthorized.contains (invoker, apiId)

/-- An admitted call used a token of this CAPIF core function, not expired, naming the AEF and
the API. -/
theorem admits_valid_token (a : Aef) (c : Id) (t : SignedToken) (i api : Id) (now : Time)
    (h : a.admits c t i api now = true) :
    t.signer = c ∧ t.claims.iss = i ∧ (a.aefId, api) ∈ t.claims.scope ∧ now < t.claims.exp := by
  simp only [Aef.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_iff_mem] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-- **After a revocation the AEF admits no call to the revoked APIs, whatever token and time.** -/
theorem revoked_never_admitted (a : Aef) (c : Id) (i : Id) (apiIds : List Id) (t : SignedToken)
    (api : Id) (now : Time) (h : api ∈ apiIds) :
    (a.revoke i apiIds).1.admits c t i api now = false := by
  have hu : (a.revoke i apiIds).1.unauthorized.contains (i, api) = true := by
    simp [Aef.revoke, h]
  unfold Aef.admits
  rw [hu]
  simp only [Bool.not_true, Bool.and_false]

/-- A revocation survives a new initiation of authentication. -/
theorem initiate_keeps_unauthorized (a : Aef) (s : Ccf) (i : Id) :
    (a.initiate s i).1.unauthorized = a.unauthorized := by
  unfold Aef.initiate
  split
  · rfl
  · split <;> rfl

/-- An AEF without the credentials admits nothing from the invoker. -/
theorem forgotten_never_admitted (a : Aef) (c : Id) (t : SignedToken) (i api : Id) (now : Time) :
    (a.forget i).admits c t i api now = false := by
  simp [Aef.admits, Aef.forget]

/-- After off-boarding and the notification, initiating authentication again does not restore
access: the CAPIF core function has no security context any more. -/
theorem offboarded_and_notified (a : Aef) (s : Ccf) (i : Id)
    (h : (s.offboard i i).2 = .ok ()) :
    ((a.forget i).initiate (s.offboard i i).1 i).1.credentials.contains i = false := by
  have hc := (offboard_removes s i i h).2.1
  have hinfo : ∀ e, (s.offboard i i).1.invokerInfo (a.forget i).aefId i = .ok e → e = [] := by
    intro e he
    unfold Ccf.invokerInfo at he
    split at he
    · simp at he
    · rw [hc] at he
      simp at he
  have hf : (a.forget i).credentials.contains i = false := by simp [Aef.forget]
  unfold Aef.initiate
  simp only [hf, Bool.false_eq_true, ite_false]
  split
  · rename_i x xs he
    exact absurd (hinfo _ he) (List.cons_ne_nil x xs)
  · exact hf

/-! ## A token that outlives the off-boarding -/

/-- A CAPIF core function with one exposing function and one onboarded invoker that negotiated
access to the API `7`. -/
def exampleCcf : Ccf :=
  { providers := [{ apiProvDomId := 1, funcs := [(2, .aef)] }]
    invokers := [{ apiInvokerId := 3, allowed := [],
                   details := { onboardingInformation := { apiInvokerPublicKey := "k" },
                                notificationDestination := "d", apiInvokerId := some 3 } }]
    security := [{ apiInvokerId := 3,
                   security := { notificationDestination := "d",
                                 securityInfo := [{ aefId := some 2, apiId := some 7,
                                                    prefSecurityMethods := [.oauth],
                                                    selSecurityMethod := some .oauth }] } }]
    next := 8 }

/-- The token that the invoker obtained before leaving, valid until time `100`. -/
def exampleToken : SignedToken :=
  { signer := 0, claims := { iss := 3, scope := [(2, 7)], exp := 100 } }

/-- The exposing function after the authentication of the invoker. -/
def exampleAef : Aef := (Aef.initiate { aefId := 2 } exampleCcf 3).1

/-- **Without the notification, an off-boarded invoker is still admitted with its unexpired
token**: the invoker is gone at the CAPIF core function, yet the AEF lets the call through. -/
theorem unnotified_aef_still_admits :
    (exampleCcf.offboard 3 3).1.onboarded 3 = false ∧
      exampleAef.admits 0 exampleToken 3 7 50 = true := by
  decide

/-! ## The steps of an API invoker -/

/-- What an invoker has done towards an AEF. -/
inductive InvokerStage
  | idle
  | negotiated (method : SecurityMethod)
  | authenticated (method : SecurityMethod)
  | connected (method : SecurityMethod)
  deriving DecidableEq, Repr

/-- The events of clause 10.3, in the order in which they have to happen. -/
inductive InvokerEvent
  | obtainSecurityMethod (selected : SecurityMethod)
  | initiateAuthentication
  | connect (method : SecurityMethod)
  deriving DecidableEq, Repr

/-- The connection uses the method negotiated with the CAPIF core function. -/
@[req "REQ-29222-10.3-003" "REQ-29222-5.6.2.2.1-001"]
def InvokerStage.step : InvokerStage → InvokerEvent → InvokerStage
  | .idle, .obtainSecurityMethod m => .negotiated m
  | .negotiated m, .initiateAuthentication => .authenticated m
  | .authenticated m, .connect m' => if m = m' then .connected m else .authenticated m
  | s, _ => s

/-- A secure connection is reached only by negotiating and authenticating first, with the
negotiated method. -/
theorem connected_means_negotiated (es : List InvokerEvent) (m : SecurityMethod)
    (h : es.foldl InvokerStage.step .idle = .connected m) :
    .obtainSecurityMethod m ∈ es := by
  have key : ∀ (es : List InvokerEvent) (s : InvokerStage) (m : SecurityMethod),
      (es.foldl InvokerStage.step s = .connected m ∨
          es.foldl InvokerStage.step s = .negotiated m ∨
          es.foldl InvokerStage.step s = .authenticated m) →
        (s = .connected m ∨ s = .negotiated m ∨ s = .authenticated m) ∨
          .obtainSecurityMethod m ∈ es := by
    intro es
    induction es with
    | nil => intro s m h; exact Or.inl h
    | cons e es ih =>
      intro s m h
      rcases ih (s.step e) m h with h' | h'
      · cases s <;> cases e <;> simp only [InvokerStage.step] at h' ⊢ <;>
          (try split at h') <;> simp_all
      · exact Or.inr (List.mem_cons_of_mem _ h')
  rcases key es .idle m (Or.inl h) with h' | h'
  · simp at h'
  · exact h'

end FiveGLean.TS29222
