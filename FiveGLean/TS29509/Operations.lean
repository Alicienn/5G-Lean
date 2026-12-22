/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29509.ProSe
import FiveGLean.TS29509.RgTls

/-!
# TS 29.509: resources and operations of `Nausf_UEAuthentication` (clause 6.1.3)

One `Op` per method of a resource: URI variables, request type, success codes
and the application causes of its response table. `Op.allows` accepts the
success codes, the redirections 307 and 308, and a problem whose cause is one of
the table (or a cause common to the API, since the mandatory statuses of
TS 29.500 Table 5.2.7.1-1 also apply). The theorems show that the replies of the
AUSF model stay inside their operation's table.
-/

namespace FiveGLean.TS29509

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS29518.Api
open FiveGLean.TS33501

structure Op where
  method : HttpMethod
  path : String
  variables : List String
  queryParams : List String := []
  /-- Request body type; `none` for an empty body. -/
  request : Option String
  success : List Nat
  /-- `(status, cause)` pairs listed in the response table. -/
  causes : List (Nat × String) := []
  /-- Headers of the success response. -/
  headers : List String := []
  deriving Repr

def Op.allows (o : Op) (status : Nat) (cause : Option String) : Bool :=
  match cause with
  | none => o.success.contains status || status == 307 || status == 308
  | some c => o.causes.contains (status, c) || causeOk ueAuthApi status c

def Op.allowsReply {α} (o : Op) : Reply α → Bool
  | .ok s _ _ => o.allows s none
  | .noContent => o.allows 204 none
  | .problem s c => o.allows s (some c)

/-- A successful creation returns a `Location` header. -/
def Op.locationOk {α} (o : Op) : Reply α → Bool
  | .ok 201 l _ => !o.headers.contains "Location" || l.isSome
  | _ => true

/-- `POST /ue-authentications`. -/
@[req "REQ-29509-6.1.3.2.2-001" "REQ-29509-6.1.3.2.3.1-001" "REQ-29509-6.1.3.2.3.1-002" "REQ-29509-6.1.3.2.3.1-003"]
def opAuthenticate : Op :=
  { method := .post, path := "/ue-authentications", variables := ["apiRoot"],
    request := some "AuthenticationInfo", success := [201], headers := ["Location"],
    causes := [(403, "AUTHENTICATION_REJECTED"), (403, "SERVING_NETWORK_NOT_AUTHORIZED"),
      (403, "INVALID_HN_PUBLIC_KEY_IDENTIFIER"), (403, "INVALID_SCHEME_OUTPUT"),
      (404, "USER_NOT_FOUND"), (500, "AV_GENERATION_PROBLEM"),
      (501, "UNSUPPORTED_PROTECTION_SCHEME")] }

/-- The application errors listed for 403, 404 and 501 are those of the table. -/
@[req "REQ-29509-6.1.3.2.3.1-005" "REQ-29509-6.1.3.2.3.1-006" "REQ-29509-6.1.3.2.3.1-008" "REQ-29509-5.2.2.2.2-009"]
theorem opAuthenticate_causes :
    opAuthenticate.causes.all (fun c => causeOk ueAuthApi c.1 c.2) = true := by decide

/-- `POST /ue-authentications/deregister`. -/
@[req "REQ-29509-6.1.3.2.4.2.2-001" "REQ-29509-6.1.3.2.4.2.2-002" "REQ-29509-5.2.2.3.1-005" "REQ-29509-5.2.2.3.1-006"]
def opDeregister : Op :=
  { method := .post, path := "/ue-authentications/deregister", variables := ["apiRoot"],
    request := some "DeregistrationInfo", success := [204],
    causes := [(404, "CONTEXT_NOT_FOUND")] }

/-- `PUT .../5g-aka-confirmation`. -/
@[req "REQ-29509-6.1.3.3.2-001" "REQ-29509-6.1.3.3.3.1-001" "REQ-29509-6.1.3.3.3.1-002" "REQ-29509-5.2.2.2.2-018"]
def opConfirm : Op :=
  { method := .put, path := "/ue-authentications/{authCtxId}/5g-aka-confirmation",
    variables := ["apiRoot", "authCtxId"], request := some "ConfirmationData", success := [200] }

/-- `DELETE .../5g-aka-confirmation`. -/
@[req "REQ-29509-6.1.3.3.3.2-001" "REQ-29509-6.1.3.3.3.2-002" "REQ-29509-5.2.2.2.5-005" "REQ-29509-5.2.2.2.5-006"]
def opDeleteAka : Op :=
  { method := .delete, path := "/ue-authentications/{authCtxId}/5g-aka-confirmation",
    variables := ["apiRoot", "authCtxId"], request := none, success := [204] }

/-- `POST .../eap-session`. -/
@[req "REQ-29509-6.1.3.4.2-001" "REQ-29509-6.1.3.4.3.1-001" "REQ-29509-6.1.3.4.3.1-002" "REQ-29509-5.2.2.2.3.2-014"]
def opEapSession : Op :=
  { method := .post, path := "/ue-authentications/{authCtxId}/eap-session",
    variables := ["apiRoot", "authCtxId"], request := some "EapSession", success := [200] }

/-- `DELETE .../eap-session`. -/
@[req "REQ-29509-6.1.3.4.3.2-001" "REQ-29509-6.1.3.4.3.2-002" "REQ-29509-5.2.2.2.6-005" "REQ-29509-5.2.2.2.6-006"]
def opDeleteEap : Op :=
  { method := .delete, path := "/ue-authentications/{authCtxId}/eap-session",
    variables := ["apiRoot", "authCtxId"], request := none, success := [204] }

/-- `POST /rg-authentications`. -/
@[req "REQ-29509-6.1.3.5.2-001" "REQ-29509-6.1.3.5.3.1-001" "REQ-29509-6.1.3.5.3.1-002" "REQ-29509-5.2.2.2.4-005"]
def opRg : Op :=
  { method := .post, path := "/rg-authentications", variables := ["apiRoot"],
    request := some "RgAuthenticationInfo", success := [201], headers := ["Location"],
    causes := [(403, "AUTHENTICATION_REJECTED"), (403, "INVALID_SCHEME_OUTPUT"),
      (404, "USER_NOT_FOUND")] }

@[req "REQ-29509-6.1.3.5.3.1-004" "REQ-29509-6.1.3.5.3.1-005" "REQ-29509-5.2.2.2.4-006"]
theorem opRg_causes : opRg.causes.all (fun c => causeOk ueAuthApi c.1 c.2) = true := by decide

/-- `POST /prose-authentications`. -/
@[req "REQ-29509-6.1.3.6.2-001" "REQ-29509-6.1.3.6.3.1-001" "REQ-29509-6.1.3.6.3.1-002" "REQ-29509-6.1.3.6.3.1-003"]
def opProSe : Op :=
  { method := .post, path := "/prose-authentications", variables := ["apiRoot"],
    request := some "ProSeAuthenticationInfo", success := [200, 201], headers := ["Location"],
    causes := [(403, "AUTHENTICATION_REJECTED"), (403, "INVALID_HN_PUBLIC_KEY_IDENTIFIER"),
      (403, "INVALID_SCHEME_OUTPUT"), (404, "USER_NOT_FOUND"), (500, "AV_GENERATION_PROBLEM")] }

@[req "REQ-29509-6.1.3.6.3.1-004" "REQ-29509-6.1.3.6.3.1-005" "REQ-29509-6.1.3.6.3.1-006" "REQ-29509-5.2.2.4.1-013"]
theorem opProSe_causes : opProSe.causes.all (fun c => causeOk ueAuthApi c.1 c.2) = true := by decide

/-- `POST .../prose-auth`. -/
@[req "REQ-29509-6.1.3.7.2-001" "REQ-29509-6.1.3.7.3.1-001" "REQ-29509-6.1.3.7.3.1-002" "REQ-29509-5.2.2.4.1-012"]
def opProSeAuth : Op :=
  { method := .post, path := "/prose-authentications/{authCtxId}/prose-auth",
    variables := ["apiRoot", "authCtxId"], request := some "ProSeEapSession", success := [200] }

/-- `DELETE .../prose-auth`. -/
@[req "REQ-29509-6.1.3.7.3.2-001" "REQ-29509-6.1.3.7.3.2-002" "REQ-29509-5.2.2.4.2-005" "REQ-29509-5.2.2.4.2-006"]
def opDeleteProSe : Op :=
  { method := .delete, path := "/prose-authentications/{authCtxId}/prose-auth",
    variables := ["apiRoot", "authCtxId"], request := none, success := [204] }

/-! ## The model stays inside the tables -/

theorem fail_allowed {α} (o : Op) (e : UdmError) : o.allowsReply (fail e : Reply α) = true := by
  simp [fail, Op.allowsReply, Op.allows, udm_causes_in_table]

theorem contextNotFound_allowed {α} (o : Op) : o.allowsReply (contextNotFound : Reply α) = true := by
  have : causeOk ueAuthApi 404 "CONTEXT_NOT_FOUND" = true := by decide
  simp [contextNotFound, Op.allowsReply, Op.allows, this]

/-- Every reply to an authentication request is in the `POST /ue-authentications`
table, and a 201 carries its `Location`. -/
@[req "REQ-29509-5.2.2.2.2-008" "REQ-29509-5.2.2.2.3.2-009" "REQ-29509-5.2.2.2.3.2-010"]
theorem authenticate_allowed (env : Env) (i : AuthenticationInfo) (f : Bool)
    (udm : Except UdmError UdmData) (s : Ausf) :
    opAuthenticate.allowsReply (authenticate env i f udm s).2 = true ∧
      opAuthenticate.locationOk (authenticate env i f udm s).2 = true := by
  cases udm with
  | error e => exact ⟨fail_allowed _ e, rfl⟩
  | ok d => cases hv : d.vector <;> simp [authenticate, hv, opAuthenticate, Op.allowsReply,
      Op.allows, Op.locationOk]

theorem confirm_allowed (re : Bool) (pvs : List String) (id : Nat) (res : Option Octets)
    (s : Ausf) : opConfirm.allowsReply (confirm re pvs id res s).2.1 = true := by
  have ok : opConfirm.allows 200 none = true := by decide
  unfold confirm
  dsimp only
  repeat' split
  all_goals first
    | exact contextNotFound_allowed _
    | exact ok

/-- Every reply of the EAP session is in its table. -/
@[req "REQ-29509-5.2.2.2.3.2-015" "REQ-29509-5.2.2.2.3.2-021" "REQ-29509-5.2.2.2.3.2-022" "REQ-29509-5.2.2.2.2-019"]
theorem eapSession_allowed (env : Env) (pvs : List String) (id : Nat) (r : EapRequest) (s : Ausf) :
    opEapSession.allowsReply (eapSession env pvs id r s).2.1 = true := by
  have ok : opEapSession.allows 200 none = true := by decide
  unfold eapSession
  dsimp only
  repeat' split
  all_goals first
    | exact contextNotFound_allowed _
    | exact ok

theorem deleteResult_allowed (m : AuthType) (id : Nat) (s : Ausf) :
    opDeleteAka.allowsReply (removeResult m id s).2.1 = true := by
  have ok : opDeleteAka.allows 204 none = true := by decide
  unfold removeResult
  repeat' split
  all_goals first
    | exact contextNotFound_allowed _
    | exact ok

theorem deregister_allowed (supi : Octets) (s : Ausf) :
    opDeregister.allowsReply (deregister supi s).2 = true := by
  have ok : opDeregister.allows 204 none = true := by decide
  unfold deregister
  split
  · exact ok
  · exact contextNotFound_allowed _

theorem rg_allowed (root : String) (n : Nat) (i : RgAuthenticationInfo)
    (udm : Except UdmError RgUdmData) : opRg.allowsReply (rgAuthenticate root n i udm) = true := by
  unfold rgAuthenticate
  split
  · exact fail_allowed _ _
  · split
    · rfl
    · exact fail_allowed _ _

theorem proSe_allowed (env : ProSeEnv) (i : ProSeAuthenticationInfo) (src : ProSeSource)
    (s : ProSeAusf) : opProSe.allowsReply (proSeAuthenticate env i src s).2 = true := by
  unfold proSeAuthenticate
  dsimp only
  repeat' split
  all_goals first
    | exact fail_allowed _ _
    | rfl

@[req "REQ-29509-5.2.2.4.1-016" "REQ-29509-5.2.2.4.1-017" "REQ-29509-5.2.2.4.1-023" "REQ-29509-5.2.2.4.1-024"]
theorem proSeEapSession_allowed (env : ProSeEnv) (i : ProSeAuthenticationInfo) (id : Nat)
    (r : EapRequest) (s : ProSeAusf) :
    opProSeAuth.allowsReply (proSeEapSession env i id r s).2.1 = true := by
  have ok : opProSeAuth.allows 200 none = true := by decide
  unfold proSeEapSession
  dsimp only
  repeat' split
  all_goals first
    | exact contextNotFound_allowed _
    | exact ok

/-! ## Remaining data types -/

/-- `ConfirmationData` (Table 6.1.6.2.6-1): RES*, null if the UE provided none. -/
@[req "REQ-29509-6.1.6.2.6-001"]
structure ConfirmationData where
  resStar : Option Octets
  supportedFeatures : Option FiveGLean.TS29571.SupportedFeatures := none

/-- `DeregistrationInfo` (Table 6.1.6.2.11-1). -/
@[req "REQ-29509-6.1.6.2.11-001"]
structure DeregistrationInfo where
  supi : Octets
  supportedFeatures : Option FiveGLean.TS29571.SupportedFeatures := none

/-- `EapSession` sends `supportedFeatures` when the consumer announced one. -/
@[req "REQ-29509-6.1.6.2.7-004"]
def eapSessionFeaturesOk (consumerHasFeatures : Bool)
    (sf : Option FiveGLean.TS29571.SupportedFeatures) : Bool :=
  requestFeaturesOk ueAuthApi "EapSession" sf consumerHasFeatures

/-! ## String formats (clause 6.1.6.3.2) -/

def isHexDigit (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def hexOk (n : Nat) (s : String) : Bool := s.length == n && s.all isHexDigit

/-- `ResStar`, `HxresStar`: 32 hex digits; `Kseaf`, `KnrProSe`: 64; `Msk`: 128. -/
def resStarOk := hexOk 32
def kseafOk := hexOk 64
def mskOk := hexOk 128

end FiveGLean.TS29509
