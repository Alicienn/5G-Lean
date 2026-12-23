/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29562.Common
import FiveGLean.TS29562.Types

/-!
# TS 29.562 clauses 5.4 and 5.6: authentication services of the HSS

Nhss_imsUEAuthentication gives the S-CSCF the SIP authentication data of an IMS
private identity; Nhss_gbaUEAuthentication gives the GBA BSF authentication
vectors.
-/

namespace FiveGLean.TS29562.Auth

open FiveGLean.Spec FiveGLean.TS29562

/-! ## SIP authentication data (clause 5.4.2.2) -/

/-- The content of the `generate-sip-auth-data` request: the private identity, the
S-CSCF name, the SIP authentication scheme and, for a resynchronisation, the
information to do it. -/
@[req "REQ-29562-5.4.2.2.2-001" "REQ-29562-5.4.2.2.2-002"]
structure SipAuthRequest where
  impi : Impi
  serverName : String
  scheme : SipAuthenticationScheme
  resynchronization : Option (String × String) := none
  items : Nat := 1
  deriving DecidableEq, Repr

/-- The authentication data, one constructor per scheme. -/
inductive SipAuthData where
  | aka (vectors : List String)
  | digest (realm algorithm qop ha1 : String)
  | nassBundled (lineIdentifiers : List String)
  | gprsBundled (ipAddress : String)
  deriving DecidableEq, Repr

structure Hss where
  known : Impi → Bool
  /-- The user has the subscription data needed. -/
  subscribed : Impi → Bool
  /-- The schemes the HPLMN supports for the user. -/
  schemes : Impi → List SipAuthenticationScheme
  data : Impi → SipAuthenticationScheme → Nat → SipAuthData
  elsewhere : Option String := none

/-- Generate authentication data: 404 for an unknown user, 403 without the
required subscription data or for a scheme that is not supported, else 200. -/
def generateSipAuthData (h : Hss) (r : SipAuthRequest) : Hss × Reply SipAuthData :=
  serve h.elsewhere h <|
    if !h.known r.impi then (h, .fail 404 "USER_NOT_FOUND")
    else if !h.subscribed r.impi then (h, .fail 403 "AUTHENTICATION_REJECTED")
    else if (h.schemes r.impi).contains r.scheme then (h, .ok (h.data r.impi r.scheme r.items))
    else (h, .fail 403 "UNSUPPORTED_SIP_AUTH_SCHEME")

@[req "REQ-29562-5.4.2.2.2-003"]
theorem generateSipAuthData_rejected (h : Hss) (r : SipAuthRequest) (he : h.elsewhere = none)
    (hk : h.known r.impi = true) (hs : h.subscribed r.impi = false) :
    (generateSipAuthData h r).2.status = 403 ∧ (generateSipAuthData h r).2.problem.isSome := by
  simp [generateSipAuthData, serve, he, hk, hs, Reply.fail]

@[req "REQ-29562-5.4.2.2.2-004" "REQ-29562-5.4.2.2.2-005"]
theorem generateSipAuthData_answers (h : Hss) (r : SipAuthRequest) :
    Answers h.elsewhere h (generateSipAuthData h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_ok _

/-! ## GBA authentication data (clause 5.6.2.2) -/

/-- The `ueId` of the GBA services: IMSI, MSISDN, IMPI or IMPU. -/
inductive GbaUeId where
  | imsi (v : String)
  | msisdn (v : String)
  | impi (v : Impi)
  | impu (v : Impu)
  deriving DecidableEq, Repr

@[req "REQ-29562-5.6.2.2.2-001"]
structure GbaAuthRequest where
  ueId : GbaUeId
  requester : String
  deriving DecidableEq, Repr

structure GbaHss where
  known : GbaUeId → Bool
  /-- The identity may use GBA services. -/
  gbaAllowed : GbaUeId → Bool
  /-- The requesting node may fetch the data. -/
  authorized : String → Bool
  vectors : GbaUeId → List String
  elsewhere : Option String := none

/-- Generate GBA authentication vectors: 404 for an unknown identity, 403 when the
identity may not use GBA or the node may not fetch, else 200. -/
def generateGbaAuthData (h : GbaHss) (r : GbaAuthRequest) : GbaHss × Reply (List String) :=
  serve h.elsewhere h <|
    if !h.known r.ueId then (h, .fail 404 "USER_NOT_FOUND")
    else if h.gbaAllowed r.ueId && h.authorized r.requester then (h, .ok (h.vectors r.ueId))
    else (h, .fail 403 "OPERATION_NOT_ALLOWED")

@[req "REQ-29562-5.6.2.2.2-002" "REQ-29562-5.6.2.2.2-003"]
theorem generateGbaAuthData_errors (h : GbaHss) (r : GbaAuthRequest) (he : h.elsewhere = none) :
    (h.known r.ueId = true → h.gbaAllowed r.ueId = false ∨ h.authorized r.requester = false →
        (generateGbaAuthData h r).2.status = 403 ∧ (generateGbaAuthData h r).2.problem.isSome) ∧
      (h.known r.ueId = false →
        (generateGbaAuthData h r).2.status = 404 ∧ (generateGbaAuthData h r).2.problem.isSome) := by
  refine ⟨fun hk hf => ?_, fun hk => ?_⟩
  · rcases hf with hf | hf <;> simp [generateGbaAuthData, serve, he, hk, hf, Reply.fail]
  · simp [generateGbaAuthData, serve, he, hk, Reply.fail]

@[req "REQ-29562-5.6.2.2.2-004"]
theorem generateGbaAuthData_answers (h : GbaHss) (r : GbaAuthRequest) :
    Answers h.elsewhere h (generateGbaAuthData h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_ok _

end FiveGLean.TS29562.Auth
