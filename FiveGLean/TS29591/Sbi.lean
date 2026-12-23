/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Http
import FiveGLean.TS29500.StatusCodes
import FiveGLean.TS29500.Security
import FiveGLean.TS29500.ReqHeaders
import FiveGLean.TS29558.Procedures.Core

/-!
# TS 29.591 clause 5: the service based interface provisions that every API repeats

Each API of clause 5 states that the transport, content types, custom headers, notifications,
error responses and authorization of TS 29.500 and TS 29.501 apply to it. The functions here are
those provisions; `tools/gen_ts29591_api.py` applies them to each API.
-/

namespace FiveGLean.TS29591.Sbi

open FiveGLean.TS29500

/-- HTTP/2 is used, over a transport protected by TLS unless it is protected by other means. -/
def transportOk (v : HttpVersion) (tls protectedOtherwise : Bool) : Bool :=
  v.isHttp2 && (tls || !tlsRequired protectedOtherwise)

/-- Without other protection, only TLS over HTTP/2 is accepted. -/
theorem transportOk_unprotected (v : HttpVersion) (tls : Bool) :
    transportOk v tls false = true ↔ v.isHttp2 = true ∧ tls = true := by
  simp [transportOk, tlsRequired]

/-- JSON bodies are `application/json`; the details of an error are
`application/problem+json`. -/
def contentType (problemDetails : Bool) : MediaType :=
  if problemDetails then .problemJson else .json

/-- The mandatory custom headers of TS 29.500 are supported; `optional` lists the optional ones
that this implementation also supports. -/
def headerSupported (h : ReqHeaders.CustomHeaderName) (optional : Bool) : Bool :=
  ReqHeaders.mandatoryCustomHeaders.contains h || optional

/-- Every mandatory custom header is supported whatever the implementation chooses. -/
theorem headerSupported_mandatory (h : ReqHeaders.CustomHeaderName) (o : Bool)
    (hm : h ∈ ReqHeaders.mandatoryCustomHeaders) : headerSupported h o = true := by
  simp [headerSupported, hm]

/-- A notification is a `POST` to the URI that the consumer gave. -/
def notify (notifUri type : String) : FiveGLean.TS29558.HttpReq :=
  FiveGLean.TS29558.notification notifUri type

/-- An error response: status, content type and application cause. -/
structure ErrorReply where
  status : Nat
  contentType : MediaType := .problemJson
  cause : Option String := none
  deriving Repr, DecidableEq

/-- An HTTP error response carries its details as `ProblemDetails`. -/
def errorReply (status : Nat) (cause : Option String) : ErrorReply := { status, cause }

theorem errorReply_problemJson (s : Nat) (c : Option String) :
    (errorReply s c).contentType = contentType true := rfl

/-- The protocol and application errors to support for a method: those of the common table whose
status code is mandatory for that method. -/
def mandatoryErrors (m : HttpMethod) : List ErrorCauseEntry :=
  serverErrorTable.filter fun e => statusSupportFor e.statusCode m == some .mandatory

/-- Each listed error is a common error whose status code is mandatory for the method. -/
theorem mem_mandatoryErrors (m : HttpMethod) (e : ErrorCauseEntry) :
    e ∈ mandatoryErrors m ↔
      e ∈ serverErrorTable ∧ statusSupportFor e.statusCode m = some .mandatory := by
  simp [mandatoryErrors]

/-- With OAuth2 configured, a request needs a valid token with the required scopes; without it,
the request is not subject to OAuth2. -/
def authorizeRequest (configured : Bool) (now : Nat) (needed : List String)
    (token : Option BearerToken) : AuthResult :=
  if configured then authorize now true needed token else .allow

/-- With OAuth2 configured, an accepted token has not expired and holds every needed scope. -/
theorem authorizeRequest_token (now : Nat) (needed : List String) (t : BearerToken)
    (h : authorizeRequest true now needed (some t) = .allow) :
    now < t.expiry ∧ needed.all t.scopes.contains = true := by
  have := authorize_allow_token now true needed t (by simpa [authorizeRequest] using h)
  exact ⟨this.1, this.2.2⟩

/-- A consumer that uses OAuth2 has a token before it invokes the service. -/
def mayConsume (oauth : Bool) (token : Option BearerToken) : Bool := !oauth || token.isSome

end FiveGLean.TS29591.Sbi
