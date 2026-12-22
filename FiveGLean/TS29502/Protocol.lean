/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.Enums

/-!
# TS 29.502 clauses 6.1.1, 6.1.2, 6.1.5, 6.1.7, 6.1.9, 6.1.10, A.2 and D.1.4: protocol rules

The API URI, HTTP and multipart usage, retries, error origin, authorization, redirection and
the hand over of charging identifiers.
-/

namespace FiveGLean.TS29502.Protocol

open FiveGLean.Spec FiveGLean.TS29502

/-! ### API, clause 6.1.1 -/

@[req "REQ-29502-6.1.1-001" "REQ-29502-6.1.1-005"]
def apiName : String := "nsmf-pdusession"
@[req "REQ-29502-6.1.1-006"]
def apiVersion : String := "v1"

/-- `{apiRoot}/<apiName>/<apiVersion>/<resource>`. -/
@[req "REQ-29502-6.1.1-002" "REQ-29502-6.1.1-003" "REQ-29502-6.1.1-004" "REQ-29502-6.1.1-007"]
def resourceUri (apiRoot resource : String) : String :=
  apiRoot ++ "/" ++ apiName ++ "/" ++ apiVersion ++ resource

#guard resourceUri "https://smf.example" "/sm-contexts" ==
  "https://smf.example/nsmf-pdusession/v1/sm-contexts"

/-! ### HTTP and content types, clause 6.1.2 -/

@[req "REQ-29502-6.1.2.1-001" "REQ-29502-6.1.2.1-002" "REQ-29502-6.1.2.1-003"]
def httpVersion : Nat := 2

@[req "REQ-29502-6.1.2.2.2-001" "REQ-29502-6.1.2.2.2-002"
  "REQ-29502-6.1.2.2.2-003" "REQ-29502-6.1.2.2.2-004"]
def jsonContent : String := "application/json"
@[req "REQ-29502-6.1.2.2.2-005" "REQ-29502-6.1.2.2.2-006"]
def problemContent : String := "application/problem+json"
@[req "REQ-29502-6.1.2.2.2-007" "REQ-29502-6.1.2.2.2-008"
  "REQ-29502-6.1.2.2.2-009" "REQ-29502-6.1.2.2.2-010"]
def multipartContent : String := "multipart/related"

/-- A body part of a multipart message. -/
structure Part where
  contentType : String
  contentId : Option String
  deriving DecidableEq, Repr

/-- A multipart message: its `type` parameter, the parts in order, and the Content-ID values
referenced by the `RefToBinaryData` attributes of the JSON part. -/
structure Multipart where
  typeParam : String
  parts : List Part
  references : List String
  deriving DecidableEq, Repr

/-- The HTTP messages that may carry multipart bodies. -/
inductive Message where
  | createSmContext | updateSmContext | releaseSmContext | create | update | other
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.2.4-001" "REQ-29502-6.1.2.4-002"
  "REQ-29502-6.1.2.4-003" "REQ-29502-6.1.2.4-004"]
def mayBeMultipart : Message → Bool
  | .createSmContext | .updateSmContext | .releaseSmContext => true
  | .create | .update => true
  | .other => false

@[req "REQ-29502-6.1.2.4-005" "REQ-29502-6.1.2.4-006"]
theorem create_update_multipart : mayBeMultipart .create ∧ mayBeMultipart .update := by
  decide

/-- The interface that carries the message. -/
inductive Interface where
  | n11 | n16 | n16a
  deriving DecidableEq, Repr

/-- The most binary parts: N1 and/or N2 over N11, N1 payloads over N16, up to three N4 payloads
over N16a. -/
@[req "REQ-29502-6.1.2.4-008" "REQ-29502-6.1.2.4-009"
  "REQ-29502-6.1.2.4-010" "REQ-29502-6.1.2.4-011"]
def maxBinaryParts : Interface → Nat
  | .n11 => 2
  | .n16 => 2
  | .n16a => 3

/-- One JSON root part first, at least one and at most the allowed number of binary parts, each
with a Content-ID that the JSON part references. -/
@[req "REQ-29502-6.1.2.4-007" "REQ-29502-6.1.2.4-012"
  "REQ-29502-6.1.2.4-013" "REQ-29502-6.1.2.4-015"]
def wellFormed (i : Interface) (m : Multipart) : Bool :=
  match m.parts with
  | root :: binaries =>
    root.contentType == "application/json" && !binaries.isEmpty &&
      decide (binaries.length ≤ maxBinaryParts i) &&
      binaries.all fun p => p.contentType.startsWith "application/vnd.3gpp." &&
        (match p.contentId with
        | some id => m.references.contains id
        | none => false)
  | [] => false

@[req "REQ-29502-6.1.2.4-014"]
def typeParamOk (m : Multipart) : Bool := m.typeParam == jsonContent

def sample : Multipart :=
  { typeParam := "application/json"
    parts := [⟨"application/json", none⟩, ⟨"application/vnd.3gpp.5gnas", some "n1"⟩]
    references := ["n1"] }

#guard wellFormed .n11 sample && typeParamOk sample
#guard !wellFormed .n11 { sample with references := [] }
#guard !wellFormed .n11 { sample with parts := sample.parts.reverse }

/-- The standard HTTP headers of TS 29.500 are supported; dates follow RFC 9110. -/
@[req "REQ-29502-6.1.2.2.1-001" "REQ-29502-6.1.2.3.2-001"]
def headerSpecifications : List String :=
  ["TS 29.500 5.2.2", "RFC 9110 5.6.7: day-name, date1, time-of-day"]

/-- The URI variables of each resource: `apiRoot`, and the reference of an individual resource
or of a callback. -/
@[req "REQ-29502-6.1.3.2.2-001" "REQ-29502-6.1.3.3.2-001" "REQ-29502-6.1.3.5.2-001"
  "REQ-29502-6.1.3.6.2-001"]
def uriVariables : String → List String
  | "/sm-contexts" => ["apiRoot"]
  | "/sm-contexts/{smContextRef}" => ["apiRoot", "smContextRef"]
  | "/pdu-sessions" => ["apiRoot"]
  | "/pdu-sessions/{pduSessionRef}" => ["apiRoot", "pduSessionRef"]
  | _ => []

@[req "REQ-29502-6.1.3.7.2-001"]
def callbackUriVariables : List String := ["statusNotificationUri", "vsmfPduSessionUri"]

/-! ### Retries, clause 6.1.2.5 -/

/-- A request attempt. -/
structure Attempt where
  endpoint : String
  originationTimestamp : Nat
  senderTimestamp : Nat
  newConnection : Bool
  deriving DecidableEq, Repr

/-- The next attempt: a new connection to an alternative endpoint chosen from the candidates,
with fresh timestamps; no attempt when the procedure no longer allows it. -/
@[req "REQ-29502-6.1.2.5-001" "REQ-29502-6.1.2.5-002"
  "REQ-29502-6.1.2.5-003" "REQ-29502-6.1.2.5-005"]
def retry (allowed : Bool) (candidates : List String) (now : Nat) :
    Option Attempt :=
  if allowed then
    candidates.head?.map fun e => ⟨e, now, now, true⟩
  else none

/-- Prefer the candidates that are not overloaded, when that information is available. -/
@[req "REQ-29502-6.1.2.5-004"]
def preferLoaded (overloaded : String → Bool) (candidates : List String) : List String :=
  candidates.filter (fun c => !overloaded c) ++ candidates.filter overloaded

/-- The SMF answers a repeated request as the first one, without repeating its effect. -/
@[req "REQ-29502-6.1.2.5-006"]
def handleRepeated (done : List (Nat × Nat)) (key answer : Nat) : List (Nat × Nat) × Nat :=
  match done.lookup key with
  | some a => (done, a)
  | none => ((key, answer) :: done, answer)

theorem handleRepeated_idem (d : List (Nat × Nat)) (k a b : Nat) :
    (handleRepeated (handleRepeated d k a).1 k b).2 = (handleRepeated d k a).2 := by
  cases h : d.lookup k <;> simp [handleRepeated, h]

/-! ### Notifications, clause 6.1.5 -/

/-- The SMF notifies the consumer that gave a callback URI when the status changes, with a POST
on that URI. -/
@[req "REQ-29502-6.1.5.1-001"]
def notificationMethod : String := "POST"

@[req "REQ-29502-6.1.5.2.1-001"]
def statusNotification (callback : Option String) (changed : Bool) :
    Option (String × String) :=
  if changed then callback.map fun u => (notificationMethod, u) else none

@[req "REQ-29502-6.1.5.2.2-001" "REQ-29502-6.1.5.2.2-002" "REQ-29502-6.1.5.2.2-003"]
theorem notification_uses_callback (u : String) :
    statusNotification (some u) true = some ("POST", u) := rfl

/-! ### Errors, clause 6.1.7 -/

/-- Where an error originated. -/
inductive Origin where
  | remoteEntity | respondingEntity
  deriving DecidableEq, Repr

/-- `remoteError` of the ProblemDetails of a V-SMF or I-SMF: true for an error of the remote
entity, optionally false for its own. -/
@[req "REQ-29502-6.1.7.1-001" "REQ-29502-6.1.7.1-002" "REQ-29502-6.1.7.1-003"]
def remoteError (o : Origin) (signalLocal : Bool) : Option Bool :=
  match o with
  | .remoteEntity => some true
  | .respondingEntity => if signalLocal then some false else none

/-- The V-SMF or I-SMF rejects with 504 and `PEER_NOT_RESPONDING` when the other side cannot be
reached, even after retrying alternative endpoints. -/
@[req "REQ-29502-6.1.7.1-004"]
def unreachablePeer (retriesExhausted : Bool) : Option (Nat × String) :=
  if retriesExhausted then some (504, "PEER_NOT_RESPONDING") else none

@[req "REQ-29502-6.1.7.2-001"]
def protocolErrorStatuses : List Nat := [400, 401, 403, 404, 405, 406, 408, 409, 410, 411, 412,
  413, 414, 415, 429, 500, 501, 502, 503, 504]

/-- The common application errors of TS 29.500 may be used; a consumer may count them. -/
@[req "REQ-29502-6.1.7.3-001" "REQ-29502-6.1.7.3-002"]
def countCause (kpi : List (String × Nat)) (cause : String) : List (String × Nat) :=
  match kpi.lookup cause with
  | some n => (cause, n + 1) :: kpi.filter fun p => p.1 != cause
  | none => (cause, 1) :: kpi

/-! ### Authorization and redirection, clauses 6.1.9 and 6.1.10 -/

/-- With OAuth2 in use, a consumer needs a token from the NRF before consuming the service. -/
@[req "REQ-29502-6.1.9-001" "REQ-29502-6.1.9-002"]
def mayConsume (oauth2 hasToken : Bool) : Bool := !oauth2 || hasToken

/-- A redirection to another SMF of the set names the new SMF in `3gpp-Sbi-Target-Nf-Id`. -/
@[req "REQ-29502-6.1.10-001" "REQ-29502-6.1.10-002"]
def redirectHeaders (status : Nat) (location newSmf oldSmf : String) :
    Option (List (String × String)) :=
  if status == 307 || status == 308 then
    some (("Location", location) ::
      if newSmf == oldSmf then [] else [("3gpp-Sbi-Target-Nf-Id", newSmf)])
  else none

/-- On a change of H-SMF or SMF within the set, the V-SMF or I-SMF notifies the AMF. -/
@[req "REQ-29502-6.1.10-003"]
def smfChangeNotification (hrOrIsmf changed : Bool) :
    Option (Enums.ResourceStatus × Enums.Cause) :=
  if hrOrIsmf && changed then some (.updated, .changedAnchorSmf) else none

/-! ### Annex A.2: API roots -/

/-- The resource URIs may differ from the authority of the NF profile; the map of NRF API roots
is keyed by the name of an NRF service. -/
@[req "REQ-29502-A.2-001" "REQ-29502-A.2-002"]
def nrfApiRoot (roots : List (String × String)) (service : String) : Option String :=
  roots.lookup service

/-! ### Annex D.1.4: charging identifiers in mobility -/

/-- What a V-SMF provides to the H-SMF: the Charging ID, and the SMF Charging ID only if both
support the SCID feature. -/
@[req "REQ-29502-D.1.4-001" "REQ-29502-D.1.4-002" "REQ-29502-D.1.4-003"]
def provided (chargingId smfChargingId : String) (vsmfScid hsmfScid : Bool) :
    String × Option String :=
  (chargingId, if vsmfScid && hsmfScid then some smfChargingId else none)

/-- The Charging ID passes unchanged from the source V-SMF to the target V-SMF. -/
@[req "REQ-29502-D.1.4-004"]
def passToTarget (chargingId : String) : String := chargingId

theorem provided_scid (c s : String) (v h : Bool) :
    (provided c s v h).2 = some s ↔ v = true ∧ h = true := by
  cases v <;> cases h <;> simp [provided]

end FiveGLean.TS29502.Protocol
