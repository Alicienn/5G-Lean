/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.IndirectDiscovery

/-!
# TS 29.500: errors, redirection and loop detection with SCPs (clauses 6.10.8 to 6.10.10)
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ApiRoot)

/-! ## Clause 6.10.8.1: retransmission information -/

/-- An error response on its way back to the HTTP client. -/
structure SbiError where
  status : Nat
  cause : Option String := none
  /-- `Server`: NF type and identity of the originator. -/
  server : Option (String × String) := none
  /-- `Via` entries added by relaying proxies (type, FQDN). -/
  via : List (String × String) := []
  noRetry : Bool := false
  retransmitted : Option Bool := none
  attempted : List String := []
  deriving DecidableEq, Repr

/-- Where a client may try again. -/
inductive RetryScope where
  | none
  | otherPath
  | otherServer
  deriving DecidableEq, Repr

/-- Clause 6.10.8.1: with `no-retry` nothing is retried; otherwise a failure at a proxy
calls for another path, a failure at the server for another server. -/
def retryScope (atProxy : Bool) (e : SbiError) : RetryScope :=
  if e.noRetry then .none else if atProxy then .otherPath else .otherServer

/-- The application errors by which a proxy or server rejects for lack of resources. -/
def resourceRejectionCauses : List String :=
  ["INSUFFICIENT_RESOURCES", "NF_CONGESTION", "NF_SERVICE_CONGESTION"]

/-- Clause 6.10.8.1: after a rejection for lack of resources, the client may try the same
server through another SCP or SEPP when a proxy rejected, or another server when the server
did. `none`: this rule permits no retry. -/
@[req "REQ-29500-6.10.8.1-003"]
def resourceRetryScope (atProxy : Bool) (e : SbiError) : Option RetryScope :=
  if !e.noRetry && e.cause.any resourceRejectionCauses.contains then
    some (retryScope atProxy e)
  else none

theorem retryScope_noRetry (b : Bool) (e : SbiError) (h : e.noRetry = true) :
    retryScope b e = .none := by simp [retryScope, h]

/-- Clause 6.10.8.1: an SCP that retransmitted says so, with the optional list of what it
tried (`listed`, possibly empty); one that did not may say so (`saysNot`). -/
@[req "REQ-29500-6.10.8.1-005" "REQ-29500-6.10.8.1-006" "REQ-29500-6.10.8.1-007"]
def markRetransmission (didRetransmit saysNot : Bool) (listed : List String)
    (e : SbiError) : SbiError :=
  if didRetransmit then { e with retransmitted := some true, attempted := listed }
  else if saysNot then { e with retransmitted := some false }
  else e

/-- Clause 6.10.8.1: an error that says the request was retransmitted is forwarded unmodified
by a SEPP, and by an SCP that does not reselect; an SCP whose reselection fails may add what
it tried. -/
@[req "REQ-29500-6.10.8.1-009"]
def relayRetransmitted (isScp : Bool) (reselectedFailed : List String) (e : SbiError) :
    SbiError :=
  if isScp && e.retransmitted == some true && !reselectedFailed.isEmpty then
    { e with attempted := e.attempted ++ reselectedFailed }
  else e

theorem relayRetransmitted_sepp (l : List String) (e : SbiError) :
    relayRetransmitted false l e = e := rfl

theorem relayRetransmitted_unmodified (b : Bool) (e : SbiError) :
    relayRetransmitted b [] e = e := by simp [relayRetransmitted]

/-! ## Clause 6.10.8.2, 6.10.8.3: originator of an error -/

/-- Clause 6.10.8.2: the originator should set `Server` with its type and identity (FQDN of
an SCP or SEPP, instance id of an NF). -/
@[req "REQ-29500-6.10.8.2-001"]
def originate (nfType identity : String) (status : Nat) (cause : Option String) : SbiError :=
  { status, cause, server := some (nfType, identity) }

/-- Clause 6.10.8.3: a relaying SCP or SEPP adds `Via` (protocol, its type and FQDN) and
forwards status and application error unchanged. -/
@[req "REQ-29500-6.10.8.3-006"]
def relayError (nfType fqdn : String) (e : SbiError) : SbiError :=
  { e with via := e.via ++ [(nfType, fqdn)] }

theorem relayError_unchanged (t f : String) (e : SbiError) :
    (relayError t f e).status = e.status ∧ (relayError t f e).cause = e.cause ∧
    (relayError t f e).server = e.server := ⟨rfl, rfl, rfl⟩

/-- Who originated an error, as seen by the client whose next hop is `nextHop`. -/
@[req "REQ-29500-6.10.8.2-004" "REQ-29500-6.10.8.3-005"]
def originatedByNextHop (nextHop : String) (e : SbiError) : Option Bool :=
  if e.via.any (·.2 == nextHop) then some false
  else e.server.map (·.2 == nextHop)

theorem originatedByNextHop_originate (t i : String) (s : Nat) (c : Option String) :
    originatedByNextHop i (originate t i s c) = some true := by
  simp [originatedByNextHop, originate]

/-- Failures an SCP may hit when handling a request. -/
inductive ScpFailure where
  | noReachableTarget
  | nrfUnreachable
  /-- Status answered by the NRF to the discovery request. -/
  | nrfError (status : Nat) (cause : Option String)
  | noMatchingProducer
  deriving DecidableEq, Repr

/-- Clause 6.10.8.2: the error an SCP originates, with its FQDN in `Server`. -/
@[req "REQ-29500-6.10.8.2-005" "REQ-29500-6.10.8.2-008" "REQ-29500-6.10.8.2-009" "REQ-29500-6.10.8.2-010"]
def scpError (fqdn : String) : ScpFailure → SbiError
  | .noReachableTarget => originate "SCP" fqdn 504 (some "TARGET_NF_NOT_REACHABLE")
  | .nrfUnreachable => originate "SCP" fqdn 504 (some "NRF_NOT_REACHABLE")
  | .nrfError s c =>
    if 500 ≤ s ∨ s = 429 then originate "SCP" fqdn 502 (some "NF_DISCOVERY_ERROR")
    else originate "SCP" fqdn s c
  | .noMatchingProducer => originate "SCP" fqdn 400 (some "NF_DISCOVERY_FAILURE")

/-- Clause 6.10.8.2: NRF 4xx errors are relayed with their cause; every case carries the SCP
identity. -/
theorem scpError_server (f : String) (x : ScpFailure) : (scpError f x).server = some ("SCP", f) := by
  cases x <;> simp only [scpError, originate]
  split <;> rfl

/-- Clause 6.10.8.2: a 4xx answer of the NRF is relayed with its status and cause. -/
@[req "REQ-29500-6.10.8.2-011"]
theorem scpError_nrf_client_error (f : String) (s : Nat) (c : Option String)
    (h4 : 400 ≤ s ∧ s < 500) (h429 : s ≠ 429) :
    (scpError f (.nrfError s c)).status = s ∧ (scpError f (.nrfError s c)).cause = c := by
  have h : ¬ (500 ≤ s ∨ s = 429) := by omega
  simp [scpError, originate, h]

/-- Clause 6.10.8.2: no matching producer in a successful discovery gives 400. -/
@[req "REQ-29500-6.10.8.2-012"]
theorem scpError_no_producer (f : String) :
    (scpError f .noMatchingProducer).status = 400 ∧
    (scpError f .noMatchingProducer).cause = some "NF_DISCOVERY_FAILURE" := ⟨rfl, rfl⟩

/-- Clause 6.10.8.2: a cSEPP rejects a request carrying `encBlockIndex` from an NF, naming
itself and the incorrect IE, the one that carries it (`ie`, mandatory or not). -/
@[req "REQ-29500-6.10.8.2-007" "REQ-29500-6.10.8.2-006"]
def cseppRejectEncBlockIndex (fqdn : String) (mandatoryIe : Bool) (ie : String) :
    SbiError × List String :=
  -- the second component is the `invalidParams` attribute
  (originate "SEPP" fqdn 400
    (some (if mandatoryIe then "MANDATORY_IE_INCORRECT" else "OPTIONAL_IE_INCORRECT")),
   [ie])

/-! ## Clause 6.10.9.1: redirection -/

/-- A redirect answer. -/
structure Redirect where
  status : Nat
  location : Option String
  targetNfId : Option String := none
  /-- `RedirectResponse` cause and the proxy it points at. -/
  cause : Option String := none
  targetProxy : Option ApiRoot := none
  deriving DecidableEq, Repr

/-- Clause 6.10.9.1: redirection to another instance uses 307 or 308 with `Location`, and
should name the instance in `3gpp-Sbi-Target-Nf-Id` when it changes. -/
@[req "REQ-29500-6.10.9.1-002"]
def redirectToInstance (permanent : Bool) (location : String) (nfId : Option String) : Redirect :=
  { status := if permanent then 308 else 307, location := some location, targetNfId := nfId }

/-- Clause 6.10.9.1: redirection to another SCP or SEPP: `RedirectResponse` with the cause
and the target, plus an implementation specific `Location`. -/
@[req "REQ-29500-6.10.9.1-007" "REQ-29500-6.10.9.1-008" "REQ-29500-6.10.9.1-011"]
def redirectToProxy (permanent sepp : Bool) (target : ApiRoot) (location : String) : Redirect :=
  { status := if permanent then 308 else 307, location := some location,
    cause := some (if sepp then "SEPP_REDIRECTION" else "SCP_REDIRECTION"),
    targetProxy := some target }

/-- Clause 6.10.9.1: over an interface other than N32, a SEPP may redirect to another SEPP. -/
@[req "REQ-29500-6.10.9.1-010"]
def seppRedirect (overN32 permanent : Bool) (target : ApiRoot) (location : String) :
    Option Redirect :=
  if overN32 then none else some (redirectToProxy permanent true target location)

/-- What the client does with a redirect. -/
inductive FollowUp where
  | retryAt (uri : String)
  | retryViaProxy (apiRoot : ApiRoot)
  | fail
  deriving DecidableEq, Repr

/-- Clause 6.10.9.1: a proxy redirection ignores `Location` and uses the indicated apiRoot;
otherwise the request goes to the new instance. -/
@[req "REQ-29500-6.10.9.1-004" "REQ-29500-6.10.9.1-009" "REQ-29500-6.10.9.1-012"]
def followRedirect (r : Redirect) : FollowUp :=
  if r.cause == some "SCP_REDIRECTION" || r.cause == some "SEPP_REDIRECTION" then
    (r.targetProxy.map .retryViaProxy).getD .fail
  else (r.location.map .retryAt).getD .fail

theorem followRedirect_proxy (p s : Bool) (t : ApiRoot) (l : String) :
    followRedirect (redirectToProxy p s t l) = .retryViaProxy t := by
  cases s <;> simp [followRedirect, redirectToProxy]

/-- The path of an absolute URI, without query and fragment; a relative reference is already
a path. -/
def uriPath (uri : String) : String :=
  let chars := match uri.splitOn "://" with
    | [_, rest] => rest.toList.dropWhile fun c => c != '/' && c != '?' && c != '#'
    | _ => uri.toList
  String.ofList (chars.takeWhile fun c => c != '?' && c != '#')

/-- Clause 6.10.9.1: whether the SCP sends the request to the new target itself. A redirect to
a different URI path than the one sent is forwarded to the client; otherwise local policy
may let the SCP follow it. -/
@[req "REQ-29500-6.10.9.1-005"]
def scpOnRedirect (sentUri location : String) (followByPolicy : Bool) : Bool :=
  uriPath location == uriPath sentUri && followByPolicy

theorem scpOnRedirect_path_change (sentUri location : String) (p : Bool)
    (h : uriPath location ≠ uriPath sentUri) : scpOnRedirect sentUri location p = false := by
  simp [scpOnRedirect, h]

/-! ## Clause 6.10.10: loops -/

/-- Outcome of forwarding with loop protection. -/
inductive ForwardDecision where
  | forward (maxHops : Option Nat) (via : List String)
  | reject (status : Nat) (cause : String)
  deriving DecidableEq, Repr

/-- Clause 6.10.10.2: depth control: the client or first SCP inserts
`3gpp-Sbi-Max-Forward-Hops`; each SCP forwarding to an SCP rejects at zero, else
decrements. -/
@[req "REQ-29500-6.10.10.2-002" "REQ-29500-6.10.10.2-003" "REQ-29500-6.10.10.2-004"]
def forwardDepth (header : Option Nat) (configured : Nat) : Except (Nat × String) Nat :=
  match header with
  | none => .ok configured
  | some 0 => .error (502, "MAX_SCP_HOPS_REACHED")
  | some (n + 1) => .ok n

theorem forwardDepth_decreases (n c m : Nat) (h : forwardDepth (some n) c = .ok m) : m < n := by
  cases n with
  | zero => simp [forwardDepth] at h
  | succ k => simp [forwardDepth] at h; omega

/-- The received-by part of a `Via` entry, after the received protocol if it is written. -/
def viaReceivedBy (entry : String) : String :=
  match entry.splitOn " " with
  | _ :: by_ :: _ => by_
  | _ => entry

/-- Clause 6.10.10.3: proxies, SCPs and SEPPs record themselves in `Via`; an SCP finding its
own `SCP-<fqdn>` rejects with 400 `MSG_LOOP_DETECTED`. -/
@[req "REQ-29500-6.10.10.3-002" "REQ-29500-6.10.10.3-003"]
def forwardVia (detect : Bool) (own : String) (via : List String) : ForwardDecision :=
  let me := ("SCP-" ++ own).toLower
  if detect && via.any (fun e => e.toLower == me || (viaReceivedBy e).toLower == me) then
    .reject 400 "MSG_LOOP_DETECTED"
  else .forward none (via ++ ["SCP-" ++ own])

/-- A message cannot pass twice through the same SCP when detection is on. -/
theorem forwardVia_twice (own : String) (v w : List String) (h : Option Nat)
    (hf : forwardVia true own v = .forward h w) :
    forwardVia true own w = .reject 400 "MSG_LOOP_DETECTED" := by
  unfold forwardVia at hf ⊢
  simp only at hf ⊢
  split at hf
  · simp at hf
  · cases hf; simp

/-- Clause 6.10.10.1: several SCPs may loop; two optional mechanisms detect it. -/
structure LoopProtection where
  depthControl : Bool := false
  viaDetection : Bool := false
  deriving DecidableEq, Repr

end FiveGLean.TS29500
