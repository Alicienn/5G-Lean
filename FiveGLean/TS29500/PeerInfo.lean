/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Routing
import FiveGLean.TS29500.RespHeaders

/-!
# TS 29.500: correlation, peer and purpose information (clauses 6.13, 6.14, Annexes B, D)
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-! ## Clause 6.13.2: UE correlation -/

/-- A UE identifier with its `ctype`. -/
structure UeId where
  ctype : String
  value : String
  deriving DecidableEq, Repr

/-- Clause 6.13.2.1: at least one identifier, at most one of each type, only allowed types. -/
@[req "REQ-29500-6.13.2.1-002" "REQ-29500-6.13.2.1-004"]
def correlationOk (allowed : String → Bool) (ids : List UeId) : Bool :=
  !ids.isEmpty && decide (ids.map (·.ctype)).Nodup && ids.all (fun i => allowed i.ctype)

/-- Clauses 6.13.2.1, 6.13.2.2: when supported and enabled by policy, the client may include a
UE identity (`includes` is its choice); it takes the SUPI if it has it, else the most appropriate
known identity (the first of `known`). -/
@[req "REQ-29500-6.13.2.1-001" "REQ-29500-6.13.2.2-001" "REQ-29500-6.13.2.2-002" "REQ-29500-6.13.2.2-003"]
def correlationFor (enabled includes : Bool) (supi : Option UeId) (known : List UeId) : List UeId :=
  if enabled && includes then (supi.orElse fun _ => known.head?).toList else []

/-- Clause 6.13.2.2: a server that supports the header may return the received identity (`echo`
is its choice), may add its own on success when none was received, and adds none in an error
response to a request without the header. -/
@[req "REQ-29500-6.13.2.2-004" "REQ-29500-6.13.2.2-006" "REQ-29500-6.13.2.2-007"]
def responseCorrelation (supports echo success : Bool) (received own : List UeId) : List UeId :=
  if !supports then []
  else if !received.isEmpty then (if echo then received else [])
  else if success then own else []

theorem responseCorrelation_error (supports echo : Bool) (own : List UeId) :
    responseCorrelation supports echo false [] own = [] := by
  cases supports <;> rfl

/-- Clause 6.13.2.2: stored at subscription and repeated in callbacks. -/
def callbackCorrelation (stored : List UeId) : List UeId := stored

/-- Clause 6.13.2.2: SCPs forward it unmodified; a SEPP may remove it per policy. -/
@[req "REQ-29500-6.13.2.2-008" "REQ-29500-6.13.2.2-011"]
def forwardCorrelation (isSepp remove : Bool) (ids : List UeId) : List UeId :=
  if isSepp && remove then [] else ids

/-- A request an SCP sends while handling a service request in indirect communication. -/
inductive ScpOutgoing where
  | nrfDiscovery
  | serviceRequest (reselected : Bool)
  deriving DecidableEq, Repr

/-- Clause 6.13.2.2: the requests the SCP sends for a service request received with the identity
`received`: the NF Discovery request to the NRF if it discovers, and the request to the producer,
reselected or not, each with the identity unmodified. -/
@[req "REQ-29500-6.13.2.2-009" "REQ-29500-6.13.2.2-010"]
def scpCorrelationRequests (discovers reselects : Bool) (received : List UeId) :
    List (ScpOutgoing × List UeId) :=
  (if discovers then [(.nrfDiscovery, received)] else []) ++
    [(.serviceRequest reselects, received)]

/-! ## Clause 6.13.3: NF peer information -/

/-- Content of `3gpp-Sbi-NF-Peer-Info`. -/
structure PeerInfo where
  source : Option String := none
  destination : Option String := none
  srcScp : Option String := none
  dstScp : Option String := none
  deriving DecidableEq, Repr

/-- Clauses 6.13.3.1, 6.13.3.2: the client names itself and, if known, the destination (by
instance id, or FQDN when unknown). -/
@[req "REQ-29500-6.13.3.2-001"]
def requestPeerInfo (self : String) (destinationId destinationFqdn : Option String) : PeerInfo :=
  { source := some self, destination := destinationId.orElse fun _ => destinationFqdn }

/-- Clause 6.13.3.2: the response swaps source and destination, using the server's current
identity (also when the request had a stale one or no header). -/
@[req "REQ-29500-6.13.3.2-002" "REQ-29500-6.13.3.2-004" "REQ-29500-6.13.3.2-005"]
def responsePeerInfo (server : String) (request : Option PeerInfo) : PeerInfo :=
  { source := some server, destination := request.bind (·.source) }

/-- Clause 6.13.3.1: the client names itself and the destination, by instance id or else by FQDN,
and the server names both in its response, so requests and responses between the pair are
identified. -/
@[req "REQ-29500-6.13.3.1-001"]
theorem peerInfo_identifies_pair (client server : String) (fqdn : Option String) :
    requestPeerInfo client (some server) fqdn =
      { source := some client, destination := some server } ∧
    (requestPeerInfo client none fqdn).destination = fqdn ∧
    responsePeerInfo server (some (requestPeerInfo client (some server) fqdn)) =
      { source := some server, destination := some client } :=
  ⟨rfl, rfl, rfl⟩

theorem responsePeerInfo_swaps (s c : String) (d : Option String) :
    responsePeerInfo s (some (requestPeerInfo c d none)) =
      { source := some s, destination := some c } := rfl

/-- Clause 6.13.3.2: forwarding the header. An SCP may update the destination if it (re)selects
the receiver (`selected`) and sets `srcscp` and `dstscp` from the source and destination SCP of the
forwarded message; a SEPP only updates `dstscp`, when it relays towards an SCP (`dstScp` is then
that SCP). -/
@[req "REQ-29500-6.13.3.2-006"]
def forwardPeerInfo (isSepp : Bool) (selected : Option String) (srcScp dstScp : Option String)
    (p : PeerInfo) : PeerInfo :=
  if isSepp then { p with dstScp := dstScp.orElse (fun _ => p.dstScp) }
  else { p with destination := selected.orElse (fun _ => p.destination), srcScp, dstScp }

/-- Clause 6.13.3.2: an error generated by an SCP or SEPP names it as source and the
requester as destination. -/
@[req "REQ-29500-6.13.3.2-008"]
def proxyErrorPeerInfo (proxy : String) (request : PeerInfo) : PeerInfo :=
  { source := some proxy, destination := request.source }

/-! ## Clause 6.14: inter-PLMN signalling purpose -/

/-- Configuration of a SEPP about other PLMNs: the relationship (allowed purposes) with each
PLMN pair, preconfigured (cSEPP) or negotiated (pSEPP, TS 29.573). -/
structure PurposePolicy where
  allowed : PlmnId → PlmnId → List N32Purpose

/-- Clause 6.14.2: a consumer (or SCP in model D) targeting another PLMN may state the
purpose, with additional information. -/
@[req "REQ-29500-6.14.2-001"]
def purposeHeader (targetOtherPlmn : Bool) (purpose : Option InterplmnPurposeHeader) :
    Option InterplmnPurposeHeader :=
  if targetOtherPlmn then purpose else none

/-- What the receiving SEPP evaluates, from its own network or from the peer SEPP. -/
structure PurposeSignalling where
  source : PlmnId
  target : PlmnId
  purpose : Option N32Purpose := none

/-- Verdict of a SEPP: continue, or reject a purpose that is not allowed. -/
inductive PurposeVerdict where
  | process
  | reject (status : Nat) (cause : String)
  deriving DecidableEq, Repr

/-- Clause 6.14.3: the receiving SEPP evaluates source PLMN, target PLMN and purpose; a
missing header counts as roaming and inter-PLMN mobility. -/
@[req "REQ-29500-6.14.3-005" "REQ-29500-6.14.3-006" "REQ-29500-6.14.3-008"
  "REQ-29500-6.14.3-010"]
def evaluatePurpose (policy : PurposePolicy) (source target : PlmnId)
    (header : Option N32Purpose) : PurposeVerdict :=
  let ok : Bool := match header with
    | some p => (policy.allowed source target).contains p
    | none => (policy.allowed source target).any
        (fun p => p == .roaming || p == .interPlmnMobility)
  if ok then .process else .reject 403 "REQUESTED_PURPOSE_NOT_ALLOWED"

/-- Clause 6.14.3: the receiving SEPP, on either side, evaluates the intended purpose from the
source PLMN, the target PLMN and the `3gpp-Sbi-Interplmn-Purpose` header if available. -/
@[req "REQ-29500-6.14.3-001" "REQ-29500-6.14.3-002" "REQ-29500-6.14.3-003"
  "REQ-29500-6.14.3-004"]
def evaluateSignalling (policy : PurposePolicy) (s : PurposeSignalling) : PurposeVerdict :=
  evaluatePurpose policy s.source s.target s.purpose

/-- Clause 6.14.3: a purpose that the policy does not allow is rejected with 403. -/
@[req "REQ-29500-6.14.3-009"]
theorem evaluatePurpose_not_allowed (policy : PurposePolicy) (source target : PlmnId)
    (p : N32Purpose) (h : (policy.allowed source target).contains p = false) :
    evaluatePurpose policy source target (some p) =
      .reject 403 "REQUESTED_PURPOSE_NOT_ALLOWED" := by
  unfold evaluatePurpose
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-! ## Annex B and Annex D -/

/-- Annex B: the callback value of an operation outside Table B.1 is built from the service
and operation names. -/
@[req "REQ-29500-B-001"]
def callbackValue (serviceName operation : String) : String := serviceName ++ "_" ++ operation

/-- Annex B: values compare case insensitively. -/
@[req "REQ-29500-B-002"]
def callbackValueEq (a b : String) : Bool := a.toLower == b.toLower

/-- Annex D: the collected ABNF serves parser tools. Such tools apply a left-most match, so
alternatives are written longest first (e.g. `"imeisv" / "imei"`); this is ordered choice. -/
def firstAlternative (alternatives : List String) (input : String) : Option String :=
  alternatives.find? (fun a => a.toList.isPrefixOf input.toList)

/-- The order matters: only the longest-first order reads `imeisv` entirely. -/
theorem firstAlternative_order :
    firstAlternative ["imeisv", "imei"] "imeisv" = some "imeisv" ∧
    firstAlternative ["imei", "imeisv"] "imeisv" = some "imei" := by decide

end FiveGLean.TS29500
