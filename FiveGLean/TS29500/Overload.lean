/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.LoadControl

/-!
# TS 29.500: overload control (clause 6.4)

Overload control with HTTP status codes and with the OLC-H feature (`3gpp-Sbi-Oci`):
producer reaction, client abatement with priority protection, OCI store with timestamps and
period of validity, scopes and the Loss algorithm.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ControlScope OciEntry)

/-! ## Clause 6.4.1: general -/

/-- The three layers of congestion control. -/
inductive CongestionControl where
  | tcp
  | http2FlowControl
  | statusCodes
  | oci
  deriving DecidableEq, Repr

/-- Clause 6.4.1: enforcement rejects or redirects a fraction of requests. -/
inductive Enforcement where
  | reject
  | redirect
  | pass
  deriving DecidableEq, Repr

/-- A request seen by the enforcing client. -/
structure PendingRequest where
  /-- Larger is more important. -/
  priority : Nat
  /-- MPS or other priority traffic, or emergency. -/
  protectedTraffic : Bool := false
  deriving DecidableEq, Repr

/-! ## Clause 6.4.2: overload control with status codes -/

/-- Clause 6.4.2.1: the codes a producer under or near overload may use. -/
@[req "REQ-29500-6.4.2.1-003" "REQ-29500-6.4.2.1-004" "REQ-29500-6.4.2.1-005"]
def isOverloadStatus (status : Nat) : Bool := status == 503 || status == 429 || status == 307

/-- Clause 6.4.2.1: the codes a producer may answer with to mitigate a potential overload, for
requests received during (`overloaded`) or close to reaching (`closeToOverload`) an overload
situation; outside of it none of them is used for this purpose. -/
@[req "REQ-29500-6.4.2.1-002"]
def mitigationStatuses (overloaded closeToOverload : Bool) : List Nat :=
  if overloaded || closeToOverload then [503, 429, 307] else []

/-- Order in which a client abates traffic: unprotected before protected, then lowest
priority first. -/
def abateBefore (a b : PendingRequest) : Bool :=
  if a.protectedTraffic == b.protectedTraffic then decide (a.priority ≤ b.priority)
  else !a.protectedTraffic

/-- Clauses 6.4.1 and 6.4.2.1: abate `n` requests in priority order, protected traffic
last and only if the reduction cannot be reached otherwise. -/
@[req "REQ-29500-6.4.2.1-008" "REQ-29500-6.4.2.1-009" "REQ-29500-6.4.1-004"]
def abated (n : Nat) (reqs : List PendingRequest) : List PendingRequest :=
  (reqs.mergeSort abateBefore).take n

theorem abated_length (n : Nat) (r : List PendingRequest) : (abated n r).length = min n r.length := by
  simp [abated, List.length_mergeSort]

/-- Clause 6.4.2.1: diversion to an alternative producer is preferred to throttling. -/
@[req "REQ-29500-6.4.2.1-007"]
def abateOne (alternativeAvailable : Bool) : Enforcement :=
  if alternativeAvailable then .redirect else .reject

/-- Clause 6.4.2.1: a producer blocked by a 503/429 from a third NF answers its consumer
with 502 `INBOUND_SERVER_ERROR`. The exception: a V-SMF/I-SMF between the AMF and the H-SMF/SMF
relays the status with `remoteError`. Any other status is not covered by this rule. -/
@[req "REQ-29500-6.4.2.1-010" "REQ-29500-6.4.2.1-011"]
def relayedOverload (isVsmfOrIsmf consumerIsAmf blockedByHsmfOrSmf : Bool) (downstream : Nat) :
    Option (Nat × Option String × Bool) :=
  if downstream == 503 || downstream == 429 then
    some (if isVsmfOrIsmf && consumerIsAmf && blockedByHsmfOrSmf then (downstream, none, true)
      else (502, some "INBOUND_SERVER_ERROR", false))
  else none

/-- An overload response. -/
structure OverloadResponse where
  status : Nat
  retryAfter : Option Nat := none
  location : Option String := none
  problemDetail : Option String := none
  deriving DecidableEq, Repr

/-- Clause 6.4.2.2: reject with 503, optionally with details and `Retry-After`. -/
@[req "REQ-29500-6.4.2.2-002" "REQ-29500-6.4.2.2-003"]
def reject503 (retryAfter : Option Nat) (detail : Option String) : OverloadResponse :=
  { status := 503, retryAfter, problemDetail := detail }

/-- Clause 6.4.2.3: reject with 429, if supported, optionally with `Retry-After`. -/
@[req "REQ-29500-6.4.2.3-002"]
def reject429 (supported : Bool) (retryAfter : Option Nat) : Option OverloadResponse :=
  if supported then some { status := 429, retryAfter } else none

/-- Clause 6.4.2.2: the client adapts its abatement to the rejected versus accepted ratio:
more abatement while rejections are observed, less when everything is accepted. -/
def adaptAbatement (percent rejected : Nat) : Nat :=
  if rejected = 0 then percent - 10 else min 100 (percent + 10)

theorem adaptAbatement_le (p r : Nat) (h : p ≤ 100) : adaptAbatement p r ≤ 100 := by
  unfold adaptAbatement; split <;> omega

/-- Clause 6.4.2.4: redirect to a less loaded server, SCP or SEPP, only if its load is
known; the target is given by `Location`. -/
@[req "REQ-29500-6.4.2.4-001" "REQ-29500-6.4.2.4-002" "REQ-29500-6.4.2.4-003" "REQ-29500-6.4.2.4-004"]
def redirect307 (ownLoad : Nat) (alternative : Option (String × Option Nat)) :
    Option OverloadResponse :=
  match alternative with
  | some (uri, some load) => if load < ownLoad then some { status := 307, location := some uri }
      else none
  | _ => none

theorem redirect307_unknown_load (o : Nat) (u : String) : redirect307 o (some (u, none)) = none := rfl

/-- Clause 6.4.2.4: the client detects redirection loops. -/
@[req "REQ-29500-6.4.2.4-005"]
def redirectLoop (visited : List String) (next : String) : Bool := visited.contains next

/-! ## Clauses 6.4.3.1 to 6.4.3.3: OLC-H and conveyance -/

/-- Clause 6.4.3.1: OLC-H is optional; when supported an overloaded producer or consumer
(or SCP/SEPP) sends OCI once its implementation dependent threshold is reached. -/
@[req "REQ-29500-6.4.3.1-002"]
def shouldSendOci (supported : Bool) (level threshold : Nat) : Bool :=
  supported && decide (threshold ≤ level)

/-- Clause 6.4.3.2: OCI is piggybacked in `3gpp-Sbi-Oci` headers, whether or not the peer
supports the feature. -/
@[req "REQ-29500-6.4.3.2-001" "REQ-29500-6.4.3.2-004"]
def attachOci (generated : List OciEntry) (_peerSupportsOlcH : Bool) : List (String × String) :=
  generated.map (fun e => ("3gpp-Sbi-Oci", e.print))

/-- Clause 6.4.3.2: the headers an NF, SCP or SEPP adds to the message sent to the peer: once it
detects overload (`shouldSendOci`), its current OCI in `3gpp-Sbi-Oci` headers, else nothing. -/
@[req "REQ-29500-6.4.3.2-002"]
def overloadOciHeaders (supported : Bool) (level threshold : Nat) (current : List OciEntry) :
    List (String × String) :=
  if shouldSendOci supported level threshold then attachOci current false else []

/-- Clause 6.4.3.1: an SCP or SEPP consumes OCI about SCPs and SEPPs and forwards OCI about
producers and consumers. -/
@[req "REQ-29500-6.4.3.1-006"]
def forwardOci (received : List OciEntry) : List OciEntry :=
  received.filter (fun e => !isHopScope e.scope)

/-- Clause 6.4.3.1: the receiver adjusts what it sends to the overloaded entity: service
requests towards producers, notifications towards consumers. -/
def throttledBy (ociSender : SbiNode) (isNotification : Bool) : Bool :=
  match ociSender with
  | .producer => !isNotification
  | .consumer => isNotification
  | .scp | .sepp => true

/-- Clause 6.4.3.1: a SEPP's own OCI over N32-f goes in the outer message. -/
def seppOciPlacement (_prins : Bool) : N32Placement := .outerMessage

/-- Clause 6.4.3.3: approaches for conveying OCI, which may be combined. -/
structure OciConveyance where
  onChange : Bool := true
  periodic : Option Nat := none
  refreshValidity : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29500-6.4.3.3-005" "REQ-29500-6.4.3.3-006"]
def OciConveyance.send (c : OciConveyance) (changed : Bool) (sinceLast validity : Nat) : Bool :=
  (c.onChange && changed) || c.periodic.any (· ≤ sinceLast) ||
  (c.refreshValidity && decide (validity ≤ sinceLast + 1))

/-! ## Clauses 6.4.3.4.1 to 6.4.3.4.4: the OCI -/

/-- An OCI as stored by the receiver. -/
structure OverloadRecord where
  scope : ControlScope
  snssais : List String := []
  dnns : List String := []
  time : Nat
  /-- Overload Reduction Metric, percent. -/
  metric : Nat
  validity : Nat
  receivedAt : Nat := 0
  deriving DecidableEq, Repr

/-- Clause 6.4.3.4.3: the metric lies in 0..100. -/
def OverloadRecord.valid (r : OverloadRecord) : Bool := decide (r.metric ≤ 100)

/-- Clause 6.4.3.4.3: variations of up to 5 units should not be advertised. -/
@[req "REQ-29500-6.4.3.4.3-002" "REQ-29500-6.4.3.4.3-003"]
def worthAdvertisingOci (old new : Nat) : Bool := decide (6 ≤ metricVariation old new)

def OverloadRecord.sameKey (a b : OverloadRecord) : Bool :=
  a.scope == b.scope && a.snssais == b.snssais && a.dnns == b.dnns

/-- Clause 6.4.3.4.4: the condition holds from reception until the validity period ends. -/
@[req "REQ-29500-6.4.3.4.4-001"]
def OverloadRecord.active (now : Nat) (r : OverloadRecord) : Bool :=
  decide (now < r.receivedAt + r.validity)

/-- Clause 6.4.3.4.2: a newer OCI for a scope overwrites the stored one and restarts the
validity timer; an OCI that is not newer is discarded. -/
@[req "REQ-29500-6.4.3.4.2-001" "REQ-29500-6.4.3.4.2-004" "REQ-29500-6.4.3.4.4-003"]
def storeOci (now : Nat) (store : List OverloadRecord) (r : OverloadRecord) :
    List OverloadRecord :=
  let r' := { r with receivedAt := now }
  match store.find? (·.sameKey r) with
  | some old => if old.time < r.time then r' :: store.filter (fun x => !x.sameKey r) else store
  | none => r' :: store

theorem storeOci_stale (now : Nat) (s : List OverloadRecord) (r old : OverloadRecord)
    (h : s.find? (·.sameKey r) = some old) (ht : r.time ≤ old.time) : storeOci now s r = s := by
  unfold storeOci
  simp only [h]
  simp only [show ¬ old.time < r.time by omega, ↓reduceIte]

/-- Clause 6.4.3.4.4: a newer OCI replaces the stored one of the same scope, and holds until
its validity period expires. -/
@[req "REQ-29500-6.4.3.4.4-002"]
theorem storeOci_newer (now t : Nat) (s : List OverloadRecord) (r old : OverloadRecord)
    (h : s.find? (·.sameKey r) = some old) (ht : old.time < r.time) :
    (∀ x ∈ storeOci now s r, x.sameKey r = true → x = { r with receivedAt := now }) ∧
    (({ r with receivedAt := now } : OverloadRecord).active t = true ↔ t < now + r.validity) := by
  refine ⟨fun x hx hk => ?_, by simp [OverloadRecord.active]⟩
  simp only [storeOci, h, ht, ite_true] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · rfl
  · have := (List.mem_filter.mp hx).2
    simp [hk] at this

theorem OverloadRecord.expired (r : OverloadRecord) (now : Nat)
    (h : r.receivedAt + r.validity ≤ now) : r.active now = false := by
  simp [active]; omega

/-- Clause 6.4.3.4.2: the generator changes the timestamp exactly when it modifies the OCI
or extends its validity. -/
@[req "REQ-29500-6.4.3.4.2-005" "REQ-29500-6.4.3.4.2-006"]
def nextTimestamp (old now : Nat) (modified extend : Bool) : Nat :=
  if modified || extend then max now (old + 1) else old

theorem nextTimestamp_unchanged (o n : Nat) : nextTimestamp o n false false = o := rfl

/-- Clause 6.4.3.4.2: the OCIs received at `now` for a scope, if more recent than the stored ones,
replace all of them, those for particular S-NSSAI/DNN included; their validity timers start at
`now`. -/
@[req "REQ-29500-6.4.3.4.2-002" "REQ-29500-6.4.3.4.2-003"]
def replaceOciForScope (now : Nat) (store : List OverloadRecord) (scope : ControlScope)
    (msg : List OverloadRecord) : List OverloadRecord :=
  if msg.any (fun r => store.all (fun o => o.scope != scope || decide (o.time < r.time))) then
    msg.map (fun r => { r with receivedAt := now }) ++ store.filter (fun o => o.scope != scope)
  else store

/-- Clause 6.4.3.4.1: how many OCI headers of its own a node may put in a message of each kind,
whatever the status code (`none`: no limit, `some 0`: none). A producer may include one or more in
a service response or a notification request; a consumer one in a notification response or a
service request; an SCP or SEPP one in any of the four. -/
@[req "REQ-29500-6.4.3.4.1-001" "REQ-29500-6.4.3.4.1-015" "REQ-29500-6.4.3.4.1-016"]
def maxOwnOciPerMessage : SbiNode → LciCarrier → Option Nat
  | .producer, .serviceResponse | .producer, .notificationRequest => none
  | .consumer, .notificationResponse | .consumer, .serviceRequest => some 1
  | .scp, _ | .sepp, _ => some 1
  | .producer, _ | .consumer, _ => some 0

/-- Clause 6.4.3.4.1: producer scopes (instance, service instance, set, per S-NSSAI/DNN),
possibly differing between messages. -/
@[req "REQ-29500-6.4.3.4.1-002" "REQ-29500-6.4.3.4.1-003"]
def producerOciScope (s : ControlScope) : Bool := producerReportScopes s

/-- Clause 6.4.3.4.1: scopes are independent; a new one leaves the others in force. -/
@[req "REQ-29500-6.4.3.4.1-007"]
theorem storeOci_keeps_other (now : Nat) (s : List OverloadRecord) (r x : OverloadRecord)
    (hx : x ∈ s) (h : x.sameKey r = false) : x ∈ storeOci now s r := by
  unfold storeOci
  simp only
  split
  · split
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simp [h]⟩)
    · exact hx
  · exact List.mem_cons_of_mem _ hx

/-- Clause 6.4.3.4.1: an OCI with a scope not stored yet, such as an NF instance of a set already
reported, is stored from now on, and the OCIs of the other scopes stay as they were, so they hold
until their own validity periods expire. -/
@[req "REQ-29500-6.4.3.4.1-008"]
theorem storeOci_latter (now : Nat) (s : List OverloadRecord) (r : OverloadRecord)
    (h : ∀ y ∈ s, y.sameKey r = false) :
    storeOci now s r = { r with receivedAt := now } :: s := by
  have hf : s.find? (·.sameKey r) = none := by
    rw [List.find?_eq_none]
    intro y hy
    simp [h y hy]
  simp [storeOci, hf]

/-- Valid stored metric for a scope and S-NSSAI/DNN combination (`none`: the whole scope). -/
def lookupOci (now : Nat) (store : List OverloadRecord) (s : ControlScope)
    (slice : Option (String × String)) : Option Nat :=
  (store.find? (fun r => r.scope == s && r.active now &&
    match slice with
    | none => r.snssais.isEmpty && r.dnns.isEmpty
    | some (n, d) => r.snssais.contains n && r.dnns.contains d)).map (·.metric)

/-- Clause 6.4.3.4.1: the finest applicable scope wins (service set or instance before the
enclosing instance; S-NSSAI/DNN before the whole SMF); `finest` lists the scopes of the
target from finest to coarsest. -/
def effectiveReduction (now : Nat) (store : List OverloadRecord)
    (finest : List (ControlScope × Option (String × String))) : Nat :=
  (finest.findSome? (fun p => lookupOci now store p.1 p.2)).getD 0

/-- Clause 6.4.3.4.4: once the period of validity of every stored OCI has expired, no reduction is
enforced any more. -/
@[req "REQ-29500-6.4.3.4.4-004"]
theorem effectiveReduction_expired (now : Nat) (store : List OverloadRecord)
    (finest : List (ControlScope × Option (String × String)))
    (h : ∀ r ∈ store, r.receivedAt + r.validity ≤ now) :
    effectiveReduction now store finest = 0 := by
  have hl : ∀ s d, lookupOci now store s d = none := by
    intro s d
    unfold lookupOci
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro r hr
      simp [OverloadRecord.expired r now (h r hr)]
  unfold effectiveReduction
  rw [List.findSome?_eq_none_iff.mpr (fun p _ => hl p.1 p.2)]
  rfl

@[req "REQ-29500-6.4.3.4.1-011" "REQ-29500-6.4.3.4.1-012"]
def smfOciMessageOk (applicable sent : List OverloadRecord) : Bool :=
  -- the rule applies to a message that signals OCI
  sent.isEmpty ||
  (applicable.all (fun a => sent.any (·.sameKey a)) &&
  sent.all (fun a => applicable.any (·.sameKey a)) &&
  sent.all (fun a => sent.all (fun b => a.time == b.time)))

/-! ## Clause 6.4.3.4.5: scopes -/

/-- Clauses 6.4.3.4.5.2 to 6.4.3.4.5.5: exactly one scope parameter, of a kind allowed for
the sender (Tables 6.4.3.4.5.2-1 to 6.4.3.4.5.5-1); `OverloadRecord` has exactly one. -/
@[req "REQ-29500-6.4.3.4.5.2.1-001" "REQ-29500-6.4.3.4.5.3-001" "REQ-29500-6.4.3.4.5.4-001" "REQ-29500-6.4.3.4.5.5-001"]
def ociScopeAllowed : SbiNode → ControlScope → Bool
  | .producer, s => producerReportScopes s
  | .consumer, .nfInstance _ _ | .consumer, .nfSet _ _ | .consumer, .nfServiceInstance _ _
  | .consumer, .nfServiceSet _ | .consumer, .callbackUri _ => true
  | .scp, .scpFqdn _ => true
  | .sepp, .seppFqdn _ => true
  | _, _ => false

/-- Clause 6.4.3.4.5.2.2: S-NSSAI/DNN overload is SMF only, with both parameters. -/
@[req "REQ-29500-6.4.3.4.5.2.2-002" "REQ-29500-6.4.3.4.5.2.2-003"]
def dnnOciAllowed (nfType : String) (supported : Bool) (r : OverloadRecord) : Bool :=
  (r.snssais.isEmpty && r.dnns.isEmpty) ||
  (supported && nfType == "SMF" && !r.snssais.isEmpty && !r.dnns.isEmpty &&
    producerReportScopes r.scope)

@[req "REQ-29500-6.4.3.4.5.2.2-004" "REQ-29500-6.4.3.4.5.2.2-005"]
def dnnOciWithinLimits (headers : List OverloadRecord) : Bool :=
  decide ((headers.filter (!·.dnns.isEmpty)).length ≤ 10) &&
  decide ((headers.flatMap (·.dnns)).eraseDups.length ≤ 10)

/-- Clause 6.4.3.4.5.2.2: selecting an SMF for a DNN applies the DNN level reduction. -/
@[req "REQ-29500-6.4.3.4.5.2.2-006"]
def smfSelectionReduction (now : Nat) (store : List OverloadRecord) (smf : ControlScope)
    (snssai dnn : String) : Nat :=
  effectiveReduction now store [(smf, some (snssai, dnn)), (smf, none)]

/-- Clause 6.4.3.4.6: an IMS producer (e.g. HSS) may ask consumers to extend UE
registration timers for the validity period. -/
@[req "REQ-29500-6.4.3.4.6-001"]
def extendedRegistrationTimer (now : Nat) (r : OverloadRecord) (extend : Bool)
    (timer extension : Nat) : Nat :=
  if extend && r.active now then timer + extension else timer

/-! ## Clause 6.4.3.5: enforcement and the Loss algorithm -/

/-- Clause 6.4.3.5.2: number of requests to remove from `n` for a reduction metric. -/
def lossCount (metric n : Nat) : Nat := n * min metric 100 / 100

theorem lossCount_le (m n : Nat) : lossCount m n ≤ n := by
  unfold lossCount
  have : n * min m 100 ≤ n * 100 := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  omega

/-- Clause 6.4.3.4.3: a metric in the range 0 to 100 is the percentage of the traffic that the
receiver is requested to reduce. -/
@[req "REQ-29500-6.4.3.4.3-001"]
theorem overload_metric_percentage (r : OverloadRecord) (n : Nat) (h : r.valid = true) :
    r.metric ≤ 100 ∧ lossCount r.metric n = n * r.metric / 100 := by
  have hm : r.metric ≤ 100 := by simpa [OverloadRecord.valid] using h
  exact ⟨hm, by rw [lossCount, Nat.min_eq_left hm]⟩

theorem lossCount_zero (n : Nat) : lossCount 0 n = 0 := by simp [lossCount]

theorem lossCount_full (n : Nat) : lossCount 100 n = n := by simp [lossCount]

/-- Clause 6.4.3.5.1: whether an alternative may receive a redirected request: it must lie
outside the overloaded scope and not be overloaded itself. -/
def alternativeUsable (inOverloadedScope reportedOverloaded : Bool) : Bool :=
  !inOverloadedScope && !reportedOverloaded

/-- Clause 6.4.3.5.1: throttling discards (by rejection or redirection) the computed share of
the requests that would have been sent, in priority order, using the Loss algorithm. -/
@[req "REQ-29500-6.4.3.5.1-002" "REQ-29500-6.4.3.5.1-007"]
def throttle (metric : Nat) (reqs : List PendingRequest) : List PendingRequest :=
  abated (lossCount metric reqs.length) reqs

theorem throttle_length (m : Nat) (r : List PendingRequest) :
    (throttle m r).length = lossCount m r.length := by
  rw [throttle, abated_length, Nat.min_eq_left (lossCount_le _ _)]

/-- Clause 6.4.3.5.1: a redirected request may carry `3gpp-Sbi-Request-Info` marking the
overload, which the alternative NF may use (`usesHeader`) to refuse the request when accepting
it would further overload the overloaded NF (`furtherOverloads`). -/
@[req "REQ-29500-6.4.3.5.1-005"]
def acceptRedirected (usesHeader markedOverload furtherOverloads : Bool) : Bool :=
  !(usesHeader && markedOverload) || !furtherOverloads

/-- Clause 6.4.3.6.1: the NRF returns the registered OLC-H support. -/
@[req "REQ-29500-6.4.3.6.1-002"]
def discoveredOlcH (registered : List (String × FeatureSupport)) (nf : String) : Bool :=
  (registered.find? (·.1 == nf)).any (·.2.olcH)

end FiveGLean.TS29500
