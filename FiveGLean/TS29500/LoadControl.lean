/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.ReqHeaders

/-!
# TS 29.500: load control (clauses 6.3.2 and 6.3.3)

Load information from the NRF and the LC-H feature: `3gpp-Sbi-Lci` headers
(`ReqHeaders.LciEntry`), the receiver store with timestamp ordering, forwarding by SCPs and
SEPPs, S-NSSAI/DNN scopes and feature support indications.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ControlScope LciEntry)

/-! ## Clause 6.3.2: load information via the NRF -/

/-- Capacity and load of an NF (service) instance as returned by NRF discovery. -/
structure NrfLoadInfo where
  instanceId : String
  capacity : Option Nat := none
  load : Option Nat := none
  deriving DecidableEq, Repr

/-- Clause 6.3.2: the consumer may select the least loaded candidate (unknown load counts
as 0); the actual policy is implementation specific. -/
def selectLeastLoaded : List NrfLoadInfo → Option NrfLoadInfo
  | [] => none
  | c :: cs => some <| cs.foldl (fun b x => if x.load.getD 0 < b.load.getD 0 then x else b) c

/-! ## Clause 6.3.3.1, 6.3.3.2: the LC-H feature and conveyance -/

/-- Kinds of SBI entities. -/
inductive SbiNode where
  | producer
  | consumer
  | scp
  | sepp
  deriving DecidableEq, Repr

/-- Whether the LC-H requirements apply: the feature is optional. -/
def lcHApplies (supportsLcH : Bool) : Bool := supportsLcH

/-- Clause 6.3.3.1 and 6.3.3.2: producers, SCPs and SEPPs originate LCI. -/
def mayOriginateLci : SbiNode → Bool
  | .producer | .scp | .sepp => true
  | .consumer => false

/-- Clause 6.3.3.2: LCI travels in `3gpp-Sbi-Lci`, piggybacked on signalling towards the
consumer, whether or not the consumer supports LC-H. -/
@[req "REQ-29500-6.3.3.2-001" "REQ-29500-6.3.3.2-002" "REQ-29500-6.3.3.2-004"]
def attachLci (generated : List LciEntry) (_peerSupportsLcH : Bool) :
    List (String × String) :=
  generated.map (fun e => ("3gpp-Sbi-Lci", e.print))

theorem attachLci_ignores_peer (g : List LciEntry) : attachLci g true = attachLci g false := rfl

/-- Where a SEPP puts its own LCI over N32-f. -/
inductive N32Placement where
  | outerMessage
  | insideN32fContent
  deriving DecidableEq, Repr

def seppLciPlacement (_prins : Bool) : N32Placement := .outerMessage

/-- Whether a scope names an SCP or SEPP, i.e. the LCI/OCI is consumed by the next hop. -/
def isHopScope : ControlScope → Bool
  | .scpFqdn _ | .seppFqdn _ => true
  | _ => false

/-- Clause 6.3.3.1: what an SCP or SEPP forwards: LCI about SCPs/SEPPs is removed, LCI about
producers is kept. -/
@[req "REQ-29500-6.3.3.1-007"]
def forwardLci (received : List LciEntry) : List LciEntry :=
  received.filter (fun e => !isHopScope e.scope)

theorem forwardLci_no_hop (r : List LciEntry) : ∀ e ∈ forwardLci r, isHopScope e.scope = false := by
  intro e he
  simpa [forwardLci] using (List.mem_filter.mp he).2

/-! ## Clause 6.3.3.3: frequency -/

/-- How many units a metric moved. -/
def metricVariation (old new : Nat) : Nat := (old - new) + (new - old)

/-- Clause 6.3.3.3: a new Load Metric is worth advertising when it moved by 5 units or more;
smaller variations (1 or 2) are not advertised. -/
@[req "REQ-29500-6.3.3.3-002" "REQ-29500-6.3.3.3-003"]
def worthAdvertising (old new : Nat) : Bool := decide (5 ≤ metricVariation old new)

/-- Clauses 6.3.3.3 and 6.4.3.3: new or updated load or overload control information has reached
every target receiver, after the change and within the acceptable delay. `conveyedAt` is the
time at which a receiver got it, `none` while it has not. -/
@[req "REQ-29500-6.3.3.3-001" "REQ-29500-6.4.3.3-001"]
def timelyConveyance (maxDelay changedAt : Nat) (receivers : List String)
    (conveyedAt : String → Option Nat) : Bool :=
  receivers.all fun r =>
    (conveyedAt r).any fun t => decide (changedAt ≤ t) && decide (t ≤ changedAt + maxDelay)

/-! ## Clause 6.3.3.4: receiver behaviour -/

/-- A stored LCI: scope, S-NSSAI and DNN qualifiers, timestamp (ordered) and metric. -/
structure LoadRecord where
  scope : ControlScope
  snssais : List String := []
  dnns : List String := []
  time : Nat
  metric : Nat
  relativeCapacity : Option Nat := none
  deriving DecidableEq, Repr

/-- Two records concern the same scope. -/
def LoadRecord.sameKey (a b : LoadRecord) : Bool :=
  a.scope == b.scope && a.snssais == b.snssais && a.dnns == b.dnns

/-- Clause 6.3.3.4.3: the metric is a percentage. -/
@[req "REQ-29500-6.3.3.4.3-001"]
def LoadRecord.valid (r : LoadRecord) : Bool := decide (r.metric ≤ 100)

/-- Clause 6.3.3.4.2: keep the most recent information per scope; a record that is not newer
than the stored one for the same scope is discarded. Scopes are independent. -/
@[req "REQ-29500-6.3.3.4.2-001" "REQ-29500-6.3.3.4.2-004"]
def storeLoad (store : List LoadRecord) (r : LoadRecord) : List LoadRecord :=
  match store.find? (·.sameKey r) with
  | some old => if old.time < r.time then r :: store.filter (fun x => !x.sameKey r) else store
  | none => r :: store

theorem storeLoad_stale (s : List LoadRecord) (r old : LoadRecord)
    (h : s.find? (·.sameKey r) = some old) (ht : r.time ≤ old.time) : storeLoad s r = s := by
  unfold storeLoad
  rw [h]
  simp only [show ¬ old.time < r.time by omega, ↓reduceIte]

/-- Clause 6.3.3.4.1: LCIs of different scopes are handled independently. -/
@[req "REQ-29500-6.3.3.4.1-007"]
theorem storeLoad_keeps_other (s : List LoadRecord) (r x : LoadRecord) (hx : x ∈ s)
    (h : x.sameKey r = false) : x ∈ storeLoad s r := by
  unfold storeLoad
  split
  · split
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simp [h]⟩)
    · exact hx
  · exact List.mem_cons_of_mem _ hx

/-- Clause 6.3.3.4.1: information for a new scope, e.g. an instance of a known set, is stored
and what was stored for the other scopes stays valid. -/
@[req "REQ-29500-6.3.3.4.1-008"]
theorem storeLoad_new_scope (s : List LoadRecord) (r x : LoadRecord) (hx : x ∈ s)
    (hnew : ∀ o ∈ s, o.sameKey r = false) :
    r ∈ storeLoad s r ∧ x ∈ storeLoad s r := by
  have h : s.find? (·.sameKey r) = none := by
    rw [List.find?_eq_none]
    intro o ho
    simp [hnew o ho]
  unfold storeLoad
  rw [h]
  exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hx⟩

/-- Clause 6.3.3.4.2: a message carrying the full SMF set of LCIs (same timestamp) replaces
everything previously stored for that SMF. -/
@[req "REQ-29500-6.3.3.4.2-002" "REQ-29500-6.3.3.4.2-003"]
def replaceForScope (store : List LoadRecord) (scope : ControlScope) (msg : List LoadRecord) :
    List LoadRecord :=
  if msg.any (fun r => store.all (fun o => o.scope != scope || decide (o.time < r.time))) then
    msg ++ store.filter (fun o => o.scope != scope)
  else store

/-- Clause 6.3.3.4.1: the SMF sends its complete set of LCIs under one timestamp. -/
@[req "REQ-29500-6.3.3.4.1-009"]
def fullSetOneTimestamp (applicable sent : List LoadRecord) : Bool :=
  applicable.all (fun a => sent.any (·.sameKey a)) &&
  sent.all (fun a => sent.all (fun b => a.time == b.time))

/-- Clause 6.3.3.4.1: producers report one or more LCIs with various scopes (instance,
service instance, set, per S-NSSAI/DNN), in responses or notifications, possibly in
separate messages. -/
@[req "REQ-29500-6.3.3.4.1-002" "REQ-29500-6.3.3.4.1-003"]
def producerReportScopes : ControlScope → Bool
  | .nfInstance _ _ | .nfSet _ _ | .nfServiceInstance _ _ | .nfServiceSet _ => true
  | _ => false

/-- The kinds of message on a service based interface. -/
inductive LciCarrier where
  | serviceRequest
  | serviceResponse
  | notificationRequest
  | notificationResponse
  deriving DecidableEq, Repr

/-- Clause 6.3.3.4.1: a producer may put one or more LCI headers in a service response or in
a notification or callback request towards the consumer. -/
@[req "REQ-29500-6.3.3.4.1-001"]
def producerLciCarrier : LciCarrier → Bool
  | .serviceResponse | .notificationRequest => true
  | .serviceRequest | .notificationResponse => false

/-- Messages that may carry LCI from each node: an SCP or SEPP adds at most one, in any
direction. -/
@[req "REQ-29500-6.3.3.4.1-010"]
def maxOwnLciPerMessage : SbiNode → Option Nat
  | .producer => none
  | .scp | .sepp => some 1
  | .consumer => some 0

/-! ## Clause 6.3.3.4.4, 6.3.3.4.5: scope parameters -/

/-- Clauses 6.3.3.4.4.2.1, .3, .4: the scope kinds each sender may use
(Tables 6.3.3.4.4.2.1-1, 6.3.3.4.4.3-1, 6.3.3.4.4.4-1). -/
@[req "REQ-29500-6.3.3.4.4.2.1-001" "REQ-29500-6.3.3.4.4.3-001" "REQ-29500-6.3.3.4.4.4-001"]
def lciScopeAllowed : SbiNode → ControlScope → Bool
  | .producer, s => producerReportScopes s
  | .scp, .scpFqdn _ => true
  | .sepp, .seppFqdn _ => true
  | _, _ => false

/-- Clause 5.2.3.2.10: the Load Control Scope of an LCI contains a parameter the sender may use
(instance, set, service instance or service set for a producer, `SCP-FQDN` for an SCP,
`SEPP-FQDN` for a SEPP), in a form the header has (no `Service-Name`). -/
@[req "REQ-29500-5.2.3.2.10-002"]
def lciScopeFromSender (n : SbiNode) (s : ControlScope) : Bool :=
  lciScopeAllowed n s && s.validForLci

theorem lciScopeAllowed_forwarded (n : SbiNode) (s : ControlScope)
    (h : lciScopeAllowed n s = true) : isHopScope s = (n == .scp || n == .sepp) := by
  cases n <;> cases s <;> simp_all [lciScopeAllowed, producerReportScopes, isHopScope] <;> rfl

/-- Candidate NF service instance for load balancing, with the sets it belongs to. -/
structure Candidate where
  instanceScope : ControlScope
  setScope : Option ControlScope := none
  snssai : Option String := none
  dnn : Option String := none
  deriving DecidableEq, Repr

def lookupScope (store : List LoadRecord) (s : ControlScope) : Option LoadRecord :=
  store.find? (fun r => r.scope == s && r.snssais.isEmpty && r.dnns.isEmpty)

/-- Clause 6.3.3.4.4.2.1: with overlapping scopes the finer one (the instance rather than
the set) is used. -/
@[req "REQ-29500-6.3.3.4.4.2.1-002"]
def effectiveLoad (store : List LoadRecord) (c : Candidate) : Option LoadRecord :=
  match lookupScope store c.instanceScope with
  | some r => some r
  | none => c.setScope.bind (lookupScope store)

/-- Clause 6.3.3.4.4.2.2: S-NSSAI/DNN level load is advertised only by an SMF that supports
it, qualifying an instance or set scope with S-NSSAI(s) and DNN(s). -/
@[req "REQ-29500-6.3.3.4.4.2.2-002" "REQ-29500-6.3.3.4.4.2.2-004" "REQ-29500-6.3.3.4.4.2.2-005"]
def dnnLoadAllowed (nfType : String) (supported : Bool) (r : LoadRecord) : Bool :=
  (r.snssais.isEmpty && r.dnns.isEmpty) ||
  (supported && nfType == "SMF" && !r.snssais.isEmpty && !r.dnns.isEmpty &&
    producerReportScopes r.scope)

/-- Clause 6.3.3.4.4.2.2: the S-NSSAI/DNN Load Metric is the current utilization as a
percentage of the resources configured for it; 100 when none is configured. -/
@[req "REQ-29500-6.3.3.4.4.2.2-003"]
def dnnLoadMetric (used configured : Nat) : Nat :=
  if configured = 0 then 100 else min 100 (used * 100 / configured)

/-- Clause 6.3.3.4.4.2.2: at most 10 DNNs, in one header or in up to 10 headers that carry
DNNs. -/
@[req "REQ-29500-6.3.3.4.4.2.2-007" "REQ-29500-6.3.3.4.4.2.2-008"]
def dnnLoadWithinLimits (headers : List LoadRecord) : Bool :=
  decide ((headers.filter (!·.dnns.isEmpty)).length ≤ 10) &&
  decide ((headers.flatMap (·.dnns)).eraseDups.length ≤ 10) &&
  headers.all LoadRecord.valid

/-- Clause 6.3.3.4.5: S-NSSAI/DNN LCI carries the relative capacity (a percentage). -/
@[req "REQ-29500-6.3.3.4.5-001"]
def dnnLoadHasCapacity (r : LoadRecord) : Bool :=
  r.dnns.isEmpty || (r.relativeCapacity.any (· ≤ 100))

/-- Clause 6.3.3.1: the information used per scope is the most recent one, from the NRF or
received directly; an SCP or SEPP load is used the same way for next hop balancing. -/
def latestLoad (fromNrf direct : Option LoadRecord) : Option LoadRecord :=
  match fromNrf, direct with
  | some a, some b => some (if a.time < b.time then b else a)
  | a, b => a.orElse (fun _ => b)

/-! ## Clause 6.3.3.5: feature support -/

/-- Feature indications held by the NRF for a producer. -/
structure FeatureSupport where
  lcH : Bool := false
  olcH : Bool := false
  deriving DecidableEq, Repr

/-- Clause 6.3.3.5.2: with LC-H, the consumer should not subscribe to NRF load changes. -/
@[req "REQ-29500-6.3.3.5.2-001"]
def subscribeNrfLoad (f : FeatureSupport) (wanted : Bool) : Bool := wanted && !f.lcH

end FiveGLean.TS29500
