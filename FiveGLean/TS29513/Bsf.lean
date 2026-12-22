/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.513 clauses 8.4.2, 8.5 and 8.6: the Binding Support Function

The BSF stores which PCF handles a PDU session, a UE or an MBS session. The HTTP answers are
those of the procedures; the resource representations are those of TS 29.521.
-/

namespace FiveGLean.TS29513.Bsf

open FiveGLean.Spec

/-- What a binding is for. -/
inductive Key where
  | pduSession (supi dnn snssai : String) (ipDomain : Option String)
  | ue (supi : String)
  | mbs (mbsSessionId : Nat)
  deriving DecidableEq, Repr

inductive SbaLevel where
  | nfInstance | nfSet
  deriving DecidableEq, Repr

structure PcfInfo where
  address : String
  diameter : Option (String × String) := none
  instanceId : Option String := none
  setId : Option String := none
  level : Option SbaLevel := none
  deriving DecidableEq, Repr

structure Binding where
  id : Nat
  key : Key
  addresses : List String := []
  pcf : PcfInfo
  deriving DecidableEq, Repr

structure Bsf where
  nextId : Nat := 0
  bindings : List Binding := []
  subscriptions : List (Nat × Key) := []
  deriving Repr

/-- An HTTP answer of the Nbsf_Management service. -/
inductive Response where
  | created (id : Nat)
  | ok (pcf : PcfInfo)
  | noContent
  /-- Rejected: another PCF already handles the MBS session. -/
  | rejected (existing : PcfInfo)
  | notFound
  deriving DecidableEq, Repr

def Response.status : Response → Nat
  | .created _ => 201
  | .ok _ => 200
  | .noContent => 204
  | .rejected _ => 403
  | .notFound => 404

/-- The binding already registered for an MBS session, if any. -/
def mbsBinding (b : Bsf) (k : Key) : Option Binding :=
  match k with
  | .mbs _ => b.bindings.find? (·.key == k)
  | _ => none

/-- Nbsf_Management_Register: the binding is stored and "201 Created" returned, except when
another PCF already handles the same MBS session. -/
@[req "REQ-29513-8.5.2-001" "REQ-29513-8.6.3.2-001" "REQ-29513-8.6.3.2-002"
  "REQ-29513-8.6.3.2-003"]
def register (b : Bsf) (k : Key) (addresses : List String) (pcf : PcfInfo) : Bsf × Response :=
  match mbsBinding b k with
  | some e => (b, .rejected e.pcf)
  | none =>
    ({ b with nextId := b.nextId + 1,
              bindings := ⟨b.nextId, k, addresses, pcf⟩ :: b.bindings }, .created b.nextId)

/-- At most one binding per MBS session. -/
def MbsUnique (b : Bsf) : Prop :=
  ∀ n, (b.bindings.filter (·.key == .mbs n)).length ≤ 1

/-- A second registration for the same MBS session is rejected with the first PCF. -/
@[req "REQ-29513-8.6.3.2-004"]
theorem register_mbsUnique {b : Bsf} (h : MbsUnique b) (k : Key) (a : List String)
    (p : PcfInfo) : MbsUnique (register b k a p).1 := by
  unfold register
  split
  · exact h
  · rename_i hn
    intro n
    simp only [List.filter_cons]
    split
    · rename_i hk
      have hk' : k = .mbs n := by simpa using hk
      subst hk'
      simp only [mbsBinding] at hn
      have : b.bindings.filter (·.key == .mbs n) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        exact List.find?_eq_none.1 hn x hx
      simp [this]
    · exact h n

/-- Nbsf_Management_Update: the stored information is replaced, "200 OK". -/
@[req "REQ-29513-8.5.7-001" "REQ-29513-8.6.3.3-001"]
def update (b : Bsf) (id : Nat) (addresses : List String) (pcf : PcfInfo) : Bsf × Response :=
  if b.bindings.any (·.id == id) then
    ({ b with bindings := b.bindings.map fun x =>
        if x.id == id then { x with addresses, pcf } else x }, .ok pcf)
  else (b, .notFound)

/-- Nbsf_Management_Deregister: the binding is removed, "204 No Content". -/
@[req "REQ-29513-8.5.3-001" "REQ-29513-8.6.3.4-001"]
def deregister (b : Bsf) (id : Nat) : Bsf × Response :=
  if b.bindings.any (·.id == id) then
    ({ b with bindings := b.bindings.filter (·.id != id) }, .noContent)
  else (b, .notFound)

theorem deregister_removes (b : Bsf) (id : Nat) :
    ∀ x ∈ (deregister b id).1.bindings, x.id ≠ id := by
  intro x hx
  unfold deregister at hx
  split at hx
  · simpa using (List.mem_filter.1 hx).2
  · rename_i h
    simp only [List.any_eq_true, not_exists, not_and, beq_iff_eq] at h
    exact h x hx

/-- Nbsf_Management_Discovery: "200 OK" with the PCF address information and, when available,
the set id, instance id and SBA binding level. -/
@[req "REQ-29513-8.5.4-001" "REQ-29513-8.6.3.5-001"]
def discover (b : Bsf) (k : Key) : Response :=
  match b.bindings.find? (·.key == k) with
  | some x => .ok x.pcf
  | none => .notFound

theorem discover_after_register (b : Bsf) (k : Key) (a : List String) (p : PcfInfo)
    (h : mbsBinding b k = none) : discover (register b k a p).1 k = .ok p := by
  simp [register, h, discover]

/-- Subscriptions to registration and deregistration events: "201 Created" for a new one, and
"200 OK" or "204 No Content" for a modification. -/
@[req "REQ-29513-8.5.8-001"]
def subscribe (b : Bsf) (k : Key) : Bsf × Response :=
  ({ b with nextId := b.nextId + 1, subscriptions := (b.nextId, k) :: b.subscriptions },
    .created b.nextId)

@[req "REQ-29513-8.5.8-002"]
def modifySubscription (b : Bsf) (id : Nat) (k : Key) (withContent : Option PcfInfo) :
    Bsf × Response :=
  if b.subscriptions.any (·.1 == id) then
    ({ b with subscriptions := b.subscriptions.map fun s => if s.1 == id then (id, k) else s },
      match withContent with | some p => .ok p | none => .noContent)
  else (b, .notFound)

/-- Unsubscribe: the subscription is removed, "204 No Content". -/
@[req "REQ-29513-8.5.9-001"]
def unsubscribe (b : Bsf) (id : Nat) : Bsf × Response :=
  if b.subscriptions.any (·.1 == id) then
    ({ b with subscriptions := b.subscriptions.filter (·.1 != id) }, .noContent)
  else (b, .notFound)

/-! ### SBA binding indication, clauses 8.4.2 d) and e) and 8.6.2.2 -/

/-- Where a consumer routes its requests: a binding indication of the PCF for the ongoing
service session takes precedence over the information from the BSF. -/
@[req "REQ-29513-8.4.2-002" "REQ-29513-8.4.2-003" "REQ-29513-8.4.2-004"]
def routingIndication (fromPcf fromBsf : Option (SbaLevel × String)) :
    Option (SbaLevel × String) :=
  fromPcf <|> fromBsf

@[req "REQ-29513-8.6.2.2-001" "REQ-29513-8.6.2.2-002" "REQ-29513-8.6.2.2-003"]
def mbsRoutingIndication := routingIndication

/-- The BSF indication from the stored information. -/
def indication (p : PcfInfo) : Option (SbaLevel × String) :=
  match p.level with
  | some .nfSet => p.setId.map (.nfSet, ·)
  | some .nfInstance => p.instanceId.map (.nfInstance, ·)
  | none => none

/-- The PCF registers when it determines that the same PCF has to be selected for the SM
policy associations, with the available combination of parameters. -/
@[req "REQ-29513-8.4.2-001"]
def samePcfRegistration (b : Bsf) (samePcfNeeded : Bool) (k : Key) (pcf : PcfInfo) :
    Bsf × Option Response :=
  if samePcfNeeded then ((register b k [] pcf).1, some (register b k [] pcf).2) else (b, none)

/-! ### Deployment -/

/-- The Diameter roles the BSF supports; the operator chooses the one in use. -/
inductive Mode where
  | proxy | redirect
  deriving DecidableEq, Repr

@[req "REQ-29513-8.4.2-005" "REQ-29513-8.4.2-006"]
def supportedModes : List Mode := [.proxy, .redirect]

inductive Host where
  | standalone | pcf | udr | nrf | smf
  deriving DecidableEq, Repr

@[req "REQ-29513-8.4.2-007"]
def deployments : List Host := [.standalone, .pcf, .udr, .nrf, .smf]

/-- The BSF is found with the NRF or from local configuration. -/
@[req "REQ-29513-8.4.2-008"]
def findBsf (nrf configured : Option String) : Option String := nrf <|> configured

/-- The profile information that the BSF may register at the NRF. -/
structure NrfProfile where
  ipDomains : List String := []
  ipv4Ranges : List (Nat × Nat) := []
  ipv6Ranges : List String := []
  supiRanges : List (Nat × Nat) := []
  gpsiRanges : List (Nat × Nat) := []
  groupId : Option String := none
  deriving Repr

@[req "REQ-29513-8.4.2-009"]
def profileServes (p : NrfProfile) (supi : Nat) : Bool :=
  p.supiRanges.isEmpty || p.supiRanges.any fun r => r.1 ≤ supi && supi ≤ r.2

/-! ### Rx through the BSF, clauses 8.5.5 and 8.5.6 -/

/-- The PCF selected per Rx session (Session-Id). -/
abbrev RxSessions := List (String × String)

/-- Proxy agent: reuse the PCF of the Rx session, else select one from the binding, and proxy
the request to it. -/
@[req "REQ-29513-8.5.5.1-001" "REQ-29513-8.5.5.1-002" "REQ-29513-8.5.5.2-001"]
def proxy (s : RxSessions) (select : Option String) (sessionId : String) :
    RxSessions × Option String :=
  match s.lookup sessionId with
  | some p => (s, some p)
  | none => match select with
    | some p => ((sessionId, p) :: s, some p)
    | none => (s, none)

/-- All messages of one Rx session go to the same PCF. -/
theorem proxy_sticky (s : RxSessions) (sel sel' : Option String) (i p : String)
    (h : (proxy s sel i).2 = some p) : (proxy (proxy s sel i).1 sel' i).2 = some p := by
  cases hl : s.lookup i with
  | some q =>
    simp only [proxy, hl] at h ⊢
    exact h
  | none =>
    cases sel with
    | none => simp [proxy, hl] at h
    | some q =>
      simp only [proxy, hl, List.lookup, beq_self_eq_true] at h ⊢
      exact h

/-- A Diameter redirect answer. -/
structure Redirect where
  host : String
  usage : Option Nat := none
  maxCacheTime : Option Nat := none
  deriving DecidableEq, Repr

/-- Redirect agent: the PCF of the binding is returned in Redirect-Host, with optional
Redirect-Host-Usage and Redirect-Max-Cache-Time hints. -/
@[req "REQ-29513-8.5.6.1-001" "REQ-29513-8.5.6.1-003" "REQ-29513-8.5.6.1-004"
  "REQ-29513-8.5.6.2-001"]
def redirect (binding : Option String) (usage maxCache : Option Nat) : Option Redirect :=
  binding.map fun h => ⟨h, usage, maxCache⟩

/-- A cached route of a client. -/
structure Route where
  host : String
  expires : Option Nat
  deriving DecidableEq, Repr

/-- The client takes the PCF identity from Redirect-Host and keeps the route for the cache
time. -/
@[req "REQ-29513-8.5.6.1-002"]
def cacheRoute (now : Nat) (r : Redirect) : Route := ⟨r.host, r.maxCacheTime.map (now + ·)⟩

/-- A cached, unexpired route avoids the BSF. -/
@[req "REQ-29513-8.5.6.1-005"]
def routeFor (now : Nat) (cache : Option Route) : Option String :=
  cache.bind fun r => if r.expires.all (now < ·) then some r.host else none

/-- Rx commands a client may send to a redirect BSF. -/
inductive RxRequest where
  | establish | modify | terminate
  deriving DecidableEq, Repr

/-- The AF contacts the BSF on establishment only, not for modification or termination. -/
@[req "REQ-29513-8.5.6.1-006" "REQ-29513-8.5.6.1-007"]
def contactsBsf : RxRequest → Bool
  | .establish => true
  | .modify | .terminate => false

/-! ### Example -/

private def b0 : Bsf := {}
private def p1 : PcfInfo := { address := "pcf1" }
private def p2 : PcfInfo := { address := "pcf2" }

#guard (register (register b0 (.mbs 7) [] p1).1 (.mbs 7) [] p2).2 == .rejected p1

end FiveGLean.TS29513.Bsf
