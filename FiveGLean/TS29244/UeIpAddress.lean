/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.21: UE IP address allocation

Allocation by the CP or the UP function, by an SMF set with DHCP or AAA, and UE IP
address usage reporting.
-/

namespace FiveGLean.TS29244.UeIpAddress

/-- What can be assigned over N4 or Sxb. -/
inductive UeAddress where
  | ipv4 (address : Nat)
  | ipv6 (address : Nat) (prefixLength : Nat)
  deriving DecidableEq, Repr

/-- Valid without the IP6PL feature: an IPv4 address or a /64 prefix, or a shorter
prefix used for prefix delegation; with IP6PL, any prefix length. -/
@[req "REQ-29244-5.21.1-004" "REQ-29244-5.21.1-005" "REQ-29244-5.21.1-002" "REQ-29244-5.21.1-003"]
def valid (ip6pl delegation : Bool) : UeAddress → Bool
  | .ipv4 _ => true
  | .ipv6 _ n => n ≤ 128 && (ip6pl || n == 64 || (delegation && n < 64))

theorem valid_64 (a : Nat) (d : Bool) : valid false d (.ipv6 a 64) = true := by simp [valid]

/-- Whether an address is IPv4. -/
def isV4 : UeAddress → Bool
  | .ipv4 _ => true
  | _ => false

/-- A /64 default prefix together with shorter delegated prefixes, none of which includes
the /64 prefix. -/
def defaultAndDelegated (l : List UeAddress) : Bool :=
  match l.filter (fun a => match a with | .ipv6 _ n => n == 64 | _ => false) with
  | [.ipv6 d _] => l.all fun a => match a with
      | .ipv6 x n => (n == 64 && x == d) || (decide (n < 64) && x >>> (128 - n) != d >>> (128 - n))
      | .ipv4 _ => false
  | _ => false

/-- One IPv4 address and one IPv6 prefix need no feature. With IP6PL more may be assigned (the
specification only gives examples of them); prefix delegation (IPv6D) also allows a /64 default
prefix with shorter delegated prefixes. -/
@[req "REQ-29244-5.21.1-006" "REQ-29244-5.21.1-007"]
def validSet (ip6pl delegation : Bool) (l : List UeAddress) : Bool :=
  let v4 := l.filter isV4
  let v6 := l.filter fun a => !isV4 a
  decide (v4.length ≤ 1 ∧ v6.length ≤ 1) || ip6pl ||
    (delegation && decide (v4.length ≤ 1) && defaultAndDelegated v6)

theorem validSet_needs_feature (l : List UeAddress) (h : validSet false false l = true) :
    (l.filter isV4).length ≤ 1 ∧ (l.filter fun a => !isV4 a).length ≤ 1 := by
  simpa [validSet] using h

/-- Who allocates. -/
inductive Allocator where
  | cp
  | up
  | external
  deriving DecidableEq, Repr

/-- Give the control of an address pool to an entity: refused when another entity controls the
pool already. -/
@[req "REQ-29244-5.21.1-010"]
def controlPool (pools : List (Nat × Allocator)) (pool : Nat) (entity : Allocator) :
    Option (List (Nat × Allocator)) :=
  match pools.lookup pool with
  | none => some ((pool, entity) :: pools)
  | some e => if e == entity then some pools else none

/-- UP function features relevant to allocation. -/
structure Features where
  ueip : Bool
  sset : Bool
  mpas : Bool
  perSlice : Bool := false
  usageReporting : Bool := false
  deriving DecidableEq, Repr

/-- SSET or MPAS require allocation in the UP function, which sets the UEIP
feature flag. -/
def featuresValid (f : Features) : Bool := !(f.sset || f.mpas) || f.ueip

/-- The features that a UPF advertises: with SSET or MPAS it also allocates UE IP addresses and
prefixes, and says so with UEIP. -/
@[req "REQ-29244-5.21.1-011" "REQ-29244-5.22.3-037"]
def advertisedFeatures (f : Features) : Features := { f with ueip := f.ueip || f.sset || f.mpas }

theorem advertisedFeatures_valid (f : Features) : featuresValid (advertisedFeatures f) = true := by
  cases hs : f.sset <;> cases hm : f.mpas <;> simp [featuresValid, advertisedFeatures, hs, hm]

/-- The CP function decides where to allocate from its configuration; with SSET
or MPAS the SMF set may decide the CP function allocates. -/
@[req "REQ-29244-5.21.1-013" "REQ-29244-5.21.1-014" "REQ-29244-5.21.1-009"]
def decideAllocator (f : Features) (configuredUp smfSetWantsCp : Bool) : Allocator :=
  if (f.sset || f.mpas) && smfSetWantsCp then .cp
  else if f.ueip && configuredUp then .up
  else .cp

theorem decideAllocator_up (f : Features) (c s : Bool) (h : decideAllocator f c s = .up) :
    f.ueip = true := by
  unfold decideAllocator at h
  split at h
  · cases h
  · split at h
    · rename_i h2; simp at h2; exact h2.1
    · cases h

/-! ## Allocation in the CP function (5.21.2) -/

/-- The full list of addresses the CP function provides in the PDI or Traffic
Endpoint: it replaces what the UP function had. -/
def provide (_old assigned : List UeAddress) : List UeAddress := assigned

/-- Servers used by an SMF set, several for resiliency. -/
structure Servers where
  dhcpV4 : List Nat
  dhcpV6 : List Nat
  aaa : List Nat
  deriving DecidableEq, Repr

/-- A lease, held by whichever SMF currently serves the session. -/
structure Lease where
  address : UeAddress
  holder : Nat
  expiry : Nat
  deriving DecidableEq, Repr

/-- Operations on a lease. -/
inductive LeaseOp where
  | takeOver (smf : Nat)
  | renew (lifetime : Nat)
  | release
  deriving DecidableEq, Repr

/-- Any SMF of the set may take over, renew or release; renewing keeps the
address. -/
def applyLease (now : Nat) (l : Lease) : LeaseOp → Option Lease
  | .takeOver s => some { l with holder := s }
  | .renew t => some { l with expiry := now + t }
  | .release => none

theorem renew_keeps_address (now t : Nat) (l l' : Lease)
    (h : applyLease now l (.renew t) = some l') : l'.address = l.address := by
  simp [applyLease] at h; subst h; rfl

/-- The lease time may be set long; renewal starts when expiry approaches. -/
def renewalDue (now margin : Nat) (l : Lease) : Bool := decide (l.expiry ≤ now + margin)

/-! ## Allocation in the UP function (5.21.3.1) -/

/-- The request from the CP function in a PDR or Traffic Endpoint. -/
structure Request where
  chooseV4 : Bool
  chooseV6 : Bool
  prefixLength : Option Nat
  networkInstance : Nat
  pool : Option Nat
  deriving DecidableEq, Repr

/-- The CP function sets the CHOOSE flags and includes the network instance. It indicates
the prefix length only for a prefix other than the default /64 and other than for prefix
delegation, to a UP function with IP6PL. -/
@[req "REQ-29244-5.21.3.1-002" "REQ-29244-5.21.3.1-003" "REQ-29244-5.21.3.1-004"]
def request (v4 v6 delegation ip6pl : Bool) (length : Nat) (ni : Nat) (pool : Option Nat) :
    Request :=
  { chooseV4 := v4, chooseV6 := v6
    prefixLength := if v6 && length != 64 && !delegation && ip6pl then some length else none
    networkInstance := ni, pool := pool }

/-- A request for one address shared by several PDRs: each PDR gets the CHOOSE
flag. -/
def requestShared (r : Request) (pdrs : List Nat) : List (Nat × Request) := pdrs.map (·, r)

/-- A pool of the UP function: a free list and what is assigned to whom. -/
structure Pool where
  free : List Nat
  assigned : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Allocate an address to an owner (a PDR, Traffic Endpoint or session). -/
def Pool.alloc (p : Pool) (owner : Nat) : Option (Pool × Nat) :=
  match p.free with
  | [] => none
  | a :: rest => some (⟨rest, (owner, a) :: p.assigned⟩, a)

/-- Release the addresses of an owner. -/
def Pool.release (p : Pool) (owner : Nat) : Pool :=
  ⟨p.free ++ (p.assigned.filter (·.1 == owner)).map (·.2), p.assigned.filter (·.1 != owner)⟩

theorem release_clears (p : Pool) (o : Nat) : ∀ x ∈ (p.release o).assigned, x.1 ≠ o := by
  intro x hx
  simp [Pool.release] at hx
  exact hx.2

/-- The removals which release addresses. -/
inductive Removal where
  | deleteSession (owners : List Nat)
  | removeTrafficEndpoint (owner : Nat)
  | removePdr (owner : Nat) (pdrsLeftWithAddress : Nat)
  deriving DecidableEq, Repr

/-- The UP function releases the address when the session is deleted, when the Traffic
Endpoint is removed, or when the last PDR using the address is removed. -/
@[req "REQ-29244-5.21.3.1-008"]
def Pool.onRemoval (p : Pool) : Removal → Pool
  | .deleteSession owners => owners.foldl Pool.release p
  | .removeTrafficEndpoint o => p.release o
  | .removePdr o left => if left = 0 then p.release o else p

theorem onRemoval_keeps_used (p : Pool) (o n : Nat) (h : n ≠ 0) :
    p.onRemoval (.removePdr o n) = p := by simp [Pool.onRemoval, h]

/-- On success the response returns the full list of assigned addresses. -/
def responseAddresses (p : Pool) (owner : Nat) : List Nat :=
  (p.assigned.filter (·.1 == owner)).map (·.2)

theorem alloc_in_response (p p' : Pool) (o a : Nat) (h : p.alloc o = some (p', a)) :
    a ∈ responseAddresses p' o := by
  unfold Pool.alloc at h
  split at h
  · cases h
  · simp at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    simp [responseAddresses]

/-- With the per slice feature enabled the S-NSSAI is part of the pool choice. -/
def poolKey (f : Features) (ni : Nat) (pool : Option Nat) (snssai : Nat) :
    Nat × Option Nat × Option Nat :=
  (ni, pool, if f.perSlice then some snssai else none)

/-! ## Usage reporting (5.21.3.2) -/

/-- A UE IP Address Usage Information. -/
structure Usage where
  networkInstance : Nat
  pool : Option Nat
  sequence : Nat
  validUntil : Nat
  ratio : Nat
  snssai : Option Nat
  deriving DecidableEq, Repr

/-- The UP function reports pools whose occupation exceeds the threshold, when
both sides support the feature. -/
@[req "REQ-29244-5.21.3.2-002"]
def shouldReport (upSupports cpSupports : Bool) (used configured threshold : Nat) : Bool :=
  upSupports && cpSupports && decide (threshold * configured < 100 * used)

/-- A report per network instance or pool, with the S-NSSAI if per slice. -/
def report (perSlice : Bool) (snssai : Nat) (u : Usage) : Usage :=
  { u with snssai := if perSlice then some snssai else none }

/-- A renewed or changed report increments the sequence number and carries a new
validity timer. -/
@[req "REQ-29244-5.21.3.2-008" "REQ-29244-5.21.3.2-009"]
def renew (u : Usage) (ratio validUntil : Nat) : Usage :=
  { u with ratio := ratio, validUntil := validUntil, sequence := u.sequence + 1 }

theorem renew_sequence (u : Usage) (r v : Nat) : u.sequence < (renew u r v).sequence :=
  Nat.lt_succ_self _

/-- The CP function stores the latest information and ignores older ones. -/
@[req "REQ-29244-5.21.3.2-010" "REQ-29244-5.21.3.2-011" "REQ-29244-5.21.3.2-012"]
def receive (stored : Option Usage) (incoming : Option Usage) : Option Usage :=
  match stored, incoming with
  | s, none => s
  | none, some u => some u
  | some s, some u => if u.sequence ≤ s.sequence then some s else some u

theorem receive_ignores_old (s u : Usage) (h : u.sequence ≤ s.sequence) :
    receive (some s) (some u) = some s := by simp [receive, h]

theorem receive_keeps_without (s : Usage) : receive (some s) none = some s := rfl

/-- Expired information is deleted. -/
@[req "REQ-29244-5.21.3.2-013"]
def expire (now : Nat) (s : Option Usage) : Option Usage := s.filter (now < ·.validUntil)

end FiveGLean.TS29244.UeIpAddress
