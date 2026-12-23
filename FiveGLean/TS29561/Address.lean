/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Types
import FiveGLean.TS23501.UserPlane.Addressing

/-!
# TS 29.561 clauses 8.2 and 10.2.5: IPv4 and IPv6 address allocation

The pools an address may come from, the IPv6 prefix of a PDU Session (with prefix delegation
and prefix exclusion), and the interface identifier the SMF keeps for its own side of the
link. Theorems: a /64 carved out of a shorter prefix stays inside it, excluding it leaves it
out of the delegated space, forwarding depends only on the prefix, and a pool never hands out
an address twice.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec
open FiveGLean.TS23501.UserPlane (Prefix6 aggregates excludedPrefix)

/-! ## Where an address comes from (clause 8.2) -/

/-- The sources of an address. -/
inductive Source where
  | smfPool
  | upfPool
  | dhcpServer
  | radiusAaa
  | diameterAaa
  | subscription
  deriving DecidableEq, Repr

/-- IPv4 addresses may come from the subscription, a local pool of the Intranet/ISP space in
the SMF or UPF, or the address servers of the Intranet/ISP. -/
@[req "REQ-29561-8.2.2.2-002"]
def ipv4Sources : List Source :=
  [.subscription, .smfPool, .upfPool, .dhcpServer, .radiusAaa, .diameterAaa]

/-- IPv4 configuration parameters and Protocol Configuration Options may come from a local
database of the SMF or an external server, when the UE asks for them. -/
@[req "REQ-29561-8.2.2.2-003"]
def configurationSources (requested : Bool) : List Source :=
  if requested then [.smfPool, .dhcpServer, .radiusAaa, .diameterAaa] else []

/-- A DN-AAA may authenticate the user as part of the session establishment. -/
@[req "REQ-29561-8.2.2.2-001" "REQ-29561-8.1-001" "REQ-29561-8.1-002"]
structure Interworking where
  /-- The DN is IP based: an intranet or the Internet. -/
  intranet : Bool
  authenticate : Bool
  deriving DecidableEq, Repr

/-- Which servers each address method interworks with (tables 8.2.2.2-1 and 8.2.2.3-1). -/
@[req "REQ-29561-8.2.2.2-006" "REQ-29561-8.2.2.3-017"]
inductive Method where
  | localPool
  | localPoolRadiusAuth
  | radiusAuthAndAddress
  | dhcpv6AfterRadiusAuth
  deriving DecidableEq, Repr

/-- The IPv6 prefix allocation options of clause 8.2.2.3: what authenticates and what
allocates. -/
@[req "REQ-29561-8.2.2.3-005" "REQ-29561-8.2.2.3-006" "REQ-29561-8.2.2.3-007"
  "REQ-29561-8.2.2.3-009"]
def prefixOption : Method → (Option Source) × Source
  | .localPool => (none, .smfPool)
  | .localPoolRadiusAuth => (some .radiusAaa, .smfPool)
  | .radiusAuthAndAddress => (some .radiusAaa, .radiusAaa)
  | .dhcpv6AfterRadiusAuth => (some .radiusAaa, .dhcpServer)

/-- The DN-AAA answers an authentication with acceptance or rejection only. -/
inductive AuthResponse where
  | accessAccept
  | accessReject
  deriving DecidableEq, Repr

/-- The session goes on only after an Access-Accept. -/
@[req "REQ-29561-8.2.2.3-008" "REQ-29561-8.2.2.3-010" "REQ-29561-8.2.2.3-011"]
def radiusOutcome : AuthResponse → Bool
  | .accessAccept => true
  | .accessReject => false

/-- The SMF may also use RADIUS or Diameter, besides DHCPv6, to get an IPv6 prefix. -/
@[req "REQ-29561-8.2.2.3-012" "REQ-29561-8.2.2.3-018"]
def prefixRetrieval : List Source := [.dhcpServer, .radiusAaa, .diameterAaa]

/-! ## IPv6 Stateless Address Autoconfiguration -/

/-- How an IPv6 address is assigned to the UE. -/
inductive Assignment where
  | slaac
  | dhcp
  deriving DecidableEq, Repr

/-- IPv6 addresses are assigned by Stateless Address Autoconfiguration; the SMF announces the
prefix by Router Advertisements. -/
@[req "REQ-29561-8.2.2.1-001" "REQ-29561-8.2.2.3-004" "REQ-29561-8.2.2.1-002"
  "REQ-29561-8.2.2.1-003"]
def ipv6Assignment : Assignment := .slaac

/-- A transparent session needs no authentication at establishment, and then neither the SMF
nor the UPF takes part in it; an insecure path to the intranet may carry IPsec. -/
@[req "REQ-29561-8.2.2.1-004" "REQ-29561-8.2.2.1-005" "REQ-29561-8.2.2.1-006"
  "REQ-29561-8.2.2.1-007"]
def smfInvolved (transparent : Bool) : Bool := !transparent

/-- The communication towards the Intranet/ISP may cross an insecure network; a security
protocol may then be used between the UPF and the DN. -/
@[req "REQ-29561-8.2.2.2-004" "REQ-29561-8.2.2.2-005"]
def needsSecurityProtocol (secureLink wanted : Bool) : Bool := !secureLink && wanted

/-- The user plane does no address signalling. -/
@[req "REQ-29561-8.2.2.3-001"]
def userPlaneState : List Nat := []

/-! ## Prefixes -/

/-- The network part of a 128 bit address at a prefix length. -/
def network (len addr : Nat) : Nat := addr / 2 ^ (128 - len)

/-- A global prefix has at most 64 bits, the maximum for a global IPv6 address; forwarding of
mobile terminated packets only looks at it. -/
@[req "REQ-29561-8.2.2.3-002" "REQ-29561-8.2.2.3-003"]
def forwardTo (sessions : List (Nat × Prefix6)) (dst : Nat) : Option Nat :=
  (sessions.find? (fun s => decide (network s.2.length s.2.value = network s.2.length dst))).map
    (·.1)

/-- Two destinations that agree on the first 64 bits are forwarded alike: the interface
identifier plays no part. -/
theorem forwardTo_prefix_only (sessions : List (Nat × Prefix6)) (d1 d2 : Nat)
    (h : ∀ s ∈ sessions, s.2.length ≤ 64) (e : network 64 d1 = network 64 d2) :
    forwardTo sessions d1 = forwardTo sessions d2 := by
  unfold forwardTo
  congr 1
  induction sessions with
  | nil => rfl
  | cons s t ih =>
    have hs := h s List.mem_cons_self
    have : network s.2.length d1 = network s.2.length d2 := by
      have key : ∀ x, network s.2.length x = network 64 x / 2 ^ (64 - s.2.length) := by
        intro x
        unfold network
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add,
          show 128 - 64 + (64 - s.2.length) = 128 - s.2.length by omega]
      rw [key d1, key d2, e]
    simp only [List.find?_cons, this]
    split
    · rfl
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The `k`th /64 of a prefix shorter than /64. -/
def sub64 (p : Prefix6) (k : Nat) : Prefix6 :=
  ⟨64, network p.length p.value * 2 ^ (128 - p.length) + k * 2 ^ 64⟩

/-- The SMF may give a session a prefix shorter than /64, from its own pool or DHCPv6, and
takes the default /64 of stateless autoconfiguration from it. -/
@[req "REQ-29561-10.2.5.1-001" "REQ-29561-10.2.5.1-002"]
def defaultPrefix (p : Prefix6) (k : Nat) : Prefix6 := if p.length < 64 then sub64 p k else p

theorem sub64_inside (p : Prefix6) (k : Nat) (hp : p.length < 64)
    (hk : k < 2 ^ (64 - p.length)) : aggregates p (sub64 p k) = true := by
  simp only [aggregates, sub64, network, Bool.and_eq_true]
  refine ⟨decide_eq_true (show p.length ≤ 64 by omega), decide_eq_true ?_⟩
  have hsplit : 2 ^ (128 - p.length) = 2 ^ (64 - p.length) * 2 ^ 64 := by
    rw [← Nat.pow_add, show 64 - p.length + 64 = 128 - p.length by omega]
  have hlt : k * 2 ^ 64 < 2 ^ (128 - p.length) := by
    rw [hsplit]; exact Nat.mul_lt_mul_of_pos_right hk (by decide)
  have hpos : 0 < 2 ^ (128 - p.length) := Nat.two_pow_pos _
  show (_ / 2 ^ (128 - p.length) * 2 ^ (128 - p.length) + k * 2 ^ 64) / 2 ^ (128 - p.length) = _
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- The prefix may come from a local pool, the PSA UPF or the external DN, as configured. -/
@[req "REQ-29561-10.2.5.1-003"]
def prefixSource (configured : Source) : Option Source :=
  if configured == .smfPool || configured == .upfPool || configured == .dhcpServer ||
     configured == .radiusAaa || configured == .diameterAaa then some configured else none

/-- A UE that supports prefix exclusion says so with OPTION_PD_EXCLUDE in OPTION_ORO. -/
@[req "REQ-29561-10.2.5.1-005" "REQ-29561-10.2.5.1-006"]
def supportsExclude (oro : List Nat) (pdExcludeCode : Nat) : Bool := oro.contains pdExcludeCode

/-- The prefix delegated to the UE, and the part of it that is excluded (RFC 6603) because it
is the /64 the session already uses. -/
structure Delegation where
  delegated : Prefix6
  excluded : Option Prefix6
  deriving DecidableEq, Repr

@[req "REQ-29561-10.2.5.1-004" "REQ-29561-8.2.2.3-013"]
def delegate (p session64 : Prefix6) (oro : List Nat) (code : Nat) : Delegation :=
  ⟨p, excludedPrefix p session64 (supportsExclude oro code)⟩

/-- Whether an address falls in the delegated space. -/
def Delegation.covers (d : Delegation) (addr : Nat) : Bool :=
  decide (network d.delegated.length addr = network d.delegated.length d.delegated.value) &&
    match d.excluded with
    | none => true
    | some e => decide (network e.length addr ≠ network e.length e.value)

/-- The excluded /64 of the session is not in the delegated space. -/
theorem excluded_not_delegated (p s : Prefix6) (oro : List Nat) (code addr : Nat)
    (hex : supportsExclude oro code = true) (hin : aggregates p s = true)
    (ha : network s.length addr = network s.length s.value) :
    (delegate p s oro code).covers addr = false := by
  simp [delegate, excludedPrefix, Delegation.covers, hex, hin, ha]

/-- A Residential Gateway may get its own shorter prefixes by DHCPv6, delegated outside the
/64 of the session. -/
@[req "REQ-29561-10.2.5.2-001"]
def rgDelegationAllowed (isRg : Bool) (session64 candidate : Prefix6) : Bool :=
  isRg && !(aggregates candidate session64)

/-- Both IA_NA and IA_PD in one message may be answered together, or IA_NA first. -/
inductive IaReply where
  | together
  | naThenPd
  deriving DecidableEq, Repr

@[req "REQ-29561-10.2.5.2-002"]
def iaOrder : IaReply → List Bool
  | .together => [true, false]
  | .naThenPd => [true, false]

/-! ## Interface identifiers and uniqueness -/

/-- The interface identifier of the UE may be anything, but not the one the SMF uses on its own
side of the link. -/
@[req "REQ-29561-8.2.2.3-014" "REQ-29561-8.2.2.3-015"]
def interfaceIdOk (ueId smfId : Nat) : Bool := decide (ueId ≠ smfId)

/-- A prefix pool: those still free. -/
structure Pool where
  free : List Nat
  used : List Nat := []
  deriving DecidableEq, Repr

/-- Allocate the next free prefix; the prefixes of the SMF, PGW-C or DN-AAA are unique. -/
@[req "REQ-29561-8.2.2.3-016"]
def Pool.alloc (p : Pool) : Option (Nat × Pool) :=
  match p.free with
  | [] => none
  | x :: xs => some (x, ⟨xs, x :: p.used⟩)

/-- Return a prefix to the pool. -/
def Pool.release (p : Pool) (x : Nat) : Pool :=
  if x ∈ p.used then ⟨p.free ++ [x], p.used.erase x⟩ else p

/-- Free and used prefixes are all distinct. -/
def Pool.wf (p : Pool) : Prop := (p.free ++ p.used).Nodup

theorem Pool.alloc_fresh (p : Pool) (h : p.wf) (x : Nat) (p' : Pool)
    (ha : p.alloc = some (x, p')) : x ∉ p.used ∧ p'.wf := by
  obtain ⟨free, used⟩ := p
  cases free with
  | nil => simp [Pool.alloc] at ha
  | cons y ys =>
    simp only [Pool.alloc, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp only [Pool.wf, List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    refine ⟨h.1.2, ?_⟩
    have hp : (ys ++ y :: used).Perm (y :: (ys ++ used)) := List.perm_middle
    refine hp.nodup_iff.mpr ?_
    simp only [List.nodup_cons, List.mem_append, not_or]
    exact ⟨h.1, h.2⟩

end FiveGLean.TS29561
