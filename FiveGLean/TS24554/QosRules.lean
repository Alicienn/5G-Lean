/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.Filters

/-!
# TS 24.554 clauses 11.3.5 and 11.3.29: PC5 QoS rules and QoS flow descriptions

Well-formedness of packet filters, of QoS rule operations and of flow description
parameters, and the handling of parameters by the receiver.
-/

namespace FiveGLean.TS24554.Qos

/-! ## Packet filters -/

/-- Component kinds that match on an IP header. -/
def Kind.isIp (k : Kind) : Bool :=
  [Kind.ipv4Remote, .ipv4Local, .ipv6Remote, .ipv6Local, .protocol, .localPort,
   .localPortRange, .remotePort, .remotePortRange, .spi, .tos, .flowLabel].contains k

def atMostOneOf (a b : Kind) (ks : List Kind) : Bool := !(ks.contains a && ks.contains b)

/-- No component type occurs twice. -/
@[req "REQ-24554-11.3.29-021"]
def noDuplicates (ks : List Kind) : Bool := ks.eraseDups.length == ks.length

/-- IPv4 and IPv6 address components of the same end exclude each other. -/
@[req "REQ-24554-11.3.29-022" "REQ-24554-11.3.29-023"]
def addressExclusive (ks : List Kind) : Bool :=
  atMostOneOf .ipv4Remote .ipv6Remote ks && atMostOneOf .ipv4Local .ipv6Local ks

@[req "REQ-24554-11.3.29-024" "REQ-24554-11.3.29-025"]
def portExclusive (ks : List Kind) : Bool :=
  atMostOneOf .localPort .localPortRange ks && atMostOneOf .remotePort .remotePortRange ks

/-- "match-all" must be alone, and then the contents length is one octet. -/
@[req "REQ-24554-11.3.29-026"]
def matchAllAlone (ks : List Kind) : Bool := !ks.contains .matchAll || ks == [.matchAll]

/-- With an Ethertype other than IPv4 or IPv6 no IP component may appear. -/
@[req "REQ-24554-11.3.29-027"]
def ethertypeAllowsIp (cs : List Component) : Bool :=
  cs.all fun c => match c with
    | .ethertype v => v == 0x0800 || v == 0x86DD || !(cs.any fun d => d.kind.isIp)
    | _ => true

def FilterOk (cs : List Component) : Bool :=
  let ks := cs.map Component.kind
  !cs.isEmpty && noDuplicates ks && addressExclusive ks && portExclusive ks &&
    matchAllAlone ks && ethertypeAllowsIp cs

theorem matchAll_length : (Component.encode .matchAll).length = 1 := rfl

/-! ## Rule operations -/

inductive RuleOp where
  | create | delete | addFilters | replaceFilters | deleteFilters | modifyNoFilters
  deriving Repr, DecidableEq

def RuleOp.code : RuleOp → Fin 8
  | .create => 1 | .delete => 2 | .addFilters => 3 | .replaceFilters => 4
  | .deleteFilters => 5 | .modifyNoFilters => 6

/-- A rule as carried in the information element. -/
structure Rule where
  /-- PC5 QoS rule identifier (PQRI). -/
  pqri : UInt8
  op : RuleOp
  isDefault : Bool := false
  /-- Packet filter identifiers and components; identifiers only for deletion. -/
  filters : List (BitVec 4 × List Component) := []
  precedence : Option UInt8 := none
  pqfi : Option (BitVec 6) := none
  proseIdentifier : Option Lv := none

/-- PQRI and PQFI values zero are not assigned by the sender. -/
@[req "REQ-24554-11.3.29-001" "REQ-24554-11.3.29-004"]
def Rule.idsAssigned (r : Rule) : Bool := r.pqri != 0 && r.pqfi.all (fun q => q != 0)

@[req "REQ-24554-11.3.29-002" "REQ-24554-11.3.29-003"]
def Rule.precedenceOk (r : Rule) : Bool :=
  match r.op with
  | .delete => r.precedence.isNone
  | .create => r.precedence.isSome
  | _ => true

@[req "REQ-24554-11.3.29-005" "REQ-24554-11.3.29-006"]
def Rule.pqfiOk (r : Rule) : Bool :=
  match r.op with
  | .delete => r.pqfi.isNone
  | .create => r.pqfi.isSome
  | _ => true

/-- Bounds on the number of packet filters by operation. -/
@[req "REQ-24554-11.3.29-008" "REQ-24554-11.3.29-009" "REQ-24554-11.3.29-010"]
def Rule.filterCountOk (r : Rule) : Bool :=
  let n := r.filters.length
  match r.op with
  | .delete | .modifyNoFilters => n == 0
  | .create | .replaceFilters => decide (n ≤ 15)
  | .addFilters | .deleteFilters => decide (0 < n) && decide (n ≤ 15)

/-- Deletion lists identifiers only; the other operations list whole filters. -/
@[req "REQ-24554-11.3.29-011" "REQ-24554-11.3.29-012" "REQ-24554-11.3.29-014"
  "REQ-24554-11.3.29-016"]
def Rule.filterShapeOk (r : Rule) : Bool :=
  match r.op with
  | .delete | .modifyNoFilters => r.filters.isEmpty
  | .deleteFilters => r.filters.all fun f => f.2.isEmpty
  | _ => r.filters.all fun f => FilterOk f.2

/-- When the UE only requests the filters, it leaves their identifiers at zero. -/
@[req "REQ-24554-11.3.29-018"]
def Rule.requestedIdsZero (r : Rule) : Bool :=
  match r.op with
  | .create | .replaceFilters | .addFilters => r.filters.all fun f => f.1 == 0
  | _ => true

/-- The number of packet filters is carried in bits 4 to 1 of octet 7 and determines
the number of list entries. -/
@[req "REQ-24554-11.3.29-013" "REQ-24554-11.3.29-015" "REQ-24554-11.3.29-017"]
def ruleControlOctet (r : Rule) : UInt8 :=
  UInt8.ofNat (r.op.code.val * 32 + (if r.isDefault then 16 else 0) + r.filters.length % 16)

def Rule.filterCountOfOctet (o : UInt8) : Nat := o.toNat % 16

theorem Rule.count_roundTrip (r : Rule) (h : r.filters.length ≤ 15) :
    Rule.filterCountOfOctet (ruleControlOctet r) = r.filters.length := by
  have hop := r.op.code.isLt
  unfold Rule.filterCountOfOctet ruleControlOctet
  have : r.op.code.val * 32 + (if r.isDefault then 16 else 0) + r.filters.length % 16 < 256 := by
    split <;> omega
  simp [Nat.mod_eq_of_lt this]
  split <;> omega

/-- The ProSe identifier of a rule is coded as in clause 11.3.3. -/
@[req "REQ-24554-11.3.29-007"]
def Rule.proseIdentifierOctets (r : Rule) : List UInt8 :=
  r.proseIdentifier.elim [] Lv.encode

def Rule.Ok (r : Rule) : Bool :=
  r.idsAssigned && r.precedenceOk && r.pqfiOk && r.filterCountOk && r.filterShapeOk

/-- A deletion carries neither precedence, flow identifier nor filters. -/
theorem Rule.delete_is_bare (r : Rule) (h : r.Ok = true) (hd : r.op = .delete) :
    r.precedence = none ∧ r.pqfi = none ∧ r.filters = [] := by
  simp [Rule.Ok, Rule.precedenceOk, Rule.pqfiOk, Rule.filterShapeOk, hd] at h
  exact ⟨by simp_all, by simp_all, by simp_all⟩

/-! ## QoS flow descriptions (11.3.5) -/

/-- A parameter of a flow description: identifier and contents. -/
structure Parameter where
  id : UInt8
  contents : List UInt8
  deriving Repr, DecidableEq

/-- Parameter identifiers this receiver supports (01H to 09H). -/
def supportedIds : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- An unsupported parameter is discarded. -/
@[req "REQ-24554-11.3.5-003" "REQ-24554-11.3.5-004"]
def discardUnsupported (ps : List Parameter) : List Parameter :=
  ps.filter fun p => supportedIds.contains p.id

theorem discardUnsupported_supported (ps : List Parameter) :
    ∀ p ∈ discardUnsupported ps, supportedIds.contains p.id = true := by
  intro p hp
  simp [discardUnsupported] at hp ⊢
  exact hp.2

/-- With the E bit set to "extension", a new value replaces the old one. -/
@[req "REQ-24554-11.3.5-002"]
def extendParameters (old new : List Parameter) : List Parameter :=
  (old.filter fun p => !(new.any fun q => q.id == p.id)) ++ new

theorem extendParameters_new (old new : List Parameter) :
    ∀ q ∈ new, q ∈ extendParameters old new := by
  intro q hq
  simp [extendParameters, hq]

theorem extendParameters_old_overridden (old new : List Parameter) (p : Parameter)
    (hp : p ∈ extendParameters old new) (q : Parameter) (hq : q ∈ new) (h : q.id = p.id) :
    p ∈ new := by
  simp [extendParameters] at hp
  rcases hp with ⟨_, hn⟩ | hn
  · exact absurd h (hn q hq)
  · exact hn

/-- PQFI values range over 1 to 63; zero is not used by the sender. -/
@[req "REQ-24554-11.3.5-001"]
def pqfiAssignable (q : BitVec 6) : Bool := q != 0

/-- Bit rate units 0x19 and above are read as multiples of 256 Pbps. -/
@[req "REQ-24554-11.3.5-005"]
def rateUnit (o : UInt8) : UInt8 := if o ≤ 0x19 then o else 0x19

theorem rateUnit_le (o : UInt8) : rateUnit o ≤ 0x19 := by
  unfold rateUnit
  split
  · assumption
  · decide

end FiveGLean.TS24554.Qos
