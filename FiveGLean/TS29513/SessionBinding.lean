/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.513 clauses 6.1 and 6.2: PCC overview and session binding

The PCF associates the AF session information with one and only one PDU session by comparing
the parameters supplied by the AF with those of the PDU sessions it controls. All parameters
that are provided have to match, and IPv6 addresses are matched by longest prefix.
-/

namespace FiveGLean.TS29513.Binding

open FiveGLean.Spec

/-- The PDU session type, as far as binding is concerned. -/
inductive PduType where
  | ip | ethernet | unstructured
  deriving DecidableEq, Repr

/-- The reference point over which the AF sent its request. -/
inductive AfInterface where
  | n5 | rx
  deriving DecidableEq, Repr

/-- An IPv6 prefix of `len` bits (the low bits of `base` are ignored). -/
structure Prefix6 where
  base : BitVec 128
  len : Nat
  deriving DecidableEq, Repr

/-- The address lies in the prefix: its first `len` bits are those of the prefix. -/
def Prefix6.contains (p : Prefix6) (a : BitVec 128) : Bool :=
  a >>> (128 - p.len) == p.base >>> (128 - p.len)

/-- An IPv4 route (framed routes), with the same convention as `Prefix6`. -/
structure Prefix4 where
  base : BitVec 32
  len : Nat
  deriving DecidableEq, Repr

def Prefix4.contains (p : Prefix4) (a : BitVec 32) : Bool :=
  a >>> (32 - p.len) == p.base >>> (32 - p.len)

/-- A user identity of a given kind (for example `"SUPI"`). -/
structure UeIdentity where
  kind : String
  value : String
  deriving DecidableEq, Repr

/-- What the PCF knows about one PDU session. -/
structure PduSession where
  id : Nat
  pduType : PduType
  ipv4 : Option (BitVec 32) := none
  ipv6 : Option Prefix6 := none
  framedRoutes4 : List Prefix4 := []
  framedRoutes6 : List Prefix6 := []
  ueMac : Option (BitVec 48) := none
  /-- MAC address of the DS-TT port, from the TSC user plane node information. -/
  dsTtMac : Option (BitVec 48) := none
  identities : List UeIdentity := []
  dnn : String
  ipDomain : Option String := none
  snssai : String
  /-- The DNN is dedicated to 5G ProSe Layer-3 UE-to-Network Relay connectivity. -/
  relayDnn : Bool := false
  /-- The PCC related trigger that allows session binding for an Ethernet session is set. -/
  ethernetBindingAllowed : Bool := false
  deriving Repr

/-- The parameters received from the AF. A missing parameter is not compared. -/
structure AfParams where
  interface : AfInterface := .n5
  ueIpv4 : Option (BitVec 32) := none
  ueIpv6 : Option (BitVec 128) := none
  ueMac : Option (BitVec 48) := none
  identity : Option UeIdentity := none
  dnn : Option String := none
  ipDomain : Option String := none
  snssai : Option String := none
  deriving Repr

/-- Compare a provided AF parameter with a check; an absent parameter always passes. -/
def ifProvided {α : Type} (o : Option α) (check : α → Bool) : Bool :=
  match o with
  | none => true
  | some a => check a

/-- IPv4 address: the UE address itself, or an address inside a framed route. -/
def ipv4Matches (s : PduSession) (a : BitVec 32) : Bool :=
  s.ipv4 == some a || s.framedRoutes4.any (·.contains a)

/-- The length of the longest session prefix that covers the /128 address, if any. -/
def ipv6MatchLen (s : PduSession) (a : BitVec 128) : Option Nat :=
  let ps := (s.ipv6.toList ++ s.framedRoutes6).filter (·.contains a)
  (ps.map (·.len)).max?

/-- UE MAC address, or the DS-TT port MAC address when a TSN or TSC feature is supported. -/
def macMatches (tsc : Bool) (s : PduSession) (a : BitVec 48) : Bool :=
  s.ueMac == some a || (tsc && s.dsTtMac == some a)

/-- The UE identity is compared only with an identity of the same kind, and is ignored for
ProSe Layer-3 relay connectivity, where the AF and SMF identities may differ. -/
def identityMatches (s : PduSession) (i : UeIdentity) : Bool :=
  s.relayDnn || (s.identities.filter (·.kind == i.kind)).all (·.value == i.value)

/-- Session binding applies to IP sessions, and to Ethernet sessions only when allowed by the
policy control request trigger and only for N5 requests. -/
@[req "REQ-29513-6.2-005"]
def bindingApplies (i : AfInterface) (s : PduSession) : Bool :=
  match s.pduType with
  | .ip => true
  | .ethernet => s.ethernetBindingAllowed && i == .n5
  | .unstructured => false

/-- All provided parameters match the PDU session. -/
@[req "REQ-29513-6.2-002" "REQ-29513-6.2-003" "REQ-29513-6.2-004"]
def paramsMatch (tsc : Bool) (p : AfParams) (s : PduSession) : Bool :=
  ifProvided p.ueIpv4 (ipv4Matches s) &&
  ifProvided p.ueIpv6 (fun a => (ipv6MatchLen s a).isSome) &&
  ifProvided p.ueMac (macMatches tsc s) &&
  ifProvided p.identity (identityMatches s) &&
  ifProvided p.dnn (· == s.dnn) &&
  ifProvided p.ipDomain (fun d => s.ipDomain == some d) &&
  ifProvided p.snssai (· == s.snssai)

/-- A session is a candidate when binding applies to it and all parameters match. -/
def eligible (tsc : Bool) (p : AfParams) (s : PduSession) : Bool :=
  bindingApplies p.interface s && paramsMatch tsc p s

/-- The matched IPv6 prefix length, 0 when the request carries no IPv6 address. -/
def rank (p : AfParams) (s : PduSession) : Nat :=
  match p.ueIpv6 with
  | none => 0
  | some a => (ipv6MatchLen s a).getD 0

/-- Keep the first session with the strictly longest matched prefix. -/
def best (p : AfParams) : PduSession → List PduSession → PduSession
  | acc, [] => acc
  | acc, s :: rest => best p (if rank p acc < rank p s then s else acc) rest

/-- Session binding: at most one PDU session, the longest-prefix one among the candidates. -/
@[req "REQ-29513-6.2-001"]
def bindSession (tsc : Bool) (p : AfParams) (sessions : List PduSession) : Option PduSession :=
  match sessions.filter (eligible tsc p) with
  | [] => none
  | s :: rest => some (best p s rest)

/-- The PCF answer to an AF request. -/
inductive AfAnswer where
  | accept (pduSession : Nat)
  | reject
  deriving DecidableEq, Repr

/-- When no PDU session can be bound, the PCF rejects the AF request. -/
@[req "REQ-29513-6.2-007"]
def answerAf (tsc : Bool) (p : AfParams) (sessions : List PduSession) : AfAnswer :=
  match bindSession tsc p sessions with
  | none => .reject
  | some s => .accept s.id

theorem best_mem (p : AfParams) (s : PduSession) (l : List PduSession) :
    best p s l ∈ s :: l := by
  induction l generalizing s with
  | nil => simp [best]
  | cons t rest ih =>
    simp only [best]
    split
    · exact List.mem_cons_of_mem _ (ih t)
    · rcases List.mem_cons.1 (ih s) with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem rank_le_best (p : AfParams) (s : PduSession) (l : List PduSession) :
    ∀ t ∈ s :: l, rank p t ≤ rank p (best p s l) := by
  induction l generalizing s with
  | nil => simp [best]
  | cons u rest ih =>
    intro t ht
    simp only [best]
    split
    · rename_i h
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Nat.le_trans (Nat.le_of_lt h) (ih u u List.mem_cons_self)
      · exact ih u t ht
    · rename_i h
      have hacc := ih s s List.mem_cons_self
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hacc
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Nat.le_trans (Nat.le_of_not_lt h) hacc
      · exact ih s t (List.mem_cons_of_mem _ ht)

/-- Soundness: the bound session is one of the PCF's sessions and matches every parameter. -/
theorem bindSession_sound {tsc p sessions s} (h : bindSession tsc p sessions = some s) :
    s ∈ sessions ∧ eligible tsc p s = true := by
  unfold bindSession at h
  split at h
  · simp at h
  · rename_i t rest heq
    have hm := best_mem p t rest
    rw [← heq, Option.some.inj h] at hm
    exact List.mem_filter.1 hm

/-- Longest prefix match: no other candidate matches the IPv6 address with a longer prefix. -/
theorem bindSession_longest {tsc p sessions s} (h : bindSession tsc p sessions = some s) :
    ∀ t ∈ sessions, eligible tsc p t = true → rank p t ≤ rank p s := by
  intro t ht he
  unfold bindSession at h
  split at h
  · simp at h
  · rename_i u rest heq
    have hm : t ∈ u :: rest := heq ▸ List.mem_filter.2 ⟨ht, he⟩
    have := rank_le_best p u rest t hm
    rwa [Option.some.inj h] at this

/-- Completeness: the AF is rejected exactly when no session is eligible. -/
theorem answerAf_reject_iff (tsc : Bool) (p : AfParams) (sessions : List PduSession) :
    answerAf tsc p sessions = .reject ↔ ∀ s ∈ sessions, eligible tsc p s = false := by
  have key : bindSession tsc p sessions = none ↔ sessions.filter (eligible tsc p) = [] := by
    unfold bindSession
    cases sessions.filter (eligible tsc p) <;> simp
  have : answerAf tsc p sessions = .reject ↔ bindSession tsc p sessions = none := by
    unfold answerAf
    cases bindSession tsc p sessions <;> simp
  rw [this, key, List.filter_eq_nil_iff]
  simp

/-! ### Rules affected by the AF session information -/

/-- How one PCC rule is affected by new AF session information. -/
inductive RuleChange where
  | install (rule : Nat)
  | modify (rule : Nat)
  | remove (rule : Nat)
  deriving DecidableEq, Repr

/-- Compare the installed rules (identifier, content) with those needed by the AF session. -/
@[req "REQ-29513-6.2-006"]
def affectedRules (installed needed : List (Nat × String)) : List RuleChange :=
  (needed.filterMap fun (i, c) =>
    match installed.lookup i with
    | none => some (.install i)
    | some c' => if c == c' then none else some (.modify i)) ++
  (installed.filterMap fun (i, _) =>
    if (needed.lookup i).isNone then some (.remove i) else none)

#guard affectedRules [(1, "a"), (2, "b")] [(1, "a2"), (3, "c")] ==
  [.modify 1, .install 3, .remove 2]

/-! ### PCC without an AF session, clause 6.1 -/

/-- The origin of a dynamic PCC rule. -/
inductive RuleOrigin where
  | afSession | withoutAfSession
  deriving DecidableEq, Repr

/-- The PCF may authorize dynamic PCC rules whether or not an AF session exists. -/
@[req "REQ-29513-6.1-001"]
def mayAuthorizeDynamicRule : RuleOrigin → Bool
  | .afSession | .withoutAfSession => true

/-! ### Examples -/

private def s64 : PduSession :=
  { id := 1, pduType := .ip, dnn := "internet", snssai := "1",
    ipv6 := some ⟨0x20010db8000000010000000000000000#128, 64⟩ }
private def s56 : PduSession :=
  { id := 2, pduType := .ip, dnn := "internet", snssai := "1",
    ipv6 := some ⟨0x20010db8000000000000000000000000#128, 56⟩ }
private def ue : AfParams := { ueIpv6 := some 0x20010db8000000010000000000000042#128 }

#guard answerAf false ue [s56, s64] == .accept 1
#guard answerAf false ue [s56] == .accept 2
#guard answerAf false { ue with dnn := some "ims" } [s56, s64] == .reject

end FiveGLean.TS29513.Binding
