/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.12: BAP configuration of an IAB-MT

The BAP entity of an IAB node and the IP addresses it receives: each address
index holds an IPv4 address, an IPv6 address or an IPv6 prefix, used for F1-C,
F1-U, non-F1 traffic or all traffic.
-/

namespace FiveGLean.TS38331.Bap

open FiveGLean.Spec

/-- The kind of the received IAB-IP-Address. -/
inductive AddressKind where
  | ipv4
  | ipv6
  | ipv6Prefix
  deriving Repr, DecidableEq

/-- `iab-IP-Usage`: absent means all traffic. -/
inductive Usage where
  | f1c
  | f1u
  | nonF1
  | all
  deriving Repr, DecidableEq

/-- An address without `iab-IP-Usage` serves all traffic. -/
def storedUsage (u : Option Usage) : Usage := u.getD .all

/-- A stored address with the IAB-donor-DU BAP address of its index. -/
structure Address where
  index : Nat
  kind : AddressKind
  usage : Usage
  donorDu : Nat
  /-- The received IPv4 address, IPv6 address or IPv6 address prefix. -/
  value : Nat
  deriving Repr, DecidableEq

/-- The BAP fields of `bap-Config` that the entity applies. -/
structure BapConfig where
  bapAddress : Option Nat := none
  defaultUlRoutingId : Option Nat := none
  defaultUlBhChannel : Option Nat := none
  flowControlFeedback : Option Nat := none
  deriving Repr, DecidableEq

/-- The IAB-MT state: the BAP entity with the applied parameters, the cell
groups with a `bap-Config` and the IP addresses. -/
structure State where
  entity : Option BapConfig := none
  /-- `bap-Config` configured for the MCG and for the SCG. -/
  mcgConfig : Bool := false
  scgConfig : Bool := false
  addresses : List Address := []
  deriving Repr, DecidableEq

/-- Take the present fields of the new configuration, keep the others. -/
def merge (old new : BapConfig) : BapConfig :=
  ⟨new.bapAddress <|> old.bapAddress, new.defaultUlRoutingId <|> old.defaultUlRoutingId,
    new.defaultUlBhChannel <|> old.defaultUlBhChannel,
    new.flowControlFeedback <|> old.flowControlFeedback⟩

/-- Establish a BAP entity if there is none. -/
@[req "REQ-38331-5.3.5.12-002"]
def establish (s : State) : State :=
  if s.entity.isSome then s else { s with entity := some {} }

/-- `bap-Config` set to `setup`: the included parameters are applied to the BAP
entity, the others keep their value. -/
@[req "REQ-38331-5.3.5.12-003" "REQ-38331-5.3.5.12-004" "REQ-38331-5.3.5.12-005"
  "REQ-38331-5.3.5.12-006"]
def setup (mcg : Bool) (c : BapConfig) (s : State) : State :=
  let s' := establish s
  { s' with entity := s'.entity.map (merge · c),
            mcgConfig := s.mcgConfig || mcg, scgConfig := s.scgConfig || !mcg }

/-- `bap-Config` set to `release`: release it, and the BAP entity once no cell
group has a `bap-Config`. -/
@[req "REQ-38331-5.3.5.12-007" "REQ-38331-5.3.5.12-008"]
def release (mcg : Bool) (s : State) : State :=
  let s' := if mcg then { s with mcgConfig := false } else { s with scgConfig := false }
  if !s'.mcgConfig && !s'.scgConfig then { s' with entity := none } else s'

/-- The BAP entity exists exactly while some cell group has a `bap-Config`. -/
def Consistent (s : State) : Prop := s.entity.isSome ↔ (s.mcgConfig || s.scgConfig) = true

theorem setup_consistent (mcg : Bool) (c : BapConfig) (s : State) :
    Consistent (setup mcg c s) := by
  cases mcg <;> cases h : s.entity <;> simp [Consistent, setup, establish, h]

theorem release_consistent (mcg : Bool) (s : State) (h : Consistent s) :
    Consistent (release mcg s) := by
  unfold Consistent at h
  cases mcg <;> cases hm : s.mcgConfig <;> cases hs : s.scgConfig <;>
    simp_all [Consistent, release]

/-- Release the IP address configurations of the listed indices. -/
@[req "REQ-38331-5.3.5.12-010"]
def releaseAddresses (ids : List Nat) (s : State) : State :=
  { s with addresses := s.addresses.filter (fun a => a.index ∉ ids) }

/-- Addition of a new index, or modification of the configuration of a known
one. -/
@[req "REQ-38331-5.3.5.12-012" "REQ-38331-5.3.5.12-025"]
def addModAddress (s : State) (a : Address) : State :=
  if s.addresses.any (fun b => b.index = a.index) then
    { s with addresses := s.addresses.map (fun b => if b.index = a.index then a else b) }
  else { s with addresses := s.addresses ++ [a] }

/-- Store a received IPv4 address for the traffic of its usage, with the
IAB-donor-DU BAP address of its index. -/
@[req "REQ-38331-5.3.5.12-013" "REQ-38331-5.3.5.12-014" "REQ-38331-5.3.5.12-015"
  "REQ-38331-5.3.5.12-016"]
def storeIpv4 (s : State) (index donorDu value : Nat) (u : Option Usage) : State :=
  addModAddress s ⟨index, .ipv4, storedUsage u, donorDu, value⟩

/-- The same for an IPv6 address. -/
@[req "REQ-38331-5.3.5.12-017" "REQ-38331-5.3.5.12-018" "REQ-38331-5.3.5.12-019"
  "REQ-38331-5.3.5.12-020"]
def storeIpv6 (s : State) (index donorDu value : Nat) (u : Option Usage) : State :=
  addModAddress s ⟨index, .ipv6, storedUsage u, donorDu, value⟩

/-- The same for an IPv6 address prefix. -/
@[req "REQ-38331-5.3.5.12-021" "REQ-38331-5.3.5.12-022" "REQ-38331-5.3.5.12-023"
  "REQ-38331-5.3.5.12-024"]
def storeIpv6Prefix (s : State) (index donorDu value : Nat) (u : Option Usage) : State :=
  addModAddress s ⟨index, .ipv6Prefix, storedUsage u, donorDu, value⟩

/-- Store a received address of any kind. -/
def store (s : State) (index donorDu value : Nat) (k : AddressKind) (u : Option Usage) : State :=
  match k with
  | .ipv4 => storeIpv4 s index donorDu value u
  | .ipv6 => storeIpv6 s index donorDu value u
  | .ipv6Prefix => storeIpv6Prefix s index donorDu value u

/-- After the addition or modification the address is stored under its
index. -/
theorem addModAddress_mem (s : State) (a : Address) : a ∈ (addModAddress s a).addresses := by
  unfold addModAddress
  split
  · rename_i h
    rw [List.any_eq_true] at h
    obtain ⟨b, hb, he⟩ := h
    exact List.mem_map.mpr ⟨b, hb, by simp [of_decide_eq_true he]⟩
  · simp

#guard (release false (setup false {} (setup true {} {}))).entity.isSome
#guard !(release true (setup true {} {})).entity.isSome
#guard (store {} 1 7 42 .ipv6 none).addresses.map (fun a => (a.usage, a.value)) = [(.all, 42)]

end FiveGLean.TS38331.Bap
