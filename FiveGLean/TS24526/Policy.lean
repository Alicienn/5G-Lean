/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Select

/-!
# TS 24.526 clauses 4.1 and 4.2.2: provisioning, storage and re-evaluation

Where UE policies come from, how signalled URSPs are kept per network, when they can be used,
and when the association of traffic with a route is looked at again.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Spec

/-! ## Who signalled a policy -/

/-- A policy is the HPLMN's when the PLMN ID of its UE policy section identifier equals the
HPLMN code derived from the IMSI (an EHPLMN list does not change this). -/
@[req "REQ-24526-4.1-003"]
def signalledByHplmn (sectionPlmn imsiPlmn : Bytes) : Bool := sectionPlmn == imsiPlmn

/-- A pre-configured policy of a given type applies only when the PCF sent none of that
type. -/
@[req "REQ-24526-4.1-002"]
def activePolicy {α : Type} (signalled preconfigured : Option α) : Option α :=
  signalled.or preconfigured

theorem activePolicy_signalled {α : Type} (s : α) (p : Option α) :
    activePolicy (some s) p = some s := rfl

/-! ## Storage -/

/-- The network a stored URSP belongs to, with the subscriber it was stored for. -/
structure StoreKey where
  subscriber : Bytes
  /-- The signalling network: the HPLMN, a subscribed SNPN or a non-subscribed SNPN. -/
  network : Bytes
  deriving Repr, DecidableEq

/-- The non-volatile memory of signalled URSPs. -/
abbrev Store := List (StoreKey × List Rule)

/-- Adding or replacing the URSP of a network; deleting is `remove`. -/
@[req "REQ-24526-4.2.2.2-067" "REQ-24526-4.2.2.2-068" "REQ-24526-4.2.2.2-069"
  "REQ-24526-4.2.2.3-047"]
def Store.put (s : Store) (k : StoreKey) (u : List Rule) : Store :=
  (k, u) :: s.filter fun e => e.1 != k

/-- Deleting the URSP of a network. -/
def Store.remove (s : Store) (k : StoreKey) : Store := s.filter fun e => e.1 != k

/-- The URSP stored under a key: the HPLMN's with the SUPI, a subscribed or non-subscribed
SNPN's with the subscriber identifier and the SNPN identity. -/
@[req "REQ-24526-4.2.2.2-046" "REQ-24526-4.2.2.2-047" "REQ-24526-4.2.2.2-049"
  "REQ-24526-4.2.2.3-044"]
def Store.get (s : Store) (k : StoreKey) : Option (List Rule) :=
  (s.find? fun e => e.1 == k).map (·.2)

theorem Store.get_put (s : Store) (k : StoreKey) (u : List Rule) : (s.put k u).get k = some u := by
  simp [Store.put, Store.get]

theorem Store.get_remove (s : Store) (k : StoreKey) : (s.remove k).get k = none := by
  simp only [Store.get, Store.remove, Option.map_eq_none_iff, List.find?_eq_none,
    List.mem_filter]
  rintro e ⟨_, h⟩
  simpa using h

/-- Only the URSP of the selected subscribed SNPN is used. -/
@[req "REQ-24526-4.2.2.2-050"]
def usableInSnpn (s : Store) (subscriber selected : Bytes) : Option (List Rule) :=
  s.get ⟨subscriber, selected⟩

/-- A 5G-RG that does not act for an AUN3 device uses a stored URSP only with the SUPI it
was stored with, and deletes it otherwise. -/
@[req "REQ-24526-4.2.2.3-048"]
def rgOnUsim (s : Store) (supi : Bytes) : Store := s.filter fun e => e.1.subscriber == supi

theorem rgOnUsim_only_own (s : Store) (supi : Bytes) : ∀ e ∈ rgOnUsim s supi, e.1.subscriber = supi := by
  intro e h
  simpa using (List.mem_filter.mp h).2

/-- The HPLMN's pre-configured URSP stays until a new one is configured or the USIM is
removed. -/
@[req "REQ-24526-4.2.2.2-066" "REQ-24526-4.2.2.3-046"]
def preconfiguredAfter (current new : Option (List Rule)) (usimRemoved : Bool) :
    Option (List Rule) :=
  if usimRemoved then none else new.or current

/-- A UE in a non-subscribed SNPN with PLMN credentials builds the HPLMN's signalled URSP
from the rules received outside SNPN access mode, without the VPS URSP of any VPLMN. -/
@[req "REQ-24526-4.2.2.2-048"]
def composeHplmnUrsp (receivedPg : List Rule) (_receivedVps : List (List Rule)) : List Rule :=
  receivedPg

/-- The HPLMN or SNPNs may pre-configure and signal URSPs; signalled or pre-configured, the
ones in force for a network are those of `Stored.active`. -/
@[req "REQ-24526-4.2.2.2-043" "REQ-24526-4.2.2.2-044" "REQ-24526-4.2.2.2-045"
  "REQ-24526-4.2.2.3-043"]
def inForce (s : Store) (k : StoreKey) (usim me : Option (List Rule)) : List Rule :=
  Stored.active ⟨s.get k, usim, me⟩

theorem inForce_signalled (s : Store) (k : StoreKey) (u : List Rule) (usim me : Option (List Rule))
    (h : s.get k = some u) : inForce s k usim me = u := by
  simp [inForce, Stored.active, h]

/-- With pre-configured URSP rules of the HPLMN in the USIM, those in the ME, and the rules of
other PLMNs in the USIM, are ignored. -/
@[req "REQ-24526-4.2.2.2-056" "REQ-24526-4.2.2.2-058" "REQ-24526-4.2.2.2-059"]
def preconfiguredInForce (usimHplmn me : Option (List Rule)) : List Rule :=
  Stored.active ⟨none, usimHplmn, me⟩

/-! ## Re-evaluation -/

/-- Events after which the association of traffic with a route may be looked at again. -/
inductive Trigger where
  | periodic
  | sessionReleased
  | urspUpdated
  | interSystemS1ToN1
  | registeredN1
  /-- A WLAN connection appears or disappears (UE only). -/
  | wlanChange
  | nssaiChanged
  | ladnChanged
  /-- T3396, T3584 or T3585 stopped or expired (UE only). -/
  | backoffStopped
  | plmnChanged
  /-- The current TAI is one where the S-NSSAI is allowed (UE only). -/
  | taiAllowsSnssai
  deriving Repr, DecidableEq

/-- The triggers of a device kind; the device may also re-evaluate for none of them. -/
@[req "REQ-24526-4.2.2.2-070" "REQ-24526-4.2.2.3-049"]
def Trigger.appliesTo (k : Kind) : Trigger → Bool
  | .wlanChange | .backoffStopped | .taiAllowsSnssai => k == .ue
  | _ => true

/-- When a changed association takes effect: at once, or on return to 5GMM-IDLE. -/
inductive Enforce where
  | immediately
  | whenIdle
  deriving Repr, DecidableEq

/-- A change found by re-evaluation may be enforced either way, and the old session may be
released. -/
@[req "REQ-24526-4.2.2.2-071" "REQ-24526-4.2.2.3-050"]
def enforceNow (choice : Enforce) (idle : Bool) : Bool := choice == .immediately || idle

/-- Sessions the new association no longer uses may be released. -/
@[req "REQ-24526-4.2.2.2-072" "REQ-24526-4.2.2.3-051"]
def releasable (used : List Nat) (sessions : List Session) : List Nat :=
  (sessions.map (·.id)).filter fun i => !used.contains i

theorem releasable_unused (used : List Nat) (sessions : List Session) :
    ∀ i ∈ releasable used sessions, i ∉ used := by
  intro i h
  simpa using (List.mem_filter.mp h).2

/-- A successful establishment or the end of the rules ends the search for the traffic. -/
@[req "REQ-24526-4.2.2.3-016" "REQ-24526-4.2.2.3-017" "REQ-24526-4.2.2.3-018"]
def rgTryRequests := tryRequests

end FiveGLean.TS24526
