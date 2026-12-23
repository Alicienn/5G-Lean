/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Access

/-!
# TS 24.302 clauses 6.4.4 and 6.5.3: several PDN connections

Additional PDN connections over trusted access (S2a, one access specific trigger each) and over
untrusted access (S2b, one IPsec tunnel to the same ePDG each), and the handover of several
connections of one APN.
-/

namespace FiveGLean.TS24302.MultiPdn

open FiveGLean.Spec FiveGLean.TS24302 FiveGLean.TS24302.Access

/-- The attach type the UE indicates for an additional connection. -/
inductive AttachType where
  | initial | handover
  deriving DecidableEq, Repr

/-- The additional connection trigger over trusted access: an APN and the attach type. -/
structure Trigger where
  apn : String
  attach : AttachType
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.4-002" "REQ-24302-6.4.4-003" "REQ-24302-6.4.4-004" "REQ-24302-6.4.4-005"]
def additionalTrigger (apn : String) (handover : Bool) : Trigger :=
  ⟨apn, if handover then .handover else .initial⟩

/-- A UE with dynamic mobility management keeps the protocol of its first connection. -/
@[req "REQ-24302-6.4.4-001" "REQ-24302-6.5.3-001"]
def nextProtocol (first : Option Protocol) (selected : Protocol) : Protocol := first.getD selected

theorem nextProtocol_stable (p q : Protocol) : nextProtocol (some p) q = p := rfl

/-- The connections of a UE: each with its APN and, over S2b, its own tunnel. -/
structure Conn where
  apn : String
  tunnel : Nat
  deriving DecidableEq, Repr

/-- The signalling of a new S2b connection. -/
structure TunnelRequest where
  apn : String
  attach : AttachType
  homeAddress : Option String
  initialContact : Bool
  deriving DecidableEq, Repr

/-- A new tunnel per connection; the home address goes in the request for NBM address
preservation; INITIAL_CONTACT only for the first. -/
@[req "REQ-24302-6.5.3-002" "REQ-24302-6.5.3-003" "REQ-24302-6.5.3-004" "REQ-24302-6.5.3-009"]
def tunnelRequest (existing : List Conn) (apn : String) (handover : Bool)
    (nbmPreservation : Bool) (homeAddress : String) : TunnelRequest :=
  ⟨apn, if handover then .handover else .initial,
    if handover && nbmPreservation then some homeAddress else none, existing.isEmpty⟩

theorem additional_no_initialContact (c : Conn) (cs : List Conn) (a h s : _) (x : String) :
    (tunnelRequest (c :: cs) a h s x).initialContact = false := rfl

/-- A tunnel identifier not yet used by any connection. -/
def freshTunnel (cs : List Conn) : Nat := (cs.map (·.tunnel)).foldr max 0 + 1

theorem lt_freshTunnel (cs : List Conn) (c : Conn) (h : c ∈ cs) : c.tunnel < freshTunnel cs := by
  have : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr max 0 := by
    intro l; induction l with
    | nil => simp
    | cons y ys ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [List.foldr]; omega
      · have := ih x hx; simp [List.foldr]; omega
  exact Nat.lt_succ_of_le (this _ _ (List.mem_map_of_mem h))

/-- The establishment of a connection with its own tunnel. -/
def establish (cs : List Conn) (apn : String) : List Conn := ⟨apn, freshTunnel cs⟩ :: cs

/-- Each connection has one IPsec tunnel and no two share one. -/
@[req "REQ-24302-6.5.3-006"]
theorem establish_distinct (cs : List Conn) (apn : String)
    (h : (cs.map (·.tunnel)).Nodup) : ((establish cs apn).map (·.tunnel)).Nodup := by
  simp only [establish, List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, h⟩
  obtain ⟨c, hc, he⟩ := List.mem_map.1 hm
  have := lt_freshTunnel cs c hc
  omega

/-- Handover: every connection of an APN is moved when the target supports several connections
to one APN, otherwise only one. -/
@[req "REQ-24302-6.4.4-007" "REQ-24302-6.4.4-008" "REQ-24302-6.5.3-007" "REQ-24302-6.5.3-008"]
def handover (multipleSupported : Bool) (source : List Conn) (apn : String) : List Conn :=
  let ofApn := source.filter (·.apn == apn)
  if multipleSupported then ofApn else ofApn.take 1

theorem handover_all (source : List Conn) (apn : String) :
    handover true source apn = source.filter (·.apn == apn) := rfl

theorem handover_one (source : List Conn) (apn : String) :
    (handover false source apn).length ≤ 1 := by
  simp [handover, List.length_take]; omega

/-- The connections that stay behind may be released by the source network after an
implementation dependent time. -/
@[req "REQ-24302-6.4.4-011" "REQ-24302-6.5.3-013"]
def releasable (source : List Conn) (moved : List Conn) (apn : String) : List Conn :=
  (source.filter (·.apn == apn)).filter (!moved.contains ·)

theorem releasable_disjoint (source moved : List Conn) (apn : String) (c : Conn)
    (h : c ∈ releasable source moved apn) : c ∉ moved := by
  simp [releasable, List.mem_filter] at h
  exact h.2.1

/-- A request for a further connection to an APN that the network cannot serve twice: rejected,
once one connection to it is established. -/
inductive Admission where
  | accept | reject
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.4-009" "REQ-24302-6.5.3-010" "REQ-24302-6.5.3-011"]
def admit (multipleSupported : Bool) (established : List Conn) (apn : String) : Admission :=
  if !multipleSupported && established.any (·.apn == apn) then .reject else .accept

theorem second_rejected (e : List Conn) (apn : String) (c : Conn) (h : c ∈ e)
    (ha : c.apn = apn) : admit false e apn = .reject := by
  have : e.any (·.apn == apn) = true := List.any_eq_true.2 ⟨c, h, by simp [ha]⟩
  simp [admit, this]

/-- The first one is accepted: no connection of the APN exists yet. -/
theorem first_accepted (m : Bool) (e : List Conn) (apn : String)
    (h : ∀ c ∈ e, c.apn ≠ apn) : admit m e apn = .accept := by
  have : e.any (·.apn == apn) = false := by
    rw [List.any_eq_false]; intro c hc; simp [h c hc]
  simp [admit, this]

/-- The UE identifies which connection is re-established from the home address information the
network provides. -/
@[req "REQ-24302-6.4.4-010" "REQ-24302-6.5.3-012"]
def reestablished (known : List (String × Conn)) (homeAddress : String) : Option Conn :=
  known.lookup homeAddress

/-- Over S2c the multiple connection procedures are those of TS 24.303. -/
inductive Interface where
  | s2a | s2b | s2c
  deriving DecidableEq, Repr

@[req "REQ-24302-6.4.4-006" "REQ-24302-6.5.3-005"]
def proceduresTs24303 : Interface → Bool
  | .s2c => true
  | _ => false

end FiveGLean.TS24302.MultiPdn
