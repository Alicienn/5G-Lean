/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 4.12, 5.6.1, 6.8, 7.6, 8.1 and 13: PDN connections

The table of PDN connections of one UE, the rules for several PDN connections
to one APN, the selection of a connection at handover, and the storage of PDN
Gateway identities.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- One PDN connection of the UE. -/
structure PdnConn where
  /-- The PDN connection identity (or default EPS bearer identity). -/
  ident : Nat
  apn : Apn
  pgw : PgwId
  access : Access
  /-- The IP address of the UE on this connection. -/
  address : String
  /-- Activation order; larger means activated later. -/
  activatedAt : Nat
  deriving DecidableEq, Repr

/-- The connections of `t` to the APN `a`. -/
def ofApn (t : List PdnConn) (a : Apn) : List PdnConn := t.filter fun c => c.apn == a

/-- The connections of an APN all use the same access and the same PDN GW. -/
def ApnConsistent (t : List PdnConn) : Prop :=
  ∀ c ∈ t, ∀ d ∈ t, c.apn = d.apn → c.access = d.access ∧ c.pgw = d.pgw

/-- A new connection to an APN that already has one must reuse the access and PDN GW. -/
def admissible (t : List PdnConn) (c : PdnConn) : Bool :=
  t.all fun d => c.apn != d.apn || (c.access == d.access && c.pgw == d.pgw)

/-- Establishing a PDN connection: an additional connection to an APN is accepted only
on the same access and the same PDN GW as the existing ones. -/
@[req "REQ-23402-4.12-001" "REQ-23402-4.12-002"]
def establish (t : List PdnConn) (c : PdnConn) : Option (List PdnConn) :=
  if admissible t c then some (c :: t) else none

/-- Establishment preserves the one-access, one-PDN-GW property of every APN. -/
@[req "REQ-23402-4.12-002"]
theorem establish_consistent {t t' : List PdnConn} {c : PdnConn} (h : ApnConsistent t)
    (he : establish t c = some t') : ApnConsistent t' := by
  unfold establish at he
  split at he
  case isFalse => cases he
  case isTrue ha =>
    cases he
    simp only [admissible, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      Bool.and_eq_true, beq_iff_eq] at ha
    intro x hx y hy hxy
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨rfl, rfl⟩
    · exact (ha y hy').resolve_left fun hn => hn hxy
    · have := (ha x hx').resolve_left fun hn => hn hxy.symm
      exact ⟨this.1.symm, this.2.symm⟩
    · exact h x hx' y hy' hxy

/-- Connections to different APNs may use different accesses. -/
@[req "REQ-23402-4.12-003"]
theorem distinct_apn_may_differ :
    establish [⟨1, "a", .fqdn "p", .threeGpp .eutran, "x", 0⟩]
      ⟨2, "b", .fqdn "p", .trusted, "y", 1⟩ ≠ none := by decide

/-- The UE stays connected to at most one 3GPP access and one non-3GPP access. -/
def accessSetOk (l : List Access) : Bool :=
  l.all fun a => l.all fun b => a.is3gpp != b.is3gpp || a == b

/-- The set of accesses a UE may be simultaneously connected to: no more than one 3GPP
access and one non-3GPP access. -/
@[req "REQ-23402-4.12-004"]
def simultaneousAccessAllowed (l : List Access) : Bool := accessSetOk l

/-- Two different non-3GPP accesses are never allowed together. -/
theorem no_two_non3gpp : simultaneousAccessAllowed [.trusted, .untrusted] = false := by decide

/-- MAPCON: the UE connects different APNs over different accesses only if the home
network supports simultaneous connectivity. -/
@[req "REQ-23402-4.12-005"]
def mayUseSeveralAccesses (homeSupports : Bool) (accesses : List Access) : Bool :=
  simultaneousAccessAllowed accesses && (homeSupports || accesses.all (· == accesses.headD .trusted))

/-- Handover of the APN `a` to access `target`: every connection of the APN moves. -/
def handoverApn (t : List PdnConn) (a : Apn) (target : Access) : List PdnConn :=
  t.map fun c => if c.apn = a then { c with access := target } else c

/-- All connections to the same APN are handed over together. -/
@[req "REQ-23402-8.1-007"]
theorem handover_moves_all (t : List PdnConn) (a : Apn) (target : Access) :
    ∀ c ∈ handoverApn t a target, c.apn = a → c.access = target := by
  intro c hc hca
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
  split at hca <;> simp_all

/-- Handover keeps the IP address and the PDN GW of every connection. -/
theorem handover_keeps_address (t : List PdnConn) (a : Apn) (target : Access) :
    (handoverApn t a target).map (fun c => (c.ident, c.address, c.pgw)) =
      t.map (fun c => (c.ident, c.address, c.pgw)) := by
  unfold handoverApn
  rw [List.map_map]
  exact List.map_congr_left fun c _ => by simp only [Function.comp]; split <;> rfl

/-- The latest activated connection of a list. -/
def latest : List PdnConn → Option PdnConn
  | [] => none
  | c :: rest =>
    match latest rest with
    | none => some c
    | some d => if d.activatedAt ≤ c.activatedAt then some c else some d

/-- Choice of the PDN connection at handover: by the IPv6 prefix or IPv4 address carried in
the request when it matches a connection, otherwise the one activated last. -/
@[req "REQ-23402-8.1-003" "REQ-23402-8.1-005" "REQ-23402-8.1-006" "REQ-23402-8.1-008"]
def selectForHandover (t : List PdnConn) (a : Apn) (address : Option String) : Option PdnConn :=
  match address.bind (fun x => (ofApn t a).find? fun c => c.address == x) with
  | some c => some c
  | none => latest (ofApn t a)

/-- The connection found by address has the requested address. -/
theorem selected_by_address {t : List PdnConn} {a : Apn} {x : String} {c : PdnConn}
    (h : (ofApn t a).find? (fun c => c.address == x) = some c) :
    selectForHandover t a (some x) = some c ∧ c.address = x := by
  refine ⟨by simp [selectForHandover, h], ?_⟩
  simpa using List.find?_some h

/-- The PCRF selects one of the IP-CAN sessions of the APN when the target access gateway
asks for a gateway control session over a non-3GPP IP-CAN type. -/
@[req "REQ-23402-8.1-002"]
def pcrfSelects (t : List PdnConn) (a : Apn) (targetType : Access) : Option PdnConn :=
  if targetType.is3gpp then none else selectForHandover t a none

/-- The PDN GW terminates the other connections of the APN and keeps the chosen one. -/
@[req "REQ-23402-8.1-004"]
def terminateRemaining (t : List PdnConn) (keep : PdnConn) : List PdnConn :=
  t.filter fun c => c.apn != keep.apn || c.ident == keep.ident

/-- The registration of the PDN GW identity in the HSS survives that termination. -/
def pgwRecordsAfterTermination (records : List (Apn × PgwId)) : List (Apn × PgwId) := records

/-- With S2c bootstrapped on a foreign link, the home address identifies the connection. -/
@[req "REQ-23402-8.1-009"]
def selectByHomeAddress (t : List PdnConn) (homeAddress : String) : Option PdnConn :=
  t.find? fun c => c.address == homeAddress

/-- At handover from 3GPP to non-3GPP access (or back) the UE moves all connections or a
subset, but connections to one APN stay together in one access. -/
@[req "REQ-23402-8.1-001"]
def validTransfer (t : List PdnConn) (moved : List Nat) : Bool :=
  t.all fun c => t.all fun d => c.apn != d.apn || (moved.contains c.ident == moved.contains d.ident)

/-! ## The indication of multiple PDN connections (clauses 5.6.1, 6.8, 7.6) -/

/-- What a mobility anchor knows of one PDN connection establishment. -/
structure PbuInfo where
  /-- The PDN connection identity or default bearer identity, when sent. -/
  connectionId : Option Nat
  deriving DecidableEq, Repr

/-- The PDN GW states whether it supports several connections to one APN when the binding
update carries a connection identity. -/
@[req "REQ-23402-5.2-004" "REQ-23402-5.7.1-004" "REQ-23402-5.7.2-008" "REQ-23402-6.2.1-013"]
def pgwAcknowledgesMultiple (pbu : PbuInfo) (supports : Bool) : Option Bool :=
  if pbu.connectionId.isSome then some supports else none

/-- The same rule for the trusted access and the ePDG, and the Serving GW on PMIP S5/S8. -/
@[req "REQ-23402-6.8.1.1-002" "REQ-23402-8.2.2-011" "REQ-23402-5.6.1-002"]
theorem acknowledges_iff_identity (pbu : PbuInfo) (supports : Bool) :
    (pgwAcknowledgesMultiple pbu supports).isSome = pbu.connectionId.isSome := by
  unfold pgwAcknowledgesMultiple
  cases pbu.connectionId <;> rfl

/-- The Serving GW sends the default bearer identity when multiple connections per APN are
supported. -/
@[req "REQ-23402-5.6.1-001"]
def sgwBindingUpdate (multiSupported : Bool) (defaultBearer : Nat) : PbuInfo :=
  ⟨if multiSupported then some defaultBearer else none⟩

/-- Both the access gateway and the PDN GW store the identity of each connection; the ePDG
and the TWAG use the default EPS bearer identity. -/
@[req "REQ-23402-6.8.1.1-001" "REQ-23402-7.6.1-001" "REQ-23402-7.6.3-001" "REQ-23402-16.8.1-002"]
def storeIdentity (gateway pgw : List Nat) (ident : Nat) : List Nat × List Nat :=
  (ident :: gateway, ident :: pgw)

/-- Both stores agree after storing. -/
@[req "REQ-23402-7.6.1-002"]
theorem stores_agree (g p : List Nat) (i : Nat) (h : g = p) :
    (storeIdentity g p i).1 = (storeIdentity g p i).2 := by
  simp [storeIdentity, h]

/-- The Serving GW forwards the connection identity between concatenated PMIP tunnels. -/
@[req "REQ-23402-6.8.1.2-001"]
def forwardConcatenated (upstream : PbuInfo) : PbuInfo := upstream

/-- Whether a further connection to an APN that has one is rejected: by the MME when the
Serving GW lacks support, by the Serving GW when the PDN GW lacks support. -/
def secondConnectionRejectedBy (sgwSupports pgwSupports : Bool) : Option String :=
  if !sgwSupports then some "MME" else if !pgwSupports then some "Serving GW" else none

/-- Clause 5.6.1: who rejects the additional connectivity request. -/
@[req "REQ-23402-5.6.1-003" "REQ-23402-5.6.1-004"]
theorem rejection_cases (s p : Bool) :
    (s = false → secondConnectionRejectedBy s p = some "MME") ∧
    (s = true → p = false → secondConnectionRejectedBy s p = some "Serving GW") := by
  constructor
  · rintro rfl; rfl
  · rintro rfl rfl; rfl

/-- The same restriction for a PDP context requested from the SGSN. -/
@[req "REQ-23402-5.10.3-002"]
def sgsnAcceptsSecond (hasActive sgwMultiple : Bool) : Bool := !hasActive || sgwMultiple

/-- The bearer identities of S2a and S2b are numbered independently of those of S5/S8, so
equal values may denote different bearers. -/
@[req "REQ-23402-4.6.2-001" "REQ-23402-4.6.2-002"]
def bearerKey (referencePoint : String) (identity : Nat) : String × Nat := (referencePoint, identity)

theorem bearer_keys_may_overlap : bearerKey "S2b" 5 ≠ bearerKey "S5" 5 := by decide

/-! ## Storage of PDN GW identities (clause 13) -/

/-- The PDN GW identities stored for APNs that are not in the subscription context. -/
abbrev PgwStore := List (Apn × PgwId)

/-- Registration of a PDN GW for an active APN absent from the subscription context. -/
@[req "REQ-23402-13.4-001"]
def registerPgw (s : PgwStore) (a : Apn) (g : PgwId) : PgwStore := (a, g) :: s.filter (·.1 != a)

/-- Deregistration deletes both the identity and the APN. -/
@[req "REQ-23402-13.4-002"]
def deregisterPgw (s : PgwStore) (a : Apn) : PgwStore := s.filter (·.1 != a)

theorem lookup_register (s : PgwStore) (a : Apn) (g : PgwId) :
    (registerPgw s a g).find? (·.1 == a) = some (a, g) := by
  simp [registerPgw]

theorem deregister_absent (s : PgwStore) (a : Apn) : ∀ e ∈ deregisterPgw s a, e.1 ≠ a := by
  intro e he
  simpa [deregisterPgw] using (List.mem_filter.1 he).2

/-- A PDN GW identity, and a fallback identity, is an FQDN or an IP address. -/
@[req "REQ-23402-13.5-001" "REQ-23402-13.5-002" "REQ-23402-13.6-001" "REQ-23402-13.6-002"]
theorem pgwId_forms (g : PgwId) : (∃ n, g = .fqdn n) ∨ ∃ a, g = .ipAddr a := by
  cases g with
  | fqdn n => exact .inl ⟨n, rfl⟩
  | ipAddr a => exact .inr ⟨a, rfl⟩

end FiveGLean.TS23402
