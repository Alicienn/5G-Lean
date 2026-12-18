/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.412: NG signalling transport, static configuration model

The NG-C signalling bearer between one NG-RAN node and one AMF (one *NG-C interface
instance*) is carried over SCTP. Requirements on the lower layers are explicit
hypotheses of the model:

* `NodeCaps`: what a node supports (IP versions, DiffServ marking, SCTP, a single
  association, several endpoints, multi-homing, handling of an INIT on an established
  association);
* `Config`: the SCTP associations of the interface instance (who established them,
  destination port, PPID as bytes on the wire, usage restriction, remote addresses) and
  the SCTP stream pairs reserved for non UE-associated and UE-associated signalling;
* `checkNgc : Config → List Violation` is the computable checker. Each `Violation`
  names the requirement it breaks (`Violation.reqs`) and its strength.

Values that the specification only refers to ("assigned by IANA") are the fields of
`TransportParams`; their defaults are the IANA assignments (SCTP port 38412, PPID 60 for
NGAP and 47 for DTLS over SCTP, dynamic ports from 49152).

The data link layer is a parameter that no check looks at (`DataLink`,
`checkNgc_link_irrel`): this is how "shall not prevent any suitable data link protocol"
is formalized.
-/

namespace FiveGLean.TS38412

open FiveGLean.Spec

/-! ## Basic vocabulary -/

/-- Strength of a requirement. -/
inductive Strength where
  | shall
  | should
  deriving DecidableEq, Repr

/-- Which side of the interface. -/
inductive Role where
  | ngRan
  | amf
  deriving DecidableEq, Repr

/-- Kind of NGAP signalling: non UE-associated or UE-associated. -/
inductive SigKind where
  | nonUe
  | ue
  deriving DecidableEq, Repr

/-- The restriction on the usage of an SCTP association requested by the AMF. With no
restriction information every type of NG-C signalling is allowed. -/
inductive Restriction where
  | any
  | nonUeOnly
  | ueOnly
  deriving DecidableEq, Repr

/-- Is signalling of kind `k` allowed on an association under restriction `r`? -/
@[req "REQ-38412-7-006"]
def Restriction.allows : Restriction → SigKind → Bool
  | .any, _ => true
  | .nonUeOnly, .nonUe => true
  | .ueOnly, .ue => true
  | _, _ => false

/-- The data link layer under IP (PPP, Ethernet, ...): a free parameter. -/
inductive DataLink where
  | ppp
  | ethernet
  | other (name : String)
  deriving DecidableEq, Repr

/-- Scope of "a single pair of stream identifiers" for non UE-associated signalling
(REQ-38412-7-010, AMB-6501). -/
inductive PairScope where
  /-- One stream pair number for the whole node pair: every non UE-associated reservation uses
  the same stream number, on at least one association (default). -/
  | acrossAssocs
  /-- One pair per association: on each association that carries non UE-associated signalling
  a single stream number is reserved; different associations may use different numbers. -/
  | perAssoc
  deriving DecidableEq, Repr

/-- IANA assignments and dynamic port range referred to by TS 38.412 (implementation
parameters of the model: the specification text only points to them). -/
structure TransportParams where
  /-- SCTP destination port of NGAP. -/
  ngapPort : Nat := 38412
  /-- PPID for NGAP. -/
  ngapPpid : Nat := 60
  /-- PPID for DTLS over SCTP. -/
  dtlsPpid : Nat := 47
  /-- First port of the dynamic range (RFC 6335). -/
  dynPortMin : Nat := 49152
  /-- Last port of the dynamic range. -/
  dynPortMax : Nat := 65535
  /-- Reading of REQ-38412-7-010 (AMB-6501). -/
  pairScope : PairScope := .acrossAssocs
  /-- Reading of REQ-38412-7-006 (AMB-6502). `true` (default): once an association has an AMF
  usage restriction, a stream reservation or a message of an excluded kind on it is a violation.
  `false`: the restriction is a `may` request of the AMF that the checks do not enforce. -/
  restrictionBinds : Bool := true
  /-- Reading of REQ-38412-7-013 (AMB-6503). `true` (default): changing the association or
  stream of the UE-associated signalling of a UE is a `shall` violation (the NG-RAN node "shall
  use one SCTP association and one SCTP stream"). `false`: only the `should not be changed`
  applies and the report is advisory. -/
  ueRebindIsShall : Bool := true
  deriving DecidableEq, Repr

/-- The four bytes of a 32-bit PPID in big-endian (network) order. -/
def ppidBE (p : Nat) : List UInt8 :=
  [(p / 16777216 % 256).toUInt8, (p / 65536 % 256).toUInt8,
   (p / 256 % 256).toUInt8, (p % 256).toUInt8]

/-- The same four bytes in little-endian order. -/
def ppidLE (p : Nat) : List UInt8 := (ppidBE p).reverse

/-- Parse four big-endian bytes. -/
def ppidOfBE : List UInt8 → Option Nat
  | [a, b, c, d] => some (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat)
  | _ => none

/-- Round trip of the big-endian encoding of a 32-bit PPID. -/
@[req "REQ-38412-7-002"]
theorem ppidOfBE_ppidBE (p : Nat) (h : p < 4294967296) : ppidOfBE (ppidBE p) = some p := by
  simp only [ppidBE, ppidOfBE]
  have e : ∀ n : Nat, n.toUInt8.toNat = n % 256 := by intro n; simp
  simp only [e, Option.some.injEq]
  omega

/-! ## What a node supports -/

/-- Capabilities of an NG-RAN node or AMF for the NG-C transport. -/
structure NodeCaps where
  ipv4 : Bool := true
  ipv6 : Bool := true
  /-- DiffServ Code Point marking (RFC 2474). -/
  dscp : Bool := true
  /-- SCTP is the transport of the NG-C signalling bearer. -/
  sctp : Bool := true
  /-- A configuration with a single SCTP association per node pair. -/
  singleAssoc : Bool := true
  /-- Configurations with multiple SCTP endpoints per node pair. -/
  multiEndpoints : Bool := true
  /-- A multi-homed remote SCTP end-point is supported. -/
  multihomedRemote : Bool := true
  /-- An INIT received on an established association is handled as in RFC 4960, 5.2. -/
  initOnEstablished : Bool := true
  deriving DecidableEq, Repr

/-! ## Associations and stream reservations -/

/-- One SCTP association of an NG-C interface instance. -/
structure Assoc where
  id : Nat
  /-- Which node sent the INIT that established it. -/
  initiator : Role := .ngRan
  /-- Destination port number. -/
  destPort : Nat := 38412
  /-- Added dynamically at the request of the AMF. -/
  dynamic : Bool := false
  /-- The association carries DTLS over SCTP. -/
  dtls : Bool := false
  /-- The four PPID bytes as sent. -/
  ppidWire : List UInt8 := [0, 0, 0, 60]
  restriction : Restriction := .any
  /-- Number of addresses of the remote end-point (SCTP multi-homing). -/
  remoteAddrs : Nat := 1
  deriving DecidableEq, Repr

/-- A pair of SCTP stream identifiers reserved on an association for one kind of
signalling. -/
structure StreamRes where
  assoc : Nat
  stream : Nat
  kind : SigKind
  deriving DecidableEq, Repr

/-- The transport configuration of one NG-C interface instance. -/
structure Config where
  params : TransportParams := {}
  caps : NodeCaps := {}
  link : DataLink := .ethernet
  assocs : List Assoc := []
  reservations : List StreamRes := []
  deriving DecidableEq, Repr

/-! ## Violations -/

/-- A way in which a configuration breaks a requirement of clauses 6 and 7. -/
inductive Violation where
  | noIp
  | noDscp
  | noSctp
  | noSingleAssoc
  | noMultiEndpoints
  | noMultihoming
  | noInitHandling
  | ppidByteOrder (assoc : Nat)
  | wrongPpid (assoc : Nat)
  | notEstablishedByRan (assoc : Nat)
  | wrongDestPort (assoc : Nat)
  | noNonUeStream
  | manyNonUePairs
  | noUeStream
  | fewUeStreams
  | streamSharedByKinds (assoc stream : Nat)
  | reservationRestricted (assoc stream : Nat)
  | reservationUnknownAssoc (assoc : Nat)
  deriving DecidableEq, Repr

/-- The requirements a violation breaks. -/
def Violation.reqs : Violation → List String
  | .noIp => ["REQ-38412-6-001"]
  | .noDscp => ["REQ-38412-6-002"]
  | .noSctp => ["REQ-38412-7-001"]
  | .noSingleAssoc => ["REQ-38412-7-003"]
  | .noMultiEndpoints => ["REQ-38412-7-004"]
  | .noMultihoming => ["REQ-38412-7-014"]
  | .noInitHandling => ["REQ-38412-7-015"]
  | .ppidByteOrder _ => ["REQ-38412-7-002"]
  | .wrongPpid _ => ["REQ-38412-7-001"]
  | .notEstablishedByRan _ => ["REQ-38412-7-007"]
  | .wrongDestPort _ => ["REQ-38412-7-008"]
  | .noNonUeStream => ["REQ-38412-7-010"]
  | .manyNonUePairs => ["REQ-38412-7-010"]
  | .noUeStream => ["REQ-38412-7-011"]
  | .fewUeStreams => ["REQ-38412-7-012"]
  | .streamSharedByKinds .. => ["REQ-38412-7-010", "REQ-38412-7-011"]
  | .reservationRestricted .. => ["REQ-38412-7-006", "REQ-38412-7-010", "REQ-38412-7-011"]
  | .reservationUnknownAssoc _ => ["REQ-38412-7-010", "REQ-38412-7-011"]

/-- `should` violations are advisory; everything else is a `shall`. -/
def Violation.strength : Violation → Strength
  | .noMultiEndpoints => .should
  | .fewUeStreams => .should
  | _ => .shall

/-! ## Checkers -/

/-- Transport support requirements (clauses 6 and 7). -/
@[req "REQ-38412-6-001" "REQ-38412-6-002" "REQ-38412-7-001" "REQ-38412-7-003"
  "REQ-38412-7-004" "REQ-38412-7-014" "REQ-38412-7-015"]
def checkCaps (c : NodeCaps) : List Violation :=
  (if c.ipv4 || c.ipv6 then [] else [.noIp]) ++
  (if c.dscp then [] else [.noDscp]) ++
  (if c.sctp then [] else [.noSctp]) ++
  (if c.singleAssoc then [] else [.noSingleAssoc]) ++
  (if c.multiEndpoints then [] else [.noMultiEndpoints]) ++
  (if c.multihomedRemote then [] else [.noMultihoming]) ++
  (if c.initOnEstablished then [] else [.noInitHandling])

/-- Is `port` acceptable as destination port of an association? The first association
uses the IANA port; an association added at the AMF's request may also use any dynamic
port. -/
@[req "REQ-38412-7-008"]
def portOk (p : TransportParams) (a : Assoc) : Bool :=
  a.destPort == p.ngapPort ||
    (a.dynamic && p.dynPortMin ≤ a.destPort && a.destPort ≤ p.dynPortMax)

/-- The PPID expected for an association. -/
@[req "REQ-38412-7-002"]
def expectedPpid (p : TransportParams) (a : Assoc) : Nat :=
  if a.dtls then p.dtlsPpid else p.ngapPpid

/-- Checks on one association. -/
@[req "REQ-38412-7-002" "REQ-38412-7-007" "REQ-38412-7-008"]
def checkAssoc (p : TransportParams) (a : Assoc) : List Violation :=
  (if a.ppidWire == ppidBE (expectedPpid p a) then []
   else if a.ppidWire == ppidLE (expectedPpid p a) then [.ppidByteOrder a.id]
   else [.wrongPpid a.id]) ++
  (if a.initiator == .ngRan then [] else [.notEstablishedByRan a.id]) ++
  (if portOk p a then [] else [.wrongDestPort a.id])

/-- The reservations of one kind. -/
def resOf (k : SigKind) (rs : List StreamRes) : List StreamRes := rs.filter (·.kind == k)

/-- "A single pair of stream identifiers" for non UE-associated signalling, under either
reading of AMB-6501. -/
@[req "REQ-38412-7-010"]
def nonUePairsOk : PairScope → List StreamRes → Bool
  | .acrossAssocs, [] => true
  | .acrossAssocs, r :: rest => rest.all (·.stream == r.stream)
  | .perAssoc, non =>
    !(non.any fun r => non.any fun q => q.assoc == r.assoc && q.stream != r.stream)

/-- A configuration with one stream number everywhere (default reading) also has one pair on
each association (the other reading): the per-association reading is the weaker constraint. -/
@[req "REQ-38412-7-010"]
theorem nonUePairsOk_across_imp_per (non : List StreamRes)
    (h : nonUePairsOk .acrossAssocs non = true) : nonUePairsOk .perAssoc non = true := by
  cases non with
  | nil => simp [nonUePairsOk]
  | cons r rest =>
    simp only [nonUePairsOk, List.all_eq_true, beq_iff_eq] at h
    have key : ∀ x, x ∈ r :: rest → x.stream = r.stream := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact h x hx
    simp only [nonUePairsOk, Bool.not_eq_true']
    rw [List.any_eq_false]
    intro a ha
    rw [Bool.not_eq_true, List.any_eq_false]
    intro q hq
    have : q.stream = a.stream := (key q hq).trans (key a ha).symm
    simp [this]

/-- Checks on the stream reservations of the node pair. -/
@[req "REQ-38412-7-010" "REQ-38412-7-011" "REQ-38412-7-012" "REQ-38412-7-006"]
def checkStreams (as : List Assoc) (rs : List StreamRes) (p : TransportParams := {}) :
    List Violation :=
  let non := resOf .nonUe rs
  let ue := resOf .ue rs
  (if non.isEmpty then [.noNonUeStream] else []) ++
  -- a single pair of stream identifiers: every non UE reservation uses the same number
  (if nonUePairsOk p.pairScope non then [] else [.manyNonUePairs]) ++
  (if ue.isEmpty then [.noUeStream]
   else if ue.length ≤ 1 then [.fewUeStreams] else []) ++
  (rs.filterMap fun r =>
    if non.any (fun q => q.assoc == r.assoc && q.stream == r.stream) &&
       ue.any (fun q => q.assoc == r.assoc && q.stream == r.stream) && r.kind == .nonUe
    then some (.streamSharedByKinds r.assoc r.stream) else none) ++
  (rs.filterMap fun r =>
    match as.find? (·.id == r.assoc) with
    | none => some (.reservationUnknownAssoc r.assoc)
    | some a => if !p.restrictionBinds || a.restriction.allows r.kind then none
                else some (.reservationRestricted r.assoc r.stream))

/-- The checker of a whole NG-C transport configuration: all violations found. -/
@[req "REQ-38412-6-001" "REQ-38412-6-002" "REQ-38412-7-001" "REQ-38412-7-002"
  "REQ-38412-7-003" "REQ-38412-7-004" "REQ-38412-7-007" "REQ-38412-7-008"
  "REQ-38412-7-010" "REQ-38412-7-011" "REQ-38412-7-012" "REQ-38412-7-014"
  "REQ-38412-7-015"]
def checkNgc (c : Config) : List Violation :=
  checkCaps c.caps ++ (c.assocs.flatMap (checkAssoc c.params)) ++
    checkStreams c.assocs c.reservations c.params ++
    (if c.assocs.any (·.remoteAddrs > 1) && !c.caps.multihomedRemote then [.noMultihoming] else [])

/-- Only the `shall` violations. -/
def shallViolations (c : Config) : List Violation :=
  (checkNgc c).filter (·.strength == .shall)

/-- The data link layer is never examined: no data link protocol is excluded by the
transport model. -/
@[req "REQ-38412-5-001"]
theorem checkNgc_link_irrel (c : Config) (l : DataLink) :
    checkNgc { c with link := l } = checkNgc c := rfl

/-- A configuration accepted by the checker has SCTP and IP support (a `shall`). -/
@[req "REQ-38412-6-001" "REQ-38412-7-001"]
theorem checkNgc_nil_support (c : Config) (h : checkNgc c = []) :
    (c.caps.ipv4 || c.caps.ipv6) = true ∧ c.caps.sctp = true := by
  have hc : checkCaps c.caps = [] := by
    unfold checkNgc at h
    simp only [List.append_eq_nil_iff] at h
    exact h.1.1.1
  unfold checkCaps at hc
  simp only [List.append_eq_nil_iff] at hc
  obtain ⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩, _⟩ := hc
  constructor
  · cases h : c.caps.ipv4 || c.caps.ipv6 <;> simp_all
  · cases h' : c.caps.sctp <;> simp_all

end FiveGLean.TS38412
