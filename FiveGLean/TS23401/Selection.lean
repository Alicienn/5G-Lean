/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Congestion

/-!
# TS 23.401 clauses 4.3.8 to 4.3.11: node selection, pooling and sharing

Selection of PDN GW, Serving GW, MME, SGSN and PCRF, MME pools and E-UTRAN sharing.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## PDN GW selection (clause 4.3.8.1) -/

/-- A candidate gateway from the DNS answer. -/
structure GwCandidate where
  id : Nat
  weight : Nat
  inVisited : Bool
  dcn : Option Nat
  gtp : Bool
  pmip : Bool
  deriving DecidableEq, Repr

/-- The selection gives the PDN GW of the 3GPP access, balancing load with the DNS weight
factors. -/
@[req "REQ-23401-4.3.8.1-001" "REQ-23401-4.3.8.1-002" "REQ-23401-4.3.8.1-003"]
def pgwByWeight (cands : List GwCandidate) (draw : Nat) : Option Nat :=
  pickByWeight (cands.map fun c => (c.id, c.weight)) draw

/-- The HSS record says per APN whether a visited PLMN PDN GW is allowed, maybe with a PDN GW
identity for non-3GPP handover, and a wildcard APN allows any APN with dynamic addresses. -/
@[req "REQ-23401-4.3.8.1-004" "REQ-23401-4.3.8.1-005"]
def pgwPlmnCandidates (visitedAllowed : Bool) (cands : List GwCandidate) : List GwCandidate :=
  if visitedAllowed then cands else cands.filter fun c => !c.inVisited

@[req "REQ-23401-4.3.8.1-006"]
def apnAllowed (subscribed : List String) (wildcard : Bool) (apn : String) : Bool :=
  wildcard || subscribed.contains apn

#guard apnAllowed [] true "anything"

/-- With SIPTO the PDN GW suits the UE location; an IP identity is used as is, else an FQDN is
resolved by DNS for the S5/S8 protocol. -/
@[req "REQ-23401-4.3.8.1-007" "REQ-23401-4.3.8.1-008"]
def pgwAddress (identity : PgwIdentity) (dns : String → Bool → Option Nat) (gtp : Bool) :
    Option Nat :=
  match identity with
  | .ip a => some a
  | .fqdn n => dns n gtp

/-- A "LIPA only" APN is refused without an L-GW address and cannot carry a static address or
PDN GW. -/
@[req "REQ-23401-4.3.8.1-009" "REQ-23401-4.3.8.1-010"]
def lipaOnlyAdmit (lgwAddress staticAddress : Option Nat) (staticPgw : Option String) : Bool :=
  lgwAddress.isSome && staticAddress.isNone && staticPgw.isNone

/-- Domain names follow TS 29.303 with the APN-OI Replacement, falling back to the TS 23.060
and TS 23.003 method; DNS may also tell gateway capabilities. -/
@[req "REQ-23401-4.3.8.1-011" "REQ-23401-4.3.8.1-012"]
def pgwDomainName (resolve : String → Option Nat) (primary fallback : String) : Option Nat :=
  (resolve primary).orElse fun _ => resolve fallback

@[req "REQ-23401-4.3.8.1-013"]
def gwProtocols (c : GwCandidate) : Bool × Bool := (c.gtp, c.pmip)

/-- An existing connection to the APN fixes the PDN GW; its address goes to a UE that supports
host based mobility and asks for it. -/
@[req "REQ-23401-4.3.8.1-014"]
def samePgwForApn (conns : List PdnConn) (apn chosen : Nat) : Nat :=
  ((conns.find? fun c => c.apn == apn).map (·.gateway)).getD chosen

@[req "REQ-23401-4.3.8.1-015" "REQ-23401-4.3.8.1-016"]
def pgwAddressForUe (hostMobilitySupported requested : Bool) (address : Nat) : Option Nat :=
  if hostMobilitySupported && requested then some address else none

/-- With dedicated PDN GWs the DNS procedure picks a gateway of the DCN serving the UE, also
when the usage type is served by several DCNs. -/
@[req "REQ-23401-4.3.8.1-017" "REQ-23401-4.3.8.1-018"]
def gwOfDcn (dcn : Nat) (cands : List GwCandidate) : List GwCandidate :=
  cands.filter fun c => c.dcn == some dcn

theorem gwOfDcn_only (d : Nat) (l : List GwCandidate) : ∀ c ∈ gwOfDcn d l, c.dcn = some d := by
  intro c h
  simpa [gwOfDcn] using (List.mem_filter.mp h).2

/-! ## Serving GW selection (clause 4.3.8.2) -/

/-- A Serving GW with its area and capabilities. -/
structure SgwCandidate where
  id : Nat
  areas : List Nat
  weight : Nat
  gtp : Bool
  pmip : Bool
  nrDc : Bool
  combinedPgw : Bool
  deriving DecidableEq, Repr

/-- The Serving GW serves the UE location, preferring a larger area, then load balancing with
DNS weights and capabilities such as dual connectivity, CIoT, Non-IP, Ethernet or NB-IoT. -/
@[req "REQ-23401-4.3.8.2-001" "REQ-23401-4.3.8.2-002"]
def sgwServing (tai : Nat) (needNrDc : Bool) (cands : List SgwCandidate) : List SgwCandidate :=
  (cands.filter fun c => c.areas.contains tai && (!needNrDc || c.nrDc)).mergeSort
    fun a b => decide (b.areas.length ≤ a.areas.length)

/-- A subscriber needing both protocols gets a Serving GW supporting both, told which to use;
a GTP only Serving GW may be used where PMIP is not needed. -/
@[req "REQ-23401-4.3.8.2-003" "REQ-23401-4.3.8.2-004"]
def sgwFitsProtocols (needGtp needPmip : Bool) (c : SgwCandidate) : Bool × Option String :=
  ((!needGtp || c.gtp) && (!needPmip || c.pmip),
    if c.gtp && c.pmip then some (if needPmip then "PMIP" else "GTP") else none)

@[req "REQ-23401-4.3.8.2-005" "REQ-23401-4.3.8.2-006"]
def gtpOnlyLocalBreakout (visitedPgwGtp : Bool) : String :=
  if visitedPgwGtp then "use visited PDN GW" else "no visited PDN GW"

/-- A combined Serving and PDN GW is preferred, and for SIPTO at the local network the L-GW and
Serving GW are collocated. -/
@[req "REQ-23401-4.3.8.2-007" "REQ-23401-4.3.8.2-008"]
def preferCombinedSgw (cands : List SgwCandidate) : Option SgwCandidate :=
  (cands.find? (·.combinedPgw)).orElse fun _ => cands.head?

/-- DNS resolves to Serving GWs serving the location, maybe with their capabilities, and from
the DCN of the UE. -/
@[req "REQ-23401-4.3.8.2-009" "REQ-23401-4.3.8.2-010" "REQ-23401-4.3.8.2-011"
  "REQ-23401-4.3.8.2-012"]
def sgwOfDcn (dns : Nat → List (Nat × Nat)) (tai dcn : Nat) : List Nat :=
  ((dns tai).filter fun p => p.2 == dcn).map (·.1)

/-! ## MME, SGSN and PCRF selection (clauses 4.3.8.3 to 4.3.8.5) -/

/-- A candidate MME: areas, DCN, CIoT optimisations and weight. -/
structure MmeCandidate where
  id : Nat
  areas : List Nat
  dcn : Option Nat
  ciot : List String
  iab : Bool
  plmn : Nat
  deriving DecidableEq, Repr

/-- The target MME serves the UE location, preferring a wide area, stays in the same DCN and may
be found by DNS. -/
@[req "REQ-23401-4.3.8.3-001" "REQ-23401-4.3.8.3-002" "REQ-23401-4.3.8.3-003"]
def targetMmes (tai : Nat) (dcn : Option Nat) (cands : List MmeCandidate) : List MmeCandidate :=
  (cands.filter fun c => c.areas.contains tai && (dcn.isNone || c.dcn == dcn)).mergeSort
    fun a b => decide (b.areas.length ≤ a.areas.length)

theorem targetMmes_same_dcn (t d : Nat) (l : List MmeCandidate) :
    ∀ c ∈ targetMmes t (some d) l, c.dcn = some d := by
  intro c h
  have h' := (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp h)).2
  simp at h'
  exact h'.2

/-- Targets supporting all the CIoT optimisations of the UE, else those supporting the most. -/
@[req "REQ-23401-4.3.8.3-004"]
def ciotCapable (needed : List String) (cands : List MmeCandidate) : List MmeCandidate :=
  let full := cands.filter fun c => needed.all c.ciot.contains
  if full.isEmpty then
    let score := fun (c : MmeCandidate) => (needed.filter c.ciot.contains).length
    cands.filter fun c => cands.all fun d => decide (score d ≤ score c)
  else full

/-- Native and mapped GUMMEIs can be told apart by the UE indication or by the top bit of the
MME Group ID. -/
@[req "REQ-23401-4.3.8.3-005" "REQ-23401-4.3.8.3-006" "REQ-23401-4.3.8.3-007"
  "REQ-23401-4.3.8.3-008"]
def gummeiMapped (indication : Option Bool) (mmeGroupId : Nat) : Bool :=
  indication.getD (decide (mmeGroupId < 0x8000))

#guard gummeiMapped none 0x1234
#guard !gummeiMapped none 0x9000

/-- The eNodeB balances load, considers IAB support and the PLMN of the location. -/
@[req "REQ-23401-4.3.8.3-009" "REQ-23401-4.3.8.3-010" "REQ-23401-4.3.8.3-011"]
def enbMmeCandidates (iabIndication : Bool) (plmn : Nat) (cands : List MmeCandidate) :
    List MmeCandidate :=
  cands.filter fun c => (!iabIndication || c.iab) && c.plmn == plmn

/-- Keeping a UE in its DCN across pools: by the neighbours' MMEGI or NRI, by distinct value
ranges per DCN with identical eNodeB configuration, or by the DCN-ID given by the UE. -/
@[req "REQ-23401-4.3.8.3-012" "REQ-23401-4.3.8.3-013" "REQ-23401-4.3.8.3-014"
  "REQ-23401-4.3.8.3-015"]
def dcnMmeFor (dcnId : Option Nat) (cands : List MmeCandidate) : List MmeCandidate :=
  match dcnId with
  | some d => cands.filter fun c => c.dcn == some d
  | none => cands

/-- The eNodeB takes into account Release 13 NAS support for CIoT indications, the CIoT DCN
selection and the RLOS indication. -/
@[req "REQ-23401-4.3.8.3-016" "REQ-23401-4.3.8.3-017" "REQ-23401-4.3.8.3-018"]
def rrcIndicationCandidates (ciotIndicated rlos : Bool) (release13 : List MmeCandidate)
    (all : List MmeCandidate) : List MmeCandidate :=
  if ciotIndicated || rlos then release13 else all

/-- Target SGSN selection follows the same rules as for the MME. -/
@[req "REQ-23401-4.3.8.4-001" "REQ-23401-4.3.8.4-002" "REQ-23401-4.3.8.4-003"]
def targetSgsns := targetMmes

/-- PDN GW and AF may be served by PCRFs of the HPLMN and, with local breakout, the VPLMN. -/
@[req "REQ-23401-4.3.8.5-001"]
def pcrfPlmns (localBreakout : Bool) (home visited : Nat) : List Nat :=
  if localBreakout then [home, visited] else [home]

/-! ## Pools and sharing (clauses 4.3.10 and 4.3.11) -/

/-- An eNodeB connected to several MMEs picks one for a UE, and an attached UE stays with its
MME while in the coverage of its pool area. -/
@[req "REQ-23401-4.3.10-001" "REQ-23401-4.3.10-002" "REQ-23401-4.3.10-003"]
def keepMme (current : Nat) (poolMembers : List Nat) (select : Option Nat) : Option Nat :=
  if poolMembers.contains current then some current else select

theorem stays_in_pool (c : Nat) (p : List Nat) (s : Option Nat) (h : p.contains c = true) :
    keepMme c p s = some c := by
  unfold keepMme
  rw [h]
  rfl

/-- E-UTRAN sharing is transparent to users: operators may share equipment and radio resources,
may keep dedicated networks, and UEs support only the "Supporting UE" functions of TS 23.251. -/
structure SharedRan where
  operators : List Nat
  sharedRadioResources : Bool
  dedicatedRans : List String
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.11-001" "REQ-23401-4.3.11-002" "REQ-23401-4.3.11-003" "REQ-23401-4.3.11-004"]
def visibleToUe (ran : SharedRan) (selected : Nat) : Bool := ran.operators.contains selected

end FiveGLean.TS23401
