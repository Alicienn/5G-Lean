/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Features

/-!
# TS 23.501: mobility restrictions, RFSP, slice based steering and event
reporting (clauses 5.3.4 and 5.3.5)

Forbidden areas, service area restrictions, RAT restrictions, the RFSP index
in use, Target NSSAI redirection, NSAG based reselection, areas of interest and
the use of mobility analytics.
-/

namespace FiveGLean.TS23501.Mobility

open FiveGLean.Spec
open FiveGLean.TS23003.Slicing (Snssai)
open FiveGLean.TS23501.Slicing (Tai Access NetworkId)

/-! ## Clause 5.3.4.1: mobility restrictions -/

/-- What the UE knows about the areas of its PLMN. -/
inductive ServiceArea where
  /-- No Service Area Restriction, or an unlimited Allowed Area. -/
  | unlimited
  | allowed (tas : List Tai)
  | nonAllowed (tas : List Tai)
  deriving DecidableEq, Repr

/-- The network sends either an Allowed Area or a Non-Allowed Area, never both:
the type has one alternative at a time. -/
@[req "REQ-23501-5.3.4.1.2-002" "REQ-23501-5.3.4.1.2-003" "REQ-23501-5.3.4.1.2-004"]
def ServiceArea.permits : ServiceArea → Tai → Bool
  | .unlimited, _ => true
  | .allowed l, t => l.contains t
  | .nonAllowed l, t => !l.contains t

/-- A Service Area Restriction lists whole Tracking Areas, typically at most
sixteen per list. -/
@[req "REQ-23501-5.3.4.1.2-001"]
def ServiceArea.withinListLimit (limit : Nat) : ServiceArea → Bool
  | .unlimited => true
  | .allowed l => decide (l.length ≤ limit)
  | .nonAllowed l => decide (l.length ≤ limit)

/-- Forbidden Areas are per access; they are not used for untrusted or trusted
non-3GPP access. -/
@[req "REQ-23501-5.3.4.1.1-005"]
def forbiddenApplies (a : Access) (forbidden : List Tai) (t : Tai) : Bool :=
  a == .threeGpp && forbidden.contains t

/-- The Disaster Condition restricts service to its area; the rest of the PLMN
is forbidden. A UE may request the service even from a Forbidden Area of an
allowed PLMN. -/
@[req "REQ-23501-5.3.4.1.1-002" "REQ-23501-5.3.4.1.1-003"]
def disasterForbidden (disasterArea : List Tai) (t : Tai) : Bool := !disasterArea.contains t

/-- How an area is to be treated, forbidden areas taking precedence over
service area restrictions. -/
inductive AreaStatus where
  | forbidden
  | nonAllowed
  | allowed
  deriving DecidableEq, Repr

/-- Mobility Restrictions, hence Service Area Restrictions, do not apply to untrusted
or trusted non-3GPP access (wireline access is not an `Access` of this model). -/
@[req "REQ-23501-5.3.4.1.1-006" "REQ-23501-5.3.4.1.1-014" "REQ-23501-5.3.4.1.1-015"]
def areaStatus (forbidden : List Tai) (sa : ServiceArea) (a : Access) (t : Tai) : AreaStatus :=
  if forbiddenApplies a forbidden t then .forbidden
  else if a != .threeGpp || sa.permits t then .allowed else .nonAllowed

/-- No non-3GPP access is ever in a Non-Allowed or Forbidden Area. -/
theorem areaStatus_non3Gpp (f sa t) : areaStatus f sa .non3Gpp t = .allowed := rfl

/-- A forbidden TA is forbidden whatever the Service Area Restriction says. -/
theorem forbidden_wins (f sa t) (h : f.contains t = true) :
    areaStatus f sa .threeGpp t = .forbidden := by
  simp [areaStatus, forbiddenApplies, show t ∈ f by simpa using h]

/-- Priority subscriptions of a UE. -/
structure UePriority where
  emergency : Bool := false
  mps : Bool := false
  mcx : Bool := false
  deriving DecidableEq, Repr

/-- Emergency services override mobility restrictions. -/
@[req "REQ-23501-5.3.4.1.1-001"]
def restrictionsApply (p : UePriority) : Bool := !p.emergency

/-- What a UE in a Non-Allowed Area does on paging or on a NAS Notification. -/
structure PagingResponse where
  serviceRequest : Bool
  userPlaneRequested : Bool
  deriving DecidableEq, Repr

/-- It answers with a Service Request but asks for no user plane, except for
emergency services or with MPS (or, for 3GPP access, MCX) subscription. -/
@[req "REQ-23501-5.3.4.1.1-009" "REQ-23501-5.3.4.1.1-010"]
def respondInNonAllowed (forAccess : Access) (p : UePriority) : PagingResponse :=
  { serviceRequest := true
    userPlaneRequested := p.mps || (forAccess == .threeGpp && (p.emergency || p.mcx)) }

/-- A UE in a Non-Allowed Area may set up an MA PDU session over non-3GPP, but
no 3GPP user plane for it; entering the area triggers no cell reselection, PLMN
or domain selection. -/
@[req "REQ-23501-5.3.4.1.1-007" "REQ-23501-5.3.4.1.1-008"]
def maPduUserPlane (inNonAllowed : Bool) : Access → Bool
  | .threeGpp => !inNonAllowed
  | .non3Gpp => true

/-- Radio Access Technology restrictions of a subscriber, as primary or
secondary access. -/
@[req "REQ-23501-5.3.4.1.1-016"]
inductive RatRestriction where
  | nrPrimary | nrSecondary | nrUnlicensedPrimary | nrUnlicensedSecondary
  | nrLeoPrimary | nrMeoPrimary | nrGeoPrimary | nrOtherSatPrimary
  | redCapPrimary | eRedCapPrimary
  | eutraPrimary | eutraSecondary | eutraUnlicensedSecondary
  | nbIotPrimary | lteMPrimary
  | wbEutranLeo | wbEutranMeo | wbEutranGeo | wbEutranOtherSat
  | lteMLeo | lteMMeo | lteMGeo | lteMOtherSat
  deriving DecidableEq, Repr

/-- NR restrictions. -/
@[req "REQ-23501-5.3.4.1.1-017" "REQ-23501-5.3.4.1.1-018" "REQ-23501-5.3.4.1.1-019"
  "REQ-23501-5.3.4.1.1-020"]
def nrRestrictions : List RatRestriction :=
  [.nrPrimary, .nrSecondary, .nrUnlicensedPrimary, .nrUnlicensedSecondary]

/-- Satellite NR restrictions. -/
@[req "REQ-23501-5.3.4.1.1-021" "REQ-23501-5.3.4.1.1-022" "REQ-23501-5.3.4.1.1-023"
  "REQ-23501-5.3.4.1.1-024"]
def nrSatelliteRestrictions : List RatRestriction :=
  [.nrLeoPrimary, .nrMeoPrimary, .nrGeoPrimary, .nrOtherSatPrimary]

/-- RedCap and E-UTRA restrictions. -/
@[req "REQ-23501-5.3.4.1.1-025" "REQ-23501-5.3.4.1.1-026" "REQ-23501-5.3.4.1.1-027"
  "REQ-23501-5.3.4.1.1-028"]
def redCapAndEutraRestrictions : List RatRestriction :=
  [.redCapPrimary, .eRedCapPrimary, .eutraPrimary, .eutraSecondary]

/-- Unlicensed E-UTRA and IoT restrictions. -/
@[req "REQ-23501-5.3.4.1.1-029" "REQ-23501-5.3.4.1.1-030" "REQ-23501-5.3.4.1.1-031"]
def iotRestrictions : List RatRestriction :=
  [.eutraUnlicensedSecondary, .nbIotPrimary, .lteMPrimary]

/-- WB-E-UTRAN satellite restrictions. -/
@[req "REQ-23501-5.3.4.1.1-032" "REQ-23501-5.3.4.1.1-033" "REQ-23501-5.3.4.1.1-034"
  "REQ-23501-5.3.4.1.1-035"]
def wbEutranSatelliteRestrictions : List RatRestriction :=
  [.wbEutranLeo, .wbEutranMeo, .wbEutranGeo, .wbEutranOtherSat]

/-- LTE-M satellite restrictions. -/
@[req "REQ-23501-5.3.4.1.1-036" "REQ-23501-5.3.4.1.1-037" "REQ-23501-5.3.4.1.1-038"
  "REQ-23501-5.3.4.1.1-039"]
def lteMSatelliteRestrictions : List RatRestriction :=
  [.lteMLeo, .lteMMeo, .lteMGeo, .lteMOtherSat]

/-- Whether a RAT, used as primary or secondary access, is allowed. -/
@[req "REQ-23501-5.3.4.1.1-041"]
def ratAllowed (restricted : List RatRestriction) (rat : RatRestriction) : Bool :=
  !restricted.contains rat

/-- Primary RAT restrictions are enforced through Tracking Areas: every TA uses
one RAT, and the subscriber is refused in TAs of restricted RATs. -/
@[req "REQ-23501-5.3.4.1.1-040"]
def admittedTa (ratOfTa : Tai → RatRestriction) (restricted : List RatRestriction)
    (t : Tai) : Bool :=
  ratAllowed restricted (ratOfTa t)

/-- The RAN considers the per-PLMN RAT restriction when choosing a target at
handover or redirection. -/
@[req "REQ-23501-5.3.4.1.1-004"]
def targetCandidates (restricted : NetworkId → List RatRestriction)
    (cells : List (NetworkId × RatRestriction)) : List (NetworkId × RatRestriction) :=
  cells.filter fun c => ratAllowed (restricted c.1) c.2

/-- Restrictions change with subscription, location and local policy; the PCF
may adjust the Service Area Restrictions, and updates go with registration or
UE Configuration Update. -/
@[req "REQ-23501-5.3.4.1.1-011" "REQ-23501-5.3.4.1.1-012" "REQ-23501-5.3.4.1.1-013"]
def effectiveServiceArea (subscribed : ServiceArea) (pcf : Option ServiceArea) : ServiceArea :=
  pcf.getD subscribed

/-- A Registration Area of a UE lies entirely in the Allowed or entirely in the
Non-Allowed part of its restriction. -/
@[req "REQ-23501-5.3.4.1.2-005" "REQ-23501-5.3.4.1.2-006"]
def registrationAreaConsistent (sa : ServiceArea) (ra : List Tai) : Bool :=
  ra.all sa.permits || ra.all (fun t => !sa.permits t)

/-- What the AMF sends during registration: TAs that may be a subset of the
subscription or PCF list; a cap on the number of TAs is not sent. -/
@[req "REQ-23501-5.3.4.1.2-007" "REQ-23501-5.3.4.1.2-008"]
def serviceAreaForUe (sa : ServiceArea) (keep : Tai → Bool) : ServiceArea :=
  match sa with
  | .unlimited => .unlimited
  | .allowed l => .allowed (l.filter keep)
  | .nonAllowed l => .nonAllowed (l.filter keep)

/-- A subset of an Allowed Area allows nothing more than the original. -/
theorem serviceAreaForUe_allowed (l keep t)
    (h : (serviceAreaForUe (.allowed l) keep).permits t = true) : t ∈ l := by
  simp only [serviceAreaForUe, ServiceArea.permits, List.contains_iff_mem, List.mem_filter] at h
  exact h.1

/-- Extend a limited Allowed Area with TAs the UE has not visited, up to the
maximum number of Tracking Areas. -/
@[req "REQ-23501-5.3.4.1.2-015"]
def extendAllowed (maxTas : Nat) (area : List Tai) (visited : Tai) : List Tai :=
  if area.contains visited || decide (maxTas ≤ area.length) then area else visited :: area

theorem extendAllowed_le (m a v) (h : a.length ≤ m) : (extendAllowed m a v).length ≤ m := by
  unfold extendAllowed
  split
  · exact h
  · rename_i c
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at c
    simp only [List.length_cons]
    omega

/-- The PCF may widen an Allowed Area, shrink a Non-Allowed Area or raise the
maximum number of Tracking Areas, for instance from NWDAF mobility analytics. -/
@[req "REQ-23501-5.3.4.1.2-009" "REQ-23501-5.3.4.1.2-010" "REQ-23501-5.3.4.1.2-020"]
def pcfAdjust (sa : ServiceArea) (more : List Tai) : ServiceArea :=
  match sa with
  | .unlimited => .unlimited
  | .allowed l => .allowed (l ++ more)
  | .nonAllowed l => .nonAllowed (l.filter fun t => !more.contains t)

/-- The adjustment never removes a previously permitted TA. -/
theorem pcfAdjust_permits (sa more t) (h : sa.permits t = true) :
    (pcfAdjust sa more).permits t = true := by
  cases sa with
  | unlimited => rfl
  | allowed l =>
    simp only [ServiceArea.permits, pcfAdjust, List.contains_iff_mem, List.mem_append] at h ⊢
    exact Or.inl h
  | nonAllowed l =>
    simp only [ServiceArea.permits, pcfAdjust, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_filter] at h ⊢
    exact fun m => h m.1

/-- When the AMF pushes a change of restriction. -/
inductive AreaUpdateTiming where
  | immediatePaging
  | nextSignalling
  | ranMobilityRestrictionList
  deriving DecidableEq, Repr

/-- The UDM and PCF may update at any time: for a CM-CONNECTED UE the AMF tells
the RAN; for a CM-IDLE UE it pages or waits. -/
@[req "REQ-23501-5.3.4.1.2-011" "REQ-23501-5.3.4.1.2-012" "REQ-23501-5.3.4.1.2-016"
  "REQ-23501-5.3.4.1.2-019"]
def pushUpdate (cmConnected pageNow : Bool) : AreaUpdateTiming :=
  if cmConnected then .ranMobilityRestrictionList
  else if pageNow then .immediatePaging else .nextSignalling

/-- The restriction the AMF enforces: from its context, from the old AMF, or
fetched from the UDM (possibly adjusted by the PCF). -/
@[req "REQ-23501-5.3.4.1.2-013" "REQ-23501-5.3.4.1.2-014" "REQ-23501-5.3.4.1.2-018"]
def amfServiceArea (inContext fromOldAmf : Option ServiceArea) (fromUdm : ServiceArea) :
    ServiceArea :=
  (inContext.or fromOldAmf).getD fromUdm

/-- The UE replaces the stored restriction with a newly received one. -/
@[req "REQ-23501-5.3.4.1.2-017"]
def ueStoreServiceArea (stored : ServiceArea) (received : Option ServiceArea) : ServiceArea :=
  received.getD stored

/-! ## Clause 5.3.4.2: mobility pattern -/

/-- A characterisation of UE mobility the AMF may use to optimise it. -/
@[req "REQ-23501-5.3.4.2-001"]
structure MobilityPattern where
  visitedTas : List Tai
  deriving DecidableEq, Repr

/-! ## Clause 5.3.4.3: RFSP index, slices and NSAGs -/

/-- Inputs of the RFSP index in use. -/
structure RfspContext where
  subscribed : Option Nat
  pcfAuthorized : Option Nat := none
  roamingPolicy : Option Nat := none
  deriving DecidableEq, Repr

/-- The RFSP index in use: the PCF authorized one, else the visited network
policy for roamers, else the subscribed one (which the HPLMN may set from the
Subscribed S-NSSAIs). -/
@[req "REQ-23501-5.3.4.3.1-004" "REQ-23501-5.3.4.3.1-005" "REQ-23501-5.3.4.3.1-006"
  "REQ-23501-5.3.4.3.1-007"]
def rfspInUse (c : RfspContext) : Option Nat :=
  c.pcfAuthorized.or (c.roamingPolicy.or c.subscribed)

/-- The AMF may update the index in use during registration, and a target AMF
may replace a received one from its own policy and context. -/
@[req "REQ-23501-5.3.4.3.1-008" "REQ-23501-5.3.4.3.1-009"]
def rfspUpdate (received : Option Nat) (local_ : Option Nat) : Option Nat :=
  local_.or received

/-- How the RAN uses an RFSP index: cell reselection priorities in idle mode,
redirection to other frequency layers or RATs in connected mode. -/
@[req "REQ-23501-5.3.4.3.1-001" "REQ-23501-5.3.4.3.1-002" "REQ-23501-5.3.4.3.1-003"]
inductive RfspUse where
  | idleReselectionPriorities
  | connectedRedirection
  deriving DecidableEq, Repr

/-- A UE supporting NSAG may be configured with NSAGs for S-NSSAIs of its
Configured NSSAI. -/
@[req "REQ-23501-5.3.4.3.1-010"]
def nsagsForConfigured (supports : Bool) (configured : List Snssai)
    (nsags : List Slicing.Nsag) : List Slicing.Nsag :=
  Slicing.nsagForUe supports configured nsags

/-- Radio resources per data radio bearer: the RAN may serve bearers of
different slices in different bands. -/
@[req "REQ-23501-5.3.4.3.2-001" "REQ-23501-5.3.4.3.2-002"]
def bearerBands (bandOfSlice : Snssai → Nat) (bearers : List (Nat × Snssai)) :
    List (Nat × Nat) :=
  bearers.map fun (d, s) => (d, bandOfSlice s)

/-! ## Clause 5.3.4.3.3: Target NSSAI -/

/-- The sets a Target NSSAI is built from. -/
structure TargetInputs where
  requested : List Snssai
  allowed : List Snssai
  partiallyAllowed : List Snssai := []
  rejectedForRa : List Snssai := []
  rejectedPartially : List Snssai := []
  availableHere : Snssai → Bool
  /-- S-NSSAIs that could be provided in an Allowed or Partially Allowed NSSAI. -/
  allowable : Snssai → Bool

/-- A Target NSSAI is needed for dedicated bands when requested slices are not
available in the current TA. -/
@[req "REQ-23501-5.3.4.3.3-001" "REQ-23501-5.3.4.3.3-002"]
def needsTarget (t : TargetInputs) : Bool := !t.requested.all t.availableHere

/-- A candidate Target NSSAI: allowable slices among those chosen from the
Allowed, Partially Allowed and Rejected ones, with at least one rejected one.
It may drop allowed slices and add rejected ones. -/
@[req "REQ-23501-5.3.4.3.3-003" "REQ-23501-5.3.4.3.3-004" "REQ-23501-5.3.4.3.3-005"
  "REQ-23501-5.3.4.3.3-006"]
def targetNssai (t : TargetInputs) (keep : Snssai → Bool) : Option (List Snssai) :=
  let rejected := (t.rejectedForRa ++ t.rejectedPartially).filter fun s => t.allowable s && keep s
  if rejected.isEmpty then none
  else some (rejected ++ (t.allowed ++ t.partiallyAllowed).filter fun s => t.allowable s && keep s)

/-- A Target NSSAI only holds allowable S-NSSAIs. -/
theorem targetNssai_allowable (t k r) (h : targetNssai t k = some r) :
    ∀ s ∈ r, t.allowable s = true := by
  unfold targetNssai at h
  simp only at h
  split at h
  · cases h
  · cases h
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    all_goals
      have := (List.mem_filter.mp hs).2
      simp only [Bool.and_eq_true] at this
      exact this.1

/-- The policy may choose a subset of each set, or keep all of the Allowed and
Partially Allowed NSSAI with some rejected slices. -/
@[req "REQ-23501-5.3.4.3.3-007" "REQ-23501-5.3.4.3.3-008"]
def keepAllAllowed (t : TargetInputs) (preferTarget : Bool) (subset : Snssai → Bool) :
    Snssai → Bool :=
  fun s => if preferTarget then subset s else t.allowed.contains s || subset s

/-- What the AMF sends to the NG-RAN with a Target NSSAI. -/
structure RanTargetInfo where
  target : List Snssai
  rfsp : Nat
  radioCapability : Option Nat
  deriving DecidableEq, Repr

/-- The AMF adds a suitable RFSP index and the UE radio capability if it holds
it. -/
@[req "REQ-23501-5.3.4.3.3-009" "REQ-23501-5.3.4.3.3-015"]
def ranTargetInfo (rfspFor : List Snssai → Nat) (capability : Option Nat)
    (target : List Snssai) : RanTargetInfo :=
  ⟨target, rfspFor target, capability⟩

/-- NSSAA of requested slices unavailable in the current TA still proceeds, and
a Target NSSAI with RFSP may follow in a UE Configuration Update. -/
@[req "REQ-23501-5.3.4.3.3-010" "REQ-23501-5.3.4.3.3-011"]
def afterNssaaTarget (allowedNow : List Snssai) (availableHere : Snssai → Bool) :
    Option (List Snssai) :=
  if allowedNow.all availableHere then none else some allowedNow

/-- A candidate target cell. -/
structure CandidateCell where
  id : Nat
  supports : List Snssai
  deriving DecidableEq, Repr

/-- NG-RAN preference for a cell: supported Target NSSAI first, then continuity
of the slices with active sessions, then of the other allowed ones. -/
def cellScore (target active allowed : List Snssai) (c : CandidateCell) : Nat :=
  let n (l : List Snssai) := (l.filter fun s => target.contains s && c.supports.contains s).length
  let w := active.length + allowed.length + 1
  (target.filter c.supports.contains).length * w * w + n active * w + n allowed

/-- The NG-RAN picks the best matching cell, preferring one supporting the whole
Target NSSAI and keeping active PDU sessions. -/
@[req "REQ-23501-5.3.4.3.3-012" "REQ-23501-5.3.4.3.3-013" "REQ-23501-5.3.4.3.3-014"]
def selectTargetCell (target active allowed : List Snssai) (cells : List CandidateCell) :
    Option CandidateCell :=
  match cells.find? fun c => target.all c.supports.contains with
  | some c => some c
  | none =>
    Slicing.chooseByLoad (fun c => (target.length + 1) ^ 3 * (active.length + allowed.length + 1) ^ 3
      - cellScore target active allowed c) cells

/-- After redirection: inside the current RA the UE may use the slices now
supported; outside it performs a Mobility Registration Update. -/
@[req "REQ-23501-5.3.4.3.3-016" "REQ-23501-5.3.4.3.3-017"]
def afterRedirection (ra : List Tai) (newTa : Tai) : Slicing.ChangeProcedure ⊕ Unit :=
  if ra.contains newTa then .inr () else .inl .registration

/-- To force a registration when slices are rejected for the RA, the AMF keeps
the TAs supporting them out of the RA. -/
@[req "REQ-23501-5.3.4.3.3-018"]
def raExcludingRejected (supports : Tai → Snssai → Bool) (candidates : List Tai)
    (rejected : List Snssai) : List Tai :=
  candidates.filter fun t => !rejected.any (supports t)

theorem raExcludingRejected_spec (sup c rj) :
    ∀ t ∈ raExcludingRejected sup c rj, ∀ s ∈ rj, sup t s = false := by
  intro t ht s hs
  have := (List.mem_filter.mp ht).2
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  simpa using this s hs

/-! ## Clause 5.3.4.3.4: NSAG based cell reselection and random access -/

/-- NSAG information with priorities. -/
@[req "REQ-23501-5.3.4.3.4-002"]
structure PrioritisedNsag where
  nsag : Slicing.Nsag
  priority : Nat
  deriving DecidableEq, Repr

/-- Without NSAG information from the AMF the UE uses no slice based
reselection or random access. -/
@[req "REQ-23501-5.3.4.3.4-001" "REQ-23501-5.3.4.3.4-003" "REQ-23501-5.3.4.3.4-004"]
def sliceBasedAccess (info : List PrioritisedNsag) : Bool := !info.isEmpty

/-- What the NAS gives the AS: the NSAG information with the Allowed and
Partially Allowed NSSAI, or with the new Requested NSSAI when the UE intends to
register a different set. -/
@[req "REQ-23501-5.3.4.3.4-005"]
def nasToAs (info : List PrioritisedNsag) (allowed partiallyAllowed : List Snssai)
    (newRequest : Option (List Snssai)) : List PrioritisedNsag × List Snssai :=
  (info, newRequest.getD (allowed ++ partiallyAllowed))

/-- Random access resources per NSAG. -/
@[req "REQ-23501-5.3.4.3.4-006"]
def rachResources (perNsag : Nat → Nat) (nsag : PrioritisedNsag) : Nat := perNsag nsag.nsag.id

/-- The priority may account for an Alternative S-NSSAI replacing an S-NSSAI
when the alternative is not subscribed. -/
@[req "REQ-23501-5.3.4.3.4-007"]
def nsagPriority (base : Snssai → Nat) (replacedBy : Snssai → Option Snssai)
    (subscribed : Snssai → Bool) (s : Snssai) : Nat :=
  match replacedBy s with
  | some a => if subscribed a then base a else base s
  | none => base s

/-! ## Clause 5.3.4.4: UE mobility event reporting -/

/-- An Area of Interest of a mobility event subscription. -/
@[req "REQ-23501-5.3.4.4-001" "REQ-23501-5.3.4.4-002" "REQ-23501-5.3.4.4-003"]
structure AreaOfInterest where
  /-- Identifier of a predefined Presence Reporting Area. -/
  praId : Option Nat := none
  tas : List Tai := []
  timingSyncStatusChange : Bool := false
  adjustOnRa : Bool := false
  /-- Only events of these UEs (identities or internal group) are notified. -/
  ueFilter : Option (List Nat) := none
  /-- Only events of UEs with a PDU session for these DNN and S-NSSAI. -/
  sessionFilter : Option (List (String × Snssai)) := none
  deriving DecidableEq, Repr

/-- Whether an event of a UE is notified. -/
@[req "REQ-23501-5.3.4.4-004" "REQ-23501-5.3.4.4-005" "REQ-23501-5.3.4.4-006"]
def AreaOfInterest.notifies (a : AreaOfInterest) (ue : Nat)
    (sessions : List (String × Snssai)) : Bool :=
  (match a.ueFilter with | none => true | some l => l.contains ue) &&
    (match a.sessionFilter with | none => true | some l => sessions.any l.contains)

/-- Subscriptions for Any UE stay at their AMF; a new AMF need not repeat a
status the old AMF already reported. -/
@[req "REQ-23501-5.3.4.4-007" "REQ-23501-5.3.4.4-008"]
def transferOnAmfChange (anyUe reportedByOldAmf : Bool) : Bool × Bool :=
  (!anyUe, !anyUe && !reportedByOldAmf)

/-- A UE in RRC_INACTIVE may move without notification, so the AMF may start
NG-RAN location reporting or N2 Notification; it may report to the PCF. -/
@[req "REQ-23501-5.3.4.4-009" "REQ-23501-5.3.4.4-010"]
def needsRanReporting (inactivePossible cmConnected : Bool) : Bool :=
  inactivePossible && cmConnected

/-! ## Clause 5.3.5: mobility analytics -/

/-- What may trigger the AMF to ask the NWDAF for analytics. -/
@[req "REQ-23501-5.3.5-001" "REQ-23501-5.3.5-002" "REQ-23501-5.3.5-003"
  "REQ-23501-5.3.5-004"]
inductive AnalyticsTrigger where
  | eventSubscriptionByNf
  | localEvent
  | analyticsReceived
  deriving DecidableEq, Repr

/-- Whether to request analytics is operator and implementation policy, for
example on frequent re-registrations of one or more UEs. -/
@[req "REQ-23501-5.3.5-005" "REQ-23501-5.3.5-006" "REQ-23501-5.3.5-007"]
def requestAnalytics (policy : AnalyticsTrigger → Bool) (t : AnalyticsTrigger) : Bool :=
  policy t

end FiveGLean.TS23501.Mobility
