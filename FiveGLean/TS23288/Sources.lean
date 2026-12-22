/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.DataCollection
import FiveGLean.TS23288.Exposure

/-!
# TS 23.288 clauses 6.2.8 to 6.2.14: other data sources

Data from UE applications through an AF, locations from LCS, roaming data, ratings of
untrusted AFs and management data analytics.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Data from UE applications (clause 6.2.8) -/

/-- The NWDAF may collect data from the UE application through an AF. -/
@[req "REQ-23288-6.2.8.1-001" "REQ-23288-6.2.8.1-002"]
def ueDataPath : List Nf := [.nwdaf, .af]

/-- The kind of identifier that designates a UE towards an AF. -/
inductive UeIdKind where
  | supi
  | internalGroup
  | gpsi
  | externalGroup
  deriving DecidableEq, Repr

/-- A trusted AF is addressed with SUPIs or internal group IDs, an untrusted one with GPSIs or
external group IDs. -/
@[req "REQ-23288-6.2.8.1-003" "REQ-23288-6.2.8.1-004" "REQ-23288-6.2.8.1-005"
  "REQ-23288-6.2.8.1-006"]
def afIdKinds (trusted : Bool) : List UeIdKind :=
  if trusted then [.supi, .internalGroup] else [.gpsi, .externalGroup]

/-- Operator-internal identifiers never reach an untrusted AF. -/
theorem afIdKinds_untrusted :
    UeIdKind.supi ∉ afIdKinds false ∧ UeIdKind.internalGroup ∉ afIdKinds false := by
  decide

/-- Collection may start before the consumer's subscription; for "any UE" the NWDAF asks the AF
about any UE or a list of UEs found at AMF and SMF. -/
@[req "REQ-23288-6.2.8.2.3-001" "REQ-23288-6.2.8.2.3-002"]
def ueCollectionTarget (consumer : Target) (listFromAmfSmf : Option (List String)) : Target :=
  afTargets consumer listFromAmfSmf

/-- What an AF registers in the NRF: whether it correlates UE data itself and, when trusted,
its (S-NSSAI, DNN) combinations. -/
structure AfProfile where
  trusted : Bool
  mapsItself : Bool
  slices : List (String × String) := []
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2.8.2.4.1-001" "REQ-23288-6.2.8.2.4.1-002"]
def afRegistration (trusted mapsItself : Bool) (slices : List (String × String)) : AfProfile :=
  { trusted := trusted, mapsItself := mapsItself, slices := if trusted then slices else [] }

/-- Without NAT, the NWDAF may collect the address mapping before asking the AF. -/
@[req "REQ-23288-6.2.8.2.4.1-003"]
def collectsMappingFirst (nat : Bool) : Bool := !nat

/-- A (S-NSSAI, DNN) combination used to reach the AF corresponds to a single PDU session of
a UE. -/
@[req "REQ-23288-6.2.8.2.4.1-004"]
def oneSessionPerSlice (sessions : List (String × String × String)) : Bool :=
  sessions.all fun s =>
    (sessions.filter fun t => t.1 == s.1 && t.2.1 == s.2.1 && t.2.2 == s.2.2).length == 1

/-- Correlation entries between UE IP address and UE identifier (SUPI in a trusted domain,
GPSI in an untrusted one). -/
abbrev Correlation := List (String × String)

def Correlation.release (c : Correlation) (ip : String) : Correlation := c.filter (·.1 != ip)

/-- When the user plane session is released, the AF removes the correlation, with a SUPI in
a trusted domain and with a GPSI in an untrusted one. -/
@[req "REQ-23288-6.2.8.2.4.2-001"]
def Correlation.releaseTrusted (c : Correlation) (ip : String) : Correlation := c.release ip

@[req "REQ-23288-6.2.8.2.4.3-001"]
def Correlation.releaseUntrusted (c : Correlation) (ip : String) : Correlation := c.release ip

/-- The NWDAF removes its own correlation likewise. -/
@[req "REQ-23288-6.2.8.2.4.4-001"]
def Correlation.releaseAtNwdaf (c : Correlation) (ip : String) : Correlation := c.release ip

theorem Correlation.release_removes (c : Correlation) (ip : String) :
    ∀ e ∈ c.release ip, e.1 ≠ ip := by
  intro e he
  simpa [Correlation.release] using (List.mem_filter.mp he).2

/-- Behind a NAT, the NEF may add the DNN and S-NSSAI of the AF and the IP domain. -/
structure NatInfo where
  dnn : Option String := none
  snssai : Option String := none
  ipDomain : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2.8.2.4.5-001"]
def nefNatInfo (afSlice : Option (String × String)) (ipDomain : Option String) : NatInfo :=
  { snssai := afSlice.map (·.1), dnn := afSlice.map (·.2), ipDomain := ipDomain }

/-! ## Input data from the other PLMN (clauses 6.2.10 and 6.2.11) -/

/-- The input data the providing PLMN allows the other PLMN to receive. -/
structure RoamingPolicy where
  authorised : Bool
  permitted : List String
  deriving DecidableEq, Repr

/-- A RE-NWDAF may subscribe to input data of outbound (H) or inbound (V) roaming users,
optionally naming the AMFs and, for local breakout, the SMFs obtained from UDM. -/
@[req "REQ-23288-6.2.10-001" "REQ-23288-6.2.10-002" "REQ-23288-6.2.11-001"]
def roamingDataRequest (items amfs smfs : List String) (localBreakout : Bool) :
    List String × List String :=
  (items, amfs ++ (if localBreakout then smfs else []))

/-- The provider checks its policy (and in the HPLMN, user consent) and may restrict what it
exposes, keeping it for auditing. -/
@[req "REQ-23288-6.2.10-003" "REQ-23288-6.2.10-005" "REQ-23288-6.2.11-002"
  "REQ-23288-6.2.11-004"]
def roamingDataExposure (p : RoamingPolicy) (consent : Bool) (items : List String) :
    Option (List String) :=
  if p.authorised && consent then some (items.filter p.permitted.contains) else none

theorem roamingDataExposure_permitted {p c items out}
    (h : roamingDataExposure p c items = some out) : ∀ i ∈ out, i ∈ p.permitted := by
  unfold roamingDataExposure at h
  split at h
  · cases h
    intro i hi
    exact List.contains_iff_mem.mp (List.mem_filter.mp hi).2
  · cases h

/-- New data collection may be started for what is missing, with the usual procedures. -/
@[req "REQ-23288-6.2.10-004" "REQ-23288-6.2.11-003"]
def missingToCollect (collected wanted : List String) : List String :=
  wanted.filter fun w => !collected.contains w

/-! ## Locations from LCS (clause 6.2.12) -/

/-- A precision of location information: finer than cell level needs LCS. -/
inductive Granularity where
  | trackingArea
  | cell
  | finerThanCell
  deriving DecidableEq, Repr

/-- The NWDAF may query LCS instead of the AMF according to the analytics and the granularity
asked, and then uses the Ngmlc service. -/
@[req "REQ-23288-6.2.12.1-001" "REQ-23288-6.2.12.1-002" "REQ-23288-6.2.12.1-003"
  "REQ-23288-6.2.12.1-004"]
def locationSource (a : AnalyticsId) (g : Granularity) : Nf :=
  if g == .finerThanCell &&
      [AnalyticsId.ueMobility, .qosSustainability, .relativeProximity,
        .movementBehaviour].contains a
  then .gmlc else .amf

@[req "REQ-23288-6.2.12.1-005"]
def defaultGranularity : Granularity := .cell

/-- The NWDAF asks the GMLC for the location of a UE or a group of UEs. -/
@[req "REQ-23288-6.2.12.2-001" "REQ-23288-6.2.12.2-002"]
def locationRequest (t : Target) : Option (List String) :=
  match t with
  | .ues us => some us
  | .groups gs => some gs
  | _ => none

/-! ## Rating of untrusted AF data sources (clause 6.2.13) -/

/-- The rating of an untrusted AF, decreased when accuracy checks fail. -/
structure AfRating where
  af : String
  rating : Nat
  deriving DecidableEq, Repr

/-- When using an untrusted AF, the NWDAF considers its rating; low accuracy of predictions
against ground truth triggers the rating. -/
@[req "REQ-23288-6.2.13.1-001" "REQ-23288-6.2.13.1-002"]
def rate (lowAccuracy : Bool) (r : AfRating) : AfRating :=
  if lowAccuracy then { r with rating := r.rating - 1 } else r

theorem rate_not_higher (b r) : (rate b r).rating ≤ r.rating := by
  cases b <;> simp [rate]

/-- The rating enters the selection of sources and the confidence of the output. -/
@[req "REQ-23288-6.2.13.1-003" "REQ-23288-6.2.13.2-003"]
def confidenceWithRatings (base : Nat) (ratings : List AfRating) : Nat :=
  ratings.foldl (fun c r => min c r.rating) base

theorem confidenceWithRatings_le (base ratings) : confidenceWithRatings base ratings ≤ base := by
  unfold confidenceWithRatings
  induction ratings generalizing base with
  | nil => exact Nat.le_refl _
  | cons r t ih =>
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

/-- The AnLF sends the MTLF the accuracy threshold that triggers monitoring, stores the ratings
in UDSF when there is one, and the MTLF may use them when retraining. -/
@[req "REQ-23288-6.2.13.2-001" "REQ-23288-6.2.13.2-002" "REQ-23288-6.2.13.2-004"]
def ratingStore (udsf : Bool) (ratings : List AfRating) : List AfRating :=
  if udsf then ratings else []

/-! ## Analytics from MDAF (clause 6.2.14) -/

/-- The capabilities of an MDA MnS producer, as given by the MnS discovery service. -/
structure MdaCapability where
  analyticScope : List String
  deriving DecidableEq, Repr

/-- The discovered information may cover all or part of the producer's capabilities; the scope
may name an area, a slice or an NF type. -/
@[req "REQ-23288-6.2.14.2-001" "REQ-23288-6.2.14.2-002"]
def mdaProducers (all : List MdaCapability) (scope : String) : List MdaCapability :=
  all.filter fun c => c.analyticScope.contains scope

end FiveGLean.TS23288
