/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Architecture

/-!
# TS 23.288 clauses 5.2 and 5.5: discovery and selection

NF profiles registered in the NRF, the discovery queries of analytics consumers, of
federated learning servers and of VFL, and the selection rules applied to the candidates.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-- Federated learning capability of an MTLF. -/
inductive FlRole where
  | server
  | client
  deriving DecidableEq, Repr

/-- The ML Model Filter Information of a trained model. -/
structure ModelFilter where
  snssais : List String := []
  areas : List String := []
  dnns : List String := []
  applications : List String := []
  deriving DecidableEq, Repr

/-- What an NWDAF registers in the NRF. -/
structure NwdafProfile where
  id : String
  anlf : Bool := false
  mtlf : Bool := false
  analytics : List AnalyticsId := []
  services : List String := []
  servingTais : List String := []
  taiWeights : List (String × Nat) := []
  accuracyChecking : Bool := false
  modelAccuracyChecking : Bool := false
  vendorId : String := ""
  /-- Vendors whose AnLF can use the models of this MTLF. -/
  interoperableVendors : List String := []
  nfSetIds : List String := []
  nfTypes : List Nf := []
  dataExposure : Bool := false
  modelAnalytics : List AnalyticsId := []
  modelFilter : ModelFilter := {}
  flRole : Option FlRole := none
  flTimeInterval : Option (Int × Int) := none
  vflAnalytics : List AnalyticsId := []
  vflInteroperability : List (AnalyticsId × String) := []
  vflFeatureIds : List String := []
  lmfPositioningTraining : Bool := false
  deriving Repr

/-- A discovery query: every given criterion must be met. -/
structure NwdafQuery where
  analytics : List AnalyticsId := []
  services : List String := []
  tai : Option String := none
  accuracyChecking : Bool := false
  modelAccuracyChecking : Bool := false
  usableByVendor : Option String := none
  nfSetId : Option String := none
  nfType : Option Nf := none
  dataExposure : Bool := false
  snssai : Option String := none
  area : Option String := none
  flRole : Option FlRole := none
  flTimePeriod : Option (Int × Int) := none
  vflAnalytics : Option AnalyticsId := none
  vflInteroperability : Option String := none
  featureId : Option String := none
  lmfPositioning : Bool := false

/-- A criterion that is not given is met. -/
def optionMet {α} (o : Option α) (p : α → Bool) : Bool := o.elim true p

/-- Whether a profile meets a query. -/
@[req "REQ-23288-5.2-001" "REQ-23288-5.2-005" "REQ-23288-5.2-007" "REQ-23288-5.2-016"]
def NwdafQuery.matches (q : NwdafQuery) (p : NwdafProfile) : Bool :=
  q.analytics.all p.analytics.contains && q.services.all p.services.contains &&
    optionMet q.tai p.servingTais.contains && (!q.accuracyChecking || p.accuracyChecking) &&
    (!q.modelAccuracyChecking || p.modelAccuracyChecking) &&
    optionMet q.usableByVendor p.interoperableVendors.contains &&
    optionMet q.nfSetId p.nfSetIds.contains && optionMet q.nfType p.nfTypes.contains &&
    (!q.dataExposure || p.dataExposure) && optionMet q.snssai p.modelFilter.snssais.contains &&
    optionMet q.area p.modelFilter.areas.contains &&
    optionMet q.flRole (fun r => p.flRole == some r) &&
    optionMet q.flTimePeriod
      (fun t => p.flTimeInterval.elim false fun i => i.1 ≤ t.1 && t.2 ≤ i.2) &&
    optionMet q.vflAnalytics p.vflAnalytics.contains &&
    optionMet q.vflInteroperability (fun v => p.vflInteroperability.any (·.2 == v)) &&
    optionMet q.featureId p.vflFeatureIds.contains &&
    (!q.lmfPositioning || p.lmfPositioningTraining)

/-- The NRF returns the profiles that meet the query. -/
@[req "REQ-23288-5.1-007" "REQ-23288-5.1-008"]
def discover (profiles : List NwdafProfile) (q : NwdafQuery) : List NwdafProfile :=
  profiles.filter q.matches

/-- Every discovered NWDAF supports every requested analytics. -/
theorem discover_analytics {ps q p} (h : p ∈ discover ps q) :
    ∀ a ∈ q.analytics, a ∈ p.analytics := by
  have := (List.mem_filter.mp h).2
  simp only [NwdafQuery.matches, Bool.and_eq_true] at this
  intro a ha
  have h1 := this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 a ha)

/-- An MTLF that uses another vendor's models is discovered only among vendors that the
model provider lists as interoperable. -/
@[req "REQ-23288-5.2-006"]
def anlfQueryForModel (mtlf : NwdafProfile) (anlfs : List NwdafProfile) : List NwdafProfile :=
  anlfs.filter fun a => a.anlf && mtlf.interoperableVendors.contains a.vendorId

/-- The candidate with the largest serving area, used when no Area of Interest can be given. -/
@[req "REQ-23288-5.2-002" "REQ-23288-5.2-003"]
def largestServingArea : List NwdafProfile → Option NwdafProfile
  | [] => none
  | p :: ps =>
    match largestServingArea ps with
    | none => some p
    | some q => if p.servingTais.length < q.servingTais.length then some q else some p

theorem largestServingArea_max {ps p} (h : largestServingArea ps = some p) :
    ∀ q ∈ ps, q.servingTais.length ≤ p.servingTais.length := by
  induction ps generalizing p with
  | nil => simp [largestServingArea] at h
  | cons a t ih =>
    unfold largestServingArea at h
    cases hb : largestServingArea t with
    | none =>
      cases t with
      | nil => simp_all
      | cons c u =>
        simp only [largestServingArea] at hb
        split at hb <;> (try split at hb) <;> cases hb
    | some b =>
      simp only [hb] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · split at h <;> cases h <;> omega
      · have := ih hb q hq
        split at h <;> cases h <;> omega

/-- The weight an instance gives to a TAI. -/
def NwdafProfile.weight (p : NwdafProfile) (tai : String) : Nat :=
  (p.taiWeights.find? (·.1 == tai)).elim 0 (·.2)

/-- Among candidates that indicate weights for TAIs, the consumer may take the heaviest one. -/
@[req "REQ-23288-5.2-004"]
def selectByWeight (tai : String) : List NwdafProfile → Option NwdafProfile
  | [] => none
  | p :: ps =>
    match selectByWeight tai ps with
    | none => some p
    | some q => if p.weight tai < q.weight tai then some q else some p

/-- A consumer asks UDM which NWDAF is already serving a UE. -/
@[req "REQ-23288-5.2-008"]
def udmServingNwdaf (regs : List (String × String)) (supi : String) : Option String :=
  (regs.find? (·.1 == supi)).map (·.2)

/-- Query for NWDAFs that provide data collection exposure. -/
@[req "REQ-23288-5.2-009"]
def dataExposureQuery (types : Option Nf) (set : Option String) (tai : Option String) :
    NwdafQuery :=
  { services := ["Nnwdaf_DataManagement"], dataExposure := true, nfType := types, nfSetId := set,
    tai := tai }

/-- What an MTLF registers: the analytics for which a trained model exists, or nothing at
all while no model is trained. -/
@[req "REQ-23288-5.2-010" "REQ-23288-5.2-011" "REQ-23288-5.2-012"]
def mtlfRegistration (p : NwdafProfile) (trained : List AnalyticsId) : Option NwdafProfile :=
  if trained.isEmpty then none
  else some { p with modelAnalytics := trained, analytics := p.analytics ++ trained }

/-- Only the S-NSSAIs and Areas of Interest of the filter information are registered. -/
@[req "REQ-23288-5.2-013"]
def registrableFilter (f : ModelFilter) : ModelFilter := { snssais := f.snssais, areas := f.areas }

theorem registrableFilter_no_dnn (f) : (registrableFilter f).dnns = [] := rfl

/-- The query for an NWDAF containing an MTLF. -/
@[req "REQ-23288-5.2-014"]
def mtlfQuery (a : List AnalyticsId) (snssai area : Option String) (vendor : Option String) :
    NwdafQuery :=
  { analytics := a, snssai := snssai, area := area, usableByVendor := vendor }

/-- An LMF's query carries the LMF-based AI/ML Positioning indication. -/
@[req "REQ-23288-5.2-015"]
def lmfQuery (q : NwdafQuery) : NwdafQuery := { q with lmfPositioning := true }

theorem lmfQuery_requires_training {ps q p} (h : p ∈ discover ps (lmfQuery q)) :
    p.lmfPositioningTraining = true := by
  have := (List.mem_filter.mp h).2
  simp only [NwdafQuery.matches, lmfQuery, Bool.and_eq_true] at this
  simpa using this.2

/-- An MTLF supporting federated learning registers its FL capability type. -/
@[req "REQ-23288-5.2-017" "REQ-23288-5.2-018"]
def flProfileWellFormed (p : NwdafProfile) (supportsFl : Option FlRole) : Bool :=
  supportsFl.all fun r => p.mtlf && p.flRole == some r

/-- The query for FL servers and for FL clients. -/
@[req "REQ-23288-5.2-019" "REQ-23288-5.2-020"]
def flQuery (role : FlRole) (period : Option (Int × Int)) (a : List AnalyticsId)
    (set : Option String) (types : Option Nf) : NwdafQuery :=
  { flRole := some role, flTimePeriod := period, analytics := a, nfSetId := set, nfType := types }

/-- A PCF learns the NWDAFs used by AMF, SMF and UPF for a UE from their signalling. -/
@[req "REQ-23288-5.2-021"]
def pcfKnownNwdafs (amf smf upf : List String) : List String := (amf ++ smf ++ upf).eraseDups

/-- An NWDAF supporting VFL registers its VFL information per analytics; a client also
registers its interoperability indicators. -/
@[req "REQ-23288-5.2-022" "REQ-23288-5.2-023"]
def vflProfileWellFormed (p : NwdafProfile) (client : Bool) : Bool :=
  !p.vflAnalytics.isEmpty &&
    (!client || p.vflAnalytics.all fun a => p.vflInteroperability.any (·.1 == a))

/-- The query for VFL participants. -/
@[req "REQ-23288-5.2-024" "REQ-23288-5.2-025"]
def vflQuery (a : AnalyticsId) (interop : Option String) (set : Option String)
    (feature : Option String) : NwdafQuery :=
  { vflAnalytics := some a, vflInteroperability := interop, nfSetId := set, featureId := feature }

/-! ## AF discovery and selection for VFL (clause 5.5) -/

/-- What an AF that can take part in VFL provides. -/
structure AfVflProfile where
  id : String
  trusted : Bool := true
  client : Bool := true
  server : Bool := false
  interval : Option (Int × Int) := none
  interoperability : List (AnalyticsId × String) := []
  featureIds : List String := []
  deriving Repr

/-- The AF selection factors. -/
@[req "REQ-23288-5.5-001" "REQ-23288-5.5-002" "REQ-23288-5.5-003" "REQ-23288-5.5-004"]
def AfVflProfile.suits (af : AfVflProfile) (a : AnalyticsId) (indicator : String)
    (at_ : Int) : Bool :=
  af.client && af.interval.all (fun i => i.1 ≤ at_ && at_ ≤ i.2) &&
    af.interoperability.contains (a, indicator)

/-- Selection among trusted and untrusted AFs applies the same factors. -/
@[req "REQ-23288-5.5-005" "REQ-23288-5.5-006"]
def selectAfs (afs : List AfVflProfile) (a : AnalyticsId) (indicator : String) (at_ : Int)
    (features : List String) : List AfVflProfile :=
  afs.filter fun af => af.suits a indicator at_ && features.all af.featureIds.contains

theorem selectAfs_suits {afs a i t f af} (h : af ∈ selectAfs afs a i t f) :
    af.suits a i t = true := by
  have := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true] at this
  exact this.1

end FiveGLean.TS23288
