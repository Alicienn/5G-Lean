/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.Avps

/-!
# TS 29.214 clause 5.4.1: supported features of the Rx reference point

The two feature lists of the specification, their dependencies and the negotiation carried by
the `Supported-Features` AVP in the first AAR and AAA of a session.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-- A feature of Feature-List-ID 1 or 2. -/
structure Feature where
  list : Nat
  bitNumber : Nat
  name : String
  deriving DecidableEq, Repr

/-- Feature-List-ID 1 (table 5.4.1.1), in bit order. -/
def featureList1 : List String :=
  ["Rel8", "Rel9", "ProvAFsignalFlow", "SponsoredConnectivity", "Rel10", "NetLoc",
   "ExtendedFilter", "SCTimeBasedUM", "Netloc-Trusted-WLAN", "RAN-NAS-Cause",
   "GroupComService", "ResShare", "DeferredService", "DSCP", "SponsorChange", "E2EQOSMTSI",
   "NetLoc-Untrusted-WLAN", "MCPTT", "PrioritySharing", "PLMNInfo",
   "MediaComponentVersioning", "MCPTT-Preemption", "MCVideo"]

/-- Feature-List-ID 2 (table 5.4.1.2), in bit order. -/
def featureList2 : List String :=
  ["PCSCF-Restoration-Enhancement", "Extended-Max-Requested-BW-NR",
   "Extended-Min-Requested-BW-NR", "Extended-BW-E2EQOSMTSI-NR", "VBC", "CHEM", "VBCLTE",
   "FLUS", "EPSFallbackReport", "ATSSS", "QoSHint", "ReallocationOfCredit",
   "Netloc-Trusted-N3GA", "NetLoc-Wireline", "MPSforDTS", "User-Equipment-Info-Extension",
   "AuthorizationForMpsSignalling", "MPSforMessaging", "UeSatUeComm", "PcefFailureDetection",
   "CnHealthMonitor"]

/-- All features with their list and bit number. -/
def features : List Feature :=
  featureList1.zipIdx.map (fun p => ⟨1, p.2, p.1⟩) ++
    featureList2.zipIdx.map (fun p => ⟨2, p.2, p.1⟩)

theorem features_length : features.length = 44 := by decide

theorem features_names_nodup : (features.map (·.name)).Nodup := by decide +kernel

/-- A feature set: the names of the features a peer supports. -/
abbrev FeatureSet := List String

/-- The bit mask of one feature list: bit `n` set when the `n`-th feature is supported. -/
def featureMask (names : List String) (supported : FeatureSet) : Nat :=
  names.zipIdx.foldr (fun p acc => if supported.contains p.1 then acc ||| 2 ^ p.2 else acc) 0

/-- The `Supported-Features` AVP: one instance per Feature-List-ID, with the 3GPP Vendor-Id. -/
structure SupportedFeatures where
  vendorId : Nat
  listId : Nat
  featureList : Nat
  mandatory : Bool
  deriving DecidableEq, Repr

/-- The instances for a feature set, omitted when a list has no supported feature. -/
@[req "REQ-29214-5.4.1-008" "REQ-29214-5.4.1-009" "REQ-29214-5.4.1-006"]
def supportedFeaturesAvps (supported : FeatureSet) (mandatory : Bool) :
    List SupportedFeatures :=
  ([(1, featureList1), (2, featureList2)].filter
      (fun p => featureMask p.2 supported != 0)).map
    (fun p => ⟨FiveGLean.TS29212.vendor3gpp, p.1, featureMask p.2 supported, mandatory⟩)

theorem supportedFeatures_base (m : Bool) : supportedFeaturesAvps [] m = [] := by
  cases m <;> decide

theorem supportedFeatures_vendor (s : FeatureSet) (m : Bool) (a : SupportedFeatures)
    (h : a ∈ supportedFeaturesAvps s m) : a.vendorId = 10415 ∧ (a.listId = 1 ∨ a.listId = 2) := by
  simp only [supportedFeaturesAvps, List.mem_map, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at h
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := h
  rcases hp with rfl | rfl
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩

/-- The features a command may use: those both peers support. -/
@[req "REQ-29214-5.4.1-001" "REQ-29214-5.4.1-002" "REQ-29214-5.4.1-017"]
def negotiate (client server : FeatureSet) : FeatureSet :=
  client.filter (fun f => server.contains f)

theorem mem_negotiate (c s : FeatureSet) (f : String) : f ∈ negotiate c s ↔ f ∈ c ∧ f ∈ s := by
  simp [negotiate, List.mem_filter]

/-- A later command only uses AVPs of negotiated features. -/
@[req "REQ-29214-5.4.1-003" "REQ-29214-5.4.1-004"]
def usableAvp (negotiated : FeatureSet) (d : AvpDef) : Bool :=
  d.feature.isEmpty || (d.feature.splitOn " ").any (fun f => negotiated.contains f)

theorem base_avp_usable (n : FeatureSet) (d : AvpDef) (h : d.feature = "") :
    usableAvp n d = true := by
  simp [usableAvp, h]

/-- The command restricted to the usable AVPs. -/
def restrictCommand (negotiated : FeatureSet) (avps : List AvpDef) : List AvpDef :=
  avps.filter (usableAvp negotiated)

theorem restrictCommand_usable (n : FeatureSet) (avps : List AvpDef) (d : AvpDef)
    (h : d ∈ restrictCommand n avps) : d ∈ avps ∧ usableAvp n d = true :=
  List.mem_filter.1 h

/-- The AVPs introduced for a feature have the `M` bit cleared. -/
@[req "REQ-29214-5.4.1-007"]
theorem feature_avps_not_mandatory :
    ∀ d ∈ rxAvps, d.feature ≠ "" → d.mandatory = false := by
  decide +kernel

/-! ## Dependencies between features -/

/-- "It requires that ... is also supported" of the two tables. -/
def requiredFeatures : List (String × List String) :=
  [("Netloc-Trusted-WLAN", ["NetLoc"]), ("NetLoc-Untrusted-WLAN", ["NetLoc"]),
   ("SponsorChange", ["SponsoredConnectivity"]),
   ("MCPTT-Preemption", ["PrioritySharing", "MCPTT"]),
   ("Extended-Min-Requested-BW-NR", ["Rel10"]),
   ("Extended-BW-E2EQOSMTSI-NR", ["E2EQOSMTSI", "Extended-Max-Requested-BW-NR"]),
   ("Netloc-Trusted-N3GA", ["Netloc-Trusted-WLAN"]), ("NetLoc-Wireline", ["NetLoc"]),
   ("UeSatUeComm", ["NetLoc"])]

/-- Every feature of the set comes with the features it requires. -/
def closed (s : FeatureSet) : Prop :=
  ∀ p ∈ requiredFeatures, p.1 ∈ s → ∀ d ∈ p.2, d ∈ s

/-- Negotiating two consistent feature sets gives a consistent one. -/
theorem negotiate_closed (c s : FeatureSet) (hc : closed c) (hs : closed s) :
    closed (negotiate c s) := by
  intro p hp h d hd
  rw [mem_negotiate] at h ⊢
  exact ⟨hc p hp h.1 d hd, hs p hp h.2 d hd⟩

/-! ## The initial AAR and AAA -/

/-- The `M` bit of the `Supported-Features` AVPs of the AAR: cleared when the AF must also
work with a Rel-7 PCRF. -/
@[req "REQ-29214-5.4.1-011" "REQ-29214-5.4.1-012"]
def aarMandatory (worksWithRel7 : Bool) : Bool := !worksWithRel7

/-- The `Supported-Features` AVPs of the AAA: none when the AAR has none (both peers then work
as in Rel-7), else the common features with the `M` bit cleared. The `M` bit of the request
does not decide acceptance. -/
@[req "REQ-29214-5.4.1-013" "REQ-29214-5.4.1-014" "REQ-29214-5.4.1-015"
  "REQ-29214-5.4.1-016"]
def aaaFeatures (aar : Option FeatureSet) (pcrf : FeatureSet) : List SupportedFeatures :=
  match aar with
  | none => []
  | some c => supportedFeaturesAvps (negotiate c pcrf) false

theorem aaaFeatures_none (p : FeatureSet) : aaaFeatures none p = [] := rfl

theorem aaaFeatures_cleared (c : Option FeatureSet) (p : FeatureSet) (a : SupportedFeatures)
    (h : a ∈ aaaFeatures c p) : a.mandatory = false := by
  cases c with
  | none => simp [aaaFeatures] at h
  | some s =>
    simp only [aaaFeatures, supportedFeaturesAvps, List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl

/-- Handling of a `Supported-Features` AVP in an initial request (TS 29.229 clause 7.2.1): the
receiver rejects a request whose mandatory features it does not all support, else answers with
the common features. -/
@[req "REQ-29214-5.4.1-005" "REQ-29214-5.4.1-010"]
def handleInitialRequest (requested : FeatureSet) (mandatory : Bool) (own : FeatureSet) :
    Option FeatureSet :=
  if mandatory && !requested.all (fun f => own.contains f) then none
  else some (negotiate requested own)

theorem handleInitialRequest_optional (r o : FeatureSet) :
    handleInitialRequest r false o = some (negotiate r o) := rfl

/-! ## Behaviour enabled by a feature -/

/-- Features whose support by the PCRF allows the AF to provision the information. -/
@[req "REQ-29214-5.4.1-018" "REQ-29214-5.4.1-019" "REQ-29214-5.4.1-020"
  "REQ-29214-5.4.1-021"]
def afMayProvision (negotiated : FeatureSet) : List String :=
  ([("ProvAFsignalFlow", "AF signalling flow information"),
    ("SponsoredConnectivity", "Sponsored-Connectivity-Data"),
    ("SCTimeBasedUM", "CC-Time usage threshold"),
    ("DSCP", "ToS-Traffic-Class")].filter (fun p => negotiated.contains p.1)).map (·.2)

/-- `AuthorizationForMpsSignalling`: the PCRF checks the UE's MPS subscription before
enabling MPS for AF signalling. -/
@[req "REQ-29214-5.4.1-022"]
def mpsSignallingNeedsSubscriptionCheck (negotiated : FeatureSet) : Bool :=
  negotiated.contains "AuthorizationForMpsSignalling"

end FiveGLean.TS29214
