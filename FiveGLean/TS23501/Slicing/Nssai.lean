/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS23003.Slicing

/-!
# TS 23.501: network slice identification, subscription and UE NSSAI storage

Computable model of clauses 5.15.1 to 5.15.4: what a network slice instance is
made of, the kinds of NSSAI and their size limits, the subscribed S-NSSAIs, and
the UE side of the Configured, Allowed, Rejected and Pending NSSAI.
The S-NSSAI itself is the one of TS 23.003 (`FiveGLean.TS23003.Slicing`).
Selection of slices and authentication are in `Selection.lean` and `Nssaa.lean`.
-/

namespace FiveGLean.TS23501.Slicing

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)
open FiveGLean.TS23003.Slicing (Snssai Sst)

/-- Identity of a PLMN or SNPN for slicing purposes. -/
abbrev NetworkId := Nat

/-- A Network Slice instance identifier (NSI ID). -/
abbrev NsiId := Nat

/-- A Tracking Area identity. -/
abbrev Tai := Nat

/-- The two access types over which a UE can register. -/
inductive Access where
  | threeGpp
  | non3Gpp
  deriving DecidableEq, Repr

/-! ## Clause 5.15.1: network slice instances -/

/-- The parts of a Network Slice instance. -/
inductive NfPart where
  | coreControlPlane
  | coreUserPlane
  | accessNetwork
  deriving DecidableEq, Repr

/-- A Network Slice instance, defined within one PLMN or SNPN. -/
structure SliceInstance where
  network : NetworkId
  nsi : NsiId
  snssai : Snssai
  parts : List NfPart
  /-- Features delivered by the instance. -/
  features : List Nat := []
  deriving DecidableEq, Repr

/-- A Network Slice instance includes the core network control plane and user
plane functions. -/
@[req "REQ-23501-5.15.1-001" "REQ-23501-5.15.1-002"]
def SliceInstance.wellFormed (s : SliceInstance) : Bool :=
  s.parts.contains .coreControlPlane && s.parts.contains .coreUserPlane

/-- What a PLMN deployment of the 5G System supports for slice selection. -/
structure DeploymentSupport where
  selectionProcedures : Bool
  selectionInformation : Bool
  selectionConfiguration : Bool
  deriving DecidableEq, Repr

/-- A PLMN deployment supports the procedures, information and configuration
of Network Slice instance selection. -/
@[req "REQ-23501-5.15.1-003"]
def DeploymentSupport.conforming (d : DeploymentSupport) : Bool :=
  d.selectionProcedures && d.selectionInformation && d.selectionConfiguration

/-- Slices with different features, or serving different UE groups, carry
different S-NSSAIs: a different SST, or the same SST with different SDs. -/
@[req "REQ-23501-5.15.1-004" "REQ-23501-5.15.1-005"]
def distinguishable (a b : Snssai) : Bool :=
  a.sst != b.sst || a.sd != b.sd

theorem distinguishable_iff_ne (a b : Snssai) : distinguishable a b = true ↔ a ≠ b := by
  cases a with
  | mk s1 d1 => cases b with
    | mk s2 d2 => by_cases h : s1 = s2 <;> simp [distinguishable, h]

/-- The slices serving one UE, over any access types. -/
@[req "REQ-23501-5.15.1-006"]
structure ServingSlices where
  instances : List (Access × SliceInstance)
  deriving DecidableEq, Repr

/-- A PDU session belongs to exactly one Network Slice instance. -/
@[req "REQ-23501-5.15.1-007"]
structure SlicePduSession where
  id : Nat
  nsi : NsiId
  dnn : String
  deriving DecidableEq, Repr

/-- Sessions of different slice instances are different sessions, even for the
same DNN, when PDU session identifiers are unique. -/
theorem sessions_not_shared (s t : SlicePduSession) (h : s.nsi ≠ t.nsi) : s ≠ t :=
  fun e => h (e ▸ rfl)

/-! ## Clause 5.15.2.1: S-NSSAI and NSSAI -/

/-- A standard S-NSSAI value: a standardised SST and no SD. -/
def standardValue (s : Snssai) : Bool :=
  decide (s.sst.val < 128) && s.sd.isNone

/-- A non-standard S-NSSAI is only used in access stratum procedures in the
PLMN it is associated with. -/
@[req "REQ-23501-5.15.2.1-001"]
def mayUseInAccessStratum (s : Snssai) (associated current : NetworkId) : Bool :=
  standardValue s || decide (associated = current)

/-- The S-NSSAI values of a PDU Session Establishment: the Serving PLMN value
and, optionally, the HPLMN value it is mapped to. -/
@[req "REQ-23501-5.15.2.1-002"]
structure SessionSnssai where
  serving : Snssai
  mappedHplmn : Option Snssai := none
  deriving DecidableEq, Repr

/-- The kinds of NSSAI. -/
@[req "REQ-23501-5.15.2.1-003"]
inductive NssaiKind where
  | configured
  | requested
  | allowed
  | partiallyAllowed
  deriving DecidableEq, Repr

/-- Size limits on the NSSAIs carried in one Registration Accept. -/
@[req "REQ-23501-5.15.2.1-004"]
def sizesValid (allowed partiallyAllowed rejectedPartially : List Snssai) : Bool :=
  decide (partiallyAllowed.length ≤ 7) && decide (rejectedPartially.length ≤ 7) &&
    decide (allowed.length + partiallyAllowed.length ≤ 8)

/-- Truncate candidates so that the size limits hold. -/
def enforceSizes (allowed partiallyAllowed rejected : List Snssai) :
    List Snssai × List Snssai × List Snssai :=
  let p := partiallyAllowed.take 7
  (allowed.take (8 - p.length), p, rejected.take 7)

theorem enforceSizes_valid (a p r : List Snssai) :
    sizesValid (enforceSizes a p r).1 (enforceSizes a p r).2.1 (enforceSizes a p r).2.2 = true := by
  simp only [sizesValid, enforceSizes, List.length_take, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Instances of an S-NSSAI, per Tracking Area. Several instances of the same
S-NSSAI may be deployed in the same or in different Tracking Areas. -/
@[req "REQ-23501-5.15.2.1-005"]
structure Deployment where
  instances : List (Tai × SliceInstance)
  deriving DecidableEq, Repr

/-- Instances of `s` available in Tracking Area `ta`. -/
def Deployment.instancesIn (d : Deployment) (ta : Tai) (s : Snssai) : List NsiId :=
  d.instances.filterMap fun (t, i) => if t = ta ∧ i.snssai = s then some i.nsi else none

/-- The instances an AMF logically belongs to; an AMF serving a UE may be
common to several instances of one S-NSSAI. -/
@[req "REQ-23501-5.15.2.1-006"]
def amfCommonTo (amfInstances : List SliceInstance) (s : Snssai) : List NsiId :=
  (amfInstances.filter fun i => i.snssai == s).map (·.nsi)

/-- The instance serving a UE for each S-NSSAI. Being a function, it gives at
most one instance per S-NSSAI at any time. -/
abbrev ServingInstance := Snssai → Option NsiId

/-- Change the instance serving `s`, for example when the previous one is no
longer valid in the Registration Area. -/
@[req "REQ-23501-5.15.2.1-007"]
def ServingInstance.select (f : ServingInstance) (s : Snssai) (nsi : Option NsiId) :
    ServingInstance :=
  fun t => if t = s then nsi else f t

theorem ServingInstance.select_self (f : ServingInstance) (s : Snssai) (n : Option NsiId) :
    f.select s n s = n := by simp [ServingInstance.select]

/-- Subscription restrictions on simultaneous registration: pairs of S-NSSAIs
that must not be registered together. -/
@[req "REQ-23501-5.15.2.1-008"]
def simultaneousAllowed (forbidden : List (Snssai × Snssai)) (nssai : List Snssai) : Bool :=
  forbidden.all fun (a, b) => !(nssai.contains a && nssai.contains b)

/-- The (R)AN may use the Requested NSSAI to handle the control plane
connection until the 5GC has provided the Allowed NSSAI. -/
@[req "REQ-23501-5.15.2.1-009"]
def ranSliceInformation (requested : List Snssai) (allowed : Option (List Snssai)) :
    List Snssai :=
  allowed.getD requested

/-- The UE does not include the Requested NSSAI in the RRC Resume when it is
CM-CONNECTED with RRC_INACTIVE. -/
@[req "REQ-23501-5.15.2.1-010"]
def rrcResumeNssai (_cmConnectedInactive : Bool) : Option (List Snssai) := none

/-! ## Clause 5.15.3: subscribed S-NSSAIs -/

/-- One Subscribed S-NSSAI of the Subscription Information. -/
@[req "REQ-23501-5.15.3-004"]
structure Subscribed where
  snssai : Snssai
  /-- Marked as default Subscribed S-NSSAI. -/
  isDefault : Bool := false
  /-- Subscribed DNN list. -/
  dnns : List String := []
  /-- The default DNN, one of `dnns`. -/
  defaultDnn : Option String := none
  /-- Subject to Network Slice-Specific Authentication and Authorization. -/
  nssaaRequired : Bool := false
  /-- Network Slice Simultaneous Registration Groups. -/
  nssrg : List Nat := []
  deriving DecidableEq, Repr

/-- A per-S-NSSAI entry is consistent when its default DNN is subscribed. -/
@[req "REQ-23501-5.15.3-005" "REQ-23501-5.15.3-006" "REQ-23501-5.15.3-007"
  "REQ-23501-5.15.3-008"]
def Subscribed.consistent (s : Subscribed) : Bool :=
  match s.defaultDnn with
  | some d => s.dnns.contains d
  | none => true

/-- The Subscription Information holds Subscribed S-NSSAIs, at least one of
them marked default. -/
@[req "REQ-23501-5.15.3-001" "REQ-23501-5.15.3-002"]
def subscriptionValid (subs : List Subscribed) : Bool :=
  !subs.isEmpty && subs.any (·.isDefault)

/-- What the UDM sends to the AMF: in roaming, only the S-NSSAIs the HPLMN
allows in the VPLMN (`allowedInVplmn`); never a result without default. -/
@[req "REQ-23501-5.15.3-003" "REQ-23501-5.15.3-009"]
def udmToAmf (subs : List Subscribed) (roaming : Bool) (allowedInVplmn : Snssai → Bool) :
    Option (List Subscribed) :=
  let sent := if roaming then subs.filter (fun s => allowedInVplmn s.snssai) else subs
  if sent.any (·.isDefault) then some sent else none

theorem udmToAmf_has_default {subs r f out} (h : udmToAmf subs r f = some out) :
    out.any (·.isDefault) = true := by
  unfold udmToAmf at h
  generalize (if r = true then subs.filter (fun s => f s.snssai) else subs) = sent at h
  by_cases c : sent.any (·.isDefault) = true
  · rw [ite_eq_left c] at h; cases h; exact c
  · rw [ite_eq_right c] at h; cases h

theorem udmToAmf_subset {subs r f out} (h : udmToAmf subs r f = some out) :
    ∀ s ∈ out, s ∈ subs := by
  intro s hs
  unfold udmToAmf at h
  cases r
  · simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · cases h; exact hs
    · cases h
  · simp only [ite_true] at h
    split at h
    · cases h; exact (List.mem_filter.mp hs).1
    · cases h

/-! ## Clauses 5.15.4.1.1 and 5.15.4.1.2: mappings and provisioning -/

/-- One S-NSSAI of a Configured or Allowed NSSAI, with its mapping to one or
more HPLMN S-NSSAIs. -/
@[req "REQ-23501-5.15.4.1.1-003" "REQ-23501-5.15.4.1.1-016"]
structure NssaiEntry where
  snssai : Snssai
  mapped : List Snssai := []
  /-- NSSRG information of the S-NSSAI. -/
  nssrg : List Nat := []
  deriving DecidableEq, Repr

/-- Whose Configured NSSAI it is. -/
@[req "REQ-23501-5.15.4.1.1-001"]
inductive ConfiguredScope where
  /-- Configured by a Serving PLMN, applies to that PLMN. -/
  | serving (plmn : NetworkId)
  /-- Default Configured NSSAI of the HPLMN, applies to PLMNs for which no
  specific Configured NSSAI has been provided. -/
  | hplmnDefault
  deriving DecidableEq, Repr

/-- The relation between the Serving PLMN and the UE's home PLMN. -/
inductive ServingCase where
  | home
  | otherNonRoaming
  | roaming
  deriving DecidableEq, Repr

/-- Whether the network provides the mapped HPLMN S-NSSAI for a Serving PLMN
value `v` whose HPLMN value is `h`. -/
@[req "REQ-23501-5.15.4.1.1-004" "REQ-23501-5.15.4.1.1-005" "REQ-23501-5.15.4.1.1-006"]
def provideMapping (c : ServingCase) (v h : Snssai) : Bool :=
  match c with
  | .home => false
  | .otherNonRoaming => v != h
  | .roaming => true

/-- The same rule for the Allowed NSSAI. -/
@[req "REQ-23501-5.15.4.1.2-001" "REQ-23501-5.15.4.1.2-002"]
def allowedEntry (c : ServingCase) (v h : Snssai) : NssaiEntry :=
  { snssai := v, mapped := if provideMapping c v h then [h] else [] }

theorem home_never_maps (v h : Snssai) : (allowedEntry .home v h).mapped = [] := rfl

/-- The Requested NSSAI carries, for each S-NSSAI for which the UE has a
mapping, the corresponding HPLMN values. -/
@[req "REQ-23501-5.15.4.1.2-003"]
def requestedWithMapping (mapping : Snssai → List Snssai) (requested : List Snssai) :
    List NssaiEntry :=
  requested.map fun s => { snssai := s, mapped := mapping s }

/-- In roaming, the AMF may add the mapping of each Partially Allowed S-NSSAI. -/
@[req "REQ-23501-5.15.4.1.2-004"]
def partiallyAllowedMapping (roaming provide : Bool) (mapping : Snssai → List Snssai)
    (nssai : List Snssai) : List NssaiEntry :=
  nssai.map fun s => { snssai := s, mapped := if roaming && provide then mapping s else [] }

/-- The Default Configured NSSAI of a UE and its subscription. -/
structure DefaultConfiguredContext where
  defaultConfigured : List Snssai
  subscribed : List Snssai
  deriving DecidableEq, Repr

/-- The HPLMN keeps the Default Configured NSSAI inside the Subscribed
S-NSSAIs: the UDM removes S-NSSAIs that left the subscription. -/
@[req "REQ-23501-5.15.4.1.1-010" "REQ-23501-5.15.4.1.1-011"]
def updateDefaultConfigured (d : DefaultConfiguredContext) : DefaultConfiguredContext :=
  { d with defaultConfigured := d.defaultConfigured.filter d.subscribed.contains }

theorem updateDefaultConfigured_subset (d : DefaultConfiguredContext) :
    ∀ s ∈ (updateDefaultConfigured d).defaultConfigured, s ∈ d.subscribed := by
  intro s hs
  simp only [updateDefaultConfigured, List.mem_filter, List.contains_iff_mem] at hs
  exact hs.2

/-- In the HPLMN, the Configured NSSAI provided to a UE matches the Subscribed
S-NSSAIs, except for Alternative S-NSSAIs used temporarily. -/
@[req "REQ-23501-5.15.4.1.1-012"]
def hplmnConfigured (subscribed alternatives : List Snssai) : List Snssai :=
  subscribed ++ alternatives.filter (fun a => !subscribed.contains a)

/-- What the AMF sends when the Allowed NSSAI must be updated: the new Allowed
NSSAI, or an order to register again when none can be determined. -/
inductive AllowedUpdate where
  | newAllowed (nssai : List NssaiEntry)
  | registerAgain
  deriving DecidableEq, Repr

/-- Update of the Allowed NSSAI after a change of the Subscribed S-NSSAIs. -/
@[req "REQ-23501-5.15.4.1.1-013" "REQ-23501-5.15.4.1.1-014"]
def updateAllowed (old : List NssaiEntry) (stillSubscribed : Snssai → Bool) : AllowedUpdate :=
  match old.filter (fun e => stillSubscribed e.snssai) with
  | [] => .registerAgain
  | e :: es => .newAllowed (e :: es)

theorem updateAllowed_nonempty {old f n} (h : updateAllowed old f = .newAllowed n) : n ≠ [] := by
  unfold updateAllowed at h
  split at h
  · cases h
  · cases h; simp

/-- How the AMF reaches a UE that needs an updated NSSAI. -/
inductive ReachChoice where
  | alreadyConnected
  | networkTriggeredServiceRequest
  | waitForConnection
  deriving DecidableEq, Repr

/-- A CM-IDLE UE may be paged at once or updated when it next connects. -/
@[req "REQ-23501-5.15.4.1.1-015" "REQ-23501-5.15.4.2-008"]
def reachForUpdate (cmIdle pageNow : Bool) : ReachChoice :=
  if !cmIdle then .alreadyConnected
  else if pageNow then .networkTriggeredServiceRequest else .waitForConnection

/-- All S-NSSAIs share at least one Network Slice Simultaneous Registration
Group. S-NSSAIs without group information are not restricted. -/
def commonNssrg (groups : Snssai → List Nat) : List Snssai → Bool
  | [] => true
  | s :: rest =>
    let restricted := (s :: rest).filter fun x => !(groups x).isEmpty
    match restricted with
    | [] => true
    | r :: rs => (groups r).any fun g => rs.all fun x => (groups x).contains g

/-- With a Pending NSSAI the UE is still interested in, the Requested NSSAI and
the Pending NSSAI share a common NSSRG. -/
@[req "REQ-23501-5.15.4.1.1-017"]
def requestAlongPending (groups : Snssai → List Nat) (requested pending : List Snssai) : Bool :=
  commonNssrg groups (requested ++ pending)

/-! ## Clause 5.15.4.1.1: rejected S-NSSAIs -/

/-- The extent of the rejection of an S-NSSAI. -/
@[req "REQ-23501-5.15.4.1.1-018" "REQ-23501-5.15.4.1.1-019" "REQ-23501-5.15.4.1.1-020"]
inductive RejectScope where
  | plmn
  | currentRegistrationArea
  /-- Partially rejected in the current RA, with the TAs not supporting it. -/
  | partiallyInRa (unsupported : List Tai)
  deriving DecidableEq, Repr

/-- Why an S-NSSAI is rejected. -/
inductive RejectReason where
  | notSubscribed
  | notAvailable
  /-- Rejected due to congestion. -/
  | congestion
  deriving DecidableEq, Repr

/-- A rejected S-NSSAI. -/
@[req "REQ-23501-5.15.4.1.1-021"]
structure Rejected where
  snssai : Snssai
  scope : RejectScope
  reason : RejectReason := .notAvailable
  deriving DecidableEq, Repr

/-- The slicing information a UE stores for one PLMN. -/
structure UeSliceStore where
  configured : List NssaiEntry := []
  allowed3gpp : List NssaiEntry := []
  allowedNon3gpp : List NssaiEntry := []
  partiallyAllowed : List NssaiEntry := []
  rejected : List Rejected := []
  pending : List Snssai := []
  /-- Validity time of S-NSSAIs. -/
  validity : List (Snssai × Nat) := []
  /-- Location availability information of S-NSSAIs. -/
  locationAvailability : List (Snssai × List Tai) := []
  /-- Mapping of replaced S-NSSAIs to Alternative S-NSSAIs per access. -/
  alternatives : List (Access × Snssai × Snssai) := []
  deriving DecidableEq, Repr

/-- The Allowed NSSAI of an access type. -/
def UeSliceStore.allowed (u : UeSliceStore) : Access → List NssaiEntry
  | .threeGpp => u.allowed3gpp
  | .non3Gpp => u.allowedNon3gpp

/-- Whether an entry forbids requesting `s` while the UE is in `ta`. -/
def Rejected.blocks (r : Rejected) (s : Snssai) (ta : Tai) : Bool :=
  r.snssai == s &&
    match r.scope with
    | .plmn => true
    | .currentRegistrationArea => true
    | .partiallyInRa tas => tas.contains ta

/-- While RM-REGISTERED the UE does not attempt to register to an S-NSSAI
rejected for the PLMN, for the current RA, or partially for the current TA. -/
@[req "REQ-23501-5.15.4.1.1-022" "REQ-23501-5.15.4.1.1-023" "REQ-23501-5.15.4.1.1-024"]
def UeSliceStore.mayRequest (u : UeSliceStore) (s : Snssai) (ta : Tai) : Bool :=
  !u.rejected.any (·.blocks s ta)

/-- An S-NSSAI that is neither allowed, partially allowed nor rejected is not
regarded as rejected and may be requested again. -/
@[req "REQ-23501-5.15.4.1.1-025"]
theorem UeSliceStore.mayRequest_of_not_listed (u : UeSliceStore) (s : Snssai) (ta : Tai)
    (h : ∀ r ∈ u.rejected, r.snssai ≠ s) : u.mayRequest s ta = true := by
  simp only [mayRequest, Bool.not_eq_true', List.any_eq_false]
  intro r hr
  simp [Rejected.blocks, h r hr]

/-- A new Configured NSSAI for this PLMN replaces the old one together with its
mapping and NSSRG information (held in the entries) and clears the rejected
S-NSSAIs. A removal is the empty list. -/
@[req "REQ-23501-5.15.4.1.1-026" "REQ-23501-5.15.4.1.1-027" "REQ-23501-5.15.4.1.1-028"
  "REQ-23501-5.15.4.1.1-029"]
def UeSliceStore.applyConfigured (u : UeSliceStore) (new : List NssaiEntry) : UeSliceStore :=
  { u with configured := new, rejected := [] }

@[req "REQ-23501-5.15.4.1.1-030"]
theorem UeSliceStore.applyConfigured_clears_rejected (u : UeSliceStore) (n : List NssaiEntry) :
    (u.applyConfigured n).rejected = [] := rfl

/-- The stored information of all PLMNs. -/
abbrev UeStore := NetworkId → UeSliceStore

/-- Update the store of one PLMN. Stores of other PLMNs are kept, also while
the UE registers elsewhere. -/
@[req "REQ-23501-5.15.4.1.1-031"]
def UeStore.update (st : UeStore) (p : NetworkId) (f : UeSliceStore → UeSliceStore) : UeStore :=
  fun q => if q = p then f (st q) else st q

theorem UeStore.update_other (st : UeStore) (p q : NetworkId) (f) (h : q ≠ p) :
    st.update p f q = st q := by simp [UeStore.update, h]

/-- How many other PLMNs the UE keeps a Configured NSSAI for is left to the
implementation (`capacity`); the Serving PLMN and the Default Configured NSSAI
are always kept. -/
@[req "REQ-23501-5.15.4.1.1-032" "REQ-23501-5.15.4.1.1-033"]
def retainedPlmns (serving : NetworkId) (others : List NetworkId) (capacity : Nat) :
    List NetworkId :=
  serving :: others.take capacity

theorem retainedPlmns_serving (p o n) : p ∈ retainedPlmns p o n := by
  simp [retainedPlmns]

/-- An Allowed NSSAI applies to a PLMN when the RA of the message includes a
TAI of that PLMN. -/
@[req "REQ-23501-5.15.4.1.1-034"]
def allowedAppliesTo (p : NetworkId) (taiList : List (NetworkId × Tai)) : Bool :=
  taiList.any fun t => t.1 == p

/-- Store a new Allowed NSSAI and its mapping for an access type, replacing
the old one. It is kept across power off. -/
@[req "REQ-23501-5.15.4.1.1-035" "REQ-23501-5.15.4.1.1-037" "REQ-23501-5.15.4.1.1-038"
  "REQ-23501-5.15.4.1.1-039"]
def UeSliceStore.applyAllowed (u : UeSliceStore) (a : Access) (new : List NssaiEntry) :
    UeSliceStore :=
  match a with
  | .threeGpp => { u with allowed3gpp := new }
  | .non3Gpp => { u with allowedNon3gpp := new }

theorem UeSliceStore.applyAllowed_get (u : UeSliceStore) (a : Access) (n : List NssaiEntry) : (u.applyAllowed a n).allowed a = n := by
  cases a <;> rfl

/-- What survives switching the UE off. -/
@[req "REQ-23501-5.15.4.1.1-036"]
def UeSliceStore.powerOff (u : UeSliceStore) : UeSliceStore :=
  { configured := u.configured, allowed3gpp := u.allowed3gpp,
    allowedNon3gpp := u.allowedNon3gpp }

/-- The Partially Allowed NSSAI is stored like the Allowed NSSAI. -/
@[req "REQ-23501-5.15.4.1.1-040"]
def UeSliceStore.applyPartiallyAllowed (u : UeSliceStore) (new : List NssaiEntry) :
    UeSliceStore :=
  { u with partiallyAllowed := new }

/-- Store received rejected S-NSSAIs. -/
@[req "REQ-23501-5.15.4.1.1-041" "REQ-23501-5.15.4.1.1-042" "REQ-23501-5.15.4.1.1-043"]
def UeSliceStore.applyRejected (u : UeSliceStore) (new : List Rejected) : UeSliceStore :=
  { u with rejected := new ++ u.rejected }

/-- Moving out of the Registration Area deletes the S-NSSAIs rejected for it,
totally or partially. -/
def UeSliceStore.leaveRegistrationArea (u : UeSliceStore) : UeSliceStore :=
  { u with rejected := u.rejected.filter fun r => r.scope == .plmn }

/-- Leaving RM-REGISTERED in the PLMN deletes all rejected S-NSSAIs. -/
def UeSliceStore.deregister (u : UeSliceStore) : UeSliceStore :=
  { u with rejected := [] }

/-- The information a Registration Accept or UE Configuration Update may carry
in addition to the NSSAIs. -/
structure SliceExtras where
  pending : Option (List Snssai) := none
  validity : List (Snssai × Nat) := []
  locationAvailability : List (Snssai × List Tai) := []
  alternatives : List (Access × Snssai × Snssai) := []
  deriving DecidableEq, Repr

/-- Store the received extra information. -/
@[req "REQ-23501-5.15.4.1.1-044" "REQ-23501-5.15.4.1.1-045" "REQ-23501-5.15.4.1.1-046"
  "REQ-23501-5.15.4.1.1-047"]
def UeSliceStore.applyExtras (u : UeSliceStore) (x : SliceExtras) : UeSliceStore :=
  { u with
    pending := x.pending.getD u.pending
    validity := x.validity ++ u.validity
    locationAvailability := x.locationAvailability ++ u.locationAvailability
    alternatives := x.alternatives ++ u.alternatives }

/-- Default Configured NSSAI: values may be standard or PLMN-specific, the UE
may be preconfigured with one and the HPLMN may update it through the UE
Parameters Update procedure; NSSRG information may be part of the
subscription. -/
@[req "REQ-23501-5.15.4.1.1-002" "REQ-23501-5.15.4.1.1-007" "REQ-23501-5.15.4.1.1-008"
  "REQ-23501-5.15.4.1.1-009"]
structure DefaultConfigured where
  preconfigured : List NssaiEntry := []
  /-- Value received by UE Parameters Update, when any. -/
  updatedByUpu : Option (List NssaiEntry) := none
  deriving DecidableEq, Repr

/-- The Default Configured NSSAI in use. -/
def DefaultConfigured.current (d : DefaultConfigured) : List NssaiEntry :=
  d.updatedByUpu.getD d.preconfigured

/-! ## Clause 5.15.4.2: update of UE network slice configuration -/

/-- What the AMF does when an S-NSSAI is to be stopped. -/
structure SliceStopPlan where
  rejectRequests : Bool
  releaseSessions : Bool
  removeFromNssais : Bool
  validityTime : Option Nat
  deriving DecidableEq, Repr

/-- Stop a slice: reject new requests from the OAM state; by operator policy
release the PDU sessions and remove the S-NSSAI early; or, when timing
information is supported, give the S-NSSAI a validity time instead. -/
@[req "REQ-23501-5.15.4.2-002" "REQ-23501-5.15.4.2-003" "REQ-23501-5.15.4.2-004"]
def stopSlice (removeEarly : Bool) (terminationTime : Option Nat) (timingSupported : Bool) :
    SliceStopPlan :=
  match terminationTime, timingSupported with
  | some t, true => ⟨true, false, false, some t⟩
  | _, _ => ⟨true, removeEarly, removeEarly, none⟩

/-- UE capabilities indicated in the registration request that matter here. -/
structure UeSliceSupport where
  nssrg : Bool := false
  replacement : Bool := false
  deriving DecidableEq, Repr

/-- The content of a new Configured NSSAI update from the AMF. -/
structure ConfiguredUpdate where
  configured : List NssaiEntry
  alternatives : List (Snssai × Snssai)
  registrationRequired : Bool
  deriving DecidableEq, Repr

/-- Build the update: NSSRG information goes with the Configured NSSAI only to
a UE supporting it, as does the mapping to Alternative S-NSSAIs. -/
@[req "REQ-23501-5.15.4.2-001" "REQ-23501-5.15.4.2-005" "REQ-23501-5.15.4.2-006"]
def configuredUpdate (sup : UeSliceSupport) (entries : List NssaiEntry)
    (alternatives : List (Snssai × Snssai)) (registrationRequired : Bool) : ConfiguredUpdate :=
  { configured := if sup.nssrg then entries else entries.map fun e => { e with nssrg := [] }
    alternatives := if sup.replacement then alternatives else []
    registrationRequired }

theorem configuredUpdate_no_nssrg (es al r) :
    ∀ e ∈ (configuredUpdate {} es al r).configured, e.nssrg = [] := by
  intro e he
  simp only [configuredUpdate, Bool.false_eq_true, ite_false, List.mem_map] at he
  obtain ⟨x, _, rfl⟩ := he
  rfl

/-- A UE asked to register again starts a Registration procedure to obtain a
new Allowed NSSAI. -/
@[req "REQ-23501-5.15.4.2-007"]
def mustRegisterAfter (u : ConfiguredUpdate) : Bool := u.registrationRequired

end FiveGLean.TS23501.Slicing
