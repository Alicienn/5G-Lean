/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Nssaa

/-!
# TS 23.501: slicing features (clauses 5.15.12 to 5.15.20)

Simultaneous registration groups, UE-Slice-MBR, NSAGs, slice usage policy,
temporarily available slices, partial support in a Registration Area, area of
service, slice replacement and change of slice instances.
-/

namespace FiveGLean.TS23501.Slicing

open FiveGLean.Spec
open FiveGLean.TS23003.Slicing (Snssai)

/-! ## Clause 5.15.12: Network Slice Simultaneous Registration Group -/

/-- With NSSRG information, every S-NSSAI of the subscription has a group and
there is a default S-NSSAI. -/
@[req "REQ-23501-5.15.12.1-001" "REQ-23501-5.15.12.1-003" "REQ-23501-5.15.12.1-005"]
def nssrgSubscriptionValid (subs : List Subscribed) : Bool :=
  subs.all (fun s => s.nssrg.isEmpty) ||
    (subs.all (fun s => !s.nssrg.isEmpty) && subs.any (·.isDefault))

/-- The Allowed NSSAI candidates restricted to a common NSSRG. -/
@[req "REQ-23501-5.15.12.1-002"]
def restrictToCommonNssrg (groups : Snssai → List Nat) (nssai : List Snssai) : List Snssai :=
  keepCommon groups [] nssai

theorem restrictToCommonNssrg_common (g l) :
    commonNssrg g (restrictToCommonNssrg g l) = true :=
  keepCommon_common g l [] rfl

/-- What the HPLMN sends to a VPLMN that does not support NSSRG: the default
S-NSSAIs and those sharing all the groups of the defaults, without group
information. -/
@[req "REQ-23501-5.15.12.1-004"]
def toNonSupportingVplmn (subs : List Subscribed) : List Subscribed :=
  let defaultGroups := (subs.filter (·.isDefault)).flatMap (·.nssrg)
  (subs.filter fun s => s.isDefault || defaultGroups.all s.nssrg.contains).map
    fun s => { s with nssrg := [] }

theorem toNonSupportingVplmn_no_groups (subs) :
    ∀ s ∈ toNonSupportingVplmn subs, s.nssrg = [] := by
  intro s hs
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
  rfl

/-- A UE supporting the feature, having received NSSRG values, only requests
S-NSSAIs sharing a common group, together with a Pending NSSAI it still wants,
across all access types and PLMNs. -/
@[req "REQ-23501-5.15.12.2-001" "REQ-23501-5.15.12.2-002" "REQ-23501-5.15.12.2-003"
  "REQ-23501-5.15.12.2-005"]
def ueRequestable (supports : Bool) (groups : Snssai → List Nat)
    (requestedElsewhere pending requested : List Snssai) : Bool :=
  !supports || commonNssrg groups (requestedElsewhere ++ pending ++ requested)

/-- A change of NSSRG information in the subscription reaches the supporting AMF
and the UE through the UE Configuration Update. -/
@[req "REQ-23501-5.15.12.2-004"]
def nssrgChangeSteps (old new : List (Snssai × List Nat)) (amfSupports : Bool) :
    List ChangeProcedure :=
  if amfSupports && old != new then [.ueConfigurationUpdate] else []

/-- Whether the UDM gives the full subscription, ignoring common groups, for a
UE or VPLMN not supporting the feature: by configuration or recorded PEI or
Type Allocation Code. -/
@[req "REQ-23501-5.15.12.2-006" "REQ-23501-5.15.12.2-007" "REQ-23501-5.15.12.2-008"]
def udmSendsFullSet (configured : Bool) (incapableTacs : List Nat) (tac : Nat) : Bool :=
  configured || incapableTacs.contains tac

/-! ## Clause 5.15.13: UE-Slice-MBR -/

/-- The UE-Slice-MBR the AMF uses: the PCF authorized value when it was asked,
else the subscribed one; only for 3GPP access, and for the VPLMN S-NSSAI in
roaming. -/
@[req "REQ-23501-5.15.13-001" "REQ-23501-5.15.13-002" "REQ-23501-5.15.13-003"]
def ueSliceMbr (access : Access) (subscribed pcfAuthorized : Option Nat) : Option Nat :=
  if access = .threeGpp then pcfAuthorized.or subscribed else none

theorem ueSliceMbr_non3gpp (s p) : ueSliceMbr .non3Gpp s p = none := rfl

/-! ## Clause 5.15.14: Network Slice AS Groups -/

/-- One NSAG association: the group, its S-NSSAIs and the TAs where valid
(`none` when valid everywhere it applies). -/
@[req "REQ-23501-5.15.14-001" "REQ-23501-5.15.14-002" "REQ-23501-5.15.14-005"]
structure Nsag where
  id : Nat
  snssais : List Snssai
  tais : Option (List Tai) := none
  deriving DecidableEq, Repr

/-- Whether every NSAG can be unique in the PLMN. -/
@[req "REQ-23501-5.15.14-003"]
def canBeUniquePerPlmn (groups sizeLimit : Nat) : Bool := decide (groups ≤ sizeLimit)

/-- The NSAG information the AMF sends to a UE that supports NSAG, for the
S-NSSAIs of the Configured NSSAI; a TA list is included when a value has
different associations in different TAs. -/
@[req "REQ-23501-5.15.14-004"]
def nsagForUe (supports : Bool) (configured : List Snssai) (all : List Nsag) : List Nsag :=
  if supports then all.filter (fun g => g.snssais.any configured.contains) else []

/-- UE limits: at most 32 NSAGs per PLMN, at most 4 with a TAI. -/
@[req "REQ-23501-5.15.14-012" "REQ-23501-5.15.14-013"]
def nsagLimitsOk (l : List Nsag) : Bool :=
  decide (l.length ≤ 32) && decide ((l.filter (·.tais.isSome)).length ≤ 4)

/-- The NSAG information a UE stores, per PLMN or SNPN. -/
abbrev NsagStore := NetworkId → List Nsag

/-- New NSAG information replaces the stored one; a Configured NSSAI without
NSAG information deletes it. -/
@[req "REQ-23501-5.15.14-006" "REQ-23501-5.15.14-007" "REQ-23501-5.15.14-008"
  "REQ-23501-5.15.14-009"]
def NsagStore.receive (st : NsagStore) (p : NetworkId) (nsag : Option (List Nsag))
    (configuredReceived : Bool) : NsagStore :=
  fun q => if q = p then
    match nsag with
    | some l => l
    | none => if configuredReceived then [] else st q
  else st q

/-- The registered PLMN can provide information for its equivalent PLMNs too,
and the UE stores it for them. -/
@[req "REQ-23501-5.15.14-010" "REQ-23501-5.15.14-011"]
def NsagStore.receiveFor (st : NsagStore) (registered : NetworkId) (equivalent : List NetworkId)
    (l : List Nsag) : NsagStore :=
  fun q => if q = registered ∨ q ∈ equivalent then l else st q

/-! ## Clause 5.15.15: network-controlled Slice Usage Policy -/

/-- The policy for one HPLMN S-NSSAI. -/
@[req "REQ-23501-5.15.15.2-003" "REQ-23501-5.15.15.2-004"]
structure SliceUsage where
  snssai : Snssai
  /-- The UE only registers when applications need the slice. -/
  onDemand : Bool := false
  /-- Slice deregistration inactivity timer. -/
  inactivityTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- Sources of the policy at the AMF. -/
@[req "REQ-23501-5.15.15.2-002"]
def amfUsagePolicy (pcf udm localCfg : Option (List SliceUsage)) : List SliceUsage :=
  (pcf.or (udm.or localCfg)).getD []

/-- The policy goes to a supporting UE, and may be renewed with a Configured
NSSAI update. -/
@[req "REQ-23501-5.15.15.2-001" "REQ-23501-5.15.15.2-008"]
def usagePolicyForUe (supports : Bool) (configured : List Snssai) (policy : List SliceUsage) :
    List SliceUsage :=
  if supports then policy.filter (fun p => configured.contains p.snssai) else []

/-- Recovery when UE and network disagree: the AMF rejects the session and
sends the new Allowed NSSAI; the UE may then register again. -/
@[req "REQ-23501-5.15.15.2-005" "REQ-23501-5.15.15.2-006" "REQ-23501-5.15.15.2-007"]
def onSessionRequest (allowed : List Snssai) (s : Snssai) : Option (List Snssai) :=
  if allowed.contains s then none else some allowed

/-- What the AMF does when a session release reports slice inactivity. -/
inductive InactivityAction where
  | keep
  | removeFromAllowed
  | startDeregistrationTimer
  deriving DecidableEq, Repr

/-- The SMF may give slice inactivity as release cause; when the released
session was the last one of the slice on that access, the AMF may remove the
slice or start the timer. -/
@[req "REQ-23501-5.15.15.3-001" "REQ-23501-5.15.15.3-002"]
def onInactivityRelease (inactivityCause otherSessions useTimer : Bool) : InactivityAction :=
  if !inactivityCause || otherSessions then .keep
  else if useTimer then .startDeregistrationTimer else .removeFromAllowed

/-- To steer a UE to a preferred slice the AMF may ask it to move a session,
using slice replacement. -/
@[req "REQ-23501-5.15.15.3-003"]
def steerSession (s : SliceSession) (preferred : Option Snssai) : Option (Nat × Snssai) :=
  preferred.bind fun p => if p = s.snssai then none else some (s.id, p)

/-! ## Clause 5.15.16: temporarily available slices -/

/-- When a slice is available: windows `[start, stop)` known in advance. -/
@[req "REQ-23501-5.15.16-001" "REQ-23501-5.15.16-002"]
structure Validity where
  windows : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Available at `now`. -/
def Validity.available (v : Validity) (now : Nat) : Bool :=
  v.windows.any fun w => decide (w.1 ≤ now) && decide (now < w.2)

/-- Will be available again after `now`. -/
def Validity.laterAvailable (v : Validity) (now : Nat) : Bool :=
  v.windows.any fun w => decide (now < w.2)

/-- The AMF indicates validity times to a supporting UE. -/
@[req "REQ-23501-5.15.16-003" "REQ-23501-5.15.16-004"]
def validityForUe (supports : Bool) (v : List (Snssai × Validity)) : List (Snssai × Validity) :=
  if supports then v else []

/-- UE rules: it requests the slice only while available. -/
@[req "REQ-23501-5.15.16-005" "REQ-23501-5.15.16-006"]
def ueMayRequestTimed (v : Option Validity) (now : Nat) : Bool :=
  (v.map (·.available now)).getD true

/-- The UE's local actions when a slice is not available: remove it from the
Allowed and Partially Allowed NSSAI with its sessions, and from the Configured
NSSAI when it will not come back. -/
@[req "REQ-23501-5.15.16-007" "REQ-23501-5.15.16-008"]
def UeSliceStore.expire (u : UeSliceStore) (s : Snssai) (v : Validity) (now : Nat) :
    UeSliceStore :=
  if v.available now then u
  else
    let drop (l : List NssaiEntry) := l.filter (·.snssai != s)
    { u with
      allowed3gpp := drop u.allowed3gpp, allowedNon3gpp := drop u.allowedNon3gpp
      partiallyAllowed := drop u.partiallyAllowed
      configured := if v.laterAvailable now then u.configured else drop u.configured }

/-- What a UE whose only allowed slice is about to expire may do. -/
inductive ExpiryOutcome where
  | stay
  | registerForOther
  | deregisteredImplicitly
  deriving DecidableEq, Repr

/-- With one allowed slice expiring and nothing pending, the UE may register for
another one; if it does not and the Allowed NSSAI becomes empty it enters
RM-DEREGISTERED. -/
@[req "REQ-23501-5.15.16-009"]
def onExpiringAllowed (allowedLeft pendingSome registersMru otherAvailable : Bool) :
    ExpiryOutcome :=
  if allowedLeft || pendingSome then .stay
  else if registersMru && otherAvailable then .registerForOther else .deregisteredImplicitly

/-- The AMF's handling of one timed slice. -/
structure TimedSliceActions where
  sendConfigured : Bool := false
  excludeFromConfigured : Bool := false
  rejectInRa : Bool := false
  removeLocally : Bool := false
  removeWithUcu : Bool := false
  releaseSessions : Bool := false
  /-- Release without paging, the UE being CM-IDLE. -/
  localRelease : Bool := false
  deregisterImplicitly : Bool := false
  deriving DecidableEq, Repr

/-- AMF behaviour for a slice with validity time, for supporting and
non-supporting UEs. -/
@[req "REQ-23501-5.15.16-010" "REQ-23501-5.15.16-013"]
def amfTimedSlice (ueSupports : Bool) (v : Validity) (now : Nat)
    (requested inAllowed cmIdle otherAllowed : Bool) : TimedSliceActions :=
  if v.available now then {}
  else if ueSupports then
    { sendConfigured := requested
      excludeFromConfigured := requested && !v.laterAvailable now
      removeLocally := inAllowed, releaseSessions := inAllowed
      localRelease := inAllowed && cmIdle
      deregisterImplicitly := inAllowed && !otherAllowed }
  else
    { rejectInRa := requested, removeWithUcu := inAllowed, releaseSessions := inAllowed
      localRelease := inAllowed && cmIdle }

/-- A session released locally in CM-IDLE is synchronised at the next
connection; a supporting AMF with nothing left deregisters the UE. -/
@[req "REQ-23501-5.15.16-011" "REQ-23501-5.15.16-012" "REQ-23501-5.15.16-014"]
theorem amfTimedSlice_idle (v : Validity) (now : Nat) (h : v.available now = false) (s : Bool) :
    (amfTimedSlice s v now false true true false).localRelease = true ∧
      (amfTimedSlice true v now false true true false).deregisterImplicitly = true := by
  cases s <;> simp [amfTimedSlice, h]

/-! ## Clause 5.15.17: partial slice support in a Registration Area -/

/-- Where a slice is supported among the TAs of a Registration Area. -/
inductive RaSupport where
  | full
  | partialSupport
  | unsupported
  deriving DecidableEq, Repr

/-- Classify a slice against a Registration Area. -/
@[req "REQ-23501-5.15.17-001"]
def raSupport (supports : Tai → Snssai → Bool) (ra : List Tai) (s : Snssai) : RaSupport :=
  if ra.all (supports · s) then .full
  else if ra.any (supports · s) then .partialSupport else .unsupported

/-- Where an S-NSSAI goes in the Registration Accept. -/
inductive Placement where
  | allowed
  | partiallyAllowed
  | rejectedPartially
  | rejected
  | allowedWithRestrictedRa
  deriving DecidableEq, Repr

/-- Placement of a requested slice: a slice under NSAC for the number of UEs is
allowed only with an RA restricted to supporting TAs or rejected partially; a
slice with deregistration inactivity timer is rejected partially; otherwise a
partially supported slice may be partially allowed or rejected partially. -/
@[req "REQ-23501-5.15.17-004" "REQ-23501-5.15.17-006" "REQ-23501-5.15.17-007"
  "REQ-23501-5.15.17-008"]
def placement (sup : RaSupport) (nsacUes inactivityTimer restrictRa preferPartial : Bool) :
    Placement :=
  match sup with
  | .full => .allowed
  | .unsupported => .rejected
  | .partialSupport =>
    if nsacUes then (if restrictRa then .allowedWithRestrictedRa else .rejectedPartially)
    else if inactivityTimer then .rejectedPartially
    else if preferPartial then .partiallyAllowed else .rejectedPartially

/-- A UE supporting partial support gets the Partially Allowed NSSAI or the
partially rejected S-NSSAIs; different S-NSSAIs may use the two at the same
time, and NSSAA successful slices may take either. -/
@[req "REQ-23501-5.15.17-003" "REQ-23501-5.15.17-005" "REQ-23501-5.15.17-009"
  "REQ-23501-5.15.17-010"]
def partialAnswer (supports : Tai → Snssai → Bool) (ra : List Tai) (preferPartial : Snssai → Bool)
    (requested : List Snssai) : List Snssai × List Rejected :=
  let inSome := requested.filter fun s => raSupport supports ra s == .partialSupport
  (inSome.filter preferPartial,
    (inSome.filter (!preferPartial ·)).map fun s =>
      { snssai := s, scope := .partiallyInRa (ra.filter (!supports · s)) })

/-- When building the RA the AMF may trade paging signalling against
registration updates: the cost function is its choice. -/
@[req "REQ-23501-5.15.17-002"]
def chooseRa (cost : List Tai → Nat) (candidates : List (List Tai)) : Option (List Tai) :=
  chooseByLoad cost candidates

/-- The UE is registered with a partially allowed S-NSSAI in the whole RA, and
the NG-RAN receives the list without the supporting TAs. -/
@[req "REQ-23501-5.15.17-011" "REQ-23501-5.15.17-012" "REQ-23501-5.15.17-013"]
def ngranContext (partiallyAllowed : List (Snssai × List Tai)) : List Snssai :=
  partiallyAllowed.map (·.1)

/-- The area restriction the AMF tells the SMF about, repeated in later updates
while it applies; without it the SMF may unsubscribe from mobility events. -/
@[req "REQ-23501-5.15.17-014" "REQ-23501-5.15.17-015" "REQ-23501-5.15.18.3-008"
  "REQ-23501-5.15.18.3-010"]
def mobilitySubscription (areaRestricted : Bool) : Bool := areaRestricted

/-- Where the UE is relative to the area of a session. -/
inductive AoiPresence where
  | inside
  | outside
  | unknown
  deriving DecidableEq, Repr

/-- What the UE and SMF may do for a session of an area restricted slice. -/
structure SessionActions where
  userPlane : Bool
  uplinkNasData : Bool
  downlinkNasData : Bool
  releaseOrModify : Bool := true
  deriving DecidableEq, Repr

/-- UE side: no user plane resources, not even for always-on sessions, and no
data over NAS where the slice is not supported; release and modification stay
possible. -/
@[req "REQ-23501-5.15.17-016" "REQ-23501-5.15.17-017" "REQ-23501-5.15.17-018"
  "REQ-23501-5.15.17-021"]
def ueSessionActions (supportedHere : Bool) : SessionActions :=
  { userPlane := supportedHere, uplinkNasData := supportedHere, downlinkNasData := supportedHere }

/-- SMF side: outside the area it sends no downlink NAS data and disables data
notification; with unknown location operator policy decides. -/
@[req "REQ-23501-5.15.17-019" "REQ-23501-5.15.17-020" "REQ-23501-5.15.18.3-009"
  "REQ-23501-5.15.18.3-011"]
def smfDownlink (p : AoiPresence) (policyAllowsUnknown : Bool) : Bool :=
  match p with
  | .inside => true
  | .outside => false
  | .unknown => policyAllowsUnknown

/-! ## Clause 5.15.18: area of service of a slice -/

/-- How an operator may realise an area of service that does not follow TA
boundaries. -/
@[req "REQ-23501-5.15.18.1-001" "REQ-23501-5.15.18.1-002" "REQ-23501-5.15.18.3-001"]
inductive AreaRealisation where
  /-- Change TA topology to match the slice boundary. -/
  | matchTrackingAreas
  /-- Zero RRM resources for the S-NSSAI in the cells outside the area. -/
  | zeroResourcesOutside
  deriving DecidableEq, Repr

/-- Location availability information of a slice: the cells of its area. -/
structure SliceArea where
  snssai : Snssai
  cells : List Nat
  deriving DecidableEq, Repr

/-- The AMF gives location availability information to a supporting UE when the
allocated RA does not match the slice availability. -/
@[req "REQ-23501-5.15.18.1-003" "REQ-23501-5.15.18.2-001"]
def areaInfoForUe (supports raMatches : Bool) (areas : List SliceArea) : List SliceArea :=
  if supports && !raMatches then areas else []

/-- Outside the area a supporting UE activates no user plane (also for always-on
sessions), sends no uplink NAS data, and may release or modify. -/
@[req "REQ-23501-5.15.18.2-002" "REQ-23501-5.15.18.2-003" "REQ-23501-5.15.18.2-004"]
def ueInArea (a : SliceArea) (cell : Nat) : SessionActions :=
  ueSessionActions (a.cells.contains cell)

/-- What the AMF does with a slice for a non-supporting UE leaving or entering
the area. -/
structure AreaEnforcement where
  allowed : List Snssai
  rejectedInRa : List Snssai
  releaseSessions : Bool
  deriving DecidableEq, Repr

/-- Network enforcement: remove the slice (and add a default one when nothing
else is allowed), release its sessions; on return add it back. -/
@[req "REQ-23501-5.15.18.3-002" "REQ-23501-5.15.18.3-005" "REQ-23501-5.15.18.3-006"
  "REQ-23501-5.15.18.3-007"]
def enforceArea (allowed : List Snssai) (s : Snssai) (defaultOther : Option Snssai)
    (valid : Bool) : AreaEnforcement :=
  if valid then
    { allowed := if allowed.contains s then allowed else s :: allowed
      rejectedInRa := [], releaseSessions := false }
  else
    let rest := allowed.filter (· != s)
    let result := if rest.isEmpty then (defaultOther.filter (· != s)).toList else rest
    { allowed := result, rejectedInRa := [s], releaseSessions := true }

theorem enforceArea_removes (a s d) : s ∉ (enforceArea a s d false).allowed := by
  have nd : s ∉ (d.filter (· != s)).toList := by
    cases d with
    | none => simp
    | some x =>
      by_cases h : x = s
      · simp [h, Option.filter]
      · simp [Option.filter, h, Ne.symm h]
  simp only [enforceArea, Bool.false_eq_true, ite_false]
  split
  · exact nd
  · simp [List.mem_filter]

/-- The network may monitor the slice validity of a CM-CONNECTED UE, and reject
a session request of a non-supporting UE outside the area with a back-off. -/
@[req "REQ-23501-5.15.18.3-003" "REQ-23501-5.15.18.3-004"]
def onSessionOutsideArea (validHere : Bool) (backoff : Nat) : Option Nat :=
  if validHere then none else some backoff

/-! ## Clause 5.15.19: Network Slice Replacement -/

/-- Who reports that a slice is unavailable, congested or available again. -/
@[req "REQ-23501-5.15.19-001" "REQ-23501-5.15.19-006"]
inductive ReplacementSource where
  | nssf
  | pcf
  | oam
  deriving DecidableEq, Repr

/-- A notification about a slice. -/
@[req "REQ-23501-5.15.19-002" "REQ-23501-5.15.19-003" "REQ-23501-5.15.19-004"
  "REQ-23501-5.15.19-005"]
structure SliceNotification where
  source : ReplacementSource
  snssai : Snssai
  availableAgain : Bool := false
  alternative : Option Snssai := none
  /-- Congestion mitigation information, when congested. -/
  congestionMitigation : Option Nat := none
  deriving DecidableEq, Repr

/-- The Alternative S-NSSAI the AMF uses: from the notification, else local
configuration, else from the PCF; it must be supported in the Registration
Area (partially only for a UE supporting that) and, when subject to NSSAA, be
subscribed. -/
@[req "REQ-23501-5.15.19-007" "REQ-23501-5.15.19-008" "REQ-23501-5.15.19-009"
  "REQ-23501-5.15.19-010"]
def chooseAlternative (notified localCfg fromPcf : Option Snssai) (sup : Snssai → RaSupport)
    (uePartial : Bool) (needsNssaa subscribed : Snssai → Bool) : Option Snssai :=
  ((notified.or localCfg).or fromPcf).filter fun a =>
    (sup a == .full || (uePartial && sup a == .partialSupport)) &&
      (!needsNssaa a || subscribed a)

theorem chooseAlternative_nssaa {n l p sup up need subd a}
    (h : chooseAlternative n l p sup up need subd = some a) (hn : need a = true) :
    subd a = true := by
  unfold chooseAlternative at h
  have := (Option.filter_eq_some_iff.mp h).2
  simp [hn] at this
  exact this.2

/-- The S-NSSAIs in a PDU Session Establishment message: both when the UE holds
a mapping to an Alternative S-NSSAI for that access. -/
@[req "REQ-23501-5.15.19-011"]
def establishmentSnssais (u : UeSliceStore) (a : Access) (s : Snssai) : Snssai × Option Snssai :=
  (s, (u.alternatives.find? fun m => m.1 == a && m.2.1 == s).map (·.2.2))

/-- A Requested NSSAI may include Alternative S-NSSAIs that are not subscribed;
the AMF verifies them against the UE context. -/
@[req "REQ-23501-5.15.19-012"]
def requestedVerified (subscribed alternativesInContext requested : List Snssai) : Bool :=
  requested.all fun s => subscribed.contains s || alternativesInContext.contains s

/-- Ongoing procedures that replacement must not disturb. -/
inductive OngoingProcedure where
  | handover
  | nssaaReauthentication
  | none
  deriving DecidableEq, Repr

/-- Replacement waits for the end of a handover or an NSSAA run. -/
@[req "REQ-23501-5.15.19-013" "REQ-23501-5.15.19-014" "REQ-23501-5.15.19-015"]
def mayReplaceNow (p : OngoingProcedure) : Bool := p == .none

/-! ## Clause 5.15.20: change of the Network Slice instance -/

/-- A PDU session with the NSI it was selected with. -/
structure InstanceSession where
  id : Nat
  nsi : NsiId
  deriving DecidableEq, Repr

/-- When an instance is congested or no longer available, as notified by the
NSSF on subscription, the AMF deletes its NSI ID and has the SMFs release the
affected sessions so that another instance can serve the S-NSSAI. -/
@[req "REQ-23501-5.15.20-001" "REQ-23501-5.15.20-002" "REQ-23501-5.15.20-003"]
def onInstanceUnavailable (lost : NsiId) (serving : ServingInstance) (s : Snssai)
    (sessions : List InstanceSession) : ServingInstance × List Nat :=
  (if serving s = some lost then serving.select s none else serving,
    (sessions.filter (·.nsi == lost)).map (·.id))

end FiveGLean.TS23501.Slicing
