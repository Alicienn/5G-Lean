/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Selection

/-!
# TS 23.501: slicing in roaming, EPC interworking, access stratum NSSAI and NSSAA

Computable model of clauses 5.15.6 to 5.15.10: slices in roaming, interworking
with EPC, restrictions per Tracking Area, the Access Stratum Connection
Establishment NSSAI Inclusion Mode, and Network Slice-Specific Authentication
and Authorization.
-/

namespace FiveGLean.TS23501.Slicing

open FiveGLean.Spec
open FiveGLean.TS23003.Slicing (Snssai)

/-! ## Clause 5.15.6: network slicing support for roaming -/

/-- The AMF may choose the VPLMN values used and their mapping to the
Subscribed S-NSSAIs, according to operator policy. -/
@[req "REQ-23501-5.15.6-001" "REQ-23501-5.15.6-003"]
def vplmnEntries (policy : Snssai → Snssai) (subscribed : List Subscribed) : List NssaiEntry :=
  subscribed.map fun s =>
    { snssai := policy s.snssai, mapped := [s.snssai], nssrg := s.nssrg }

/-- Each VPLMN entry maps back to exactly its subscribed value. -/
theorem vplmnEntries_mapped (p subs) :
    (vplmnEntries p subs).flatMap (·.mapped) = subs.map (·.snssai) := by
  induction subs with
  | nil => rfl
  | cons s t ih =>
    simp only [vplmnEntries, List.map_cons, List.flatMap_cons, List.singleton_append] at ih ⊢
    rw [ih]

/-- Home-routed selection: the slice instance and the V-SMF and H-SMF are
chosen from the analytics of the VPLMN and of the HPLMN. -/
@[req "REQ-23501-5.15.6-002" "REQ-23501-5.15.6-004"]
def chooseHomeRouted {α : Type} (vLoad hLoad : α → Nat) (candidates : List α) : Option α :=
  chooseByLoad (fun x => vLoad x + hLoad x) candidates

/-- The notifications the NSSF of the VPLMN subscribes to at the HPLMN NSSF. -/
inductive HplmnNotification where
  | replacementNeeded
  | instanceCongestedOrUnavailable
  deriving DecidableEq, Repr

/-- Both notifications are subscribed. -/
@[req "REQ-23501-5.15.6-005" "REQ-23501-5.15.6-006"]
def vNssfSubscriptions : List HplmnNotification :=
  [.replacementNeeded, .instanceCongestedOrUnavailable]

theorem vNssfSubscriptions_complete (n : HplmnNotification) : n ∈ vNssfSubscriptions := by
  cases n <;> simp [vNssfSubscriptions]

/-! ## Clause 5.15.7: interworking with EPC -/

/-- How the MME is selected in EPC: with Dedicated Core Networks a UE may give
the RAN a DCN-ID. -/
@[req "REQ-23501-5.15.7.1-001" "REQ-23501-5.15.7.1-002"]
def mmeSelection {α : Type} (dcnMme : Nat → Option α) (default : α) (dcnId : Option Nat) : α :=
  (dcnId.bind dcnMme).getD default

/-- The PCO sent to the SMF+PGW-C for a PDN connection. -/
@[req "REQ-23501-5.15.7.1-003"]
structure SliceProtocolOptions where
  snssai : Snssai
  pduSessionId : Nat
  deriving DecidableEq, Repr

/-- The S-NSSAI an SMF+PGW-C selects for an APN: the one the UE provides when it
is mapped to a subscribed S-NSSAI that is not subject to NSSAA, otherwise
another subscribed one the APN supports. -/
@[req "REQ-23501-5.15.7.1-004"]
def smfPgwSelect (supportedForApn : List Snssai) (subscribed : List Subscribed)
    (ue : Option Snssai) : Option Snssai :=
  let eligible := supportedForApn.filter fun s =>
    subscribed.any fun e => e.snssai == s && !e.nssaaRequired
  (ue.filter eligible.contains).or eligible.head?

theorem smfPgwSelect_not_nssaa {a subs ue s} (h : smfPgwSelect a subs ue = some s) :
    subs.any (fun e => e.snssai == s && !e.nssaaRequired) = true := by
  simp only [smfPgwSelect] at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · have := (Option.filter_eq_some_iff.mp h).2
    exact (List.mem_filter.mp (List.contains_iff_mem.mp this)).2
  · exact (List.mem_filter.mp (List.mem_of_mem_head? h)).2

/-- An SMF+PGW-C that does not support the S-NSSAI received in the PCO may
hand over to another one supporting the DNN and the S-NSSAI. -/
@[req "REQ-23501-5.15.7.1-005"]
def redirectPgw (supportsHere : Bool) (others : List (Nat × Bool)) : Option Nat :=
  if supportsHere then none else (others.find? (·.2)).map (·.1)

/-- After a move from EPS to 5GS the AMF may have to be reallocated when it
cannot serve the S-NSSAIs of the established PDN connections. -/
@[req "REQ-23501-5.15.7.1-006" "REQ-23501-5.15.7.2-001"]
def amfReallocationNeeded (serves : Snssai → Bool) (sessions : List Snssai) : Bool :=
  !sessions.all serves

/-! ## Clause 5.15.8: availability of slices -/

/-- Availability configuration: the TAs supporting a slice (`none` when the
whole PLMN does) and operator restrictions per TA and HPLMN of the UE. -/
structure AvailabilityPolicy where
  supportedTas : Snssai → Option (List Tai)
  restrictedFor : Tai → NetworkId → Snssai → Bool

/-- Whether a UE of HPLMN `home` can use `s` in `ta`. -/
@[req "REQ-23501-5.15.8-001" "REQ-23501-5.15.8-002" "REQ-23501-5.15.8-003"
  "REQ-23501-5.15.8-005"]
def AvailabilityPolicy.available (p : AvailabilityPolicy) (ta : Tai) (home : NetworkId)
    (s : Snssai) : Bool :=
  (match p.supportedTas s with
    | none => true
    | some tas => tas.contains ta) && !p.restrictedFor ta home s

/-- A restriction always wins over the supported TA list. -/
theorem restricted_unavailable (p : AvailabilityPolicy) (ta h s)
    (r : p.restrictedFor ta h s = true) : p.available ta h s = false := by
  simp [AvailabilityPolicy.available, r]

/-- The per-TA restrictions the NSSF provides to the AMFs of an AMF Set, at
setup and whenever they change. -/
@[req "REQ-23501-5.15.8-004"]
def restrictionPush (old new : List (Tai × NetworkId × Snssai)) (setup : Bool) :
    Option (List (Tai × NetworkId × Snssai)) :=
  if setup || old != new then some new else none

/-! ## Clause 5.15.9: NSSAI in the Access Stratum -/

/-- The Access Stratum Connection Establishment NSSAI Inclusion Mode. -/
@[req "REQ-23501-5.15.9-001"]
inductive InclusionMode where
  | a
  | b
  | c
  | d
  deriving DecidableEq, Repr

/-- What causes the connection. -/
inductive ConnectionCause where
  | serviceRequest (triggering : List Snssai)
  | periodicOrCapabilityUpdate
  | mobilityOrInitialRegistration
  deriving DecidableEq, Repr

/-- The NSSAI the UE puts in the Access Stratum Connection Establishment. -/
@[req "REQ-23501-5.15.9-002" "REQ-23501-5.15.9-003" "REQ-23501-5.15.9-004"
  "REQ-23501-5.15.9-005"]
def asNssai (m : InclusionMode) (cause : ConnectionCause) (allowed requested : List Snssai) :
    Option (List Snssai) :=
  match m, cause with
  | .d, _ => none
  | _, .mobilityOrInitialRegistration => some requested
  | .a, _ => if allowed.isEmpty then none else some allowed
  | .b, .serviceRequest t => some t
  | .b, .periodicOrCapabilityUpdate => some allowed
  | .c, _ => none

/-- In modes a, b and c the Requested NSSAI is included at Mobility
Registration Update and Initial Registration. -/
@[req "REQ-23501-5.15.9-006"]
theorem asNssai_registration (m : InclusionMode) (al r : List Snssai) (h : m ≠ .d) :
    asNssai m .mobilityOrInitialRegistration al r = some r := by
  cases m <;> first | rfl | exact absurd rfl h

theorem asNssai_private (cause al r) : asNssai .d cause al r = none := by
  cases cause <;> rfl

/-- The mode the UE stores, per PLMN and access type. -/
@[req "REQ-23501-5.15.9-007"]
abbrev ModeStore := NetworkId → Access → Option InclusionMode

/-- Non-3GPP and wireline access kinds, which have their own default mode. -/
inductive AccessTechnology where
  | threeGpp
  | untrustedNon3gpp
  | trustedNon3gpp
  | w5gan
  deriving DecidableEq, Repr

/-- Default mode of operation. -/
@[req "REQ-23501-5.15.9-009" "REQ-23501-5.15.9-010" "REQ-23501-5.15.9-011"
  "REQ-23501-5.15.9-012"]
def defaultMode : AccessTechnology → InclusionMode
  | .threeGpp => .d
  | .untrustedNon3gpp => .b
  | .trustedNon3gpp => .d
  | .w5gan => .b

/-- The mode in use: the one provided, else an operator preconfiguration in the
HPLMN (mode c), else the default. -/
@[req "REQ-23501-5.15.9-013"]
def effectiveMode (provided : Option InclusionMode) (hplmnPreconfiguredC inHplmn : Bool)
    (t : AccessTechnology) : InclusionMode :=
  provided.getD (if hplmnPreconfiguredC && inHplmn then .c else defaultMode t)

/-- Without an HPLMN indication in the subscription data, the serving AMF only
instructs mode d on 3GPP access. -/
@[req "REQ-23501-5.15.9-008"]
def instructedMode (hplmnAllowsRrcNssai : Bool) (t : AccessTechnology) (wanted : InclusionMode) :
    InclusionMode :=
  if t == .threeGpp && !hplmnAllowsRrcNssai then .d else wanted

theorem instructedMode_privacy (w) : instructedMode false .threeGpp w = .d := rfl

/-! ## Clause 5.15.10: Network Slice-Specific Authentication and Authorization -/

/-- The UE's support indicated in its 5GMM Core Network Capability. -/
@[req "REQ-23501-5.15.10-002" "REQ-23501-5.15.10-004"]
structure NssaaCapability where
  nssaa : Bool
  remoteProvisioning : Bool := false
  deriving DecidableEq, Repr

/-- How the AMF treats a requested subscribed S-NSSAI. -/
inductive NssaaDecision where
  | allow
  | authenticate
  | rejectForPlmn
  deriving DecidableEq, Repr

/-- NSSAA is performed for the S-NSSAIs subject to it; for a UE without the
feature they are rejected for the PLMN and the procedure is not triggered. -/
@[req "REQ-23501-5.15.10-001" "REQ-23501-5.15.10-003"]
def nssaaDecision (cap : NssaaCapability) (subjectToNssaa : Bool) : NssaaDecision :=
  if !subjectToNssaa then .allow
  else if cap.nssaa then .authenticate else .rejectForPlmn

theorem nssaaDecision_unsupported (b) : nssaaDecision ⟨false, b⟩ true = .rejectForPlmn := rfl

/-- A UE provisioned with NSSAA credentials over the user plane needs a PDU
session on an S-NSSAI and DNN that reach the provisioning server. -/
@[req "REQ-23501-5.15.10-005"]
def provisioningPath (cap : NssaaCapability) (options : List (Snssai × String))
    (reaches : Snssai × String → Bool) : Option (Snssai × String) :=
  if cap.remoteProvisioning then options.find? reaches else none

/-- The NSSAA state of the AMF's UE context, per HPLMN S-NSSAI. -/
abbrev NssaaContext := Snssai → NssaaStatus

/-- Record a result. -/
def NssaaContext.record (c : NssaaContext) (s : Snssai) (r : NssaaStatus) : NssaaContext :=
  fun t => if t = s then r else c t

/-- The status is retained over periodic and mobility registrations while the
UE stays RM-REGISTERED, and dropped when it leaves that state. -/
@[req "REQ-23501-5.15.10-008"]
def NssaaContext.afterRmEvent (c : NssaaContext) (stillRegistered : Bool) : NssaaContext :=
  if stillRegistered then c else fun _ => .notStarted

/-- Whether an authentication must be (re)run: a retained result avoids it,
unless the AAA server challenges the UE. -/
@[req "REQ-23501-5.15.10-009"]
def mustAuthenticate (c : NssaaContext) (s : Snssai) (aaaChallenge : Bool) : Bool :=
  aaaChallenge || c s == .notStarted

theorem retained_result_not_rerun (c : NssaaContext) (s : Snssai) :
    mustAuthenticate (c.record s .success) s false = false := by
  simp [mustAuthenticate, NssaaContext.record]

/-- Consequence of a failure or revocation on the Allowed NSSAI of one access. -/
structure NssaaUpdate where
  allowed : List Snssai
  releaseSessions : List Nat
  deregister : Bool
  deriving DecidableEq, Repr

/-- Remove the failed or revoked S-NSSAIs from the Allowed NSSAI of an access,
release their PDU sessions, add the default S-NSSAIs when nothing is left, and
deregister when even that is impossible. -/
@[req "REQ-23501-5.15.10-006" "REQ-23501-5.15.10-007" "REQ-23501-5.15.10-010"]
def applyNssaaFailure (allowed defaults : List Snssai) (failed : Snssai → Bool)
    (sessions : List SliceSession) : NssaaUpdate :=
  let kept := allowed.filter fun s => !failed s
  let result := if kept.isEmpty then defaults.filter (fun s => !failed s) else kept
  { allowed := result
    releaseSessions := (sessions.filter fun s => failed s.snssai).map (·.id)
    deregister := result.isEmpty }

/-- A failed S-NSSAI is never left in the Allowed NSSAI. -/
theorem applyNssaaFailure_removes (al df f ss) :
    ∀ s ∈ (applyNssaaFailure al df f ss).allowed, f s = false := by
  intro s hs
  simp only [applyNssaaFailure] at hs
  split at hs <;> simpa using (List.mem_filter.mp hs).2

end FiveGLean.TS23501.Slicing
