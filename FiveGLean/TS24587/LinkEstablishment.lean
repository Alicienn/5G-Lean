/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.Authorization
import FiveGLean.TS24587.IE
import FiveGLean.TS24554.Retransmission

/-!
# TS 24.587 clause 6.1.2.2: establishing a PC5 unicast link

The initiating UE checks its preconditions, builds the DIRECT LINK ESTABLISHMENT REQUEST and
supervises it with T5000. A request without target user info (V2X service oriented
establishment) may be answered by several target UEs, each giving its own link. The target
UE accepts or rejects. Security mode control and authentication are in `SecurityMode` and
`Authentication`; the composed exchange is in `TwoUe`.
-/

namespace FiveGLean.TS24587.Link

open FiveGLean.TS24554.IE (Policy)
open FiveGLean.TS24554.Link (Supervision)
open FiveGLean.TS24587.IE (Cause PolicyPair IpAddressConfiguration)

/-- An application layer ID. -/
abbrev AppId := Nat

/-- A policy pair asks for protection when its integrity policy is "required" or
"preferred". -/
def wantsIntegrity (p : Policy) : Bool := p == .required || p == .preferred

/-- Two policies cannot be served by one link: one needs protection, the other excludes it. -/
def compatible (a b : Policy) : Bool :=
  !((a == .required && b == .notNeeded) || (a == .notNeeded && b == .required))

theorem compatible_symm (a b : Policy) : compatible a b = compatible b a := by
  cases a <;> cases b <;> decide

/-- An established link, as recorded in a UE. -/
structure LinkCtx where
  linkId : Nat
  ownL2 : L2Id
  peerL2 : L2Id
  peerApp : Option AppId
  services : List ServiceId
  ipData : Bool
  policy : PolicyPair
  deriving Repr, DecidableEq

/-! ## Initiation by the initiating UE (clause 6.1.2.2.2) -/

/-- What the upper layers ask for. -/
structure UpperRequest where
  services : List ServiceId
  /-- The target's application layer ID, for a UE oriented establishment. -/
  targetApp : Option AppId
  ipData : Bool := false
  deriving Repr, DecidableEq

structure InitiatorConfig where
  appId : AppId
  ownL2 : L2Id
  /-- Destination layer-2 ID: the target's unicast one or the broadcast one. -/
  destL2 : Option L2Id
  destIsUnicast : Bool := false
  unicastMode : Bool := true
  authorisation : Authorisation := { servingPlmn := true }
  serving : Serving := .served
  inNonOperatorArea : Bool := false
  maxLinks : Nat := 8
  policy : PolicyPair := ⟨.required, .preferred⟩
  capabilities : Nat := 0x07
  nonce : Nat := 0
  msbSessId : Nat := 0
  /-- An existing K NRP for the target UE. -/
  knrpId : Option Nat := none
  /-- The NR Tx profile of the initial signalling of the services, if any. -/
  txProfile : Option Nat := none
  /-- The service of ranging and sidelink positioning, if configured. -/
  rangingService : Option ServiceId := none
  maxRetransmissions : Nat := 3
  deriving Repr, DecidableEq

/-- There is no link for this pair of application layer IDs, or the existing one cannot serve
the request: a different network layer protocol, or a security policy that is not
compatible. -/
@[req "REQ-24587-6.1.2.2.2-030" "REQ-24587-6.1.2.2.2-031"]
def needsNewLink (links : List LinkCtx) (r : UpperRequest) (policy : PolicyPair) : Bool :=
  (links.filter (fun l => r.targetApp.isSome && l.peerApp == r.targetApp)).all fun l =>
    l.ipData != r.ipData || !compatible l.policy.integrity policy.integrity ||
    !compatible l.policy.ciphering policy.ciphering

theorem needsNewLink_none (r : UpperRequest) (p : PolicyPair) : needsNewLink [] r p = true := rfl

/-- The source layer-2 ID is not used by another link to the same destination. -/
@[req "REQ-24587-6.1.2.2.2-004"]
def sourceL2Free (links : List LinkCtx) (c : InitiatorConfig) : Bool :=
  links.all fun l => !(l.ownL2 == c.ownL2 && some l.peerL2 == c.destL2)

/-- All the preconditions: an upper layer request, unicast mode, a destination layer-2 ID, a
free source layer-2 ID, authorisation, a need for a new link and room for it. -/
@[req "REQ-24587-6.1.2.2.2-001" "REQ-24587-6.1.2.2.2-002" "REQ-24587-6.1.2.2.2-003"
  "REQ-24587-6.1.2.2.2-005"]
def mayInitiate (c : InitiatorConfig) (links : List LinkCtx) (r : UpperRequest) : Bool :=
  !r.services.isEmpty && c.unicastMode && c.destL2.isSome && sourceL2Free links c &&
  authorised c.authorisation c.serving c.inNonOperatorArea &&
  needsNewLink links r c.policy && decide (links.length < c.maxLinks)

/-- The number of links stays within the maximum. -/
@[req "REQ-24587-6.1.2.2.2-032"]
theorem mayInitiate_room (c : InitiatorConfig) (links : List LinkCtx) (r : UpperRequest)
    (h : mayInitiate c links r = true) : links.length < c.maxLinks := by
  simp only [mayInitiate, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

structure Request where
  seq : Nat
  services : List ServiceId
  sourceApp : AppId
  targetApp : Option AppId
  /-- Key establishment information container, provided by the upper layers. -/
  keyContainer : Bool
  nonce1 : Option Nat
  msbSessId : Option Nat
  knrpId : Option Nat
  capabilities : Nat
  policy : PolicyPair
  rsppMetadata : Bool
  deriving Repr, DecidableEq

/-- The security material goes with the request when the signalling integrity policy is
"required" or "preferred". -/
@[req "REQ-24587-6.1.2.2.2-011" "REQ-24587-7.3.1.3-001"]
def keyContainerIncluded (p : PolicyPair) (optIn : Bool) : Bool :=
  wantsIntegrity p.integrity || (p.integrity == .notNeeded && optIn)

@[req "REQ-24587-6.1.2.2.2-012" "REQ-24587-7.3.1.4-001"]
def nonce1Of (p : PolicyPair) (nonce : Nat) : Option Nat :=
  if wantsIntegrity p.integrity then some nonce else none

@[req "REQ-24587-6.1.2.2.2-014" "REQ-24587-7.3.1.5-001"]
def msbOf (p : PolicyPair) (msb : Nat) : Option Nat :=
  if wantsIntegrity p.integrity then some msb else none

/-- The target user info is included when the upper layers give it or the destination layer-2
ID is the target's unicast one. -/
@[req "REQ-24587-6.1.2.2.2-010" "REQ-24587-7.3.1.2-001"]
def targetInfoOf (c : InitiatorConfig) (r : UpperRequest) (unicastPeer : Option AppId) :
    Option AppId :=
  r.targetApp <|> (if c.destIsUnicast then unicastPeer else none)

/-- A K NRP ID may be included when the UE has a K NRP for the target. -/
@[req "REQ-24587-6.1.2.2.2-015" "REQ-24587-7.3.1.6-001"]
def knrpIdOf (c : InitiatorConfig) (include_ : Bool) : Option Nat :=
  if include_ then c.knrpId else none

/-- The policies of the services served by one link must be compatible with each other. -/
@[req "REQ-24587-6.1.2.2.2-017"]
def servicePoliciesCompatible (ps : List Policy) : Bool :=
  ps.all fun a => ps.all fun b => compatible a b

/-- The RSPP metadata accompanies the ranging and sidelink positioning service. -/
@[req "REQ-24587-6.1.2.2.2-018"]
def rsppIncluded (c : InitiatorConfig) (services : List ServiceId) : Bool :=
  c.rangingService.any (services.contains ·)

/-- The DIRECT LINK ESTABLISHMENT REQUEST: source user info, V2X service identifiers,
capabilities and signalling security policy, with the conditional parameters. -/
@[req "REQ-24587-6.1.2.2.2-007" "REQ-24587-6.1.2.2.2-008" "REQ-24587-6.1.2.2.2-009"
  "REQ-24587-6.1.2.2.2-013"]
def buildRequest (c : InitiatorConfig) (r : UpperRequest) (seq : Nat)
    (unicastPeer : Option AppId) : Request :=
  { seq, services := r.services, sourceApp := c.appId,
    targetApp := targetInfoOf c r unicastPeer,
    keyContainer := keyContainerIncluded c.policy false, nonce1 := nonce1Of c.policy c.nonce,
    msbSessId := msbOf c.policy c.msbSessId, knrpId := knrpIdOf c true,
    capabilities := c.capabilities, policy := c.policy,
    rsppMetadata := rsppIncluded c r.services }

/-- The request carries the signalling security policy of the initiating UE. -/
@[req "REQ-24587-6.1.2.2.2-016"]
theorem buildRequest_policy (c : InitiatorConfig) (r : UpperRequest) (s : Nat)
    (p : Option AppId) : (buildRequest c r s p).policy = c.policy := rfl

/-- What goes to the lower layers with the request. -/
structure Transmission where
  srcL2 : L2Id
  dstL2 : L2Id
  txProfile : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.2.2-019" "REQ-24587-6.1.2.2.2-020" "REQ-24587-6.1.2.2.2-021"]
def transmissionOf (c : InitiatorConfig) : Option Transmission :=
  c.destL2.map fun d => ⟨c.ownL2, d, c.txProfile⟩

/-- One establishment in progress. -/
structure Pending where
  request : Request
  timer : Supervision
  /-- Accepting peers heard so far: their source layer-2 IDs. -/
  answered : List L2Id := []
  deriving Repr, DecidableEq

structure Initiator where
  pending : Option Pending := none
  links : List LinkCtx := []
  /-- The link identifier given next. -/
  nextLink : Nat := 1
  nextSeq : Nat := 0
  deriving Repr, DecidableEq

/-- Starting the procedure: the request, T5000 running. A second request to the same target
application layer ID is not sent while T5000 runs. -/
@[req "REQ-24587-6.1.2.2.2-022"]
def start (c : InitiatorConfig) (s : Initiator) (r : UpperRequest)
    (unicastPeer : Option AppId := none) : Option (Initiator × Request) :=
  if s.pending.any (fun p => p.timer.isRunning &&
      p.request.targetApp == targetInfoOf c r unicastPeer) then none
  else if s.pending.isSome then none
  else if !mayInitiate c s.links r then none
  else
    let q := buildRequest c r s.nextSeq unicastPeer
    some ({ s with pending := some ⟨q, .start, []⟩, nextSeq := (s.nextSeq + 1) % 256 }, q)

theorem start_needs_preconditions (c : InitiatorConfig) (s s' : Initiator) (r : UpperRequest)
    (u : Option AppId) (q : Request) (h : start c s r u = some (s', q)) :
    mayInitiate c s.links r = true := by
  unfold start at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp_all

/-! ## Completion by the initiating UE (clause 6.1.2.2.4) -/

/-- What an ACCEPT carries, with the layer-2 IDs it arrived with. -/
structure Accept where
  sourceApp : AppId
  srcL2 : L2Id
  dstL2 : L2Id
  services : List ServiceId
  /-- The IP address configuration of the target, when IP is used. -/
  ipConfig : Option IpAddressConfiguration := none
  linkLocal : Option Nat := none
  deriving Repr, DecidableEq

/-- What the lower layers get after an ACCEPT. -/
structure LinkToLowerLayers where
  linkId : Nat
  pqfis : List Nat
  userPlaneProtection : Bool
  srcL2 : L2Id
  dstL2 : L2Id
  deriving Repr, DecidableEq

/-- Each ACCEPT from a new peer creates its own link context with a unique link identifier.
With target user info the first one stops T5000; without it the initiating UE may keep T5000
running to collect more. -/
@[req "REQ-24587-6.1.2.2.4-001" "REQ-24587-6.1.2.2.4-002" "REQ-24587-6.1.2.2.4-003"
  "REQ-24587-6.1.2.2.4-004"]
def onAccept (s : Initiator) (a : Accept) : Initiator × Option LinkToLowerLayers :=
  match s.pending with
  | none => (s, none)
  | some p =>
    if p.answered.contains a.srcL2 then (s, none)
    else
      let ctx : LinkCtx :=
        { linkId := s.nextLink, ownL2 := a.dstL2, peerL2 := a.srcL2,
          peerApp := some a.sourceApp, services := a.services,
          ipData := a.ipConfig.isSome, policy := p.request.policy }
      let pending := if p.request.targetApp.isSome then none
        else some { p with answered := a.srcL2 :: p.answered }
      ({ s with links := ctx :: s.links, nextLink := s.nextLink + 1, pending },
       some ⟨s.nextLink, [], wantsIntegrity p.request.policy.integrity, a.dstL2, a.srcL2⟩)

/-- The established link is what is used from then on, and the lower layers get its link
identifier and layer-2 IDs. -/
@[req "REQ-24587-6.1.2.2.4-005" "REQ-24587-6.1.2.2.4-006" "REQ-24587-6.1.2.2.4-007"
  "REQ-24587-6.1.2.2.4-008"]
theorem onAccept_link (s : Initiator) (a : Accept) (s' : Initiator) (o : LinkToLowerLayers)
    (h : onAccept s a = (s', some o)) :
    ∃ ctx ∈ s'.links, ctx.linkId = o.linkId ∧ ctx.peerL2 = o.dstL2 ∧ ctx.ownL2 = o.srcL2 := by
  unfold onAccept at h
  cases hp : s.pending with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    split at h
    · simp at h
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp

/-- The activation of user plane protection is reported when protection applies. -/
@[req "REQ-24587-6.1.2.2.4-009"]
theorem onAccept_protection (s : Initiator) (a : Accept) (s' : Initiator)
    (o : LinkToLowerLayers) (p : Pending) (hp : s.pending = some p)
    (h : onAccept s a = (s', some o)) :
    o.userPlaneProtection = wantsIntegrity p.request.policy.integrity := by
  unfold onAccept at h
  simp only [hp] at h
  split at h
  · simp at h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rfl

/-- A UE oriented establishment is over after one ACCEPT; a service oriented one is not. -/
theorem onAccept_keeps_oriented (s : Initiator) (a : Accept) (p : Pending)
    (hp : s.pending = some p) (hn : p.answered.contains a.srcL2 = false) :
    (onAccept s a).1.pending.isSome = p.request.targetApp.isNone := by
  unfold onAccept
  simp only [hp, hn]
  cases h : p.request.targetApp <;> simp

/-- The link identifiers of a UE are distinct and below the next one. -/
def IdsFresh (s : Initiator) : Prop :=
  (s.links.map (·.linkId)).Nodup ∧ ∀ l ∈ s.links, l.linkId < s.nextLink

theorem onAccept_idsFresh (s : Initiator) (a : Accept) (h : IdsFresh s) :
    IdsFresh (onAccept s a).1 := by
  cases hp : s.pending with
  | none => simpa [onAccept, hp] using h
  | some p =>
    cases hd : p.answered.contains a.srcL2 with
    | true => simpa only [onAccept, hp, hd, ite_true] using h
    | false =>
      obtain ⟨hn, hl⟩ := h
      simp only [onAccept, hp, hd, Bool.false_eq_true, ite_false]
      refine ⟨?_, ?_⟩
      · refine List.nodup_cons.2 ⟨fun hm => ?_, hn⟩
        obtain ⟨l, hm, e⟩ := List.mem_map.1 hm
        have := hl l hm
        simp only at e
        omega
      · intro l hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hl l hm)

/-- A duplicate ACCEPT from the same peer creates no second link. -/
theorem onAccept_duplicate (s : Initiator) (a : Accept) (p : Pending)
    (hp : s.pending = some p) (h : p.answered.contains a.srcL2 = true) :
    onAccept s a = (s, none) := by
  unfold onAccept; simp only [hp, h, ite_true]

/-- T5011 starts when a service of the link needs privacy. -/
@[req "REQ-24587-6.1.2.2.4-010"]
def startsPrivacyTimer (privacyServices services : List ServiceId) : Bool :=
  services.any (privacyServices.contains ·)

/-! ## Abnormal cases at the initiating UE (clause 6.1.2.2.6.1) -/

inductive Outcome where
  | retransmit (q : Request)
  /-- The procedure is aborted; the upper layer may be told. -/
  | aborted (targeted : Bool)
  /-- A service oriented establishment that received ACCEPTs: left to the implementation. -/
  | implementationChoice
  | none
  deriving Repr, DecidableEq

/-- T5000 expiry: the request is retransmitted until the maximum; then the procedure is
aborted and the upper layer may be told that the target, or no target, is reachable. -/
@[req "REQ-24587-6.1.2.2.6.1-001" "REQ-24587-6.1.2.2.6.1-002" "REQ-24587-6.1.2.2.6.1-003"
  "REQ-24587-6.1.2.2.6.1-004"]
def onT5000 (c : InitiatorConfig) (s : Initiator) : Initiator × Outcome :=
  match s.pending with
  | .none => (s, .none)
  | some p =>
    if p.answered.isEmpty then
      match p.timer.expire c.maxRetransmissions with
      | .aborted => ({ s with pending := .none }, .aborted p.request.targetApp.isSome)
      | t => ({ s with pending := some { p with timer := t } }, .retransmit p.request)
    else (s, .implementationChoice)

/-- A service oriented establishment with no answer is aborted after the last
retransmission. -/
@[req "REQ-24587-10.3-001"]
theorem oriented_aborts (c : InitiatorConfig) (s : Initiator) (p : Pending)
    (hp : s.pending = some p) (ha : p.answered = []) (ht : p.timer = .running c.maxRetransmissions)
    (hn : p.request.targetApp = none) : (onT5000 c s).2 = .aborted false := by
  simp [onT5000, hp, ha, ht, hn, Supervision.expire]

/-- When the need for the link disappears the procedure is aborted. -/
@[req "REQ-24587-6.1.2.2.6.1-005"]
def onNeedGone (s : Initiator) : Initiator := { s with pending := none }

/-- An aborted establishment deactivates the security protection and deletes the security
context. -/
@[req "REQ-24587-6.1.2.2.6.1-006" "REQ-24587-6.1.2.2.6.1-007"]
def deactivatesOnAbort : Outcome → Bool
  | .aborted _ => true
  | _ => false

/-- `n` expiries of T5000 with no answer. -/
def t5000Expiries (c : InitiatorConfig) : Nat → Initiator → Initiator × List Request
  | 0, s => (s, [])
  | n + 1, s =>
    let (s₁, o) := onT5000 c s
    let (s₂, qs) := t5000Expiries c n s₁
    (s₂, (match o with | .retransmit q => [q] | _ => []) ++ qs)

theorem t5000Expiries_aborts (c : InitiatorConfig) (s : Initiator) (p : Pending)
    (k : Nat) (hp : s.pending = some p) (ha : p.answered = []) (ht : p.timer = .running k)
    (hk : k ≤ c.maxRetransmissions) :
    (t5000Expiries c (c.maxRetransmissions - k + 1) s).1.pending = none := by
  generalize hm : c.maxRetransmissions - k = m
  induction m generalizing s p k with
  | zero =>
    have : ¬ k < c.maxRetransmissions := by omega
    simp [t5000Expiries, onT5000, hp, ha, ht, Supervision.expire, this]
  | succ m ih =>
    have hlt : k < c.maxRetransmissions := by omega
    have step : onT5000 c s =
        ({ s with pending := some { p with timer := .running (k + 1) } },
         .retransmit p.request) := by
      simp [onT5000, hp, ha, ht, Supervision.expire, hlt]
    rw [t5000Expiries, step]
    exact ih { s with pending := some { p with timer := .running (k + 1) } }
      { p with timer := .running (k + 1) } (k + 1) rfl ha rfl (by omega) (by omega)

/-- A request that nobody answers is retransmitted a bounded number of times and then given
up. -/
theorem unanswered_establishment_ends (c : InitiatorConfig) (s : Initiator) (r : UpperRequest)
    (u : Option AppId) (s' : Initiator) (q : Request) (h : start c s r u = some (s', q)) :
    (t5000Expiries c (c.maxRetransmissions + 1) s').1.pending = none := by
  have hs : s' = ({ s with
      pending := some (Pending.mk q Supervision.start []),
      nextSeq := (s.nextSeq + 1) % 256 } : Initiator) := by
    unfold start at h
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  subst hs
  simpa using t5000Expiries_aborts c _ (Pending.mk q Supervision.start []) 0 rfl rfl rfl
    (Nat.zero_le _)

/-! ## Acceptance by the target UE (clause 6.1.2.2.3) -/

structure TargetConfig where
  appId : AppId
  /-- The V2X services the UE is interested in. -/
  interests : List ServiceId
  /-- Whether the UE role in the RSPP metadata matches. -/
  roleMatches : Bool := true
  rangingService : Option ServiceId := none
  /-- The UE is allowed to accept, by operator policy and configuration. -/
  allowed : Bool := true
  maxLinks : Nat := 8
  /-- The layer-2 ID the UE assigns to the link. -/
  linkL2 : L2Id
  policy : PolicyPair := ⟨.preferred, .preferred⟩
  ipv6AllocationSupported : Bool := false
  congested : Bool := false
  /-- K NRPs the UE holds, by identifier. -/
  knrpIds : List Nat := []
  deriving Repr, DecidableEq

/-- The request concerns the UE: it names it, or names nobody and the UE is interested, and
for ranging the role matches. -/
def concerns (c : TargetConfig) (q : Request) : Bool :=
  (match q.targetApp with
    | some a => a == c.appId
    | none => q.services.any (c.interests.contains ·)) &&
  (!c.rangingService.any (q.services.contains ·) || c.roleMatches)

/-- The NR Tx profile of a service the target is interested in goes to the lower layers. -/
@[req "REQ-24587-6.1.2.2.3-001"]
def targetTxProfile (profiles : List (ServiceId × Nat)) (c : TargetConfig) : List Nat :=
  (profiles.filter fun p => c.interests.contains p.1).map (·.2)

/-- What the target does about K NRP before security mode control. -/
inductive KeyStep where
  /-- An existing K NRP, identified by the request. -/
  | useExisting (id : Nat)
  /-- A new K NRP, possibly after one or more authentication procedures. -/
  | deriveNew
  deriving Repr, DecidableEq

/-- An existing K NRP is used when the request names one the UE holds and the UE does not wish
to renew it. -/
@[req "REQ-24587-6.1.2.2.3-005" "REQ-24587-6.1.2.2.3-006" "REQ-24587-6.1.2.2.3-007"]
def keyStep (c : TargetConfig) (q : Request) (renew : Bool) : Option KeyStep :=
  if !concerns c q then none
  else match q.knrpId with
    | some k => if c.knrpIds.contains k && !renew then some (.useExisting k) else some .deriveNew
    | none => some .deriveNew

theorem keyStep_existing_held (c : TargetConfig) (q : Request) (r : Bool) (k : Nat)
    (h : keyStep c q r = some (.useExisting k)) : k ∈ c.knrpIds ∧ q.knrpId = some k := by
  unfold keyStep at h
  split at h
  · simp at h
  cases hk : q.knrpId with
  | none => simp [hk] at h
  | some j =>
    simp only [hk] at h
    split at h
    · simp only [Option.some.injEq, KeyStep.useExisting.injEq] at h
      subst h
      simp_all
    · simp at h

/-- After the key step the target initiates security mode control. It may authenticate
first. -/
@[req "REQ-24587-6.1.2.2.3-004" "REQ-24587-6.1.2.2.3-008"]
def authenticateBeforeSmc (s : KeyStep) (authenticationWanted : Bool) : Bool :=
  match s with
  | .deriveNew => true
  | .useExisting _ => authenticationWanted

/-- A request from a layer-2 ID that already has a link, or one in progress, with another user
info, type of data or security policy conflicts. -/
def conflicts (links : List LinkCtx) (q : Request) (srcL2 : L2Id) (ipData : Bool) : Bool :=
  links.any fun l => l.peerL2 == srcL2 &&
    (l.peerApp != some q.sourceApp || l.ipData != ipData || l.policy != q.policy)

/-- The reject cause, if any: not allowed, layer-2 ID conflict, lack of resources, else
accepted. -/
@[req "REQ-24587-6.1.2.2.5-001" "REQ-24587-6.1.2.2.5-002" "REQ-24587-6.1.2.2.5-003"
  "REQ-24587-6.1.2.2.5-004"]
def rejectCause (c : TargetConfig) (links : List LinkCtx) (q : Request) (srcL2 : L2Id)
    (ipData : Bool) : Option Cause :=
  if !c.allowed || (c.rangingService.any (q.services.contains ·) && !c.roleMatches) then
    some .notAllowed
  else if conflicts links q srcL2 ipData then some .layer2IdConflict
  else if decide (c.maxLinks ≤ links.length) || c.congested then some .lackOfResources
  else none

/-- Any other failure has the cause "protocol error, unspecified". -/
@[req "REQ-24587-6.1.2.2.5-005"]
def otherFailureCause : Cause := .protocolErrorUnspecified

theorem rejectCause_notAllowed (c : TargetConfig) (l : List LinkCtx) (q : Request) (s : L2Id)
    (i : Bool) (h : c.allowed = false) : rejectCause c l q s i = some .notAllowed := by
  simp [rejectCause, h]

/-- The same peer asking again with the same user info, data type and policy is processed as a
new request. -/
@[req "REQ-24587-6.1.2.2.6.2-001"]
theorem same_request_processed (links : List LinkCtx) (q : Request)
    (s : L2Id) (i : Bool)
    (h : ∀ l ∈ links, l.peerL2 = s →
      l.peerApp = some q.sourceApp ∧ l.ipData = i ∧ l.policy = q.policy) :
    conflicts links q s i = false := by
  simp only [conflicts, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and,
    Bool.not_eq_true]
  intro l hl e
  obtain ⟨h1, h2, h3⟩ := h l hl e
  simp [h1, h2, h3]

/-- The ACCEPT: source user info, the accepted services with their PQFIs and parameters, the IP
address configuration, the user plane security configuration and RSPP metadata. -/
structure AcceptContent where
  sourceApp : AppId
  services : List ServiceId
  ipConfig : Option IpAddressConfiguration
  linkLocal : Option Nat
  userPlaneProtection : Bool
  rsppMetadata : Bool
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.2.3-012" "REQ-24587-6.1.2.2.3-013" "REQ-24587-6.1.2.2.3-014"
  "REQ-24587-7.3.2.2-001"]
def ipConfigOf (c : TargetConfig) (ipData : Bool) : Option IpAddressConfiguration :=
  if !ipData then none
  else some (if c.ipv6AllocationSupported then .ipv6Router else .notSupported)

/-- A link local IPv6 address is included when allocation is not supported and the security
mode complete message carried one. -/
@[req "REQ-24587-6.1.2.2.3-015" "REQ-24587-7.3.2.3-001"]
def linkLocalOf (config : Option IpAddressConfiguration) (peerSentOne : Bool) (own : Nat) :
    Option Nat :=
  if config == some .notSupported && peerSentOne then some own else none

@[req "REQ-24587-6.1.2.2.3-009" "REQ-24587-6.1.2.2.3-010" "REQ-24587-6.1.2.2.3-011"
  "REQ-24587-6.1.2.2.3-016"]
def buildAccept (c : TargetConfig) (q : Request) (ipData peerSentLinkLocal : Bool)
    (userProtection : Bool) (ownLinkLocal : Nat) : AcceptContent :=
  { sourceApp := c.appId,
    services := q.services.filter (c.interests.contains ·),
    ipConfig := ipConfigOf c ipData,
    linkLocal := linkLocalOf (ipConfigOf c ipData) peerSentLinkLocal ownLinkLocal,
    userPlaneProtection := userProtection,
    rsppMetadata := c.rangingService.any (q.services.contains ·) }

/-- The ACCEPT carries RSPP metadata for the ranging service. -/
@[req "REQ-24587-6.1.2.2.3-017"]
theorem accept_rspp (c : TargetConfig) (q : Request) (i l u : Bool) (a : Nat) :
    (buildAccept c q i l u a).rsppMetadata = c.rangingService.any (q.services.contains ·) := rfl

/-- A target UE and the links it holds. -/
structure Target where
  links : List LinkCtx := []
  nextLink : Nat := 1
  deriving Repr, DecidableEq

/-- On accepting, the target assigns a link identifier and a new layer-2 ID, creates the
context and stores the layer-2 IDs; the older link with the same peer is deleted only once
the new one is established. -/
@[req "REQ-24587-6.1.2.2.3-002" "REQ-24587-6.1.2.2.3-003" "REQ-24587-6.1.2.2.6.2-002"]
def establishTarget (c : TargetConfig) (s : Target) (q : Request) (srcL2 : L2Id)
    (ipData : Bool) : Target × LinkCtx :=
  let ctx : LinkCtx :=
    { linkId := s.nextLink, ownL2 := c.linkL2, peerL2 := srcL2, peerApp := some q.sourceApp,
      services := q.services, ipData, policy := q.policy }
  ({ links := ctx :: s.links.filter (fun l => !(l.peerL2 == srcL2 && l.peerApp == ctx.peerApp)),
     nextLink := s.nextLink + 1 }, ctx)

/-- What accompanies the ACCEPT to the lower layers, and T5011 for privacy. -/
@[req "REQ-24587-6.1.2.2.3-018" "REQ-24587-6.1.2.2.3-019" "REQ-24587-6.1.2.2.3-020"
  "REQ-24587-6.1.2.2.3-021"]
def acceptToLowerLayers (ctx : LinkCtx) (pqfis : List Nat) : LinkToLowerLayers :=
  ⟨ctx.linkId, pqfis, wantsIntegrity ctx.policy.integrity, ctx.ownL2, ctx.peerL2⟩

@[req "REQ-24587-6.1.2.2.3-022"]
theorem acceptToLowerLayers_protection (ctx : LinkCtx) (p : List Nat) :
    (acceptToLowerLayers ctx p).userPlaneProtection = wantsIntegrity ctx.policy.integrity := rfl

/-! ## The reject at both ends (clause 6.1.2.2.5) -/

/-- What the lower layer is told after a reject: the two layer-2 IDs, and to deactivate the
protection and delete the security context. -/
structure Deactivation where
  sourceL2 : L2Id
  destinationL2 : L2Id
  deleteContext : Bool
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.2.5-006" "REQ-24587-6.1.2.2.5-007"]
def afterReject (targetL2 initiatorL2 : L2Id) : Deactivation := ⟨targetL2, initiatorL2, true⟩

/-- After a reject with these causes the same target is not tried again for a period T. -/
def backsOff (c : Cause) : Bool := c == .notAllowed || c == .lackOfResources

/-- The initiating UE, on a reject to a UE oriented request: T5000 stops, the procedure is
aborted and the protection deactivated. -/
@[req "REQ-24587-6.1.2.2.5-008" "REQ-24587-6.1.2.2.5-009" "REQ-24587-6.1.2.2.5-010"
  "REQ-24587-6.1.2.2.5-011"]
def onReject (s : Initiator) (c : Cause) : Initiator × Bool × Bool :=
  match s.pending with
  | some p =>
    if p.request.targetApp.isSome then ({ s with pending := none }, backsOff c, true)
    else (s, false, false)
  | none => (s, false, false)

/-! ## Multiple links (clause 6.1.2.2.1) -/

/-- Without target user info the initiating UE handles the responses of all targets. -/
@[req "REQ-24587-6.1.2.2.1-001" "REQ-24587-6.1.2.2.2-023"]
def onAccepts (s : Initiator) (as : List Accept) : Initiator :=
  as.foldl (fun s a => (onAccept s a).1) s

theorem onAccepts_idsFresh (s : Initiator) (as : List Accept) (h : IdsFresh s) :
    IdsFresh (onAccepts s as) := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih => exact ih _ (onAccept_idsFresh s a h)

/-- The number of links does not exceed the maximum: a request beyond it is rejected. -/
@[req "REQ-24587-6.1.2.2.1-002"]
theorem rejected_when_full (c : TargetConfig) (l : List LinkCtx) (q : Request) (s : L2Id)
    (i : Bool) (ha : c.allowed = true) (hr : c.roleMatches = true)
    (hc : conflicts l q s i = false) (h : c.maxLinks ≤ l.length) :
    rejectCause c l q s i = some .lackOfResources := by
  simp [rejectCause, ha, hr, hc, h]

end FiveGLean.TS24587.Link
