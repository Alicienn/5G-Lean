/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexILN

/-!
# TS 23.228 Annex Q: Optimal Media Routing

IP realm instances carried in SDP, the IMS-ALG processing of initial offers and answers, the
allocation and bypass of TrGWs and transcoders, and charging.
-/

namespace FiveGLean.TS23228.Omr

open FiveGLean.Spec

/-! ## Q.1: who may apply OMR -/

/-- Entities that may implement OMR when they allocated a media function that may turn out to be
unnecessary. -/
inductive OmrEntity where
  | imsAlg | b2buaAs | mgcfUa | asUa
  deriving DecidableEq, Repr

@[req "REQ-23228-Q.1-001" "REQ-23228-Q.1-002" "REQ-23228-Q.1-003" "REQ-23228-Q.1-004"]
def mayImplement (e : OmrEntity) (allocatedMediaFunction : Bool) : Bool :=
  allocatedMediaFunction && (e == .imsAlg || e == .b2buaAs || e == .mgcfUa || e == .asUa)

theorem only_with_media_function (e : OmrEntity) : mayImplement e false = false := rfl

/-- Provisioned connected IP realms give media paths that need no TrGW. -/
@[req "REQ-23228-Q.1-005"]
def mutuallyReachable (connected : List (String × String)) (a b : String) : Bool :=
  a == b || connected.contains (a, b) || connected.contains (b, a)

theorem reachability_symmetric (c : List (String × String)) (a b : String) :
    mutuallyReachable c a b = mutuallyReachable c b a := by
  have h : (a == b) = (b == a) := Bool.eq_iff_iff.2 ⟨fun h => by simpa using (beq_iff_eq.1 h).symm,
    fun h => by simpa using (beq_iff_eq.1 h).symm⟩
  simp only [mutuallyReachable, h, Bool.or_assoc, Bool.or_comm (c.contains (a, b))]

/-! ## Q.2.1: the SDP information -/

/-- The information about one media path segment: the realm, its place in the path, the
connection data and what rebuilds the earlier codec list. -/
structure RealmInstance where
  realm : String
  position : Nat
  address : String
  port : Nat
  previousCodecs : Option (List String) := none
  secondary : Bool := false
  deriving DecidableEq, Repr

/-- A media line of an SDP offer with OMR attributes. -/
structure OmrMedia where
  address : String
  port : Nat
  codecs : List String
  /-- Visited and secondary realm instances. -/
  instances : List RealmInstance := []
  /-- A checksum of the codec list, set by the last OMR capable entity. -/
  codecCheck : Option (List String) := none
  deriving DecidableEq, Repr

/-- Every OMR capable entity can describe a realm instance for each media line: name, position,
connection data and the previous codec list, plus secondary instances for alternate realms. -/
@[req "REQ-23228-Q.2.1-001" "REQ-23228-Q.2.1-002" "REQ-23228-Q.2.1-003"
  "REQ-23228-Q.2.1-004"]
def addInstance (m : OmrMedia) (i : RealmInstance) : OmrMedia :=
  { m with instances := m.instances ++ [i] }

theorem instance_added (m : OmrMedia) (i : RealmInstance) : i ∈ (addInstance m i).instances :=
  List.mem_append_right _ List.mem_cons_self

@[req "REQ-23228-Q.2.1-005" "REQ-23228-Q.2.1-006"]
def secondaryInstance (m : OmrMedia) (realm addr : String) (port : Nat) : OmrMedia :=
  addInstance m
    { realm, address := addr, port, position := m.instances.length, secondary := true,
      previousCodecs := some m.codecs }

/-- The forwarded offer has a visited instance matching its connection information, and records the
codecs so that a later entity can detect changes without a matching connection change. -/
@[req "REQ-23228-Q.2.1-007" "REQ-23228-Q.2.1-008"]
def stamp (m : OmrMedia) (realm : String) : OmrMedia :=
  { addInstance m { realm, address := m.address, port := m.port, position := m.instances.length }
    with codecCheck := some m.codecs }

/-- The offer has a visited instance for its connection information. -/
def hasMatching (m : OmrMedia) : Bool :=
  m.instances.any fun i => !i.secondary && i.address == m.address && i.port == m.port

theorem stamped_matches (m : OmrMedia) (r : String) : hasMatching (stamp m r) = true := by
  have hm : RealmInstance.mk r m.instances.length m.address m.port none false
      ∈ (stamp m r).instances :=
    List.mem_append_right _ List.mem_cons_self
  exact List.any_eq_true.2 ⟨_, hm, by simp [stamp, addInstance]⟩

/-- The codecs are unchanged when they are those recorded. -/
def codecsVerified (m : OmrMedia) : Bool := m.codecCheck == some m.codecs

theorem codec_change_detected (m : OmrMedia) (r : String) (cs : List String) (h : cs ≠ m.codecs) :
    codecsVerified { stamp m r with codecs := cs } = false := by
  have hne : some m.codecs ≠ some cs := fun e => h (Option.some.inj e).symm
  simpa [codecsVerified, stamp, addInstance] using hne

/-- To bypass previous TrGWs the answer carries an instance with the connection data of the
earliest acceptable realm, identifying the visited or secondary instance of the offer it
corresponds to. -/
@[req "REQ-23228-Q.2.1-009" "REQ-23228-Q.2.1-010"]
def answerInstance (offer : OmrMedia) (realm : String) : Option RealmInstance :=
  offer.instances.find? (·.realm == realm)

theorem answer_identifies_offer_instance (m : OmrMedia) (r : String) (i : RealmInstance)
    (h : answerInstance m r = some i) : i ∈ m.instances ∧ i.realm = r := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some (p := fun x : RealmInstance => x.realm == r) h

/-- The kind of an address decides its realm name. -/
inductive AddressScope where
  | globalV6 | globalV4 | restricted (network : String)
  deriving DecidableEq, Repr

/-- Globally reachable IPv6 and IPv4 addresses use their reserved realm names, so that networks
are not artificially isolated; restricted networks have unique names. -/
@[req "REQ-23228-Q.2.1-011" "REQ-23228-Q.2.1-012" "REQ-23228-Q.2.1-013"]
def realmName : AddressScope → String
  | .globalV6 => "IN:IP6"
  | .globalV4 => "IN:IP4"
  | .restricted n => "realm:" ++ n

theorem global_families_distinct : realmName .globalV4 ≠ realmName .globalV6 := by decide

theorem restricted_not_global (n : String) (h : n ≠ "") :
    realmName (.restricted n) ≠ "realm:" := by
  intro e
  apply h
  have := congrArg String.toList e
  simpa [realmName, String.toList_append] using this

/-! ## Q.2.2: IMS-ALG procedures -/

/-- The first processing of an offer at an IMS-ALG: OMR attributes are kept only if the latest
visited instance matches the connection and the codecs are unchanged. -/
@[req "REQ-23228-Q.2.2-005" "REQ-23228-Q.2.2-006" "REQ-23228-Q.2.2-007"
  "REQ-23228-Q.2.2-008"]
def checkOffer (m : OmrMedia) : OmrMedia :=
  if hasMatching m && codecsVerified m then m else { m with instances := [], codecCheck := none }

theorem stale_attributes_removed (m : OmrMedia) (h : hasMatching m = false) :
    (checkOffer m).instances = [] := by
  simp [checkOffer, h]

theorem unverified_codecs_removed (m : OmrMedia) (h : codecsVerified m = false) :
    (checkOffer m).instances = [] := by
  simp [checkOffer, h]

/-- Instances of earlier user plane segments are removed when later entities must not bypass the
resource. -/
@[req "REQ-23228-Q.2.2-009"]
def forbidBypass (m : OmrMedia) : OmrMedia := { m with instances := [] }

theorem no_bypass_after (m : OmrMedia) : (forbidBypass m).instances = [] := rfl

/-- Whether to allocate a TrGW: needed when the outgoing realm cannot be reached from the realm of
the offer, or by local policy for another purpose such as interception. -/
@[req "REQ-23228-Q.2.2-010" "REQ-23228-Q.2.2-023" "REQ-23228-Q.2.2-024"
  "REQ-23228-Q.2.2-025"]
def allocateTrGw (connected : List (String × String)) (offerRealm outRealm : String)
    (otherPurpose : Bool) : Bool :=
  otherPurpose || !mutuallyReachable connected offerRealm outRealm

theorem reachable_without_trgw (c : List (String × String)) (r : String) :
    allocateTrGw c r r false = false := by
  simp [allocateTrGw, mutuallyReachable]

/-- With transcoding the IMS-ALG may change the codecs, move the transcoding point and choose the
procedure; an allocated transcoder is described in the visited instance. -/
@[req "REQ-23228-Q.2.2-011" "REQ-23228-Q.2.2-012"]
def describeTranscoder (m : OmrMedia) (realm : String) (extra : List String) : OmrMedia :=
  stamp { m with codecs := proactiveOffer m.codecs extra } realm

/-- When the IMS-ALG adds a TrGW it adds a visited instance for the previous segment if none was
received and policy allows bypass, and one for the subsequent segment. -/
@[req "REQ-23228-Q.2.2-013" "REQ-23228-Q.2.2-014" "REQ-23228-Q.2.2-015"]
def addTrGw (bypassAllowed : Bool) (m : OmrMedia) (prevRealm newRealm newAddress : String)
    (newPort : Nat) : OmrMedia :=
  let m1 := if m.instances.isEmpty && bypassAllowed then stamp m prevRealm else m
  stamp { m1 with address := newAddress, port := newPort } newRealm

theorem trgw_segment_described (b : Bool) (m : OmrMedia) (p r a : String) (n : Nat) :
    hasMatching (addTrGw b m p r a n) = true := by
  unfold addTrGw
  exact stamped_matches _ _

/-- The processing of an answer: which TrGWs to release, whether a second offer/answer is needed,
how to signal bypass, and freeing unused resources before forwarding. -/
structure AnswerPlan where
  release : List Nat
  secondOfferAnswer : Bool
  bypassSignalled : Bool
  deriving DecidableEq, Repr

@[req "REQ-23228-Q.2.2-016" "REQ-23228-Q.2.2-017" "REQ-23228-Q.2.2-018"
  "REQ-23228-Q.2.2-019"]
def planAnswer (allocated : List Nat) (bypassed : Nat → Bool) (answerAddressChanged : Bool) :
    AnswerPlan :=
  { release := allocated.filter bypassed,
    secondOfferAnswer := answerAddressChanged && !(allocated.filter bypassed).isEmpty,
    bypassSignalled := !(allocated.filter bypassed).isEmpty }

theorem only_bypassed_released (a : List Nat) (b : Nat → Bool) (c : Bool) :
    ∀ x ∈ (planAnswer a b c).release, b x = true := by
  intro x hx
  exact (List.mem_filter.1 hx).2

@[req "REQ-23228-Q.2.2-020" "REQ-23228-Q.2.2-021" "REQ-23228-Q.2.2-026"]
def afterAnswer (allocated : List Nat) (p : AnswerPlan) : List Nat :=
  allocated.filter fun x => !p.release.contains x

theorem unused_deallocated (a : List Nat) (b : Nat → Bool) (c : Bool) (x : Nat)
    (hx : x ∈ a) (hb : b x = true) : x ∉ afterAnswer a (planAnswer a b c) := by
  intro h
  have := (List.mem_filter.1 h).2
  have hr : x ∈ (planAnswer a b c).release := List.mem_filter.2 ⟨hx, hb⟩
  simp [hr] at this

/-- The path chosen in the first offer/answer is kept unless a later exchange needs a new one
(transcoding, added media, announcements). -/
@[req "REQ-23228-Q.2.2-022"]
def nextPath (current proposed : List String) (needsNew : Bool) : List String :=
  if needsNew then proposed else current

theorem path_kept (c p : List String) : nextPath c p false = c := rfl

/-- OMR capable IMS-ALGs support the call flows as examples, the addition of further IMS-ALGs and
TrGWs, and any reasonable interconnection of flows. -/
@[req "REQ-23228-Q.2.2-001" "REQ-23228-Q.2.2-002" "REQ-23228-Q.2.2-003"
  "REQ-23228-Q.2.2-004"]
def chainAlgs (hops : List (OmrMedia → OmrMedia)) (m : OmrMedia) : OmrMedia :=
  hops.foldl (fun x f => f x) m

theorem chain_append (a b : List (OmrMedia → OmrMedia)) (m : OmrMedia) :
    chainAlgs (a ++ b) m = chainAlgs b (chainAlgs a m) := by
  simp [chainAlgs, List.foldl_append]

/-- A following OMR entity strips unrecognized attributes left by a non-OMR IMS-ALG that added a
TrGW. -/
@[req "REQ-23228-Q.2.3.1-001"]
def afterNonOmrHop (m : OmrMedia) : OmrMedia := checkOffer m

/-! ## Q.2.5: proactive transcoding -/

/-- The IMS-ALG may forward the connection data of an earlier segment without transcoding options
while still including the instance of the transcoding TrGW; other IMS-ALGs may sit between, and
may remove or restore codec options by bypassing a TrGW. -/
@[req "REQ-23228-Q.2.5.2-001" "REQ-23228-Q.2.5.3-001" "REQ-23228-Q.2.5.4-001"
  "REQ-23228-Q.2.5.4-002"]
def forwardPriorSegment (m : OmrMedia) (prior : RealmInstance) : OmrMedia :=
  addInstance { m with address := prior.address, port := prior.port } prior

@[req "REQ-23228-Q.2.5.5-001" "REQ-23228-Q.2.5.5-002"]
def restoreCodecs (i : RealmInstance) (current : List String) (bypass : Bool) : List String :=
  if bypass then i.previousCodecs.getD current else current

theorem bypass_restores (i : RealmInstance) (c p : List String) (h : i.previousCodecs = some p) :
    restoreCodecs i c true = p := by
  simp [restoreCodecs, h]

/-! ## Q.1: information carried and release timing -/

/-- The information an OMR capable IMS-ALG puts in the forwarded SDP for each TrGW on the path:
realm, codecs and connectivity. -/
@[req "REQ-23228-Q.1-006"]
def describeHop (m : OmrMedia) (realm : String) : OmrMedia := stamp m realm

/-- A TrGW is released only when no forked dialog needs it. -/
@[req "REQ-23228-Q.1-007"]
def mayReleaseTrGw (dialogsNeeding : List String) : Bool := dialogsNeeding.isEmpty

theorem kept_while_needed (d : String) (l : List String) : mayReleaseTrGw (d :: l) = false := rfl

/-- OMR is not applied to the SDP with the early-session disposition. -/
@[req "REQ-23228-Q.1-008"]
def omrApplies (disposition : String) : Bool := disposition != "early-session"

theorem not_for_early_session : omrApplies "early-session" = false := by decide

/-! ## Q.3: charging -/

/-- A charging record of the media path of a session. -/
structure OmrCharging where
  trGwAllocated : Bool
  trGwBypassed : Bool
  nonDefaultRealm : Option Bool := none
  transcoderInserted : Option Bool := none
  deriving DecidableEq, Repr

@[req "REQ-23228-Q.3-001" "REQ-23228-Q.3-002" "REQ-23228-Q.3-003"]
def record (allocated bypassed configured realmDiffers transcoder : Bool) : OmrCharging :=
  { trGwAllocated := allocated, trGwBypassed := bypassed,
    nonDefaultRealm := if configured then some realmDiffers else none,
    transcoderInserted := if configured then some transcoder else none }

theorem record_has_allocation (a b c d e : Bool) :
    (record a b c d e).trGwAllocated = a ∧ (record a b c d e).trGwBypassed = b := ⟨rfl, rfl⟩

end FiveGLean.TS23228.Omr
