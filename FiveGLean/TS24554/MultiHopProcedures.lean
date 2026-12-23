/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.MultiHopSolicit
import FiveGLean.TS24554.RelayProcedures

/-!
# TS 24.554 clauses 8b.2.2 to 8b.2.11: multi-hop relay communication

Link establishment along the path, reselection, selection, radio resources, QoS, addresses,
additional parameters and public warning. Numbered `8.2.15.3` by the extractor.
-/

namespace FiveGLean.TS24554.MultiHop.Procedures

open Discovery ModelB

/-! ## Link establishment along the path (8b.2.2) -/

/-- Model A: each child establishes a link with its parent, from the multi-hop relay
outwards, then asks its own parent to update it. -/
@[req "REQ-24554-8.2.15.3-642"]
def modelALinks (chain : List Nat) : List (Nat × Nat) := chain.tail.zip chain

theorem modelALinks_length (chain : List Nat) :
    (modelALinks chain).length = chain.length - 1 := by
  simp [modelALinks]

/-- Model A: an intermediate relay announces only once its own link towards the network
side stands. -/
@[req "REQ-24554-8.2.15.3-641"]
def mayAnnounceModelA (multiHopRelay linkedToParent : Bool) : Bool :=
  multiHopRelay || linkedToParent

/-- Only the multi-hop relay opens the PDU session and reports the remote UE; the
intermediate relays do neither. -/
@[req "REQ-24554-8.2.15.3-640"]
def initiatesPduSession (multiHopRelay needed : Bool) : Bool := multiHopRelay && needed

theorem intermediate_opens_no_session (n : Bool) : initiatesPduSession false n = false := rfl

/-- Model B: the remote UE carries the discovered path in the establishment request, ordered
from the first intermediate relay. -/
structure EstablishRequest where
  path : List Hop
  endToEndQos : Option (List Nat) := none
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-644" "REQ-24554-8.2.15.3-645"
  "REQ-24554-8.2.15.3-646" "REQ-24554-8.2.15.3-647"]
def establishRequest (path : List Hop) (qos : Option (List Nat)) : EstablishRequest :=
  ⟨path, qos⟩

/-- The establishment path from a discovery response: the intermediate relays it lists
after the remote UE, then the multi-hop relay named by the discoveree info. -/
def pathFromResponse (x : Response) (relayL2 : Nat) : List Hop :=
  x.path.tail ++ [⟨x.userInfo, relayL2⟩]

/-- The request is first addressed to the first hop of the path. -/
@[req "REQ-24554-8.2.15.3-643" "REQ-24554-8.2.15.3-689"
  "REQ-24554-8.2.15.3-715"]
def requestTarget (r : EstablishRequest) : Option Nat := r.path.head?.map (·.userInfo)

@[req "REQ-24554-8.2.15.3-690" "REQ-24554-8.2.15.3-691"]
def nextHop (self : Nat) : List Hop → Option Nat
  | a :: b :: rest => if a.userInfo = self then some b.userInfo else nextHop self (b :: rest)
  | _ => none

/-- A relay accepting the request passes the same path to the relay after it. -/
@[req "REQ-24554-8.2.15.3-648" "REQ-24554-8.2.15.3-649"
  "REQ-24554-8.2.15.3-650" "REQ-24554-8.2.15.3-651"]
def nextRequest (r : EstablishRequest) (self : Nat) : Option (Nat × EstablishRequest) :=
  (nextHop self r.path).map (·, r)

theorem first_relay_forwards_path (a b : Hop) (rest : List Hop) (q : Option (List Nat)) :
    nextRequest ⟨a :: b :: rest, q⟩ a.userInfo = some (b.userInfo, ⟨a :: b :: rest, q⟩) := by
  simp [nextRequest, nextHop]

/-- Once every link stands, parents are told in turn (model A). -/
@[req "REQ-24554-8.2.15.3-652" "REQ-24554-8.2.15.3-653"
  "REQ-24554-8.2.15.3-693" "REQ-24554-8.2.15.3-714"]
def notifyParents (chain : List Nat) : List (Nat × Nat) := chain.zip chain.tail

/-! ### Modification (8b.2.2.3) -/

structure RemoteUeParameters where
  userInfo : Nat
  address : Option Nat := none
  count : Nat := 1
  hopCount : Nat
  qos : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- The list added by a remote UE names it alone; each relay on the way passes the list and
completes its own modification. -/
@[req "REQ-24554-8.2.15.3-654" "REQ-24554-8.2.15.3-655"
  "REQ-24554-8.2.15.3-656" "REQ-24554-8.2.15.3-657"]
def remoteParameters (user : Nat) (address : Option Nat) (hops : Nat)
    (qos : Option (List Nat)) : RemoteUeParameters :=
  { userInfo := user, address, count := 1, hopCount := hops, qos }

@[req "REQ-24554-8.2.15.3-658" "REQ-24554-8.2.15.3-659"
  "REQ-24554-8.2.15.3-660" "REQ-24554-8.2.15.3-661"]
theorem remoteParameters_single (u h : Nat) (a : Option Nat) (q : Option (List Nat)) :
    (remoteParameters u a h q).count = 1 ∧ (remoteParameters u a h q).hopCount = h ∧
    (remoteParameters u a h q).qos = q := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-662" "REQ-24554-8.2.15.3-663"
  "REQ-24554-8.2.15.3-664" "REQ-24554-8.2.15.3-665"]
def relayTotal (entries : List RemoteUeParameters) : Nat :=
  (entries.map (·.count)).sum

@[req "REQ-24554-8.2.15.3-666" "REQ-24554-8.2.15.3-667"]
def reselectionIndication (linkProblem : Bool) : Bool := linkProblem

/-! ## Reselection (8b.2.3) -/

abbrev Trigger := Relay.ReselectionTrigger

@[req "REQ-24554-8.2.15.3-668" "REQ-24554-8.2.15.3-669"
  "REQ-24554-8.2.15.3-670" "REQ-24554-8.2.15.3-671"]
def triggersReselection (t : Trigger) : Bool := Relay.triggersReselection t

@[req "REQ-24554-8.2.15.3-672" "REQ-24554-8.2.15.3-673"
  "REQ-24554-8.2.15.3-674" "REQ-24554-8.2.15.3-675"]
theorem release_causes (c : Nat) :
    triggersReselection (.releaseRequested c) = true ↔ c = 1 ∨ c = 4 ∨ c = 13 :=
  Relay.triggering_causes c

/-- A rejection for congestion also starts the reselection. -/
@[req "REQ-24554-8.2.15.3-1008" "REQ-24554-8.2.15.3-1009"]
theorem congestion_triggers : triggersReselection (.establishmentRejected 13) = true ∧
    triggersReselection (.releaseRequested 13) = true := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-1010"]
theorem security_failure_triggers :
    triggersReselection (.establishmentRejected 15) = true := rfl

/-- The relay that sent a rejection or release with cause #1 or #13 is left out, and so is
one that rejected with cause #15 an establishment whose request identified the UE by
SUCI. -/
@[req "REQ-24554-8.2.15.3-676" "REQ-24554-8.2.15.3-677"]
def candidatesAfter (t : Trigger) (sentSuci : Bool) (serving : Nat) (cs : List Nat) :
    List Nat :=
  if Relay.excludesRelay t sentSuci then cs.filter (· != serving) else cs

theorem unreachable_keeps_relay (u : Bool) (s : Nat) (cs : List Nat) :
    candidatesAfter (.releaseRequested 4) u s cs = cs := rfl

theorem rejected_excluded (u : Bool) (s : Nat) (cs : List Nat) :
    s ∉ candidatesAfter (.establishmentRejected 1) u s cs := by
  simp [candidatesAfter, Relay.excludesRelay]

@[req "REQ-24554-8.2.15.3-678" "REQ-24554-8.2.15.3-679"
  "REQ-24554-8.2.15.3-680"]
def reselectionDiscovery (modelA modelB : Bool) : List Nat :=
  (if modelA then [1] else []) ++ (if modelB then [2] else [])

/-- An intermediate relay that detects link problems reselects, or tells the remote UE,
which may then reselect. -/
@[req "REQ-24554-8.2.15.3-681" "REQ-24554-8.2.15.3-682"
  "REQ-24554-8.2.15.3-683" "REQ-24554-8.2.15.3-684"]
def sendsIndication (modelA targetFound reselects : Bool) : Bool :=
  if modelA then !targetFound || !reselects else true

@[req "REQ-24554-8.2.15.3-685" "REQ-24554-8.2.15.3-686"
  "REQ-24554-8.2.15.3-687"]
theorem model_b_indicates (t r : Bool) : sendsIndication false t r = true := rfl

/-- After reselection the remote UE keeps its address when the multi-hop relay is the
same. -/
@[req "REQ-24554-8.2.15.3-692"]
def addressAfterReselection (sameRelay : Bool) (old : Nat) : Option Nat :=
  if sameRelay then some old else none

/-- The link towards the old relay is modified, or released when nothing else uses it. -/
inductive LinkChange where
  | modify | release
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-694" "REQ-24554-8.2.15.3-695"
  "REQ-24554-8.2.15.3-696"]
def oldLinkChange (otherFlows : Bool) : LinkChange :=
  if otherFlows then .modify else .release

/-! ## Selection of the path (8b.2.5) -/

structure Path where
  id : Nat
  hops : Nat
  /-- The multi-hop relay the path ends at. -/
  relay : Nat := 0
  layer2 : Bool := false
  /-- PLMNs provided by a layer-2 multi-hop relay. -/
  plmns : List Nat := []
  meetsProseCriteria : Bool := true
  meetsRadioCriteria : Bool := true
  hasResources : Bool := true
  deriving Repr, DecidableEq

structure Context where
  authorisedLayer3 : Bool
  /-- PLMNs in which layer-2 multi-hop relaying is authorised. -/
  authorisedPlmns : List Nat
  selectedPlmn : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-707" "REQ-24554-8.2.15.3-708"
  "REQ-24554-8.2.15.3-709" "REQ-24554-8.2.15.3-710"]
def eligible (x : Context) (p : Path) : Bool :=
  (if p.layer2 then
      p.plmns.contains x.selectedPlmn && x.authorisedPlmns.contains x.selectedPlmn
    else x.authorisedLayer3) && p.meetsProseCriteria && p.meetsRadioCriteria

@[req "REQ-24554-8.2.15.3-711" "REQ-24554-8.2.15.3-712"]
theorem eligible_criteria (x : Context) (p : Path) (h : eligible x p = true) :
    p.meetsProseCriteria = true ∧ p.meetsRadioCriteria = true := by
  simp [eligible] at h
  exact ⟨h.1.2, h.2⟩

/-- The candidates: eligible paths, those ending at the previous multi-hop relay if any,
then those with resources if any. -/
def pool (x : Context) (previous : Option Nat) (ps : List Path) : List Path :=
  let ok := ps.filter (eligible x)
  let same := ok.filter (fun p => some p.relay == previous)
  let near := if same.isEmpty then ok else same
  if near.any (·.hasResources) then near.filter (·.hasResources) else near

theorem pool_eligible (x : Context) (previous : Option Nat) (ps : List Path) (p : Path)
    (h : p ∈ pool x previous ps) : eligible x p = true := by
  unfold pool at h
  dsimp only at h
  split at h <;> split at h <;> simp only [List.mem_filter] at h
  all_goals first
    | exact h.1.2
    | exact h.1.1.2
    | exact h.2

def fewer (best : Option Path) (p : Path) : Option Path :=
  match best with
  | none => some p
  | some b => if p.hops < b.hops then some p else some b

/-- The choice among the candidates is left to the implementation: here the fewest hops. -/
@[req "REQ-24554-8.2.15.3-688" "REQ-24554-8.2.15.3-713"]
def selectPath (x : Context) (previous : Option Nat) (ps : List Path) : Option Path :=
  (pool x previous ps).foldl fewer none

theorem fewer_mem (l : List Path) :
    ∀ (acc : Option Path) (r : Path), l.foldl fewer acc = some r → r ∈ l ∨ acc = some r := by
  induction l with
  | nil => intro acc r h; exact Or.inr h
  | cons a t ih =>
    intro acc r h
    rcases ih _ r h with m | e
    · exact Or.inl (List.mem_cons_of_mem _ m)
    · cases acc with
      | none => cases e; exact Or.inl List.mem_cons_self
      | some b =>
        simp only [fewer] at e
        split at e
        · cases e; exact Or.inl List.mem_cons_self
        · exact Or.inr e

theorem selectPath_eligible (x : Context) (previous : Option Nat) (ps : List Path) (r : Path)
    (h : selectPath x previous ps = some r) : eligible x r = true := by
  rcases fewer_mem _ _ _ h with m | e
  · exact pool_eligible x previous ps r m
  · cases e

/-! ## Radio resources (8b.2.4) -/

@[req "REQ-24554-8.2.15.3-697" "REQ-24554-8.2.15.3-698" "REQ-24554-8.2.15.3-699"
  "REQ-24554-8.2.15.3-700"]
def radioDecision (s : RadioSituation) : RadioDecision := decide6216 s

@[req "REQ-24554-8.2.15.3-701" "REQ-24554-8.2.15.3-702" "REQ-24554-8.2.15.3-703"
  "REQ-24554-8.2.15.3-704"]
theorem radio_without_area (s : RadioSituation) (h : s.area = none) :
    radioDecision s = .stop := no_area_no_discovery s h

@[req "REQ-24554-8.2.15.3-705" "REQ-24554-8.2.15.3-706"]
def radioOnAreaChange (s : RadioSituation) (area : Option Nat) : RadioDecision :=
  onAreaChange s area

/-! ## QoS (8b.2.6) -/

structure EndToEnd where
  pqi : Nat
  gfbr : Option Nat := none
  mfbr : Option Nat := none
  window : Option Nat := none
  /-- Maximum packet delay budget end to end. -/
  maxPdb : Nat
  filters : List Nat := []
  deriving Repr, DecidableEq

structure HopFlow where
  pqi : Nat
  gfbr : Option Nat
  mfbr : Option Nat
  window : Option Nat
  pdb : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-717" "REQ-24554-8.2.15.3-718"
  "REQ-24554-8.2.15.3-719" "REQ-24554-8.2.15.3-720"]
def endToEnd (mapping : Nat → Nat × Nat) (fiveQi : Nat) (gfbr mfbr window : Option Nat)
    (uuFilters : List Nat) : EndToEnd :=
  { pqi := (mapping fiveQi).1, gfbr, mfbr, window, maxPdb := (mapping fiveQi).2,
    filters := uuFilters }

@[req "REQ-24554-8.2.15.3-716" "REQ-24554-8.2.15.3-721"
  "REQ-24554-8.2.15.3-722"]
theorem endToEnd_from_mapping (m : Nat → Nat × Nat) (q : Nat) (g b w : Option Nat)
    (f : List Nat) :
    (endToEnd m q g b w f).maxPdb = (m q).2 ∧ (endToEnd m q g b w f).filters = f :=
  ⟨rfl, rfl⟩

/-- The PC5 flow of one hop: bit rates as end to end, the delay budget divided by the hops
to the remote UE (the hop adjustment factor). -/
@[req "REQ-24554-8.2.15.3-723" "REQ-24554-8.2.15.3-724"
  "REQ-24554-8.2.15.3-725" "REQ-24554-8.2.15.3-726"]
def hopFlow (e : EndToEnd) (hops : Nat) : HopFlow :=
  { pqi := e.pqi, gfbr := e.gfbr, mfbr := e.mfbr, window := e.window,
    pdb := e.maxPdb / max hops 1 }

@[req "REQ-24554-8.2.15.3-727" "REQ-24554-8.2.15.3-732"]
theorem hop_budgets_fit (e : EndToEnd) (hops : Nat) (h : 0 < hops) :
    hops * (hopFlow e hops).pdb ≤ e.maxPdb := by
  have : max hops 1 = hops := by omega
  simp only [hopFlow, this]
  exact Nat.mul_div_le e.maxPdb hops

@[req "REQ-24554-8.2.15.3-730"]
theorem end_to_end_rates (e : EndToEnd) (n : Nat) :
    (hopFlow e n).gfbr = e.gfbr ∧ (hopFlow e n).window = e.window := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-731"]
theorem hop_mfbr (e : EndToEnd) (n : Nat) : (hopFlow e n).mfbr = e.mfbr := rfl

structure QosModification where
  flow : HopFlow
  endToEnd : EndToEnd
  rules : List Nat
  deriving Repr, DecidableEq

/-- The modification request each relay sends towards the remote UE. -/
@[req "REQ-24554-8.2.15.3-728" "REQ-24554-8.2.15.3-729"
  "REQ-24554-8.2.15.3-733"]
def qosModification (e : EndToEnd) (hops : Nat) : QosModification :=
  ⟨hopFlow e hops, e, e.filters⟩

/-- QoS requested by the remote UE travels hop by hop to the multi-hop relay, each relay
forwarding what it received. -/
@[req "REQ-24554-8.2.15.3-734" "REQ-24554-8.2.15.3-735"
  "REQ-24554-8.2.15.3-736" "REQ-24554-8.2.15.3-737"]
def propagate (request : List Nat) (chain : List Nat) : List (Nat × List Nat) :=
  chain.map (·, request)

@[req "REQ-24554-8.2.15.3-738" "REQ-24554-8.2.15.3-739"]
theorem propagate_keeps_request (r : List Nat) (c : List Nat) :
    ∀ x ∈ propagate r c, x.2 = r := by
  intro x hx
  simp [propagate] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- The multi-hop relay takes a configured mapping entry for the requirement, or chooses
itself. -/
@[req "REQ-24554-8.2.15.3-740"]
def relayQos (mapping : List Relay.QosMappingEntry) (own : Nat → Relay.QosMappingEntry)
    (requirement : Nat) : Relay.QosMappingEntry :=
  Relay.selectQos mapping own requirement

inductive UuRequest where
  | flowDescriptions (fiveQi : Nat)
  | rules (filters : List Nat)
  deriving Repr, DecidableEq

/-- The multi-hop relay asks the network to set up or modify the Uu flow only when
needed. -/
@[req "REQ-24554-8.2.15.3-741" "REQ-24554-8.2.15.3-742"
  "REQ-24554-8.2.15.3-743" "REQ-24554-8.2.15.3-744"]
def uuRequest (needed : Bool) (fiveQi : Nat) (pc5Rules : Option (List Nat))
    (derive : List Nat → List Nat) : List UuRequest :=
  if needed then
    .flowDescriptions fiveQi :: (pc5Rules.map (fun r => .rules (derive r))).toList
  else []

@[req "REQ-24554-8.2.15.3-745"]
def authorisedPqi (mapping : Nat → Nat) (requested authorised current : Nat) : Nat :=
  if authorised = requested then current else mapping authorised

/-- Each relay replies to the previous hop with the hop flow and the end-to-end values. -/
@[req "REQ-24554-8.2.15.3-746" "REQ-24554-8.2.15.3-747"
  "REQ-24554-8.2.15.3-748" "REQ-24554-8.2.15.3-749"]
def reply (e : EndToEnd) (hops : Nat) : HopFlow × EndToEnd := (hopFlow e hops, e)

@[req "REQ-24554-8.2.15.3-750" "REQ-24554-8.2.15.3-751"
  "REQ-24554-8.2.15.3-752" "REQ-24554-8.2.15.3-753"]
theorem reply_carries_end_to_end (e : EndToEnd) (n : Nat) : (reply e n).2 = e := rfl

/-! ## Addresses (8b.2.7) -/

@[req "REQ-24554-8.2.15.3-754" "REQ-24554-8.2.15.3-755"
  "REQ-24554-8.2.15.3-756"]
def addressMethod (i : Relay.RouterIndication) (preferV6 : Bool) : Relay.AddressMethod :=
  Relay.addressMethod i preferV6

theorem address_from_router (p : Bool) : addressMethod .ipv6Router p = .slaac := rfl

@[req "REQ-24554-8.2.15.3-757"]
def onReactivation (multiHopRelay : Bool) (sscMode cause : Nat) (i : Relay.RouterIndication)
    (preferV6 : Bool) : Option Relay.AddressMethod :=
  Relay.onReactivation multiHopRelay sscMode cause i preferV6

/-! ## Additional parameters announcement (8b.2.8) -/

@[req "REQ-24554-8.2.15.3-758"]
def mayRunAdditional (remote intermediates relay : Bool) : Bool :=
  remote && intermediates && relay

@[req "REQ-24554-8.2.15.3-759" "REQ-24554-8.2.15.3-760"]
def initiatesAdditional (linked wanted fromDiscovery t5106Expired : Bool) : Bool :=
  Relay.initiatesAdditional linked wanted fromDiscovery t5106Expired

/-- The request is relayed hop by hop from the remote UE to the multi-hop relay. -/
@[req "REQ-24554-8.2.15.3-761" "REQ-24554-8.2.15.3-762"
  "REQ-24554-8.2.15.3-763"]
def requestPath (chain : List Nat) : List (Nat × Nat) := chain.zip chain.tail

/-- Each intermediate relay relays the response back. -/
@[req "REQ-24554-8.2.15.3-764"]
def responsePath (chain : List Nat) : List (Nat × Nat) := requestPath chain.reverse

@[req "REQ-24554-8.2.15.3-765"]
def announcesAdditional (receivedFromParent : Bool) : Bool := receivedFromParent

/-- The multi-hop relay answers as a single-hop relay does, with T5107 above T5106. -/
@[req "REQ-24554-8.2.15.3-766" "REQ-24554-8.2.15.3-767"
  "REQ-24554-8.2.15.3-768" "REQ-24554-8.2.15.3-769"]
def onAdditionalRequest (refresh margin : Nat) : Relay.RelayAdditional :=
  Relay.onAdditionalRequest refresh margin

@[req "REQ-24554-8.2.15.3-770"]
theorem remote_timer_below_relay (r m : Nat) :
    Relay.onAdditionalResponse (onAdditionalRequest r m).response <
      (onAdditionalRequest r m).timers.t5107 := Relay.remote_timer_below_relay r m

@[req "REQ-24554-8.2.15.3-771" "REQ-24554-8.2.15.3-772"]
def retransmits (delivered answered : Bool) : Bool :=
  Relay.retransmitAdditional delivered answered

/-! ## Public warning relay (8b.2.9) -/

structure WarningMessage where
  warning : List UInt8
  hopCount : Nat
  unstructured : Bool := true
  sourceL2 : Nat
  destinationL2 : Nat
  pqfi : Nat
  deriving Repr, DecidableEq

structure WarningRelay where
  served : Bool
  authorised : Bool
  plmnAllowed : Bool
  configured : Bool
  sourceL2 : Nat
  destinationL2 : Nat
  pqfi : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-773" "REQ-24554-8.2.15.3-774"
  "REQ-24554-8.2.15.3-775" "REQ-24554-8.2.15.3-776"]
def mayBroadcast (r : WarningRelay) : Bool :=
  r.served && r.authorised && r.plmnAllowed && r.configured

/-- The multi-hop relay broadcasts the network's warning with hop count 1. -/
@[req "REQ-24554-8.2.15.3-777" "REQ-24554-8.2.15.3-778"
  "REQ-24554-8.2.15.3-779" "REQ-24554-8.2.15.3-780"]
def broadcast (r : WarningRelay) (w : List UInt8) : Option WarningMessage :=
  if mayBroadcast r then
    some ⟨w, 1, true, r.sourceL2, r.destinationL2, r.pqfi⟩
  else none

@[req "REQ-24554-8.2.15.3-781" "REQ-24554-8.2.15.3-782"
  "REQ-24554-8.2.15.3-783" "REQ-24554-8.2.15.3-784"]
theorem broadcast_fields (r : WarningRelay) (w : List UInt8) (m : WarningMessage)
    (h : broadcast r w = some m) :
    m.warning = w ∧ m.hopCount = 1 ∧ m.unstructured = true ∧
    m.destinationL2 = r.destinationL2 := by
  unfold broadcast at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-785" "REQ-24554-8.2.15.3-786"]
theorem broadcast_qos (r : WarningRelay) (w : List UInt8) (m : WarningMessage)
    (h : broadcast r w = some m) : m.pqfi = r.pqfi := by
  unfold broadcast at h
  split at h
  · cases h; rfl
  · cases h

@[req "REQ-24554-8.2.15.3-787" "REQ-24554-8.2.15.3-788"]
def requestsResources (servingSupportsPc5 broadcastsResources : Bool) : Bool :=
  servingSupportsPc5 && !broadcastsResources

@[req "REQ-24554-8.2.15.3-789" "REQ-24554-8.2.15.3-790"
  "REQ-24554-8.2.15.3-791" "REQ-24554-8.2.15.3-799"]
def receive (configured : List Nat) (m : WarningMessage) : Option (List UInt8) :=
  if configured.contains m.destinationL2 && m.unstructured then some m.warning else none

/-- The hop count an intermediate relay compares with: the largest of its discovery
entries, else the one of the recorded path. -/
@[req "REQ-24554-8.2.15.3-797" "REQ-24554-8.2.15.3-798"]
def comparisonHopCount (entries : List Nat) (path : Option Nat) : Option Nat :=
  entries.max?.or path

/-- An intermediate relay forwards the warning with the hop count incremented only up to the
hop count of its discovery entry (or of the recorded path). -/
@[req "REQ-24554-8.2.15.3-792" "REQ-24554-8.2.15.3-793"
  "REQ-24554-8.2.15.3-794" "REQ-24554-8.2.15.3-795"]
def forwardWarning (storedHopCount : Option Nat) (m : WarningMessage) (sourceL2 : Nat) :
    Option WarningMessage :=
  match storedHopCount with
  | some k =>
    if m.hopCount ≤ k then some { m with hopCount := m.hopCount + 1, sourceL2 } else none
  | none => none

@[req "REQ-24554-8.2.15.3-796"]
theorem warning_stops_past_entry (k : Nat) (m : WarningMessage) (l : Nat)
    (h : k < m.hopCount) : forwardWarning (some k) m l = none := by
  unfold forwardWarning
  have n : ¬ m.hopCount ≤ k := by omega
  simp [n]

theorem forwarded_hop_count (k : Nat) (m n : WarningMessage) (l : Nat)
    (h : forwardWarning (some k) m l = some n) :
    n.hopCount = m.hopCount + 1 ∧ n.warning = m.warning := by
  unfold forwardWarning at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

end FiveGLean.TS24554.MultiHop.Procedures
