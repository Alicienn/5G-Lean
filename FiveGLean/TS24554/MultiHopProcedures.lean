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
@[req "REQ-24554-8.2.15.3-640" "REQ-24554-8.2.15.3-641" "REQ-24554-8.2.15.3-642"
  "REQ-24554-8.2.15.3-643"]
def modelALinks (chain : List Nat) : List (Nat × Nat) := chain.tail.zip chain

theorem modelALinks_length (chain : List Nat) :
    (modelALinks chain).length = chain.length - 1 := by
  simp [modelALinks]

/-- Model B: the remote UE carries the discovered path in the establishment request, ordered
from the first intermediate relay. -/
structure EstablishRequest where
  path : List Hop
  endToEndQos : Option (List Nat) := none
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-644" "REQ-24554-8.2.15.3-645" "REQ-24554-8.2.15.3-646"
  "REQ-24554-8.2.15.3-647"]
def establishRequest (path : List Hop) (qos : Option (List Nat)) : EstablishRequest :=
  ⟨path, qos⟩

def nextHop (self : Nat) : List Hop → Option Nat
  | a :: b :: rest => if a.userInfo = self then some b.userInfo else nextHop self (b :: rest)
  | _ => none

/-- A relay accepting the request passes the same path to the relay after it. -/
@[req "REQ-24554-8.2.15.3-648" "REQ-24554-8.2.15.3-649" "REQ-24554-8.2.15.3-650"
  "REQ-24554-8.2.15.3-651"]
def nextRequest (r : EstablishRequest) (self : Nat) : Option (Nat × EstablishRequest) :=
  (nextHop self r.path).map (·, r)

theorem first_relay_forwards_path (a b : Hop) (rest : List Hop) (q : Option (List Nat)) :
    nextRequest ⟨a :: b :: rest, q⟩ a.userInfo = some (b.userInfo, ⟨a :: b :: rest, q⟩) := by
  simp [nextRequest, nextHop]

/-- Once every link stands, parents are told in turn (model A). -/
@[req "REQ-24554-8.2.15.3-652" "REQ-24554-8.2.15.3-653"]
def notifyParents (chain : List Nat) : List (Nat × Nat) := chain.zip chain.tail

/-! ### Modification (8b.2.2.3) -/

structure RemoteUeParameters where
  userInfo : Nat
  address : Option Nat := none
  count : Nat := 1
  qos : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- The list added by a remote UE names it alone; each relay on the way passes the list and
completes its own modification. -/
@[req "REQ-24554-8.2.15.3-654" "REQ-24554-8.2.15.3-655" "REQ-24554-8.2.15.3-656"
  "REQ-24554-8.2.15.3-657"]
def remoteParameters (user : Nat) (address : Option Nat) (qos : Option (List Nat)) :
    RemoteUeParameters := { userInfo := user, address, count := 1, qos }

@[req "REQ-24554-8.2.15.3-658" "REQ-24554-8.2.15.3-659" "REQ-24554-8.2.15.3-660"
  "REQ-24554-8.2.15.3-661"]
theorem remoteParameters_single (u : Nat) (a : Option Nat) (q : Option (List Nat)) :
    (remoteParameters u a q).count = 1 ∧ (remoteParameters u a q).qos = q := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-662" "REQ-24554-8.2.15.3-663" "REQ-24554-8.2.15.3-664"
  "REQ-24554-8.2.15.3-665"]
def relayTotal (entries : List RemoteUeParameters) : Nat :=
  (entries.map (·.count)).sum

@[req "REQ-24554-8.2.15.3-666" "REQ-24554-8.2.15.3-667"]
def reselectionIndication (linkProblem : Bool) : Bool := linkProblem

/-! ## Reselection (8b.2.3) -/

inductive Trigger where
  | radioCriteriaLost | parametersUpdated
  | establishmentRejected (cause : Nat)
  | releaseRequested (cause : Nat)
  | noResponseToSignalling | noResponseToDiscovery
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-668" "REQ-24554-8.2.15.3-669" "REQ-24554-8.2.15.3-670"
  "REQ-24554-8.2.15.3-671"]
def triggersReselection : Trigger → Bool
  | .establishmentRejected c => c == 1 || c == 13 || c == 15
  | .releaseRequested c => c == 1 || c == 4 || c == 13
  | _ => true

@[req "REQ-24554-8.2.15.3-672" "REQ-24554-8.2.15.3-673" "REQ-24554-8.2.15.3-674"
  "REQ-24554-8.2.15.3-675"]
theorem release_causes (c : Nat) :
    triggersReselection (.releaseRequested c) = true ↔ c = 1 ∨ c = 4 ∨ c = 13 := by
  simp [triggersReselection, or_assoc]

/-- A rejection for congestion also starts the reselection. -/
@[req "REQ-24554-8.2.15.3-1008" "REQ-24554-8.2.15.3-1009"]
theorem congestion_triggers : triggersReselection (.establishmentRejected 13) = true ∧
    triggersReselection (.releaseRequested 13) = true := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-1010"]
theorem security_failure_triggers :
    triggersReselection (.establishmentRejected 15) = true := rfl

@[req "REQ-24554-8.2.15.3-676" "REQ-24554-8.2.15.3-677"]
def candidatesAfter (t : Trigger) (serving : Nat) (cs : List Nat) : List Nat :=
  match t with
  | .establishmentRejected _ | .releaseRequested _ => cs.filter (· != serving)
  | _ => cs

theorem rejected_excluded (c s : Nat) (cs : List Nat) :
    s ∉ candidatesAfter (.releaseRequested c) s cs := by simp [candidatesAfter]

@[req "REQ-24554-8.2.15.3-678" "REQ-24554-8.2.15.3-679" "REQ-24554-8.2.15.3-680"]
def reselectionDiscovery (modelA modelB : Bool) : List Nat :=
  (if modelA then [1] else []) ++ (if modelB then [2] else [])

/-- An intermediate relay that detects link problems reselects, or tells the remote UE,
which may then reselect. -/
@[req "REQ-24554-8.2.15.3-681" "REQ-24554-8.2.15.3-682" "REQ-24554-8.2.15.3-683"
  "REQ-24554-8.2.15.3-684"]
def sendsIndication (modelA targetFound reselects : Bool) : Bool :=
  if modelA then !targetFound || !reselects else true

@[req "REQ-24554-8.2.15.3-685" "REQ-24554-8.2.15.3-686" "REQ-24554-8.2.15.3-687"]
theorem model_b_indicates (t r : Bool) : sendsIndication false t r = true := rfl

/-! ## Selection of the path (8b.2.5) -/

structure Path where
  id : Nat
  hops : Nat
  layer2 : Bool := false
  meetsProseCriteria : Bool := true
  meetsRadioCriteria : Bool := true
  hasResources : Bool := true
  deriving Repr, DecidableEq

structure Context where
  authorisedLayer3 : Bool
  authorisedLayer2 : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-707" "REQ-24554-8.2.15.3-708" "REQ-24554-8.2.15.3-709"
  "REQ-24554-8.2.15.3-710"]
def eligible (x : Context) (p : Path) : Bool :=
  (if p.layer2 then x.authorisedLayer2 else x.authorisedLayer3) && p.meetsProseCriteria &&
  p.meetsRadioCriteria

@[req "REQ-24554-8.2.15.3-711" "REQ-24554-8.2.15.3-712"]
theorem eligible_criteria (x : Context) (p : Path) (h : eligible x p = true) :
    p.meetsProseCriteria = true ∧ p.meetsRadioCriteria = true := by
  simp [eligible] at h
  exact ⟨h.1.2, h.2⟩

/-- Among eligible paths one with resources is preferred, then the fewest hops. -/
@[req "REQ-24554-8.2.15.3-688" "REQ-24554-8.2.15.3-689" "REQ-24554-8.2.15.3-690"
  "REQ-24554-8.2.15.3-713"]
def selectPath (x : Context) (ps : List Path) : Option Path :=
  let ok := ps.filter (eligible x)
  let pool := if ok.any (·.hasResources) then ok.filter (·.hasResources) else ok
  pool.foldl (fun best p => match best with
    | none => some p
    | some b => if p.hops < b.hops then some p else some b) none

/-- After selecting the path: the links are set up, modified or released. -/
@[req "REQ-24554-8.2.15.3-691" "REQ-24554-8.2.15.3-692" "REQ-24554-8.2.15.3-693"
  "REQ-24554-8.2.15.3-694"]
inductive LinkChange where
  | establish | modify | release
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-695" "REQ-24554-8.2.15.3-696" "REQ-24554-8.2.15.3-714"
  "REQ-24554-8.2.15.3-715"]
def linkChange (hadLink keeps : Bool) : LinkChange :=
  if !hadLink then .establish else if keeps then .modify else .release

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

@[req "REQ-24554-8.2.15.3-716" "REQ-24554-8.2.15.3-717" "REQ-24554-8.2.15.3-718"
  "REQ-24554-8.2.15.3-719"]
def endToEnd (mapping : Nat → Nat × Nat) (fiveQi : Nat) (gfbr mfbr window : Option Nat) :
    EndToEnd :=
  { pqi := (mapping fiveQi).1, gfbr, mfbr, window, maxPdb := (mapping fiveQi).2 }

/-- The PC5 flow of one hop: bit rates as end to end, the delay budget divided by the hops
still to go (the hop adjustment factor). -/
@[req "REQ-24554-8.2.15.3-723" "REQ-24554-8.2.15.3-724" "REQ-24554-8.2.15.3-725"
  "REQ-24554-8.2.15.3-726"]
def hopFlow (e : EndToEnd) (hops : Nat) : HopFlow :=
  { pqi := e.pqi, gfbr := e.gfbr, mfbr := e.mfbr, window := e.window,
    pdb := e.maxPdb / max hops 1 }

@[req "REQ-24554-8.2.15.3-727" "REQ-24554-8.2.15.3-728" "REQ-24554-8.2.15.3-729"
  "REQ-24554-8.2.15.3-732"]
theorem hop_budgets_fit (e : EndToEnd) (hops : Nat) (h : 0 < hops) :
    hops * (hopFlow e hops).pdb ≤ e.maxPdb := by
  have : max hops 1 = hops := by omega
  simp only [hopFlow, this]
  exact Nat.mul_div_le e.maxPdb hops

@[req "REQ-24554-8.2.15.3-720" "REQ-24554-8.2.15.3-721" "REQ-24554-8.2.15.3-722"
  "REQ-24554-8.2.15.3-730"]
theorem end_to_end_rates (e : EndToEnd) (n : Nat) :
    (hopFlow e n).gfbr = e.gfbr ∧ (hopFlow e n).window = e.window := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-731" "REQ-24554-8.2.15.3-733"]
theorem hop_mfbr (e : EndToEnd) (n : Nat) : (hopFlow e n).mfbr = e.mfbr := rfl

/-- QoS requested by the remote UE travels hop by hop to the multi-hop relay, each relay
forwarding what it received. -/
@[req "REQ-24554-8.2.15.3-734" "REQ-24554-8.2.15.3-735" "REQ-24554-8.2.15.3-736"
  "REQ-24554-8.2.15.3-737"]
def propagate (request : List Nat) (chain : List Nat) : List (Nat × List Nat) :=
  chain.map (·, request)

@[req "REQ-24554-8.2.15.3-738" "REQ-24554-8.2.15.3-739" "REQ-24554-8.2.15.3-740"
  "REQ-24554-8.2.15.3-741"]
theorem propagate_keeps_request (r : List Nat) (c : List Nat) :
    ∀ x ∈ propagate r c, x.2 = r := by
  intro x hx
  simp [propagate] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

inductive UuRequest where
  | flowDescriptions (fiveQi : Nat)
  | rules (filters : List Nat)
  deriving Repr, DecidableEq

/-- The multi-hop relay asks the network to set up or modify the Uu flow. -/
@[req "REQ-24554-8.2.15.3-742" "REQ-24554-8.2.15.3-743" "REQ-24554-8.2.15.3-744"]
def uuRequest (fiveQi : Nat) (filters : List Nat) : List UuRequest :=
  .flowDescriptions fiveQi :: (if filters.isEmpty then [] else [.rules filters])

@[req "REQ-24554-8.2.15.3-745" "REQ-24554-8.2.15.3-746" "REQ-24554-8.2.15.3-747"
  "REQ-24554-8.2.15.3-748"]
def authorisedPqi (mapping : Nat → Nat) (requested authorised current : Nat) : Nat :=
  if authorised = requested then current else mapping authorised

/-- Each relay replies to the previous hop with the hop flow and the end-to-end values. -/
@[req "REQ-24554-8.2.15.3-749" "REQ-24554-8.2.15.3-750" "REQ-24554-8.2.15.3-751"
  "REQ-24554-8.2.15.3-752"]
def reply (e : EndToEnd) (hops : Nat) : HopFlow × EndToEnd := (hopFlow e hops, e)

@[req "REQ-24554-8.2.15.3-753"]
theorem reply_carries_end_to_end (e : EndToEnd) (n : Nat) : (reply e n).2 = e := rfl

/-! ## Addresses (8b.2.7) -/

@[req "REQ-24554-8.2.15.3-754" "REQ-24554-8.2.15.3-755" "REQ-24554-8.2.15.3-756"
  "REQ-24554-8.2.15.3-757"]
def addressMethod (i : Relay.RouterIndication) (preferV6 : Bool) : Relay.AddressMethod :=
  Relay.addressMethod i preferV6

@[req "REQ-24554-8.2.15.3-758"]
theorem address_from_router (p : Bool) : addressMethod .ipv6Router p = .slaac := rfl

/-! ## Additional parameters announcement (8b.2.9) -/

inductive Stage where
  | remoteToIntermediate | intermediateToParent | parentToRelay
  deriving Repr, DecidableEq

structure Timers where
  t5106 : Nat
  t5107 : Nat
  deriving Repr, DecidableEq

/-- The request is relayed hop by hop to the multi-hop relay, which answers with timers;
each intermediate relay relays the response back. -/
@[req "REQ-24554-8.2.15.3-759" "REQ-24554-8.2.15.3-760" "REQ-24554-8.2.15.3-761"
  "REQ-24554-8.2.15.3-762"]
def requestPath (chain : List Nat) : List (Nat × Nat) := chain.zip chain.tail

@[req "REQ-24554-8.2.15.3-763" "REQ-24554-8.2.15.3-764" "REQ-24554-8.2.15.3-765"
  "REQ-24554-8.2.15.3-766"]
def responsePath (chain : List Nat) : List (Nat × Nat) := requestPath chain.reverse

@[req "REQ-24554-8.2.15.3-767" "REQ-24554-8.2.15.3-768" "REQ-24554-8.2.15.3-769"
  "REQ-24554-8.2.15.3-770"]
def allocateTimers (refresh margin : Nat) : Timers := ⟨refresh, refresh + margin + 1⟩

theorem t5107_longer (r m : Nat) : (allocateTimers r m).t5106 < (allocateTimers r m).t5107 := by
  simp [allocateTimers]; omega

@[req "REQ-24554-8.2.15.3-771" "REQ-24554-8.2.15.3-772"]
def retransmits (answered : Bool) : Bool := !answered

/-! ## Public warning relay (8b.2.10) -/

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

@[req "REQ-24554-8.2.15.3-773" "REQ-24554-8.2.15.3-774" "REQ-24554-8.2.15.3-775"
  "REQ-24554-8.2.15.3-776"]
def mayBroadcast (r : WarningRelay) : Bool :=
  r.served && r.authorised && r.plmnAllowed && r.configured

/-- The multi-hop relay broadcasts the network's warning with hop count 1. -/
@[req "REQ-24554-8.2.15.3-777" "REQ-24554-8.2.15.3-778" "REQ-24554-8.2.15.3-779"
  "REQ-24554-8.2.15.3-780"]
def broadcast (r : WarningRelay) (w : List UInt8) : Option WarningMessage :=
  if mayBroadcast r then
    some ⟨w, 1, true, r.sourceL2, r.destinationL2, r.pqfi⟩
  else none

@[req "REQ-24554-8.2.15.3-781" "REQ-24554-8.2.15.3-782" "REQ-24554-8.2.15.3-783"
  "REQ-24554-8.2.15.3-784"]
theorem broadcast_fields (r : WarningRelay) (w : List UInt8) (m : WarningMessage)
    (h : broadcast r w = some m) :
    m.warning = w ∧ m.hopCount = 1 ∧ m.unstructured = true ∧
    m.destinationL2 = r.destinationL2 := by
  unfold broadcast at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-785" "REQ-24554-8.2.15.3-786" "REQ-24554-8.2.15.3-787"
  "REQ-24554-8.2.15.3-788"]
def requestsResources (servingSupportsPc5 broadcastsResources : Bool) : Bool :=
  servingSupportsPc5 && !broadcastsResources

@[req "REQ-24554-8.2.15.3-789" "REQ-24554-8.2.15.3-790" "REQ-24554-8.2.15.3-791"]
def receive (configured : List Nat) (m : WarningMessage) : Option (List UInt8) :=
  if configured.contains m.destinationL2 && m.unstructured then some m.warning else none

/-- An intermediate relay forwards the warning with the hop count incremented only up to the
hop count of its discovery entry (or of the recorded path). -/
@[req "REQ-24554-8.2.15.3-792" "REQ-24554-8.2.15.3-793" "REQ-24554-8.2.15.3-794"
  "REQ-24554-8.2.15.3-795"]
def forwardWarning (storedHopCount : Option Nat) (m : WarningMessage) (sourceL2 : Nat) :
    Option WarningMessage :=
  match storedHopCount with
  | some k =>
    if m.hopCount ≤ k then some { m with hopCount := m.hopCount + 1, sourceL2 } else none
  | none => none

@[req "REQ-24554-8.2.15.3-796" "REQ-24554-8.2.15.3-797" "REQ-24554-8.2.15.3-798"]
theorem warning_stops_past_entry (k : Nat) (m : WarningMessage) (l : Nat)
    (h : k < m.hopCount) : forwardWarning (some k) m l = none := by
  unfold forwardWarning
  have n : ¬ m.hopCount ≤ k := by omega
  simp [n]

@[req "REQ-24554-8.2.15.3-799"]
theorem forwarded_hop_count (k : Nat) (m n : WarningMessage) (l : Nat)
    (h : forwardWarning (some k) m l = some n) :
    n.hopCount = m.hopCount + 1 ∧ n.warning = m.warning := by
  unfold forwardWarning at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

end FiveGLean.TS24554.MultiHop.Procedures
