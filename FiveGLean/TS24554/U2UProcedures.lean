/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelayProcedures
import FiveGLean.TS24554.U2UDiscovery

/-!
# TS 24.554 clauses 8a.2.2 to 8a.2.8: UE-to-UE relay selection, reselection, unicast
communication, addresses, QoS and Ethernet (numbered `8.2.15.3` by the extractor)
-/

namespace FiveGLean.TS24554.U2U

/-! ## Selection (8a.2.2) -/

structure Candidate where
  id : Nat
  layer2 : Bool := false
  meetsProseCriteria : Bool := true
  meetsRadioCriteria : Bool := true
  hasResources : Bool := true
  /-- Ranking given by the lower layer criteria. -/
  signal : Nat := 0
  /-- User infos of the end UEs announced in the direct discovery set. -/
  announced : List Nat := []
  deriving Repr, DecidableEq

structure Context where
  authorisedLayer3 : Bool
  authorisedLayer2 : Bool
  target : Nat
  deriving Repr, DecidableEq

/-- A candidate needs the authorisation of its layer, both criteria, and the target end UE
in its direct discovery set. -/
@[req "REQ-24554-8.2.15.3-148" "REQ-24554-8.2.15.3-149" "REQ-24554-8.2.15.3-150"
  "REQ-24554-8.2.15.3-151"]
def eligible (x : Context) (c : Candidate) : Bool :=
  (if c.layer2 then x.authorisedLayer2 else x.authorisedLayer3) && c.meetsProseCriteria &&
  c.meetsRadioCriteria && c.announced.contains x.target

@[req "REQ-24554-8.2.15.3-152" "REQ-24554-8.2.15.3-153"]
theorem eligible_announces_target (x : Context) (c : Candidate) (h : eligible x c = true) :
    c.meetsRadioCriteria = true ∧ x.target ∈ c.announced := by
  simp [eligible] at h
  exact ⟨h.1.2, h.2⟩

def better (best : Option Candidate) (c : Candidate) : Option Candidate :=
  match best with
  | none => some c
  | some b => if b.signal < c.signal then some c else some b

/-- Ineligible candidates are discarded; among the rest one with resources is preferred and
then the highest ranking of the lower layer criteria. -/
@[req "REQ-24554-8.2.15.3-154" "REQ-24554-8.2.15.3-155"]
def selectRelay (x : Context) (cs : List Candidate) : Option Candidate :=
  let ok := cs.filter (eligible x)
  let pool := if ok.any (·.hasResources) then ok.filter (·.hasResources) else ok
  pool.foldl better none

theorem best_mem (l : List Candidate) :
    ∀ (acc : Option Candidate) (r : Candidate), l.foldl better acc = some r →
      r ∈ l ∨ acc = some r := by
  induction l with
  | nil => intro acc r h; exact Or.inr h
  | cons a t ih =>
    intro acc r h
    rcases ih _ r h with m | e
    · exact Or.inl (List.mem_cons_of_mem _ m)
    · cases acc with
      | none => cases e; exact Or.inl List.mem_cons_self
      | some b =>
        simp only [better] at e
        split at e
        · cases e; exact Or.inl List.mem_cons_self
        · exact Or.inr e

theorem selected_eligible (x : Context) (cs : List Candidate) (r : Candidate)
    (h : selectRelay x cs = some r) : eligible x r = true := by
  unfold selectRelay at h
  rcases best_mem _ _ _ h with m | e
  · split at m
    · exact (List.mem_filter.1 (List.mem_filter.1 m).1).2
    · exact (List.mem_filter.1 m).2
  · cases e

/-! ## Reselection (8a.2.3) -/

inductive Trigger where
  | radioCriteriaLost
  /-- The relay parameters changed; the serving relay may or may not still qualify. -/
  | parametersUpdated (stillEligible : Bool)
  | establishmentRejected (cause : Nat)
  | releaseRequested (cause : Nat)
  | noResponseToSignalling | noResponseToDiscovery
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-156" "REQ-24554-8.2.15.3-157" "REQ-24554-8.2.15.3-158"
  "REQ-24554-8.2.15.3-159"]
def triggersReselection : Trigger → Bool
  | .establishmentRejected c => c == 1 || c == 13 || c == 22
  | .releaseRequested c => c == 1 || c == 4 || c == 13
  | .parametersUpdated stillEligible => !stillEligible
  | _ => true

@[req "REQ-24554-8.2.15.3-160" "REQ-24554-8.2.15.3-161" "REQ-24554-8.2.15.3-162"
  "REQ-24554-8.2.15.3-163"]
theorem release_causes (c : Nat) :
    triggersReselection (.releaseRequested c) = true ↔ c = 1 ∨ c = 4 ∨ c = 13 := by
  simp [triggersReselection, or_assoc]

/-- A rejection for congestion also starts the reselection. -/
@[req "REQ-24554-8.2.15.3-996" "REQ-24554-8.2.15.3-997"]
theorem congestion_triggers : triggersReselection (.establishmentRejected 13) = true ∧
    triggersReselection (.releaseRequested 13) = true := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-998"]
theorem security_failure_triggers :
    triggersReselection (.establishmentRejected 22) = true := rfl

/-- The relay that rejected (causes #1, #13, #22) or released (causes #1, #13) is left out;
after a release with cause #4 it stays a candidate. -/
@[req "REQ-24554-8.2.15.3-164"]
def candidatesAfter (t : Trigger) (serving : Nat) (cs : List Candidate) : List Candidate :=
  match t with
  | .establishmentRejected c =>
    if c == 1 || c == 13 || c == 22 then cs.filter (·.id != serving) else cs
  | .releaseRequested c => if c == 1 || c == 13 then cs.filter (·.id != serving) else cs
  | _ => cs

@[req "REQ-24554-8.2.15.3-165" "REQ-24554-8.2.15.3-166" "REQ-24554-8.2.15.3-167"
  "REQ-24554-8.2.15.3-168"]
def reselectionDiscovery (modelA modelB : Bool) : List Nat :=
  (if modelA then [1] else []) ++ (if modelB then [2] else [])

/-! ### Candidate relay discovery (8a.2.3.3) -/

/-- The three discovery messages of the candidate discovery: the target end UE solicits,
the relay answers, and the target end UE checks the answer. The direct discovery set holds
one protected user info whose application layer ID is zero. -/
structure CandidateMessage where
  rsc : Nat
  relayInfo : Nat
  set : List Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-169" "REQ-24554-8.2.15.3-170" "REQ-24554-8.2.15.3-171"
  "REQ-24554-8.2.15.3-172"]
def candidateSolicitation (rsc relayInfo defaultL2 : Nat) (relayL2 : Option Nat) :
    CandidateMessage :=
  { rsc, relayInfo, set := [0], destinationL2 := relayL2.getD defaultL2 }

@[req "REQ-24554-8.2.15.3-173" "REQ-24554-8.2.15.3-174"]
theorem solicitation_addressing (rsc i d : Nat) :
    (candidateSolicitation rsc i d none).destinationL2 = d ∧
    (∀ l, (candidateSolicitation rsc i d (some l)).destinationL2 = l) :=
  ⟨rfl, fun _ => rfl⟩

/-- A relay named in a solicitation with a zero application layer ID answers it itself. -/
def answersCandidate (ownUserInfo : Nat) (m : CandidateMessage) : Bool :=
  m.set == [0] && m.relayInfo == ownUserInfo

@[req "REQ-24554-8.2.15.3-175" "REQ-24554-8.2.15.3-176" "REQ-24554-8.2.15.3-177"
  "REQ-24554-8.2.15.3-178"]
def candidateResponse (m : CandidateMessage) (solicitorL2 : Nat) : CandidateMessage :=
  { m with set := [0], destinationL2 := solicitorL2 }

/-- The target end UE keeps the candidate when RSC, set and relay info are those expected. -/
@[req "REQ-24554-8.2.15.3-179" "REQ-24554-8.2.15.3-180" "REQ-24554-8.2.15.3-181"
  "REQ-24554-8.2.15.3-182"]
def candidateDiscovered (rsc relayInfo : Nat) (m : CandidateMessage) : Bool :=
  m.rsc == rsc && m.set == [0] && m.relayInfo == relayInfo

@[req "REQ-24554-8.2.15.3-183"]
theorem response_is_discovered (rsc i d s : Nat) (l : Option Nat) :
    answersCandidate i (candidateSolicitation rsc i d l) = true ∧
    candidateDiscovered rsc i (candidateResponse (candidateSolicitation rsc i d l) s)
      = true := by
  simp [answersCandidate, candidateDiscovered, candidateResponse, candidateSolicitation]

/-! ## Unicast communication and addresses (8a.2.4, 8a.2.5) -/

/-- With a layer-2 relay the source end UE starts the end-to-end link only once the links of
both hops are up. -/
@[req "REQ-24554-8.2.15.3-184"]
def establishesEndToEnd (layer2 firstHop secondHop : Bool) : Bool :=
  layer2 && firstHop && secondHop

theorem no_end_to_end_without_both_hops (l f s : Bool)
    (h : establishesEndToEnd l f s = true) : f = true ∧ s = true := by
  simp [establishesEndToEnd] at h
  exact ⟨h.1.2, h.2⟩

/-- Between a layer-3 end UE and a layer-3 relay the address is configured as on a relay
link to the network. -/
@[req "REQ-24554-8.2.15.3-185" "REQ-24554-8.2.15.3-186"]
def hopAddressMethod (i : Relay.RouterIndication) (preferV6 : Bool) : Relay.AddressMethod :=
  Relay.addressMethod i preferV6

/-- Addresses are allocated as for a unicast link, and a layer-3 relay may serve DNS for
the end UEs. -/
structure DnsEntry where
  userInfo : Nat
  rsc : Nat
  address : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-187"]
def resolve (table : List DnsEntry) (userInfo rsc : Nat) : Option Nat :=
  (table.find? (fun e => e.userInfo == userInfo && e.rsc == rsc)).map (·.address)

@[req "REQ-24554-8.2.15.3-188"]
def needsDns (received : Option Nat) : Bool := received.isNone

/-! ## QoS handling (8a.2.7) -/

structure HopPqi where
  first : Nat
  second : Nat
  deriving Repr, DecidableEq

structure SourceQosRequest where
  /-- End-to-end requirement carried in the PC5 QoS flow context. -/
  requirement : Nat
  /-- Packet filters of the PC5 QoS rules, when flows are added or modified. -/
  rules : Option (List Nat)
  /-- Sent in the security mode control or establishment procedure, else in a modification. -/
  atSetup : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-189" "REQ-24554-8.2.15.3-190"]
def sourceQosRequest (linkExists : Bool) (requirement : Nat) (rules : Option (List Nat)) :
    SourceQosRequest :=
  ⟨requirement, rules, !linkExists⟩

/-- The relay splits the end-to-end QoS of the source end UE into a PQI for each hop. -/
@[req "REQ-24554-8.2.15.3-191"]
def splitPqi (own : Nat → HopPqi) (r : SourceQosRequest) : HopPqi := own r.requirement

structure SecondHopRequest where
  pqi : Nat
  filters : Option (List Nat)
  /-- Carried by a new link establishment, else by a modification. -/
  establishes : Bool
  deriving Repr, DecidableEq

/-- A flow to be added or changed on the second hop is requested from the target end UE with
the PQI and, if derived from the rules of the source, the filters. -/
@[req "REQ-24554-8.2.15.3-192" "REQ-24554-8.2.15.3-193" "REQ-24554-8.2.15.3-194"
  "REQ-24554-8.2.15.3-195"]
def secondHop (needed linked : Bool) (h : HopPqi) (r : SourceQosRequest)
    (derive : List Nat → List Nat) : Option SecondHopRequest :=
  if needed then some ⟨h.second, r.rules.map derive, !linked⟩ else none

theorem no_request_without_need (l : Bool) (h : HopPqi) (r : SourceQosRequest)
    (d : List Nat → List Nat) : secondHop false l h r d = none := rfl

/-- First hop filters may be derived from the rules that the target end UE accepted. -/
@[req "REQ-24554-8.2.15.3-196"]
def firstHopFilters (accepted : Option (List Nat)) (derive : List Nat → List Nat) :
    Option (List Nat) :=
  accepted.map derive

/-- The source end UE is told the first hop PQI, or its update. -/
@[req "REQ-24554-8.2.15.3-197"]
def toldToSource (h : HopPqi) (updated : Option Nat) : Nat := updated.getD h.first

/-! ## Ethernet traffic (8a.2.8) -/

inductive MacMessage where
  | smcComplete | establishmentAccept | securityEstablishmentAccept
  | modificationRequest | modificationAccept
  deriving Repr, DecidableEq

inductive MacOwner where
  | sourceEnd | targetEnd
  deriving Repr, DecidableEq

/-- The MAC addresses indicated on the source direct link: at establishment both, at
modification the source one in the request if it changed, else the target one in the
accept. -/
@[req "REQ-24554-8.2.15.3-198" "REQ-24554-8.2.15.3-199"]
def sourceLinkMacs (establishing sourceChanged : Bool) : List (MacMessage × MacOwner) :=
  if establishing then [(.smcComplete, .sourceEnd), (.establishmentAccept, .targetEnd)]
  else if sourceChanged then [(.modificationRequest, .sourceEnd)]
  else [(.modificationAccept, .targetEnd)]

/-- The MAC addresses indicated on the target direct link. -/
@[req "REQ-24554-8.2.15.3-200" "REQ-24554-8.2.15.3-201"]
def targetLinkMacs (establishing targetChanged : Bool) : List (MacMessage × MacOwner) :=
  if establishing then
    [(.securityEstablishmentAccept, .sourceEnd), (.establishmentAccept, .targetEnd)]
  else if targetChanged then
    [(.modificationRequest, .sourceEnd), (.modificationAccept, .targetEnd)]
  else [(.modificationRequest, .sourceEnd)]

structure EthernetAssociation where
  link : Nat
  mac : List UInt8
  deriving Repr, DecidableEq

/-- MAC addresses carried in link modification messages are associated to the direct
link. -/
def associate (t : List EthernetAssociation) (link : Nat) (mac : List UInt8) :
    List EthernetAssociation :=
  ⟨link, mac⟩ :: t.filter (·.mac != mac)

@[req "REQ-24554-8.2.15.3-202" "REQ-24554-8.2.15.3-203"]
def linkFor (t : List EthernetAssociation) (mac : List UInt8) : Option Nat :=
  (t.find? (·.mac == mac)).map (·.link)

theorem linkFor_associate (t : List EthernetAssociation) (l : Nat) (m : List UInt8) :
    linkFor (associate t l m) m = some l := by
  simp [linkFor, associate]

end FiveGLean.TS24554.U2U
