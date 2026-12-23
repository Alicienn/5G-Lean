/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkProcedure
import FiveGLean.TS24554.Retransmission

/-!
# TS 24.554 clause 7.2.3: the direct link modification procedure

The profile of a link (PC5 QoS flows and ProSe identifiers), the operations that change
it, the request and accept contents, rejection and collisions.
-/

namespace FiveGLean.TS24554.Link

open IE (Cause)

/-! ## The profile of a link and the operations on it -/

structure Flow where
  pqfi : Nat
  qos : Nat
  apps : List Nat := []
  deriving Repr, DecidableEq

abbrev Profile := List Flow

/-- The link modification operation code. -/
inductive Operation where
  | addFlows (flows : List Flow)
  | modifyQos (flows : List Flow)
  | associateApps (changes : List (Nat × Nat))
  | removeApps (changes : List (Nat × Nat))
  | removeFlows (pqfis : List Nat)
  | addEndUeL3 | addEndUeL2 | removeEndUeL3
  deriving Repr, DecidableEq

def Profile.apply (p : Profile) : Operation → Profile
  | .addFlows fs => p ++ fs
  | .modifyQos fs => p.map fun f => (fs.find? fun g => g.pqfi == f.pqfi).getD f
  | .associateApps cs => p.map fun f =>
      { f with apps := f.apps ++ (cs.filter (·.1 == f.pqfi)).map (·.2) }
  | .removeApps cs => p.filterMap fun f =>
      let left := f.apps.filter fun a => !cs.contains (f.pqfi, a)
      if left.isEmpty && !f.apps.isEmpty then none else some { f with apps := left }
  | .removeFlows ids => p.filter fun f => !ids.contains f.pqfi
  | _ => p

/-- Removing flows leaves none of the removed identifiers. -/
theorem Profile.removeFlows_removes (p : Profile) (ids : List Nat) :
    ∀ f ∈ p.apply (.removeFlows ids), ids.contains f.pqfi = false := by
  intro f hf
  simp [Profile.apply] at hf ⊢
  exact hf.2

/-- No removed ProSe application stays associated with its flow. -/
theorem Profile.removeApps_removes (p : Profile) (cs : List (Nat × Nat)) :
    ∀ f ∈ p.apply (.removeApps cs), ∀ a ∈ f.apps, cs.contains (f.pqfi, a) = false := by
  intro f hf a ha
  simp only [Profile.apply, List.mem_filterMap] at hf
  obtain ⟨g, _, hg⟩ := hf
  split at hg
  · simp at hg
  · cases hg
    simpa using (List.mem_filter.mp ha).2

/-! ## Pre-conditions (7.2.3.2) -/

structure ModCtx where
  linkExists : Bool := true
  sameAppIdsAndProtocol : Bool := true
  relayOnLink : Bool := false
  policyAligned : Bool := true
  t5091Running : Bool := false
  peerRekeying : Bool := false
  sourceEnd : Bool := false
  viaRelay : Bool := false
  wantsReselection : Bool := false
  candidateRelays : List Nat := []
  actsL3End : Bool := false
  actsL3Relay : Bool := false
  additionalEndSameRsc : Bool := false
  otherEndRequested : Bool := false
  ongoingWithRelay : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.3.2-005" "REQ-24554-7.2.3.2-006"]
def notBlocked (c : ModCtx) : Bool := !c.t5091Running && !c.peerRekeying

@[req "REQ-24554-7.2.3.2-001" "REQ-24554-7.2.3.2-002" "REQ-24554-7.2.3.2-003"
  "REQ-24554-7.2.3.2-004"]
def mayAddApplication (c : ModCtx) : Bool :=
  c.linkExists && (c.relayOnLink || c.sameAppIdsAndProtocol) && c.policyAligned && notBlocked c

@[req "REQ-24554-7.2.3.2-007" "REQ-24554-7.2.3.2-008" "REQ-24554-7.2.3.2-009"
  "REQ-24554-7.2.3.2-010"]
def mayNegotiateRelay (c : ModCtx) : Bool :=
  c.linkExists && c.sourceEnd && c.viaRelay && c.wantsReselection && !c.candidateRelays.isEmpty

@[req "REQ-24554-7.2.3.2-011"]
theorem negotiation_needs_candidates (c : ModCtx) (h : mayNegotiateRelay c = true) :
    c.candidateRelays ≠ [] := by
  simp [mayNegotiateRelay] at h; exact h.2

/-- An end UE wants another end UE with the same RSC, or the relay was asked by one. -/
@[req "REQ-24554-7.2.3.2-015" "REQ-24554-7.2.3.2-016"]
def endUeReason (c : ModCtx) : Bool :=
  (c.actsL3End && c.additionalEndSameRsc) || (c.actsL3Relay && c.otherEndRequested)

@[req "REQ-24554-7.2.3.2-012" "REQ-24554-7.2.3.2-013" "REQ-24554-7.2.3.2-014"]
def mayAddEndUe (c : ModCtx) : Bool :=
  c.linkExists && (c.actsL3End || c.actsL3Relay) && endUeReason c

/-- A UE not relaying on the link first looks for a matching QoS flow and derives the
parameters and PQFIs only for unmatched ones. -/
@[req "REQ-24554-7.2.3.2-017" "REQ-24554-7.2.3.2-018"]
def newFlowsNeeded (relaying : Bool) (p : Profile) (wanted : List Flow) : List Flow :=
  if relaying then wanted
  else wanted.filter fun f => !p.any fun g => g.qos == f.qos

/-! ## The request -/

/-- Which end UE information goes with a request over a UE-to-UE relay link. -/
structure EndInfo where
  sourceShall : Bool := false
  sourceMay : Bool := false
  targetShall : Bool := false
  targetMay : Bool := false
  layer2IdMay : Bool := false
  mac : Bool := false
  deriving Repr, DecidableEq

structure SharedCtx where
  role : Role := .plain
  /-- The link is relay to target (true) or source to relay (false). -/
  onTargetSide : Bool := false
  layer3 : Bool := true
  multipleSources : Bool := false
  multipleTargets : Bool := false
  onlyOne : Bool := false
  ethernet : Bool := false
  provideMac : Bool := false
  deriving Repr, DecidableEq

/-- The end UE information of a request that changes PC5 QoS flows (add, modify, associate). -/
def endInfoOf (c : SharedCtx) : EndInfo :=
  { sourceShall := c.role == .relayU2u && c.onTargetSide && c.layer3 && c.multipleSources
    sourceMay := c.role == .relayU2u && c.onTargetSide && c.onlyOne
    targetShall := c.role == .sourceEnd && !c.onTargetSide && c.layer3 && c.multipleTargets
    targetMay := (c.role == .sourceEnd && !c.onTargetSide && c.onlyOne) ||
      (c.role == .relayU2u && c.onTargetSide)
    layer2IdMay := c.role == .sourceEnd && !c.onTargetSide
    mac := c.ethernet && c.role == .relayU2u && c.onTargetSide && c.layer3 && c.provideMac }

structure ModRequest where
  operation : Option Operation := none
  flows : List Flow := []
  rules : Bool := false
  info : EndInfo := {}
  reselection : Bool := false
  relayIds : List Nat := []
  targetIps : List Nat := []
  sourceIp : Option Nat := none
  relayL2Ids : List Nat := []
  newMsbKnrpId : Bool := false
  deriving Repr, DecidableEq

/-- Add new PC5 QoS flows: the PQFIs and parameters, the operation code and the rules. -/
@[req "REQ-24554-7.2.3.2-019" "REQ-24554-7.2.3.2-020" "REQ-24554-7.2.3.2-021"
  "REQ-24554-7.2.3.2-022"]
def addFlowsRequest (c : SharedCtx) (fs : List Flow) (rules : Bool) : ModRequest :=
  { operation := some (.addFlows fs), flows := fs, rules, info := endInfoOf c }

@[req "REQ-24554-7.2.3.2-023" "REQ-24554-7.2.3.2-024" "REQ-24554-7.2.3.2-025"
  "REQ-24554-7.2.3.2-026"]
theorem addFlows_endInfo (c : SharedCtx) (fs : List Flow) (r : Bool) :
    (addFlowsRequest c fs r).info = endInfoOf c := rfl

/-- Who may name the target end UE and its layer-2 ID in a request about QoS flows. -/
@[req "REQ-24554-7.2.3.2-027" "REQ-24554-7.2.3.2-028" "REQ-24554-7.2.3.2-029"]
theorem addFlows_target_may (c : SharedCtx) (fs : List Flow) (r : Bool) :
    (addFlowsRequest c fs r).info.targetMay =
      ((c.role == .sourceEnd && !c.onTargetSide && c.onlyOne) ||
        (c.role == .relayU2u && c.onTargetSide)) ∧
    (addFlowsRequest c fs r).info.layer2IdMay = (c.role == .sourceEnd && !c.onTargetSide) :=
  ⟨rfl, rfl⟩

/-- Only the relay towards the target end UE adds the source MAC address, to provide it. -/
@[req "REQ-24554-7.2.3.2-030"]
theorem addFlows_mac (c : SharedCtx) (fs : List Flow) (r : Bool) :
    (addFlowsRequest c fs r).info.mac =
      (c.ethernet && c.role == .relayU2u && c.onTargetSide && c.layer3 && c.provideMac) := rfl

@[req "REQ-24554-7.2.3.2-031" "REQ-24554-7.2.3.2-032" "REQ-24554-7.2.3.2-033"
  "REQ-24554-7.2.3.2-034"]
def modifyQosRequest (c : SharedCtx) (fs : List Flow) (rules : Bool) : ModRequest :=
  { operation := some (.modifyQos fs), flows := fs, rules,
    info := { endInfoOf c with mac := false } }

@[req "REQ-24554-7.2.3.2-035" "REQ-24554-7.2.3.2-036" "REQ-24554-7.2.3.2-037"
  "REQ-24554-7.2.3.2-038"]
theorem modifyQos_endInfo (c : SharedCtx) (fs : List Flow) (r : Bool) :
    (modifyQosRequest c fs r).info = { endInfoOf c with mac := false } := rfl

@[req "REQ-24554-7.2.3.2-039" "REQ-24554-7.2.3.2-040" "REQ-24554-7.2.3.2-041"]
theorem modifyQos_target_may (c : SharedCtx) (fs : List Flow) (r : Bool) :
    (modifyQosRequest c fs r).info.targetMay =
      ((c.role == .sourceEnd && !c.onTargetSide && c.onlyOne) ||
        (c.role == .relayU2u && c.onTargetSide)) ∧
    (modifyQosRequest c fs r).info.layer2IdMay = (c.role == .sourceEnd && !c.onTargetSide) :=
  ⟨rfl, rfl⟩

@[req "REQ-24554-7.2.3.2-042" "REQ-24554-7.2.3.2-043" "REQ-24554-7.2.3.2-044"
  "REQ-24554-7.2.3.2-045"]
def associateRequest (c : SharedCtx) (cs : List (Nat × Nat)) (fs : List Flow) (rules : Bool) :
    ModRequest :=
  { operation := some (.associateApps cs), flows := fs, rules,
    info := { endInfoOf c with mac := false } }

@[req "REQ-24554-7.2.3.2-046" "REQ-24554-7.2.3.2-047" "REQ-24554-7.2.3.2-048"
  "REQ-24554-7.2.3.2-049"]
theorem associate_endInfo (c : SharedCtx) (cs : List (Nat × Nat)) (fs : List Flow) (r : Bool) :
    (associateRequest c cs fs r).info = { endInfoOf c with mac := false } := rfl

@[req "REQ-24554-7.2.3.2-050" "REQ-24554-7.2.3.2-051" "REQ-24554-7.2.3.2-052"]
theorem associate_target_may (c : SharedCtx) (cs : List (Nat × Nat)) (fs : List Flow)
    (r : Bool) :
    (associateRequest c cs fs r).info.targetMay =
      ((c.role == .sourceEnd && !c.onTargetSide && c.onlyOne) ||
        (c.role == .relayU2u && c.onTargetSide)) ∧
    (associateRequest c cs fs r).info.layer2IdMay =
      (c.role == .sourceEnd && !c.onTargetSide) := ⟨rfl, rfl⟩

@[req "REQ-24554-7.2.3.2-053" "REQ-24554-7.2.3.2-054" "REQ-24554-7.2.3.2-055"]
def removeAppsRequest (cs : List (Nat × Nat)) (fs : List Flow) : ModRequest :=
  { operation := some (.removeApps cs), flows := fs }

@[req "REQ-24554-7.2.3.2-056" "REQ-24554-7.2.3.2-057" "REQ-24554-7.2.3.2-058"]
def removeFlowsRequest (ids : List Nat) : ModRequest := { operation := some (.removeFlows ids) }

/-- Establishing relay communication with an additional layer-3 end UE. -/
@[req "REQ-24554-7.2.3.2-059" "REQ-24554-7.2.3.2-060" "REQ-24554-7.2.3.2-068"
  "REQ-24554-7.2.3.2-069"]
def addEndUeL3Request (c : SharedCtx) (fs : List Flow) (rules : Bool) : ModRequest :=
  { operation := some .addEndUeL3, flows := fs, rules,
    info := { targetShall := c.role == .sourceEnd || c.role == .relayU2u,
              sourceShall := c.role == .relayU2u && c.onTargetSide,
              layer2IdMay := c.role == .sourceEnd && !c.onTargetSide } }

/-- MAC addresses in an Ethernet request for an additional end UE. -/
@[req "REQ-24554-7.2.3.2-061" "REQ-24554-7.2.3.2-062" "REQ-24554-7.2.3.2-063"
  "REQ-24554-7.2.3.2-064"]
def sourceMacNeeded (ethernet relay targetSide macChanged sourceEndActing : Bool) : Bool :=
  ethernet && ((relay && targetSide) || (sourceEndActing && macChanged && !targetSide))

@[req "REQ-24554-7.2.3.2-065" "REQ-24554-7.2.3.2-066" "REQ-24554-7.2.3.2-067"]
def targetMacNeeded (ethernet relay sourceSide : Bool) : Bool := ethernet && relay && sourceSide

@[req "REQ-24554-7.2.3.2-070" "REQ-24554-7.2.3.2-071" "REQ-24554-7.2.3.2-072"]
theorem addEndUeL3_optional_items (c : SharedCtx) (fs : List Flow) (r : Bool) :
    (addEndUeL3Request c fs r).flows = fs ∧ (addEndUeL3Request c fs r).rules = r ∧
    (addEndUeL3Request c fs r).info.layer2IdMay = (c.role == .sourceEnd && !c.onTargetSide) :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-7.2.3.2-073" "REQ-24554-7.2.3.2-074" "REQ-24554-7.2.3.2-075"
  "REQ-24554-7.2.3.2-076"]
def addEndUeL2Request (c : SharedCtx) : ModRequest :=
  { operation := some .addEndUeL2,
    info := { targetShall := c.role == .sourceEnd || (c.role == .relayU2u && c.onTargetSide),
              sourceShall := c.role == .relayU2u && c.onTargetSide } }

/-- A source end UE waits for its ongoing procedure with the relay to complete. -/
@[req "REQ-24554-7.2.3.2-077" "REQ-24554-7.2.3.2-078"]
def mayAddEndUeL2 (c : ModCtx) : Bool := !(c.sourceEnd && c.ongoingWithRelay)

@[req "REQ-24554-7.2.3.2-079" "REQ-24554-7.2.3.2-080" "REQ-24554-7.2.3.2-081"
  "REQ-24554-7.2.3.2-082"]
def releaseEndUeRequest (c : SharedCtx) : ModRequest :=
  { operation := some .removeEndUeL3,
    info := { sourceShall := c.role == .relayU2u,
              targetShall := c.role == .sourceEnd || c.role == .targetEnd } }

/-- The layer-3 relay reselection request of a source end UE. -/
@[req "REQ-24554-7.2.3.2-083" "REQ-24554-7.2.3.2-084" "REQ-24554-7.2.3.2-085"
  "REQ-24554-7.2.3.2-086"]
def reselectionL3Request (relays targetIps l2Ids : List Nat) (ipUsed : Bool) : ModRequest :=
  { reselection := true, relayIds := relays, relayL2Ids := l2Ids,
    targetIps := if ipUsed then targetIps else [] }

@[req "REQ-24554-7.2.3.2-087" "REQ-24554-7.2.3.2-088" "REQ-24554-7.2.3.2-089"
  "REQ-24554-7.2.3.2-090"]
def reselectionFromSource (relays l2Ids : List Nat) (ip : Nat) (ipUsed : Bool) : ModRequest :=
  { reselection := true, relayIds := relays, relayL2Ids := l2Ids,
    sourceIp := if ipUsed then some ip else none }

/-- The relay sends one reselection request per target address. -/
@[req "REQ-24554-7.2.3.2-092"]
def relayForwardsReselection (r : ModRequest) (targetAddresses : List Nat) : List ModRequest :=
  targetAddresses.map fun a => { r with targetIps := [a] }

@[req "REQ-24554-7.2.3.2-091"]
theorem relayForwards_keeps_l2Ids (r : ModRequest) (l : List Nat) :
    (relayForwardsReselection r l).length = l.length ∧
    ∀ x ∈ relayForwardsReselection r l, x.relayL2Ids = r.relayL2Ids := by
  refine ⟨by simp [relayForwardsReselection], fun x hx => ?_⟩
  simp only [relayForwardsReselection, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

@[req "REQ-24554-7.2.3.2-093" "REQ-24554-7.2.3.2-094" "REQ-24554-7.2.3.2-095"
  "REQ-24554-7.2.3.2-096"]
def reselectionL2Request (relays l2Ids : List Nat) : ModRequest :=
  { reselection := true, relayIds := relays, relayL2Ids := l2Ids, newMsbKnrpId := true }

@[req "REQ-24554-7.2.3.2-097"]
theorem reselectionL2_l2Ids (r l : List Nat) : (reselectionL2Request r l).relayL2Ids = l := rfl

/-- A reselection request carries an operation code other than the reserved one; the
receiver ignores it. -/
@[req "REQ-24554-7.2.3.2-098" "REQ-24554-7.2.3.3-031"]
def effectiveOperation (r : ModRequest) : Option Operation :=
  if r.reselection then none else r.operation

theorem effectiveOperation_reselection (r : ModRequest) (h : r.reselection = true) :
    effectiveOperation r = none := by simp [effectiveOperation, h]

/-- The request is sent and supervised by T5081; no second request to the same target
while it runs. -/
@[req "REQ-24554-7.2.3.2-099" "REQ-24554-7.2.3.2-100"]
def sendModification (s : Supervision) : Option Supervision :=
  if s.isRunning then none else some .start

/-! ## Acceptance by the target (7.2.3.3) -/

structure ModAccept where
  flows : List Flow := []
  rules : Bool := false
  info : EndInfo := {}
  reselection : Bool := false
  newRelayId : Option Nat := none
  initiatorIp : Option Nat := none
  /-- The target's IP address to be used with the newly selected relay. -/
  targetIp : Option Nat := none
  /-- The target's IP address, named by a relay. -/
  targetCurrentIp : Option Nat := none
  newLsbKnrpId : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.3.3-001" "REQ-24554-7.2.3.3-002" "REQ-24554-7.2.3.3-003"]
def acceptFlows (accepted : List Flow) (rules : Bool) : ModAccept := { flows := accepted, rules }

/-- End UE information in an accept. -/
@[req "REQ-24554-7.2.3.3-004" "REQ-24554-7.2.3.3-005" "REQ-24554-7.2.3.3-006"
  "REQ-24554-7.2.3.3-007"]
def acceptEndInfo (c : SharedCtx) : EndInfo :=
  { sourceShall := c.role == .targetEnd && c.onTargetSide && c.layer3 && c.multipleSources
    sourceMay := c.role == .targetEnd && c.onTargetSide && c.onlyOne
    targetShall := c.role == .relayU2u && !c.onTargetSide && c.multipleTargets
    targetMay := c.role == .relayU2u && !c.onTargetSide && c.onlyOne }

/-- The target removes what the request asks to remove, and gives the lower layers the
added, modified or removed flows with the link identifier. -/
@[req "REQ-24554-7.2.3.3-008" "REQ-24554-7.2.3.3-009" "REQ-24554-7.2.3.3-010"
  "REQ-24554-7.2.3.3-011"]
def applyAccepted (p : Profile) (o : Operation) : Profile × List Nat :=
  (p.apply o, match o with
    | .addFlows fs | .modifyQos fs => fs.map (·.pqfi)
    | .associateApps cs | .removeApps cs => cs.map (·.1)
    | .removeFlows ids => ids
    | _ => [])

/-- A relay adding an end UE first establishes a link with it, then accepts. -/
@[req "REQ-24554-7.2.3.3-012" "REQ-24554-7.2.3.3-013" "REQ-24554-7.2.3.3-021"
  "REQ-24554-7.2.3.3-022"]
def addEndUeSteps (isRelay : Bool) : List RelayStep :=
  if isRelay then [.modifyToAddTarget, .acceptModification] else [.acceptModification]

/-- A target end UE names both end UEs and a changed MAC address; a relay names the target
end UE and always gives its MAC address. -/
@[req "REQ-24554-7.2.3.3-014" "REQ-24554-7.2.3.3-015" "REQ-24554-7.2.3.3-016"
  "REQ-24554-7.2.3.3-018"]
def addEndUeAccept (relay ethernet macChanged : Bool) : EndInfo :=
  { sourceShall := !relay, targetShall := true, mac := ethernet && (relay || macChanged) }

@[req "REQ-24554-7.2.3.3-017" "REQ-24554-7.2.3.3-019" "REQ-24554-7.2.3.3-020"]
def addEndUeExtras (ip : Option Nat) (dataIp : Bool) (flows : List Flow) (rules : Bool) :
    ModAccept := { flows, rules, targetIp := if dataIp then ip else none }

@[req "REQ-24554-7.2.3.3-023" "REQ-24554-7.2.3.3-024"]
def addEndUeL2Accept (relay : Bool) : EndInfo :=
  { sourceShall := !relay, targetShall := true }

/-- Releasing communication with one end UE: the relay may release the other link or just
remove its flows. -/
@[req "REQ-24554-7.2.3.3-025" "REQ-24554-7.2.3.3-026" "REQ-24554-7.2.3.3-027"]
def peerCleanup (keepPeerLink : Bool) : List String :=
  if keepPeerLink then ["modification: remove flows"] else ["release"]

@[req "REQ-24554-7.2.3.3-028" "REQ-24554-7.2.3.3-029" "REQ-24554-7.2.3.3-030"]
def releaseEndUeAccept (c : SharedCtx) : EndInfo :=
  { sourceShall := c.role == .targetEnd, targetShall := c.role == .relayU2u }

/-- Relay reselection at the target end UE: it may discover candidates and sets up a link
with the selected relay unless one exists. -/
@[req "REQ-24554-7.2.3.3-032" "REQ-24554-7.2.3.3-033"]
def linkToRelayNeeded (existingRelays : List Nat) (selected : Nat) : Bool :=
  !existingRelays.contains selected

@[req "REQ-24554-7.2.3.3-034" "REQ-24554-7.2.3.3-035" "REQ-24554-7.2.3.3-036"
  "REQ-24554-7.2.3.3-037"]
def reselectionAccept (relay : Nat) (initiatorIp targetIp : Nat) (ipUsed : Bool) : ModAccept :=
  { reselection := true, newRelayId := some relay, initiatorIp := some initiatorIp,
    targetIp := if ipUsed then some targetIp else none }

@[req "REQ-24554-7.2.3.3-038"]
theorem reselectionAccept_target_ip (relay a b : Nat) :
    (reselectionAccept relay a b true).targetIp = some b := rfl

/-- The relay's accept to the source end UE, sent after the target's. -/
@[req "REQ-24554-7.2.3.3-039" "REQ-24554-7.2.3.3-040" "REQ-24554-7.2.3.3-041"
  "REQ-24554-7.2.3.3-042"]
def reselectionAcceptRelay (relay : Nat) (currentIp newIp : Nat) (ipUsed : Bool) : ModAccept :=
  { reselection := true, newRelayId := some relay, targetCurrentIp := some currentIp,
    targetIp := if ipUsed then some newIp else none }

@[req "REQ-24554-7.2.3.3-043" "REQ-24554-7.2.3.3-044" "REQ-24554-7.2.3.3-045"]
def reselectionAcceptL2 (relay : Nat) : ModAccept :=
  { reselection := true, newRelayId := some relay, newLsbKnrpId := true }

@[req "REQ-24554-7.2.3.3-046"]
theorem reselectionAcceptL2_lsb (r : Nat) : (reselectionAcceptL2 r).newLsbKnrpId = true := rfl

/-- After sending the accept the target passes it down and, for layer-3 reselection, runs
T5096 during which no new accept is sent to the same initiator. -/
@[req "REQ-24554-7.2.3.3-047" "REQ-24554-7.2.3.3-048" "REQ-24554-7.2.3.3-049"]
def sendModAccept (t5096 : Bool) (reselectionL3 : Bool) : Option Bool :=
  if t5096 then none else some reselectionL3

@[req "REQ-24554-7.2.3.3-050"]
def mayDoQosAfterAccept (accepted : Bool) : Bool := accepted

/-- The new K_NRP ID is made of the MSBs of the initiator and the LSBs of the responder. -/
@[req "REQ-24554-7.2.3.3-051" "REQ-24554-7.2.3.3-052" "REQ-24554-7.2.3.3-053"
  "REQ-24554-7.2.3.4-011"]
def newKnrpId (msb lsb : BitVec 16) : BitVec 32 := msb ++ lsb

theorem newKnrpId_msb (m l : BitVec 16) : (newKnrpId m l).extractLsb' 16 16 = m := by
  unfold newKnrpId; bv_decide

theorem newKnrpId_lsb (m l : BitVec 16) : (newKnrpId m l).extractLsb' 0 16 = l := by
  unfold newKnrpId; bv_decide

/-! ## Completion by the initiating UE (7.2.3.4) -/

/-- The initiator stops T5081 and tells the lower layers about added, modified or removed
flows. -/
@[req "REQ-24554-7.2.3.4-001" "REQ-24554-7.2.3.4-002" "REQ-24554-7.2.3.4-003"]
def onModAccept (s : Supervision) (p : Profile) (o : Operation) :
    Supervision × Profile × List Nat := (s.stop, applyAccepted p o)

/-- A layer-3 relay answers the source end UE once the target end UE accepted: with an
establishment accept for an added end UE, with a modification accept for a change of QoS
flows. -/
@[req "REQ-24554-7.2.3.4-004" "REQ-24554-7.2.3.4-005"]
def relayAnswersSource (isL3Relay : Bool) (o : Operation) : Option String :=
  if isL3Relay then
    match o with
    | .addEndUeL3 => some "establishment accept"
    | .addFlows _ | .modifyQos _ | .removeFlows _ => some "modification accept"
    | _ => none
  else none

/-- After a relay reselection the source end UE links to the new relay and, at layer 3,
acknowledges with addresses; the relay passes the acknowledgement on. -/
@[req "REQ-24554-7.2.3.4-006" "REQ-24554-7.2.3.4-007"]
def afterReselection (existingRelays : List Nat) (selected : Nat) (layer3Source : Bool) :
    Bool × Bool := (linkToRelayNeeded existingRelays selected, layer3Source)

structure ModAck where
  reselection : Bool := true
  sourceIpNewRelay : Option Nat := none
  targetIp : Option Nat := none
  sourceIp : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.3.4-008"]
def ackFromSource (newSourceIp targetIp : Nat) (ipUsed : Bool) : ModAck :=
  if ipUsed then { sourceIpNewRelay := some newSourceIp, targetIp := some targetIp } else {}

@[req "REQ-24554-7.2.3.4-009" "REQ-24554-7.2.3.4-010"]
def ackFromRelay (newSourceIp oldSourceIp : Nat) (ipUsed : Bool) : ModAck :=
  if ipUsed then { sourceIpNewRelay := some newSourceIp, sourceIp := some oldSourceIp } else {}

@[req "REQ-24554-7.2.3.4-012" "REQ-24554-7.2.3.4-013" "REQ-24554-7.2.3.4-014"]
def replaceKnrpId (_old : BitVec 32) (msb lsb : BitVec 16) : BitVec 32 := newKnrpId msb lsb

@[req "REQ-24554-7.2.3.4-015" "REQ-24554-7.2.3.4-016"]
def modAcceptDuplicateMac (ethernet relay : Bool) (known : List Nat) (mac : Nat) : Bool :=
  releaseForDuplicateMac ethernet relay known mac

/-- On the acknowledgement the target and the relay stop T5096 and the target starts to
use the new relay. -/
@[req "REQ-24554-7.2.3.4-017" "REQ-24554-7.2.3.4-018"]
def onModAck (_t5096 : Bool) : Bool := false

/-! ## Rejection (7.2.3.5) -/

structure ModRejectCtx where
  notAllowed : Bool := false
  congested : Bool := false
  notSelectedRelay : Bool := false
  policyMisaligned : Bool := false
  associating : Bool := false
  noPacketFilters : Bool := false
  duplicateMac : Bool := false
  endUeRejected : Bool := false
  otherFailure : Bool := false
  /-- LADN PDU session of a relay outside the service area, or refused with cause #46. -/
  ladnUnavailable : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.3.5-001" "REQ-24554-7.2.3.5-002" "REQ-24554-7.2.3.5-003"
  "REQ-24554-7.2.3.5-004"]
def modPolicyCause (c : ModRejectCtx) : Option Cause :=
  if c.notAllowed then some .requiredServiceNotAllowed
  else if c.ladnUnavailable then some .protocolErrorUnspecified
  else if c.congested then some .lackOfResources
  else none

/-- The relay cause for a relay not selected, the misaligned policy of an association and
the lack of packet filters. -/
@[req "REQ-24554-7.2.3.5-005" "REQ-24554-7.2.3.5-006"]
def modRelayCause (c : ModRejectCtx) : Option Cause :=
  if c.notSelectedRelay then some .relayNotSelected
  else if c.associating && c.policyMisaligned then some .securityPolicyNotAligned
  else none

/-- Cause #16 "lack of local capabilities" is not in table 11.3.8.1, whose value 16 names
another cause (see ambiguities.md). -/
@[req "REQ-24554-7.2.3.5-007"]
def lackOfCapabilitiesCode : UInt8 := 16

@[req "REQ-24554-7.2.3.5-009" "REQ-24554-7.2.3.5-012"]
def modOtherCause (c : ModRejectCtx) : Option Cause :=
  if c.endUeRejected then some .endUeFailure
  else if c.duplicateMac then some .macNotUnique
  else if c.otherFailure then some .protocolErrorUnspecified
  else none

@[req "REQ-24554-7.2.3.5-015" "REQ-24554-7.2.3.5-017" "REQ-24554-7.2.3.5-018"]
theorem duplicate_mac_cause (c : ModRejectCtx) (h : c.duplicateMac = true)
    (n : c.endUeRejected = false) : modOtherCause c = some .macNotUnique := by
  simp [modOtherCause, h, n]

/-- After releasing the other link for a duplicate MAC address the source is told #111. -/
@[req "REQ-24554-7.2.3.5-016" "REQ-24554-7.2.3.5-019"]
def modMacFollowUp : Cause := .protocolErrorUnspecified

/-- A target end UE may name the source end UE in its reject. -/
@[req "REQ-24554-7.2.3.5-008"]
def targetEndRejectDetails (cause : Cause) : Reject := { cause, sourceEndInfo := true }

/-- Extra information elements of the relay's reject. -/
@[req "REQ-24554-7.2.3.5-010" "REQ-24554-7.2.3.5-011"]
def modRejectDetails (received : Cause) : Reject :=
  { cause := .endUeFailure, endUeFailureCause := some received, targetEndInfo := true }

/-- On reject the initiator stops T5081, aborts and, for some causes, does not try the
same change again for a while. -/
@[req "REQ-24554-7.2.3.5-013" "REQ-24554-7.2.3.5-014"]
def onModReject (s : Supervision) (c : Cause) : Supervision × Bool :=
  (s.stop, c == .requiredServiceNotAllowed || c == .lackOfResources ||
    c == .securityPolicyNotAligned)

/-! ## Abnormal cases (7.2.3.6) -/

@[req "REQ-24554-7.2.3.6.1-001" "REQ-24554-7.2.3.6.1-002"]
def onT5081 (max : Nat) (s : Supervision) : Supervision := s.expire max

inductive Collision where
  | releaseRequest | modificationRequest
  deriving Repr, DecidableEq

/-- A release or modification request of the peer aborts the own modification; a release
then proceeds. -/
@[req "REQ-24554-7.2.3.6.1-003" "REQ-24554-7.2.3.6.1-004" "REQ-24554-7.2.3.6.2-001"]
def onCollision (s : Supervision) (c : Collision) : Supervision × Bool :=
  (s.stop, c == .releaseRequest)

theorem onCollision_stops (s : Supervision) (c : Collision) :
    (onCollision s c).1.isRunning = false := rfl

end FiveGLean.TS24554.Link
