/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Son

/-!
# TS 38.300 clauses 16.1 to 16.8: URLLC, IMS voice, network slicing, RedCap barring, NPN and time
sensitive communications
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## URLLC: duplication and redundancy (16.1) -/

/-- State of the RLC entities of a duplication bearer. -/
structure DupBearer where
  /-- Secondary RLC entities and whether each is activated. -/
  secondaries : List (Nat × Bool)
  deriving DecidableEq, Repr

/-- A MAC CE activates or deactivates each configured secondary RLC entity. -/
@[req "REQ-38300-16.1.3-001"]
def dupControl (b : DupBearer) (ce : Nat → Option Bool) : DupBearer :=
  ⟨b.secondaries.map fun e => (e.1, (ce e.1).getD e.2)⟩

theorem dupControl_same_entities (b : DupBearer) (ce : Nat → Option Bool) :
    (dupControl b ce).secondaries.map (·.1) = b.secondaries.map (·.1) := by
  simp [dupControl, Function.comp_def]

/-- Effects of deactivating a secondary RLC entity: no re-establishment, no HARQ flush, PDCP tells
it to discard duplicated PDUs. -/
structure DupDeactivation where
  reestablish : Bool
  flushHarq : Bool
  discardDuplicates : Bool
  deriving DecidableEq, Repr

@[req "REQ-38300-16.1.3-002"]
def deactivateSecondary : DupDeactivation := ⟨false, false, true⟩

/-- Each activated RLC entity needs an activated serving cell for its logical channel; without one
duplication is deactivated for that entity. -/
@[req "REQ-38300-16.1.3-003"]
def dupAfterScellDeactivation (b : DupBearer) (hasActiveCell : Nat → Bool) : DupBearer :=
  ⟨b.secondaries.map fun e => (e.1, e.2 && hasActiveCell e.1)⟩

theorem active_dup_has_cell (b : DupBearer) (f : Nat → Bool) (e : Nat)
    (h : (e, true) ∈ (dupAfterScellDeactivation b f).secondaries) : f e = true := by
  simp [dupAfterScellDeactivation] at h
  obtain ⟨x, _, rfl, hf⟩ := h
  exact hf

/-- A duplicate and the original PDCP PDU are not sent on the same carrier; an acknowledgement
by one RLC entity discards the copies in the others. -/
@[req "REQ-38300-16.1.3-004" "REQ-38300-16.1.3-005"]
def carriersDisjoint (original duplicate : List Nat) : Bool := original.all (!duplicate.contains ·)

def discardOnAck (pending : List (Nat × Nat)) (ackedSn ackingEntity : Nat) : List (Nat × Nat) :=
  pending.filter fun p => p.1 != ackedSn || p.2 == ackingEntity

theorem other_copies_discarded (p : List (Nat × Nat)) (sn e e' : Nat) (h : e' ≠ e) :
    (sn, e') ∉ discardOnAck p sn e := by
  simp [discardOnAck, h]

/-- Redundant PDU sessions: the UE may set up two; their DRB resources are isolated; if the RAN
cannot keep the user planes disjoint, local configuration decides whether to keep them. -/
@[req "REQ-38300-16.1.6-001" "REQ-38300-16.1.6.1-001" "REQ-38300-16.1.6.1-002"
  "REQ-38300-16.1.6.1-003"]
def redundantSessions (first second : List Nat) (keepIfOverlap : Bool) : Bool :=
  first.all (!second.contains ·) || keepIfOverlap

/-- Configured grant retransmission with a CG retransmission timer: the UE picks the HARQ process,
possibly by logical channel priority when the overlapping prioritization is configured. -/
@[req "REQ-38300-16.1.7-001" "REQ-38300-16.1.7-002" "REQ-38300-16.1.7-003"]
def harqProcessForCg (retxTimer byPriority : Bool) (free : List (Nat × Nat)) (fixedByFormula : Nat) :
    Option Nat :=
  if !retxTimer then some fixedByFormula
  else if byPriority then (free.mergeSort fun a b => a.2 ≤ b.2).head?.map (·.1)
  else free.head?.map (·.1)

/-! ## IMS voice and video (16.2) -/

/-- The gNB may recommend a bit rate; a UE may use it, and may ask the gNB whether a rate proposed
by its peer can be provided. -/
@[req "REQ-38300-16.2.1.1-001" "REQ-38300-16.2.1.1-002" "REQ-38300-16.2.1.1-003"]
def adaptRate (current : Nat) (recommended : Option Nat) : Nat := recommended.getD current

def rateQuery (peerRate gnbMax : Nat) : Bool := peerRate ≤ gnbMax

/-- A UE in good coverage may prefer a shorter DRX cycle to cut air delay, reported by
`DelayBudgetReport`, and updates it when quality changes. -/
@[req "REQ-38300-16.2.1.2-001" "REQ-38300-16.2.1.2-002"]
def delayBudgetReport (goodCoverage qualityChanged : Bool) (preference : Int) : Option Int :=
  if goodCoverage || qualityChanged then some preference else none

/-! ## Network slicing (16.3) -/

/-- Resources reserved for one slice by the RRM policies. -/
structure SlicePolicy where
  slice : Nat
  dedicated : Nat
  prioritized : Nat := 0
  maxBitRate : Option Nat := none
  deriving DecidableEq, Repr

/-- A node may support several slices and apply its own policy to each; a per-slice maximum bit
rate may be enforced per UE; dedicating all resources to one slice is possible. -/
@[req "REQ-38300-16.3.1-001" "REQ-38300-16.3.1-002" "REQ-38300-16.3.1-003"
  "REQ-38300-16.3.1-006"]
def sliceRate (p : List SlicePolicy) (slice requested : Nat) : Nat :=
  match (p.find? (·.slice == slice)).bind (·.maxBitRate) with
  | some m => min requested m
  | none => requested

theorem slice_mbr_enforced (p : List SlicePolicy) (s r m : Nat)
    (h : (p.find? (·.slice == s)).bind (·.maxBitRate) = some m) : sliceRate p s r ≤ m := by
  simp [sliceRate, h, Nat.min_le_right]

/-- Protection against starvation: each slice keeps its dedicated resources when others overload
the shared pool. -/
@[req "REQ-38300-16.3.1-005"]
def sliceGrant (p : SlicePolicy) (shared demand : Nat) : Nat :=
  min demand (p.dedicated + p.prioritized + shared)

theorem dedicated_guaranteed (p : SlicePolicy) (sh d : Nat) (h : p.dedicated ≤ d) :
    p.dedicated ≤ sliceGrant p sh d := by
  unfold sliceGrant; omega

/-- NSSAI may help the selection of the AMF at initial attach. -/
@[req "REQ-38300-16.3.1-004"]
def selectAmf (nssai : Option (List Nat)) (amfs : List (Nat × List Nat)) (dflt : Nat) : Nat :=
  match nssai with
  | some n => ((amfs.find? fun a => n.all a.2.contains).map (·.1)).getD dflt
  | none => dflt

/-- Barring per access category may protect against congested slices; a slice may only be
available in part of the network. -/
@[req "REQ-38300-16.3.1-007" "REQ-38300-16.3.1-008"]
def sliceAvailable (area : List Nat) (cell : Nat) (barred : Bool) : Bool :=
  area.contains cell && !barred

/-- Neighbour slice knowledge (and NSAG information) may be configured by OAM or exchanged, to help
inter-frequency mobility. -/
@[req "REQ-38300-16.3.1-009" "REQ-38300-16.3.1-010"]
def preferNeighbour (neighbours : List (Nat × List Nat)) (slice : Nat) : Option Nat :=
  (neighbours.find? fun n => n.2.contains slice).map (·.1)

/-- A service request for a slice is handled whether or not the slice is available in the area:
admission depends on support, resources and the requested service. -/
@[req "REQ-38300-16.3.1-011" "REQ-38300-16.3.1-012"]
def admitSlice (supported resources serviceSupported : Bool) : Bool :=
  supported && resources && serviceSupported

/-- Partially allowed NSSAI: received from the AMF, possibly used for mobility. -/
@[req "REQ-38300-16.3.1-013" "REQ-38300-16.3.1-014"]
def mobilitySlices (allowed partially : List Nat) (usePartial : Bool) : List Nat :=
  if usePartial then allowed ++ partially else allowed

/-- Cells outside the area of service may get zero resources for a slice, and neighbours may be
told. -/
@[req "REQ-38300-16.3.1-015" "REQ-38300-16.3.1-016"]
def outOfServiceResources (inArea : Bool) (share : Nat) : Nat := if inArea then share else 0

theorem zero_outside (s : Nat) : outOfServiceResources false s = 0 := rfl

/-- Before the initial context setup provisional local policies may apply, from the requested
slice. -/
@[req "REQ-38300-16.3.1-017"]
def provisionalPolicy (contextSetup : Bool) (requested : Nat) : Option Nat :=
  if contextSetup then none else some requested

/-- Slice replacement for a PDU session may be supported. -/
@[req "REQ-38300-16.3.1-018"]
def replaceSlice (sessionSlice : Nat) (replacement : Option Nat) : Nat :=
  replacement.getD sessionSlice

/-- A slice may be given shared, prioritized or dedicated resources; on shortage multi-carrier
resource sharing or repartitioning may keep continuity. -/
@[req "REQ-38300-16.3.3.1-001" "REQ-38300-16.3.3.2-001"]
def allocateSlice (p : SlicePolicy) (shared otherCarrier demand : Nat) : Nat :=
  min demand (p.dedicated + p.prioritized + shared + otherCarrier)

theorem sharing_never_reduces (p : SlicePolicy) (s o d : Nat) :
    allocateSlice p s 0 d ≤ allocateSlice p s o d := by
  unfold allocateSlice; omega

/-- RRM policy measurements go to O&M, which may update the slice policies; slice-based
reselection information has priorities per NSAG and frequency. -/
@[req "REQ-38300-16.3.3.2-002" "REQ-38300-16.3.3.2-003"]
def nsagFrequencyPriority (info : List (Nat × Nat × Nat)) (nsag freq : Nat) : Option Nat :=
  (info.find? fun e => e.1 == nsag && e.2.1 == freq).map (·.2.2)

/-- The AMF Configuration Update may update the slice list; the message to the UE has the Allowed
NSSAI and the S-NSSAIs of PDU sessions, possibly a partially allowed one. -/
@[req "REQ-38300-16.3.4.2-001" "REQ-38300-16.3.4.3-001"]
def contextMessage (allowed sessionSlices : List Nat) (partially : Option (List Nat)) :
    List Nat × List Nat × Option (List Nat) := (allowed, sessionSlices, partially)

/-! ## RedCap barring, NPN (16.5 - 16.7) -/

/-- A barred cell may still be acceptable for emergency calls of (e)RedCap and 2Rx XR UEs. -/
@[req "REQ-38300-16.5.5-001"]
def acceptableForEmergency (barredForType emergencyAllowed : Bool) : Bool :=
  !barredForType || emergencyAllowed

/-- SNPN IMS emergency support indicator: "support" if any AMF supports emergency services. -/
@[req "REQ-38300-16.6.1-001"]
def emergencyIndicator (amfSupport : List Bool) : String :=
  if amfSupport.any id then "support" else "not supported"

/-- AMF check of a UE-associated NG connection on a restricted (NPN/CAG) access: failure means
rejecting it with a cause towards the NG-RAN node. -/
@[req "REQ-38300-16.6.4-001" "REQ-38300-16.7.4-001"]
def npnAccessCheck (accessAllowed : Bool) : Option String :=
  if accessAllowed then none else some "reject with cause"

/-- An SNPN may admit UEs with credentials from a Credentials Holder, and may offer restricted
connectivity for remote provisioning; both may broadcast supported GINs. -/
@[req "REQ-38300-16.6.5-001" "REQ-38300-16.6.5-002" "REQ-38300-16.6.6-001"
  "REQ-38300-16.6.6-002"]
def snpnSib18 (externalCredentials onboarding : Bool) (gins : Option (List Nat)) :
    Bool × Bool × List Nat := (externalCredentials, onboarding, gins.getD [])

/-- Dual connectivity may involve PNI-NPN and PLMN cells, within the mobility restrictions. -/
@[req "REQ-38300-16.7.1-001"]
def npnDcValid (r : Option Restrictions) (plmn : Nat) (master secondary : Option Nat) : Bool :=
  mobilityAllowed r plmn master && mobilityAllowed r plmn secondary

/-- CAG cell selection may use an autonomous search that does not contradict dedicated reselection
priorities; a PCI range for CAG cells may be broadcast. -/
@[req "REQ-38300-16.7.2.1-001" "REQ-38300-16.7.2.1-002"]
def autonomousSearchCells (dedicated : Option (List Nat)) (found : List Nat)
    (cagPciRange : Option (Nat × Nat)) : List Nat :=
  let inRange := match cagPciRange with
    | some (lo, hi) => found.filter fun p => lo ≤ p && p ≤ hi
    | none => found
  match dedicated with
  | some d => inRange.filter d.contains
  | none => inRange

theorem search_respects_dedicated (d f : List Nat) (r : Option (Nat × Nat)) :
    autonomousSearchCells (some d) f r ⊆ d := by
  intro x hx
  simp [autonomousSearchCells] at hx
  exact hx.2

/-- Paging of a CAG-restricted UE: the node may skip cells the UE is not allowed to camp on, and
pass the list to a neighbour for RAN paging of an INACTIVE UE. -/
@[req "REQ-38300-16.7.5-001" "REQ-38300-16.7.5-002" "REQ-38300-16.7.5-003"
  "REQ-38300-16.7.5-004"]
def cagPagingCells (allowed : List Nat) (nonCagAllowed : Bool) (cells : List (Nat × Option Nat)) :
    List Nat :=
  (cells.filter fun c => match c.2 with
    | some cag => allowed.contains cag
    | none => nonCagAllowed).map (·.1)

theorem cag_cell_paged_only_if_allowed (a : List Nat) (cells : List (Nat × Option Nat))
    (c : Nat) (h : c ∈ cagPagingCells a false cells) : ∃ g ∈ a, (c, some g) ∈ cells := by
  simp [cagPagingCells] at h
  obtain ⟨o, hm, ho⟩ := h
  cases o with
  | none => simp at ho
  | some g => exact ⟨g, by simpa using ho, hm⟩

/-! ## Time sensitive communications and time synchronisation (16.8) -/

/-- Reference time signalled by RRC with 10 ns granularity and an optional uncertainty. -/
structure ReferenceTime where
  time10ns : Nat
  uncertainty : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-38300-16.8.1-001" "REQ-38300-16.8.1-002"]
def referenceTime (ns : Nat) (uncertainty : Option Nat) : ReferenceTime := ⟨ns / 10, uncertainty⟩

theorem reference_time_granularity (ns : Nat) (u : Option Nat) :
    (referenceTime ns u).time10ns * 10 ≤ ns ∧ ns < (referenceTime ns u).time10ns * 10 + 10 := by
  simp [referenceTime]; omega

/-- The UE may ask for reference time; propagation delay compensation, by RTT or TA, may be done
at the UE or the gNB. -/
@[req "REQ-38300-16.8.1-003" "REQ-38300-16.8.1-004"]
def compensate (atUe : Bool) (time10ns delay10ns : Nat) : Nat :=
  if atUe then time10ns + delay10ns else time10ns

/-- TSC assistance information from the core or a source gNB may be used by the scheduler to
schedule periodic flows and meet the survival time; duplicated DRBs enter survival time state on
a retransmission grant. -/
@[req "REQ-38300-16.8.1-005" "REQ-38300-16.8.1-006" "REQ-38300-16.8.1-007"]
def survivalState (duplicationActive retxGrantOnActiveLch : Bool) : Bool :=
  duplicationActive && retxGrantOnActiveLch

/-- Timing synchronisation status: it may change; the TSCTSF may get it from the gNB or OAM; a UE
may get clock quality according to its reporting control. -/
@[req "REQ-38300-16.8.2.1-001" "REQ-38300-16.8.2.1-002" "REQ-38300-16.8.2.1-003"]
def clockQualityForUe (controlled : Bool) (status : Nat) : Option Nat :=
  if controlled then some status else none

/-- The gNB may get a RAN timing synchronisation status request from the AMF and may have
thresholds per attribute. -/
@[req "REQ-38300-16.8.2.2-001" "REQ-38300-16.8.2.2-002"]
def statusDegraded (thresholds measured : List Nat) : Bool :=
  (thresholds.zip measured).any fun p => p.1 < p.2

/-- The gNB may detect a change on a primary source event; an update makes the RRC tell NAS, which
may ask for RRC setup or resume. -/
@[req "REQ-38300-16.8.2.3-001" "REQ-38300-16.8.2.3-002" "REQ-38300-16.8.2.3-003"]
def onTimingUpdate (updateAvailable nasWantsConnection : Bool) (state : UeRrc) : Option String :=
  if updateAvailable && nasWantsConnection then
    match state with
    | .idle => some "RRCSetup"
    | .inactive => some "RRCResume"
    | .connected => none
  else none

/-- The NG-RAN may give proactive or reactive feedback and get uplink burst arrival times in UE
assistance information. -/
@[req "REQ-38300-16.8.3-001" "REQ-38300-16.8.3-002"]
def burstFeedback (arrival : Option Nat) (proactive : Bool) : Option (Nat × Bool) :=
  arrival.map (·, proactive)

end FiveGLean.TS38300
