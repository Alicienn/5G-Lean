/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Methods

/-!
# TS 38.305 clause 5: the NG-RAN UE positioning architecture

The LMF, the AMF, the NG-RAN nodes with their TRPs, the UE and the Positioning Reference
Unit, the signalling access of the LMF to NG-RAN nodes and the LMF choice of positioning
methods.

Main properties: `selected_supported` (a method the LMF selects is supported by the UE and by
every node it needs), `access_needs_common_amf` (an LMF reaches a node only through an AMF
with signalling access to both) and `prn_correction_exact` (the PRU correction removes the
error it measured).
-/

namespace FiveGLean.TS38305.Architecture

open FiveGLean.Spec
open FiveGLean.TS38305.Methods

/-! ## Signalling access between LMF and NG-RAN nodes (5.3) -/

/-- The AMFs with signalling access to an LMF and to a node. -/
structure Topology where
  lmfAmfs : List Nat
  nodeAmfs : Nat → List Nat

/-- The AMFs through which an LMF can reach a node: those with access to both. -/
def Topology.paths (t : Topology) (node : Nat) : List Nat :=
  t.lmfAmfs.filter (fun a => a ∈ t.nodeAmfs node)

/-- An LMF can interact with any node reachable through an AMF with signalling access to
both; non UE associated messages may use any such AMF. -/
@[req "REQ-38305-5.3.1-001" "REQ-38305-5.3.1-002" "REQ-38305-5.3.2-001" "REQ-38305-5.3.4-002"]
def Topology.reachable (t : Topology) (node : Nat) : Bool := !(t.paths node).isEmpty

/-- Without a common AMF there is no access. -/
theorem access_needs_common_amf (t : Topology) (n : Nat) (h : t.reachable n = true) :
    ∃ a, a ∈ t.lmfAmfs ∧ a ∈ t.nodeAmfs n := by
  simp only [Topology.reachable, Bool.not_eq_true'] at h
  cases hp : t.paths n with
  | nil => simp [hp] at h
  | cons a l =>
    have : a ∈ t.paths n := by simp [hp]
    simp [Topology.paths] at this
    exact ⟨a, this.1, this.2⟩

/-- UE associated NRPPa uses the serving AMF of the UE. -/
def ueAssociatedPath (servingAmf : Nat) (t : Topology) (node : Nat) : Option Nat :=
  if servingAmf ∈ t.paths node then some servingAmf else none

/-! ## Sounding reference signal activation (5.3.4) -/

/-- The time behaviour of a configured SRS. -/
inductive SrsType where
  | periodic
  | semiPersistent
  | aperiodic
  deriving DecidableEq, Repr

/-- The LMF may activate and deactivate a semi-persistent or aperiodic SRS; a periodic one
needs no activation. -/
@[req "REQ-38305-5.3.4-001"]
def SrsType.activatable : SrsType → Bool
  | .periodic => false
  | _ => true

/-! ## The UE (5.4.1) -/

/-- The sources a UE may measure. -/
@[req "REQ-38305-5.4.1-001"]
inductive UeMeasurementSource where
  | nrDownlink
  | sidelink
  | eutra
  | gnss
  | tbs
  | wlan
  | bluetooth
  | barometer
  | motionSensors
  deriving DecidableEq, Repr

/-- What the UE can do on its own: host an LCS application, run its own positioning function,
use network assistance with it, and run AI/ML inference of its location. -/
@[req "REQ-38305-5.4.1-002" "REQ-38305-5.4.1-003" "REQ-38305-5.4.1-004" "REQ-38305-5.4.1-005"]
structure UeFeatures where
  lcsApplication : Bool := false
  computesPosition : Bool := false
  independentPositioning : Bool := false
  usesNetworkAssistance : Bool := false
  deriving DecidableEq, Repr

/-- A position obtained by the UE's independent function, without any NG-RAN transmission. -/
def UeFeatures.independentReport (f : UeFeatures) (fix : Option Nat) : Option Nat :=
  if f.independentPositioning then fix else none

/-- A UE using AI/ML models may infer its location from NR downlink measurements. -/
@[req "REQ-38305-5.4.1-006"]
def aimlInfer (model : Option (List Int → Nat)) (downlink : List Int) : Option Nat :=
  model.map (fun f => f downlink)

/-! ## NG-RAN nodes (5.4.2, 5.4.3) -/

/-- What a transmission reception point does. -/
inductive TrpRole where
  | tpOnly
  | rpOnly
  | both
  deriving DecidableEq, Repr

/-- A TRP, served by a gNB or ng-eNB, possibly on board a satellite (NTN). -/
@[req "REQ-38305-5.4.2-003" "REQ-38305-5.4.2-004" "REQ-38305-5.4.3-002"]
structure Trp where
  id : Nat
  role : TrpRole
  onSatellite : Bool := false
  deriving DecidableEq, Repr

/-- The roles of a NG-RAN node in positioning: it may provide measurements for a UE, may make
measurements of its radio signals and report them to the LMF, and may broadcast the
assistance data received from the LMF. -/
@[req "REQ-38305-5.4.2-001" "REQ-38305-5.4.2-002" "REQ-38305-5.4.3-001" "REQ-38305-5.4.3-003"]
structure RanNode where
  id : Nat
  trps : List Trp := []
  measures : Bool := true
  broadcastInfo : Option (List String) := none
  deriving Repr

/-- The posSIBs a node broadcasts are exactly those the LMF gave it. -/
@[req "REQ-38305-5.4.2-006"]
def RanNode.broadcast (n : RanNode) : List String := n.broadcastInfo.getD []

/-- A node without assistance data broadcasts nothing. -/
theorem no_data_no_broadcast (n : RanNode) (h : n.broadcastInfo = none) : n.broadcast = [] := by
  simp [RanNode.broadcast, h]

/-- A gNB hosting an AI/ML model infers measurements from the signals of a UE. -/
@[req "REQ-38305-5.4.2-005"]
def gnbInferMeasurements (model : Option (List Int → List Int)) (signals : List Int) : List Int :=
  match model with
  | some f => f signals
  | none => signals

/-! ## The LMF (5.4.4) -/

/-- The capabilities the LMF weighs when choosing a method. -/
structure Capabilities where
  ue : List Method := []
  gnb : List Method := []
  ngEnb : List Method := []

/-- Which node a method needs: the UL and Multi-RTT methods need the gNB, the E-CID based on
LTE signals needs the ng-eNB; the others only the UE. -/
def needsGnb : Method → Bool
  | .ulTdoa | .ulAoa | .multiRtt | .nrEcid => true
  | _ => false

/-- The methods that need the ng-eNB. -/
def needsNgEnb : Method → Bool
  | .ecid | .otdoa => true
  | _ => false

/-- The LCS client type and QoS, as factors of the method choice. -/
structure Request where
  clientType : String
  accuracyMetres : Nat
  responseTimeSec : Nat
  deriving DecidableEq, Repr

/-- The LMF selects methods from the client type, the QoS (through `fits`) and the capabilities
of UE, gNB and ng-eNB; then invokes them in the UE, the gNB and the ng-eNB. -/
@[req "REQ-38305-5.4.4-006"]
def selectMethods (fits : Request → Method → Bool) (r : Request) (c : Capabilities)
    (candidates : List Method) : List Method :=
  candidates.filter (fun m =>
    fits r m && (needsGnb m || needsNgEnb m || m ∈ c.ue) &&
      (!needsGnb m || m ∈ c.gnb) && (!needsNgEnb m || m ∈ c.ngEnb))

/-- A selected method is supported by every side it needs. -/
theorem selected_supported (f : Request → Method → Bool) (r : Request) (c : Capabilities)
    (cs : List Method) (m : Method) (h : m ∈ selectMethods f r c cs) :
    (needsGnb m = true → m ∈ c.gnb) ∧ (needsNgEnb m = true → m ∈ c.ngEnb) ∧
      (needsGnb m = false → needsNgEnb m = false → m ∈ c.ue) := by
  simp [selectMethods] at h
  obtain ⟨_, ⟨⟨_, h1⟩, h2⟩, h3⟩ := h
  refine ⟨fun hg => ?_, fun hn => ?_, fun hg hn => ?_⟩
  · exact h2.resolve_left (by simp [hg])
  · exact h3.resolve_left (by simp [hn])
  · rcases h1 with (h | h) | h
    · simp [hg] at h
    · simp [hn] at h
    · exact h

/-- What the LMF gets from a method: a location estimate (UE based) or measurements (UE
assisted and network based). -/
@[req "REQ-38305-5.4.4-007"]
inductive Yield where
  | estimate (e : General.Estimate)
  | measurements (values : List Int)
  deriving Repr

/-- Services the LMF provides: positioning and delivery of assistance data, towards the UE and
towards the node for measurements. -/
@[req "REQ-38305-5.4.4-001" "REQ-38305-5.4.4-002"]
inductive LmfAction where
  | askNodeForMeasurements (node : Nat)
  | deliverAssistance (items : List String)
  | obtainLocation
  deriving DecidableEq, Repr

/-- Broadcast assistance data goes to several NG-RAN nodes, possibly segmented and ciphered. -/
@[req "REQ-38305-5.4.4-003" "REQ-38305-5.4.4-004"]
structure BroadcastPlan where
  nodes : List Nat
  segmented : Bool := false
  ciphered : Bool := false
  deriving DecidableEq, Repr

/-- Ciphering keys go from the LMF to AMFs, which distribute them to UEs. -/
@[req "REQ-38305-5.4.4-005"]
def keyRecipients (amfs : List Nat) (cipheredBroadcast : Bool) : List Nat :=
  if cipheredBroadcast then amfs else []

/-! ## Hybrid positioning -/

/-- The most accurate of a list of estimates. -/
def mostAccurate : List General.Estimate → Option General.Estimate
  | [] => none
  | e :: es =>
    match mostAccurate es with
    | none => some e
    | some b => if e.uncertaintyMetres ≤ b.uncertaintyMetres then some e else some b

/-- The LMF may combine all results into a single location estimate. The default choice keeps
the most accurate result and records every method used; the accuracy and velocity of the
result are determined with it. -/
@[req "REQ-38305-5.4.4-008" "REQ-38305-5.4.4-009"]
def combine (es : List General.Estimate) : Option General.Estimate :=
  (mostAccurate es).map (fun b => { b with usedMethods := es.flatMap (·.usedMethods) })

theorem mostAccurate_cons_ne_none (x : General.Estimate) (t : List General.Estimate) :
    mostAccurate (x :: t) ≠ none := by
  simp only [mostAccurate]
  cases mostAccurate t with
  | none => simp
  | some c =>
    by_cases hle : x.uncertaintyMetres ≤ c.uncertaintyMetres <;> simp [hle]

theorem mostAccurate_min (es : List General.Estimate) (b : General.Estimate)
    (h : mostAccurate es = some b) : ∀ e ∈ es, b.uncertaintyMetres ≤ e.uncertaintyMetres := by
  induction es generalizing b with
  | nil => simp [mostAccurate] at h
  | cons x t ih =>
    intro e he
    simp only [mostAccurate] at h
    cases hc : mostAccurate t with
    | none =>
      simp [hc] at h
      subst h
      cases t with
      | nil => simp at he; simp [he]
      | cons y u => exact absurd hc (mostAccurate_cons_ne_none y u)
    | some c =>
      have hc' := ih c hc
      simp only [hc] at h
      by_cases hle : x.uncertaintyMetres ≤ c.uncertaintyMetres
      · simp only [hle, ite_true, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 he with rfl | he
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hc' e he)
      · simp only [hle, ite_false, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 he with rfl | he
        · exact Nat.le_of_lt (Nat.lt_of_not_le hle)
        · exact hc' e he

/-- A combined estimate exists as soon as there is one result, and is never less accurate than
any of them. -/
theorem combine_not_worse (es : List General.Estimate) (c : General.Estimate)
    (h : combine es = some c) : ∀ e ∈ es, c.uncertaintyMetres ≤ e.uncertaintyMetres := by
  simp only [combine, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact mostAccurate_min es b hb

/-- The LMF passes updated positioning capability to the AMF and receives stored capability. -/
@[req "REQ-38305-5.4.4-010"]
structure CapabilityStore where
  stored : Option (List Method) := none

/-- A fresh report replaces the stored capability; the store answers what it has. -/
def CapabilityStore.update (s : CapabilityStore) (c : Option (List Method)) : CapabilityStore :=
  { stored := c.or s.stored }

/-- The LMF may hold an AI/ML model, trained by itself or elsewhere, to infer the UE location
from gNB measurements. -/
@[req "REQ-38305-5.4.4-011" "REQ-38305-5.4.4-012"]
structure LmfModel where
  infer : List Int → Nat
  trainedByLmf : Bool := false

/-- Ground truth labels with a quality indicator and time stamp, given to a gNB on request. -/
@[req "REQ-38305-5.4.4-013"]
structure GroundTruthLabel where
  value : Int
  quality : Nat
  timestamp : Nat
  deriving DecidableEq, Repr

/-- The LMF gives the labels only on request. -/
def labelsFor (requested : Bool) (labels : List GroundTruthLabel) : List GroundTruthLabel :=
  if requested then labels else []

/-! ## Positioning reference units (5.4.5) -/

/-- A PRU at a known location: the difference between what it measures and what is expected at
that place is a correction for nearby devices. -/
def pruCorrection (measured expected : Int) : Int := expected - measured

/-- A measurement corrected with a PRU. The correction can be given to the target device in its
assistance data. -/
@[req "REQ-38305-5.4.5-001"]
def corrected (targetMeasured correction : Int) : Int := targetMeasured + correction

/-- When the target sees the same error as the PRU, the correction removes it exactly. -/
theorem prn_correction_exact (truthPru truthUe err : Int) :
    corrected (truthUe + err) (pruCorrection (truthPru + err) truthPru) = truthUe := by
  simp only [corrected, pruCorrection]
  omega

/-! ## Operations between AMF and LMF (5.1, 5.2) -/

/-- What the LMF returns to the AMF: success or failure and, if requested and obtained, a
location estimate. -/
structure LocationResult where
  success : Bool
  estimate : Option General.Estimate := none
  deriving Repr

/-- Why the AMF starts a location service. -/
inductive Trigger where
  /-- A 5GC entity (e.g. GMLC) asked. -/
  | entity
  /-- The AMF decided itself (e.g. an emergency call). -/
  | amfItself
  /-- The UE asked at NAS level. -/
  | ue
  deriving DecidableEq, Repr

/-- The LMF processes the request: it may give the UE assistance data and may position it, and
returns the result to the AMF. -/
@[req "REQ-38305-5.1-001"]
def process (assistanceWanted positioningWanted : Bool) : List LmfAction :=
  (if assistanceWanted then [.deliverAssistance []] else []) ++
    (if positioningWanted then [.obtainLocation] else [])

/-- Where the AMF sends the result: back to the requester, or to the service the AMF started. -/
inductive Recipient where
  | requestingEntity
  | ue
  | triggeringService
  deriving DecidableEq, Repr

/-- The AMF uses the result according to the trigger: a self triggered request assists the
service that needed it (e.g. the location given to a GMLC for an emergency call). -/
@[req "REQ-38305-5.2-001"]
def resultRecipient : Trigger → Recipient
  | .entity => .requestingEntity
  | .amfItself => .triggeringService
  | .ue => .ue

/-- The NG-RAN node may release the signalling connection while positioning is ongoing; the
positioning session survives it. -/
@[req "REQ-38305-5.2-002"]
structure Session where
  connected : Bool := true
  active : Bool := true
  deriving DecidableEq, Repr

/-- Releasing the connection leaves the session active. -/
def Session.release (s : Session) : Session := { s with connected := false }

/-- A release never ends a positioning session. -/
theorem release_keeps_session (s : Session) : s.release.active = s.active := rfl

/-- One NG-RAN node controls several TRPs or TPs; with a split gNB, a gNB-DU may include the
TRP functionality, for a TP, an RP or both, without offering cell services. -/
@[req "REQ-38305-5.1-002" "REQ-38305-5.1-006"]
structure GnbDu where
  trps : List Trp
  offersCellService : Bool := true
  deriving Repr

/-- Proprietary connections an LMF may have outside this specification (to an E-SMLC or an
SLP). -/
@[req "REQ-38305-5.1-003" "REQ-38305-5.1-005"]
inductive ExternalPeer where
  | esmlc
  | slp
  deriving DecidableEq, Repr

/-- The LMF may set up a secure user plane connection with the UE through the UPF for
supplementary service and LPP messages. -/
@[req "REQ-38305-5.1-004"]
inductive Plane where
  | control
  | user
  deriving DecidableEq, Repr

end FiveGLean.TS38305.Architecture
