/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Npn.VnGroup

/-!
# TS 23.501: Cellular IoT, network behaviour and optimisations (clauses 5.31.1 to 5.31.6)

Preferred and Supported Network Behaviour, steering between EPC and 5GC,
Control Plane and User Plane CIoT 5GS Optimisation, NIDD and the Reliable Data
Service.
-/

namespace FiveGLean.TS23501.CIoT

open FiveGLean.Spec

/-! ## Clauses 5.31.1 and 5.31.2 -/

/-- Network behaviour a UE prefers or the AMF supports. -/
structure Behaviour where
  controlPlane : Bool
  userPlane : Bool
  n3 : Bool
  headerCompression : Bool
  deriving DecidableEq, Repr

/-- What the UE signals: it indicates N3 data transfer whenever User Plane
optimisation is supported, always Control Plane support on NB-IoT and N3 on
WB-E-UTRA. -/
@[req "REQ-23501-5.31.2-001" "REQ-23501-5.31.2-009" "REQ-23501-5.31.2-010"]
def ueBehaviour (b : Behaviour) (nbIot wbEutra : Bool) : Behaviour :=
  { controlPlane := b.controlPlane || nbIot
    userPlane := b.userPlane
    n3 := b.n3 || b.userPlane || wbEutra
    headerCompression := b.headerCompression }

/-- What the AMF indicates: N3 follows User Plane support, and NB-IoT UEs that
only support Control Plane optimisation get it. -/
@[req "REQ-23501-5.31.2-002" "REQ-23501-5.31.2-003" "REQ-23501-5.31.2-004"
  "REQ-23501-5.31.2-005"]
def amfBehaviour (b : Behaviour) (nbIotCpOnly : Bool) : Behaviour :=
  { b with n3 := b.n3 || b.userPlane, controlPlane := b.controlPlane || nbIotCpOnly }

@[req "REQ-23501-5.31.2-006" "REQ-23501-5.31.2-007" "REQ-23501-5.31.2-008"]
theorem amfBehaviour_n3 (b c) (h : b.userPlane = true) : (amfBehaviour b c).n3 = true := by
  simp [amfBehaviour, h]

theorem ueBehaviour_n3 (b n w) (h : b.userPlane = true) : (ueBehaviour b n w).n3 = true := by
  simp [ueBehaviour, h]

/-- The preferred behaviour may cause the Registration Request to be rerouted to
another AMF; roaming agreements permitting. -/
@[req "REQ-23501-5.31.2-011" "REQ-23501-5.31.1-001"]
def mayReroute (policyNeedsOtherAmf roamingAgreement : Bool) : Bool :=
  policyNeedsOtherAmf && roamingAgreement

/-! ## Clause 5.31.3: EPC and 5GC -/

/-- NB-IoT broadcasts N3 support; a UE with CIoT optimisations also sends its
5GC preferred behaviour with the EPC one. -/
@[req "REQ-23501-5.31.3-001" "REQ-23501-5.31.3-002"]
def behaviourInAttach (supportsCiot : Bool) : List String :=
  if supportsCiot then ["EPC Preferred Network Behaviour", "5GC Preferred Network Behaviour"]
  else ["EPC Preferred Network Behaviour"]

inductive Core where
  | epc
  | fiveGc
  deriving DecidableEq, Repr

def Core.other : Core → Core
  | .epc => .fiveGc
  | .fiveGc => .epc

/-- How a UE is steered away from a core: a reject with a cause, or for a UE in
5GMM-CONNECTED first a UE Configuration Update asking to register again. -/
@[req "REQ-23501-5.31.3-003" "REQ-23501-5.31.3-004" "REQ-23501-5.31.3-005"
  "REQ-23501-5.31.3-006"]
def redirectSteps (from_ : Core) (connected : Bool) : List String :=
  match from_ with
  | .fiveGc => if connected then ["UE Configuration Update", "Registration Reject"]
      else ["Registration Reject"]
  | .epc => ["Attach Reject"]

/-- Operator policies of both cores do not send a UE back and forth. -/
def consistent (steerFrom : Core → Bool) : Bool := !(steerFrom .epc && steerFrom .fiveGc)

theorem consistent_no_ping_pong (p c) (h : consistent p = true) (hc : p c = true) :
    p c.other = false := by
  cases c <;> simp_all [consistent, Core.other]

/-- With no suitable cell after redirection the UE may re-enable the disabled
mode. -/
@[req "REQ-23501-5.31.3-007"]
def reenable (cellFound : Bool) : Bool := !cellFound

/-! ## Clause 5.31.4: Control Plane optimisation -/

/-- Header compression is negotiated for IP and Ethernet data. -/
@[req "REQ-23501-5.31.4.1-001"]
def mayCompress (ipOrEthernet : Bool) : Bool := ipOrEthernet

/-- The inputs of the AMF's decision to mark a new session Control Plane Only. -/
structure NewSession where
  n3Negotiated : Bool
  nefAnchored : Bool
  /-- Whether the AMF included the indicator for existing UPF anchored
  sessions that interwork with EPS; `none` when there are none. -/
  existingEpsIndicator : Option Bool
  interworksEps : Bool
  policyCpOnly : Bool
  deriving DecidableEq, Repr

/-- Control Plane Only Indicator: always without N3 data transfer and for NEF
anchored sessions; EPS interworking UPF sessions follow the earlier ones; else
policy. -/
@[req "REQ-23501-5.31.4.1-002" "REQ-23501-5.31.4.1-005" "REQ-23501-5.31.4.1-006"
  "REQ-23501-5.31.4.1-007"]
def cpOnly (s : NewSession) : Bool :=
  if !s.n3Negotiated || s.nefAnchored then true
  else match s.interworksEps, s.existingEpsIndicator with
    | true, some b => b
    | _, _ => s.policyCpOnly

@[req "REQ-23501-5.31.4.1-008"]
theorem cpOnly_consistent_eps (s b) (h3 : s.n3Negotiated = true) (hn : s.nefAnchored = false)
    (hi : s.interworksEps = true) (he : s.existingEpsIndicator = some b) : cpOnly s = b := by
  simp [cpOnly, h3, hn, hi, he]

theorem cpOnly_without_n3 (s) (h : s.n3Negotiated = false) : cpOnly s = true := by
  simp [cpOnly, h]

/-- The indicator goes to the SMF; with it the session never has a user plane
connection, and if it no longer applies the session is released. -/
@[req "REQ-23501-5.31.4.1-003" "REQ-23501-5.31.4.1-004" "REQ-23501-5.31.4.1-010"]
def onIndicator (cpOnlyIndicator stillApplies : Bool) : String :=
  if !cpOnlyIndicator then "normal" else if stillApplies then "control-plane" else "release"

/-- Without the indicator, and with N3 negotiated, UE or SMF may set up N3 data
transfer, for example for large data volumes; Early Data Transmission is for
E-UTRA. -/
@[req "REQ-23501-5.31.4.1-009" "REQ-23501-5.31.4.2-001" "REQ-23501-5.31.4.2-002"
  "REQ-23501-5.31.4.1-011"]
def mayUseN3 (n3Negotiated indicator : Bool) : Bool := n3Negotiated && !indicator

theorem no_n3_with_indicator (n) : mayUseN3 n true = false := by simp [mayUseN3]

/-- NB-IoT mobility with Control Plane optimisation may use CP Relocation
Indication. -/
@[req "REQ-23501-5.31.4.3-001"]
def cpRelocation (nbIot controlPlane : Bool) : Bool := nbIot && controlPlane

/-! ## Clause 5.31.5: NIDD -/

/-- Unstructured (non-IP) data may use NIDD; whether it goes to the NEF follows
the NEF Identity for NIDD of the DNN/S-NSSAI subscription; PCO carry
parameters. -/
@[req "REQ-23501-5.31.5-001" "REQ-23501-5.31.5-002" "REQ-23501-5.31.5-003"
  "REQ-23501-5.31.5-005"]
def niddAnchor (nefIdentity : Option Nat) : String :=
  if nefIdentity.isSome then "NEF" else "UPF"

/-- With RDS the NEF finds the association by port numbers and policies mapping
AF and user identity to a DNN. -/
@[req "REQ-23501-5.31.5-004"]
def associationByPort (ports : List (Nat × Nat)) (port : Nat) : Option Nat := ports.lookup port

/-! ## Clause 5.31.6: Reliable Data Service -/

/-- A port reservation with a serialization format. -/
structure Reservation where
  source : Nat
  destination : Nat
  format : Nat
  deriving DecidableEq, Repr

/-- RDS is used with Unstructured sessions; the receiver rejects a reservation
with an unsupported format and the sender may try another. -/
@[req "REQ-23501-5.31.6-001" "REQ-23501-5.31.6-002" "REQ-23501-5.31.6-003"
  "REQ-23501-5.31.6-006"]
def reserve (supported : List Nat) (table : List Reservation) (r : Reservation) :
    Option (List Reservation) :=
  if supported.contains r.format then some (r :: table) else none

theorem reserve_supported (s t r t') (h : reserve s t r = some t') : r.format ∈ s ∧ r ∈ t' := by
  unfold reserve at h
  split at h
  · rename_i c
    cases h
    exact ⟨List.contains_iff_mem.mp c, List.mem_cons_self⟩
  · cases h

def release (table : List Reservation) (source destination : Nat) : List Reservation :=
  table.filter fun r => !(r.source == source && r.destination == destination)

/-- The format the NEF indicates: the UE's own, else one of the AF's not
previously rejected by the UE. -/
@[req "REQ-23501-5.31.6-004" "REQ-23501-5.31.6-005" "REQ-23501-5.31.6-007"]
def nefFormat (afFormats : List Nat) (ueIndicated : Option Nat) (rejected : List Nat) : Option Nat :=
  match ueIndicated with
  | some f => if afFormats.contains f then some f else afFormats.find? (!rejected.contains ·)
  | none => afFormats.find? (!rejected.contains ·)

/-- The SMF announces RDS in PCO when the NEF or UPF accepts it and DNN and
S-NSSAI enable it; only for Control Plane sessions that the AMF does not move to
the user plane. -/
@[req "REQ-23501-5.31.6-008" "REQ-23501-5.31.6-009"]
def useRds (accepted enabledForDnn cpOnlyOrKeptOnCp : Bool) : Bool :=
  accepted && enabledForDnn && cpOnlyOrKeptOnCp

end FiveGLean.TS23501.CIoT
