/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Scheduling

/-!
# TS 38.300 clauses 12 to 14: QoS, security and UE capabilities
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## QoS (12.1) -/

/-- A QoS flow and the parameters stage 2 relies on. -/
structure QosFlow where
  qfi : Nat
  gbr : Bool
  notificationControl : Bool := false
  /-- Alternative QoS parameter sets, by reference. -/
  alternatives : List Nat := []
  moreFrequent : Bool := false
  deriving DecidableEq, Repr

/-- GBR or non-GBR is a property of the flow's profile. -/
@[req "REQ-38300-12.1-002"]
def flowType (f : QosFlow) : String := if f.gbr then "GBR" else "Non-GBR"

/-- NB-IoT UE with NG-U data: one DRB per PDU session. -/
@[req "REQ-38300-12.1-001"]
def nbIotDrbs (sessions : List Nat) : List (Nat × Nat) := sessions.map fun s => (s, s)

theorem nbIot_one_drb_per_session (l : List Nat) : (nbIotDrbs l).map (·.1) = l := by
  simp [nbIotDrbs, Function.comp_def]

/-- Notification towards the SMF when the GBR QoS of a flow cannot be guaranteed. -/
structure GbrDecision where
  notify : Bool
  keepFlow : Bool
  currentReference : Option Nat
  deriving DecidableEq, Repr

/-- With notification control, a flow is notified and kept unless conditions require releasing its
resources; the notification may name the alternative parameter set that can be met. -/
@[req "REQ-38300-12.1-003" "REQ-38300-12.1-004"]
def gbrNotPossible (f : QosFlow) (releaseNeeded : Bool) (fulfillable : Nat → Bool) : GbrDecision :=
  if f.gbr && f.notificationControl then
    ⟨true, !releaseNeeded, f.alternatives.find? fulfillable⟩
  else ⟨false, !releaseNeeded, none⟩

theorem notified_flow_kept (f : QosFlow) (ff : Nat → Bool) (h : f.gbr = true)
    (h' : f.notificationControl = true) :
    (gbrNotPossible f false ff).notify = true ∧ (gbrNotPossible f false ff).keepFlow = true := by
  simp [gbrNotPossible, h, h']

theorem reference_is_an_alternative (f : QosFlow) (r : Bool) (ff : Nat → Bool) (n : Nat)
    (h : (gbrNotPossible f r ff).currentReference = some n) : n ∈ f.alternatives ∧ ff n = true := by
  unfold gbrNotPossible at h
  split at h
  · exact ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩
  · simp at h

/-- The target may give the same reference to the source over Xn during handover. -/
@[req "REQ-38300-12.1-005"]
def targetReference (f : QosFlow) (ff : Nat → Bool) : Option Nat :=
  (gbrNotPossible f false ff).currentReference

/-- Flows that need different forwarding treatment get different DRBs; flows of one PDU session
with the same treatment can share a DRB. -/
@[req "REQ-38300-12.1-006" "REQ-38300-12.1-009"]
def mappingValid (treatment : QosFlow → Nat) (mapping : List (QosFlow × Nat)) : Bool :=
  mapping.all fun a => mapping.all fun b =>
    a.2 != b.2 || treatment a.1 == treatment b.1 || (a.1.gbr || b.1.gbr)

/-- A default DRB per PDU session receives UL packets that match no configured or reflective
rule. -/
@[req "REQ-38300-12.1-007"]
def uplinkDrb (rrcRule reflectiveRule : Option Nat) (defaultDrb : Option Nat) : Option Nat :=
  (rrcRule.or reflectiveRule).or defaultDrb

theorem default_when_no_rule (d : Option Nat) : uplinkDrb none none d = d := by
  cases d <;> rfl

/-- The 5GC may flag non-GBR flows with more frequent traffic. -/
@[req "REQ-38300-12.1-008"]
def additionalQosFlowInfo (flows : List QosFlow) : List Nat :=
  (flows.filter fun f => !f.gbr && f.moreFrequent).map (·.qfi)

/-! ## Security (13) -/

/-- Keys derived from KAMF and KgNB. -/
inductive Key where
  | kNasInt
  | kNasEnc
  | kUpEnc
  | kUpInt
  | kRrcInt
  | kRrcEnc
  deriving DecidableEq, Repr

/-- What a key protects. -/
inductive Protects where
  | nas
  | up
  | rrc
  deriving DecidableEq, Repr

inductive Protection where
  | integrity
  | encryption
  deriving DecidableEq, Repr

/-- Each key protects one kind of traffic with one kind of algorithm only. -/
@[req "REQ-38300-13.1-002" "REQ-38300-13.1-003" "REQ-38300-13.1-004"
  "REQ-38300-13.1-005"]
def keyUse : Key → Protects × Protection
  | .kNasInt => (.nas, .integrity)
  | .kNasEnc => (.nas, .encryption)
  | .kUpEnc => (.up, .encryption)
  | .kUpInt => (.up, .integrity)
  | .kRrcInt => (.rrc, .integrity)
  | .kRrcEnc => (.rrc, .encryption)

@[req "REQ-38300-13.1-006" "REQ-38300-13.1-007"]
def keyDerivedFrom : Key → String
  | .kNasInt | .kNasEnc => "KAMF"
  | _ => "KgNB"

theorem keyUse_injective (a b : Key) (h : keyUse a = keyUse b) : a = b := by
  cases a <;> cases b <;> simp [keyUse] at h <;> rfl

/-- Cleartext is processed only by protected entities in a secure environment. -/
@[req "REQ-38300-13.1-001"]
def mayProcessCleartext (physicallyProtected secureEnvironment : Bool) : Bool :=
  physicallyProtected && secureEnvironment

/-- AS security state of a UE. -/
structure AsSecurity where
  smcVerified : Bool := false
  deriving DecidableEq, Repr

/-- DL deciphering of RRC starts after the AS SMC is verified; DRBs are added only after RRC
security is active. -/
@[req "REQ-38300-13.1-008" "REQ-38300-13.1-009"]
def decipherDl (s : AsSecurity) : Bool := s.smcVerified

def addDrb (s : AsSecurity) (drbs : List Nat) (d : Nat) : List Nat :=
  if s.smcVerified then d :: drbs else drbs

theorem no_drb_before_security (l : List Nat) (d : Nat) : addDrb ⟨false⟩ l d = l := rfl

/-- A 5GC-connected UE supports integrity protected DRBs at every data rate. -/
@[req "REQ-38300-13.1-010"]
def integrityRateSupported (maxUeRate rate : Nat) : Bool := rate ≤ maxUeRate

/-- A PDU failing the integrity check is discarded by the receiving PDCP entity. -/
@[req "REQ-38300-13.1-011"]
def pdcpDeliver (macIValid : Bool) (pdu : List UInt8) : Option (List UInt8) :=
  if macIValid then some pdu else none

theorem bad_mac_discarded (p : List UInt8) : pdcpDeliver false p = none := rfl

/-- AS key change: initiated by the AMF when a different 5G AS context has to be activated. -/
@[req "REQ-38300-13.1-012"]
def rekeyNeeded (active target : Nat) : Bool := active != target

/-- Higher layer keys come from an AKA run or from another AMF at handover or idle mobility. -/
inductive KeyOrigin where
  | aka
  | transferFromAmf
  deriving DecidableEq, Repr

@[req "REQ-38300-13.3-001"]
def keyOrigin (akaRun : Bool) : KeyOrigin := if akaRun then .aka else .transferFromAmf

/-- On an intra gNB-CU handover without new algorithms the UE keeps the old ones. -/
@[req "REQ-38300-13.3-002"]
def algorithmsAfterHandover (old : Nat × Nat) (indicated : Option (Nat × Nat)) : Nat × Nat :=
  indicated.getD old

theorem algorithms_kept (o : Nat × Nat) : algorithmsAfterHandover o none = o := rfl

/-! ## UE capabilities (14) -/

/-- The level a capability parameter is defined at. -/
inductive CapabilityLevel where
  | perUe
  | perDuplex
  | perFr
  | perBand
  | perBandCombination
  deriving DecidableEq, Repr

/-- A capability parameter is defined at one level of the hierarchy. -/
@[req "REQ-38300-14-001"]
structure Capability where
  level : CapabilityLevel
  value : Nat
  deriving DecidableEq, Repr

/-- A UE may signal several feature sets for a band, each an alternative. -/
@[req "REQ-38300-14-002"]
def featureSetSupports (featureSets : List (List Nat)) (needed : List Nat) : Bool :=
  featureSets.any fun s => needed.all s.contains

/-- An eRedCap UE may ignore the capability filter, sending all bands and saying so. -/
@[req "REQ-38300-14-003"]
def filteredBands (ignoreFilter : Bool) (filter bands : List Nat) : List Nat × Bool :=
  if ignoreFilter then (bands, true) else (bands.filter filter.contains, false)

/-- A capability ID, assigned by the manufacturer or the serving PLMN, may replace the
capabilities in NAS signalling when both sides support it. -/
@[req "REQ-38300-14-004" "REQ-38300-14-005"]
def capabilityInNas (ueSupports netSupports : Bool) (id : Option Nat) (full : List UInt8) :
    CapabilityRef :=
  capabilitySignalling (if ueSupports && netSupports then id else none) full

theorem full_when_unsupported (id : Option Nat) (f : List UInt8) :
    capabilityInNas false true id f = .structure f := rfl

end FiveGLean.TS38300
