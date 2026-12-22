/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Radio
import FiveGLean.TS38304.CellSelection

/-!
# TS 38.300 clauses 7, 8 and 9.1 to 9.2.1: system information, access control, identities and
idle-mode mobility

Cell selection reuses the scan functions of TS 38.304 (`FiveGLean.TS38304`).
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## System information (7.3) -/

/-- RRC state relevant to on-demand system information. -/
inductive UeRrc where
  | idle
  | inactive
  | connected
  deriving DecidableEq, Repr

/-- How Other SI is requested. -/
inductive SiRequest where
  /-- Random access based (Msg1 or Msg3). -/
  | randomAccess
  /-- Dedicated signalling on UL-DCCH, one SIB at a time. -/
  | dedicated (sib : Nat)
  /-- A positioning SIB start or stop in dedicated signalling. -/
  | posSib (sib : Nat) (start : Bool)
  deriving DecidableEq, Repr

/-- Requests available to a UE: in CONNECTED, dedicated ones when the network configured them. -/
@[req "REQ-38300-7.3.1-001" "REQ-38300-7.3.2-001" "REQ-38300-7.3.2-004"]
def siRequestAllowed (s : UeRrc) (networkConfigured : Bool) : SiRequest → Bool
  | .randomAccess => true
  | .dedicated _ => s == .connected && networkConfigured
  | .posSib _ _ => s == .connected && networkConfigured

theorem idle_no_dedicated_request (b : Bool) (sib : Nat) :
    siRequestAllowed .idle b (.dedicated sib) = false := rfl

/-- The gNB may answer a dedicated request by an `RRCReconfiguration` carrying the SIB. -/
@[req "REQ-38300-7.3.2-002"]
def dedicatedSiAnswer (provide : Bool) (sib : Nat) : Option (String × Nat) :=
  if provide then some ("RRCReconfiguration", sib) else none

/-- Other SI may be broadcast periodically within a window, or on request. -/
structure OtherSiSchedule where
  periodicity : Nat
  duration : Nat
  onDemand : Bool
  deriving DecidableEq, Repr

/-- Whether Other SI is on air in a slot: periodically for `duration` slots, or only after a
request when on demand. -/
@[req "REQ-38300-7.3.2-003"]
def otherSiOnAir (s : OtherSiSchedule) (requested : Bool) (slot : Nat) : Bool :=
  (!s.onDemand || requested) && slot % s.periodicity < s.duration

/-- A UE that cannot obtain the full minimum SI of a cell considers it barred; a cell that does
not broadcast it cannot be camped on. -/
@[req "REQ-38300-7.3.1-002" "REQ-38300-7.3.2-005"]
def treatedAsBarred (minimumSiComplete : Bool) : Bool := !minimumSiComplete

/-- A cell can be camped on only if it is not treated as barred. -/
def campable (minimumSiComplete suitable : Bool) : Bool :=
  !treatedAsBarred minimumSiComplete && suitable

theorem no_camping_without_min_si (s : Bool) : campable false s = false := rfl

/-- Within a modification period the same SI is repeated; a change is first notified during a
period and applied from the next one. -/
@[req "REQ-38300-7.3.3-001" "REQ-38300-7.3.3-002"]
def siVersion (period : Nat) (changedInPeriod : Option Nat) (slot : Nat) (old new : Nat) : Nat :=
  match changedInPeriod with
  | some p => if slot / period ≤ p then old else new
  | none => old

theorem same_si_in_period (per : Nat) (c : Option Nat) (i j o n : Nat) (h : i / per = j / per) :
    siVersion per c i o n = siVersion per c j o n := by
  cases c <;> simp [siVersion, h]

/-! ## Access control and UE capability identity (7.4, 7.5) -/

/-- Establishment and resume causes that get priority. -/
inductive AccessCause where
  | emergency
  | mpsPriority
  | mcsPriority
  | other
  deriving DecidableEq, Repr

/-- Load of a gNB. -/
inductive Load where
  | normal
  | high
  | extreme
  deriving DecidableEq, Repr

/-- The gNB rejects emergency, MPS and MCS access only under extreme load; other causes may be
rejected from high load on. -/
@[req "REQ-38300-7.4-001"]
def admit (load : Load) (c : AccessCause) : Bool :=
  match load, c with
  | .extreme, _ => false
  | .high, .other => false
  | _, _ => true

theorem priority_rejected_only_extreme (l : Load) (c : AccessCause) (hc : c ≠ .other)
    (h : admit l c = false) : l = .extreme := by
  cases l <;> cases c <;> simp_all [admit]

/-- A UE radio capability carried as an identifier or as the whole structure. -/
inductive CapabilityRef where
  | id (n : Nat)
  | structure (bytes : List UInt8)
  deriving DecidableEq

@[req "REQ-38300-7.5-001"]
def capabilitySignalling (id : Option Nat) (full : List UInt8) : CapabilityRef :=
  match id with
  | some n => .id n
  | none => .structure full

/-! ## NAS delivery, bandwidth adaptation, assistance and segmentation (7.6 - 7.10) -/

/-- The NAS messages of one RRC message are in the order of the corresponding NGAP message. -/
@[req "REQ-38300-7.6-001"]
def rrcNasList (ngap : List (List UInt8)) : List (List UInt8) := ngap

theorem nas_order_preserved (l : List (List UInt8)) (i : Nat) : (rrcNasList l)[i]? = l[i]? := rfl

/-- A NAS PDU not related to a PDU session that the node could not deliver may be reported. -/
@[req "REQ-38300-7.6-002"]
def nasNonDelivery (pduSessionRelated delivered : Bool) : Bool := !pduSessionRelated && !delivered

/-- Bandwidth adaptation on an SCell needs DL BWPs; UL BWPs may be absent. -/
@[req "REQ-38300-7.8-001"]
def scellBaConfigValid (dlBwps _ulBwps : List Nat) : Bool := !dlBwps.isEmpty

/-- UE assistance information about leaving RRC_CONNECTED. -/
inductive ReleasePreference where
  | leave (preferred : Option UeRrc)
  | cancel
  deriving DecidableEq, Repr

/-- A UE that expects no more data may state its preference (with a state), or cancel it. -/
@[req "REQ-38300-7.9-001"]
def releaseAssistance (moreData alreadyIndicated : Bool) (preferred : Option UeRrc) :
    Option ReleasePreference :=
  if !moreData then some (.leave preferred)
  else if alreadyIndicated then some .cancel
  else none

/-- An RRC message larger than the maximum PDCP SDU size may be segmented. -/
@[req "REQ-38300-7.10-001"]
def rrcSegments (maxSdu : Nat) (msg : List UInt8) : List (List UInt8) :=
  if _h : maxSdu = 0 ∨ msg.length ≤ maxSdu then [msg]
  else msg.take maxSdu :: rrcSegments maxSdu (msg.drop maxSdu)
termination_by msg.length
decreasing_by
  simp only [List.length_drop]; omega

theorem rrcSegments_reassemble (m : Nat) (msg : List UInt8) :
    (rrcSegments m msg).flatten = msg := by
  fun_induction rrcSegments m msg <;> simp_all

/-! ## Identities and transport addresses (8) -/

/-- The PLMN identity in the NCGI should be the first PLMN broadcast for the cell identity. -/
@[req "REQ-38300-8.2-001"]
def ncgiPlmn (sib1Order : List Nat) : Option Nat := sib1Order.head?

/-- NSAG identity values are unique among the slice groups of a tracking area. -/
@[req "REQ-38300-8.2-002"]
def nsagValuesUnique (ta : List (Nat × List Nat)) : Bool := (ta.map (·.1)).Nodup

/-- IP address families offered by the core network. -/
inductive IpVersion where
  | v4
  | v6
  deriving DecidableEq, Repr

/-- The core may give one address of each version; the node picks a version it supports. -/
@[req "REQ-38300-8.3-001"]
def selectTransport (offered : List (IpVersion × Nat)) (supported : IpVersion) : Option Nat :=
  (offered.find? (·.1 == supported)).map (·.2)

/-! ## Mobility triggers (9.1) -/

/-- SRVCC from NR to UTRAN, possible only when both UE and network support it. -/
@[req "REQ-38300-9.1-001"]
def srvccPossible (ueSupports netSupports voiceOngoing : Bool) : Bool :=
  ueSupports && netSupports && voiceOngoing

/-- Core network type the AMF may indicate to the gNB for redirection decisions. -/
inductive CnType where
  | epc
  | fiveGc
  deriving DecidableEq, Repr

@[req "REQ-38300-9.1-002"]
def targetCn (emergencyFallbackEpc voiceFallbackEpc loadBalanceEpc : Bool) : CnType :=
  if emergencyFallbackEpc || voiceFallbackEpc || loadBalanceEpc then .epc else .fiveGc

/-! ## Idle-mode cell selection (9.2.1) -/

/-- Cell selection order: stored information first, then a full search, then an acceptable cell
on any frequency. -/
@[req "REQ-38300-9.2.1.1-001" "REQ-38300-9.2.1.1-003" "REQ-38300-9.2.1.1-004"]
def selectCell (suitable acceptable : TS38304.ScanCell → Bool) (stored full : TS38304.Scan) :
    Option (TS38304.ScanCell × Bool) :=
  match TS38304.storedCellSelection suitable stored full with
  | some c => some (c, true)
  | none => (TS38304.initialCellSelection acceptable full).map (·, false)

/-- On leaving CONNECTED or INACTIVE for IDLE the UE camps first on the frequency RRC assigned. -/
@[req "REQ-38300-9.2.1.1-002"]
def reorderByAssigned (assigned : Option Nat) (scan : TS38304.Scan) : TS38304.Scan :=
  match assigned with
  | some f => scan.filter (·.1 == f) ++ scan.filter (·.1 != f)
  | none => scan

theorem assigned_first (f : Nat) (s : TS38304.Scan) (c : Nat × List TS38304.ScanCell)
    (hc : c ∈ s) (hf : c.1 = f) : (reorderByAssigned (some f) s).head?.map (·.1) = some f := by
  have hm : c ∈ s.filter (·.1 == f) := by simp [hc, hf]
  unfold reorderByAssigned
  cases hs : s.filter (·.1 == f) with
  | nil => simp [hs] at hm
  | cons x xs =>
    have : x ∈ s.filter (·.1 == f) := by simp [hs]
    simp at this
    simp [hs, this.2]

/-- Cell reselection chooses the cell to camp on. -/
@[req "REQ-38300-9.2.1.2-001"]
def campingAfterReselection (current : Nat) (chosen : Option Nat) : Nat := chosen.getD current

/-- Further NAS messages may follow the first one between UE and AMF. -/
@[req "REQ-38300-9.2.1.3-001"]
def nasDialogue (first : List UInt8) (more : List (List UInt8)) : List (List UInt8) :=
  first :: more

end FiveGLean.TS38300
