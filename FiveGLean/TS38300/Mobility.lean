/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Inactive

/-!
# TS 38.300 clause 9.2.3: handover, re-establishment, conditional and L1/L2 triggered mobility
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## Handover preparation (9.2.3.1, 9.2.3.2.1, 9.2.3.6) -/

/-- Handover command content relevant at stage 2. -/
structure HandoverCommand where
  targetCell : Nat
  beam : Option Nat := none
  ulGrant : Option Nat := none
  daps : List Nat := []
  deriving DecidableEq, Repr

/-- The command may name the beam (from measurements or gNB implementation) and a UL grant. -/
@[req "REQ-38300-9.2.3.1-001" "REQ-38300-9.2.3.6-001" "REQ-38300-9.2.3.6-002"
  "REQ-38300-9.2.3.6-003"]
def handoverCommand (cell : Nat) (measuredBeam implementationBeam grant : Option Nat) :
    HandoverCommand :=
  { targetCell := cell, beam := measuredBeam.or implementationBeam, ulGrant := grant }

/-- The source may request DAPS handover for some DRBs. -/
@[req "REQ-38300-9.2.3.2.1-001"]
def requestDaps (drbs : List Nat) (wanted : Nat → Bool) : List Nat := drbs.filter wanted

/-- Admission at the target: sessions on unsupported slices are rejected when slice information
was sent. -/
structure PduSession where
  id : Nat
  slice : Nat
  deriving DecidableEq, Repr

structure Admission where
  accepted : List PduSession
  rejected : List PduSession
  deriving DecidableEq, Repr

/-- Slice-aware admission control. -/
@[req "REQ-38300-9.2.3.2.1-002" "REQ-38300-9.2.3.2.1-003" "REQ-38300-9.2.3.2.1-004"]
def sliceAdmission (sliceInfoSent : Bool) (supported : Nat → Bool) (l : List PduSession) :
    Admission :=
  if sliceInfoSent then ⟨l.filter (supported ·.slice), l.filter (!supported ·.slice)⟩
  else ⟨l, []⟩

theorem admission_partition (b : Bool) (s : Nat → Bool) (l : List PduSession) (p : PduSession)
    (h : p ∈ l) :
    p ∈ (sliceAdmission b s l).accepted ∨ p ∈ (sliceAdmission b s l).rejected := by
  unfold sliceAdmission
  split
  · cases hs : s p.slice <;> simp [h, hs]
  · simp [h]

theorem unsupported_rejected (s : Nat → Bool) (l : List PduSession) (p : PduSession)
    (hs : s p.slice = false) : p ∉ (sliceAdmission true s l).accepted := by
  simp [sliceAdmission, hs]

/-- The SN status transferred at handover. -/
structure SnStatus where
  /-- COUNT of the first missing UL PDCP SDU. -/
  firstMissingUl : Nat
  /-- Receive status of the following out-of-sequence UL SDUs. -/
  ulBitmap : Option (List Bool) := none
  /-- Next DL PDCP SN the target assigns. -/
  nextDl : Nat
  deriving DecidableEq, Repr

/-- UL receiver and DL transmitter status; forwarding goes on independently. -/
@[req "REQ-38300-9.2.3.2.1-005" "REQ-38300-9.2.3.2.1-006" "REQ-38300-9.2.3.2.2-006"]
def snStatus (received : List Nat) (nextDl : Nat) (bitmapLen : Option Nat) : SnStatus :=
  let first := (List.range (received.length + 1)).find? (!received.contains ·) |>.getD 0
  { firstMissingUl := first
    ulBitmap := bitmapLen.map fun n => (List.range n).map fun i => received.contains (first + 1 + i)
    nextDl }

example : (snStatus [0, 1, 3] 7 (some 3)).firstMissingUl = 2 ∧
    (snStatus [0, 1, 3] 7 (some 3)).ulBitmap = some [true, false, false] := by decide

theorem firstMissing_not_received (r : List Nat) (n : Nat) (b : Option Nat) :
    (snStatus r n b).firstMissingUl ∉ r := by
  show ((List.range (r.length + 1)).find? (!r.contains ·)).getD 0 ∉ r
  cases h : (List.range (r.length + 1)).find? (!r.contains ·) with
  | some k =>
    have := List.find?_some h
    simpa using this
  | none =>
    exfalso
    rw [List.find?_eq_none] at h
    have hsub : List.range (r.length + 1) ⊆ r := fun k hk => by simpa using h k hk
    have := List.Nodup.length_le_of_subset List.nodup_range hsub
    simp at this
    omega

/-- Dedicated RACH resources take priority over contention based ones while the quality threshold
of the dedicated ones is met; ongoing forwarding may continue. -/
@[req "REQ-38300-9.2.3.2.1-007" "REQ-38300-9.2.3.2.1-008" "REQ-38300-9.2.3.5.1-004"]
def rachChoice (dedicated thresholdMet : Bool) : String :=
  if dedicated && thresholdMet then "contention-free" else "contention-based"

/-! ## Data forwarding in handover (9.2.3.2.2, 9.2.3.2.3) -/

/-- The source forwards while packets arrive from the UPF or its buffer is not empty, keeping
order. -/
@[req "REQ-38300-9.2.3.2.2-001" "REQ-38300-9.2.3.2.2-002"]
def keepForwarding (packetsFromUpf bufferNonEmpty : Bool) : Bool := packetsFromUpf || bufferNonEmpty

/-- Forwarding in order: the queue is served first in, first out. -/
def forward {α : Type} (queue : List α) (n : Nat) : List α := queue.take n

theorem forward_in_order {α : Type} (q : List α) (n : Nat) : forward q n <+: q :=
  List.take_prefix n q

/-- UL status reporting is configured per DRB; the UE sends it first once it has a grant at the
target. -/
@[req "REQ-38300-9.2.3.2.2-003"]
def firstUlAfterHandover (statusConfigured : Bool) (data : List String) : List String :=
  if statusConfigured then "PDCP status report" :: data else data

/-- A downlink SDU the target holds: forwarded with an SN, forwarded without one, or new from the
5GC. -/
inductive DlSdu where
  | forwardedSn (sn : Nat)
  | forwardedNoSn (id : Nat)
  | fresh (id : Nat)
  deriving DecidableEq, Repr

/-- Order of DL retransmission at the target: forwarded SDUs with SN, then without, then new data,
leaving out those the UE acknowledged by PDCP status. -/
@[req "REQ-38300-9.2.3.2.2-004"]
def targetDlOrder (acked : List Nat) (l : List DlSdu) : List DlSdu :=
  (l.filter fun | .forwardedSn s => !acked.contains s | _ => false) ++
    (l.filter fun | .forwardedNoSn _ => true | _ => false) ++
    (l.filter fun | .fresh _ => true | _ => false)

example : targetDlOrder [4] [.fresh 1, .forwardedSn 5, .forwardedNoSn 9, .forwardedSn 4] =
    [.forwardedSn 5, .forwardedNoSn 9, .fresh 1] := by decide

theorem acked_not_retransmitted (acked : List Nat) (l : List DlSdu) (s : Nat) (h : s ∈ acked) :
    DlSdu.forwardedSn s ∉ targetDlOrder acked l := by
  simp [targetDlOrder, h]

/-- RLC-UM and dropped buffers: data may be lost (nothing is promised about delivery). -/
@[req "REQ-38300-9.2.3.2.2-005"]
def mayBeLost (rlcUm : Bool) : Bool := rlcUm

/-- Forwarding proposals of the source and decisions of the target, per QoS flow and DRB. -/
structure ForwardingProposal where
  dlQfis : List Nat
  /-- Mapping of QoS flows to DRBs at the source. -/
  qfiToDrb : List (Nat × Nat)
  ulSessions : List Nat := []
  deriving DecidableEq, Repr

@[req "REQ-38300-9.2.3.2.3-001" "REQ-38300-9.2.3.2.3-004"]
def proposeForwarding (dl : List Nat) (map : List (Nat × Nat)) (remapped : List Nat)
    (session : Nat) : ForwardingProposal :=
  { dlQfis := dl, qfiToDrb := map, ulSessions := if remapped.isEmpty then [] else [session] }

/-- The tunnels the target may set up: UL per DRB with SN preservation, DL per PDU session. -/
structure ForwardingAccept where
  ulDrbTunnels : List Nat
  dlSessionTunnels : List (Nat × Nat)
  dlDrbTunnels : List (Nat × Nat)
  deriving DecidableEq, Repr

@[req "REQ-38300-9.2.3.2.3-002" "REQ-38300-9.2.3.2.3-003" "REQ-38300-9.2.3.2.3-005"]
def acceptForwarding (snPreservingDrbs sessions : List Nat) (tnl : Nat → Nat) : ForwardingAccept :=
  ⟨snPreservingDrbs, sessions.map (fun s => (s, tnl s)), snPreservingDrbs.map (fun d => (d, tnl d))⟩

/-- Every accepted tunnel comes with its transport address. -/
theorem accepted_have_tnl (d s : List Nat) (t : Nat → Nat) (x : Nat × Nat)
    (h : x ∈ (acceptForwarding d s t).dlSessionTunnels) : x.2 = t x.1 := by
  simp [acceptForwarding] at h
  obtain ⟨y, _, rfl⟩ := h; rfl

/-- How fresh DL data of an accepted QoS flow is forwarded: through the DRB tunnel of the DRB it
was mapped to, when that tunnel exists. -/
@[req "REQ-38300-9.2.3.2.3-006" "REQ-38300-9.2.3.2.3-007"]
def forwardTunnel (qfiToDrb : List (Nat × Nat)) (drbTunnels : List Nat) (qfi : Nat) :
    Option Nat :=
  (qfiToDrb.lookup qfi).filter drbTunnels.contains

theorem forward_tunnel_stable (m : List (Nat × Nat)) (t : List Nat) (q d : Nat)
    (h : forwardTunnel m t q = some d) : m.lookup q = some d ∧ t.contains d = true := by
  unfold forwardTunnel at h
  exact ⟨(Option.filter_eq_some_iff.mp h).1, (Option.filter_eq_some_iff.mp h).2⟩

/-- A forwarded DL PDCP SDU of an SN-preserving DRB. -/
structure FwdSdu where
  sn : Option Nat
  ackedByUe : Bool
  attemptedAtSource : Bool
  deriving DecidableEq, Repr

/-- The source forwards, in order, unacknowledged SDUs with their SN. -/
@[req "REQ-38300-9.2.3.2.3-008" "REQ-38300-9.2.3.2.3-010"]
def sourceForward (buffer : List FwdSdu) : List FwdSdu := buffer.filter (!·.ackedByUe)

theorem sourceForward_order (b : List FwdSdu) : (sourceForward b).Sublist b :=
  List.filter_sublist

/-- The target may discard SDUs already attempted by the source (those with an SN), and more when
told to. -/
@[req "REQ-38300-9.2.3.2.3-009" "REQ-38300-9.2.3.2.3-011"]
def targetDiscard (discardAttempted : Bool) (discardList : List Nat) (l : List FwdSdu) :
    List FwdSdu :=
  l.filter fun s =>
    !(discardAttempted && s.attemptedAtSource && s.sn.isSome)
      && !(s.sn.any discardList.contains)

/-! ## Re-establishment (9.2.3.3) -/

/-- Failures from which a connected UE may re-establish. -/
inductive Failure where
  | radioLinkFailure
  | reconfigurationFailure
  | integrityFailure
  | handoverFailure
  deriving DecidableEq, Repr

/-- A connected UE may initiate re-establishment on a failure, and the network may then
reconfigure SRB2 and the DRBs. -/
@[req "REQ-38300-9.2.3.3-001" "REQ-38300-9.2.3.3-002"]
def reestablishmentReconfigures (securityActivated : Bool) (_f : Failure) : List String :=
  if securityActivated then ["SRB2", "DRBs"] else []

/-- To avoid losing data, the new gNB gives forwarding addresses and the last serving gNB its SN
status. -/
@[req "REQ-38300-9.2.3.3-003"]
def reestablishmentTransfer (preventLoss : Bool) (addr : Nat) (status : SnStatus) :
    Option (Nat × SnStatus) :=
  if preventLoss then some (addr, status) else none

/-! ## Conditional handover (9.2.3.4) -/

/-- CHO events that can form an execution condition. -/
inductive ChoEvent where
  | a3
  | a5
  deriving DecidableEq, Repr

/-- An execution condition has one or two A3/A5 trigger conditions. -/
@[req "REQ-38300-9.2.3.4.1-001"]
def executionConditionValid (triggers : List ChoEvent) : Bool :=
  1 ≤ triggers.length && triggers.length ≤ 2

/-- The condition holds when every configured trigger is met. -/
def executionConditionMet (triggers : List ChoEvent) (met : ChoEvent → Bool) : Bool :=
  executionConditionValid triggers && triggers.all met

/-! ## L1/L2 triggered mobility (9.2.3.5) -/

/-- State of the UE procedures prepared by LTM. -/
structure LtmUe where
  tciActive : List Nat := []
  ulSynced : List Nat := []
  taFromCommand : Option Nat := none
  deriving DecidableEq, Repr

/-- The source gNB changes the serving cell on L1 or L3 measurement reports by a MAC CE cell switch
command, which may carry a TA value without early TA acquisition and an SR configuration. -/
structure CellSwitchCommand where
  cell : Nat
  ta : Option Nat := none
  srConfig : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-38300-9.2.3.5.1-001" "REQ-38300-9.2.3.5.1-003" "REQ-38300-9.2.3.5.1-005"]
def cellSwitch (measurementReports : List Nat) (candidates : List Nat) (ta srConfig : Option Nat)
    : Option CellSwitchCommand :=
  (measurementReports.find? candidates.contains).map fun c => ⟨c, ta, srConfig⟩

theorem switch_only_to_candidate (r cs : List Nat) (t s : Option Nat) (c : CellSwitchCommand)
    (h : cellSwitch r cs t s = some c) : c.cell ∈ cs := by
  simp [cellSwitch] at h
  obtain ⟨x, hx, rfl⟩ := h
  simpa using List.find?_some hx

/-- Early TA acquisition: the network may ask the UE for it (preamble to the candidate), or the UE
measures the TA itself when configured. -/
@[req "REQ-38300-9.2.3.5.1-002" "REQ-38300-9.2.3.5.2-002" "REQ-38300-9.2.3.5.2-015"]
def earlyUlSync (s : LtmUe) (cell : Nat) (triggeredByGnb ueBased : Bool) : LtmUe :=
  if triggeredByGnb || ueBased then { s with ulSynced := cell :: s.ulSynced } else s

/-- TCI states of candidate cells are activated or deactivated as the gNB orders; early DL and UL
synchronization to candidates may be done. -/
@[req "REQ-38300-9.2.3.5.2-001" "REQ-38300-9.2.3.5.2-013" "REQ-38300-9.2.3.5.2-014"]
def tciCommand (s : LtmUe) (tci : Nat) (activate : Bool) : LtmUe :=
  { s with tciActive := if activate then tci :: s.tciActive else s.tciActive.filter (· != tci) }

theorem deactivated_tci (s : LtmUe) (t : Nat) : t ∉ (tciCommand s t false).tciActive := by
  simp [tciCommand]

/-- L1 (or L1/L3) measurements go on while the reconfiguration of the candidate list is in force. -/
@[req "REQ-38300-9.2.3.5.2-003" "REQ-38300-9.2.3.5.2-018"]
def ltmMeasuring (reconfigurationApplicable : Bool) : Bool := reconfigurationApplicable

/-- Inter-gNB LTM preparation: one HANDOVER REQUEST per candidate cell. -/
structure LtmRequest where
  candidate : Nat
  csiConfig : Option Nat := none
  noSecurityChange : Bool := false
  l2Reset : Option Nat := none
  ueTaMeasurement : Option Nat := none
  commonCsi : Option Nat := none
  idMapping : List (Nat × Nat) := []
  deriving DecidableEq, Repr

@[req "REQ-38300-9.2.3.5.2-004" "REQ-38300-9.2.3.5.2-006" "REQ-38300-9.2.3.5.2-010"]
def ltmRequests (candidates : List Nat) (template : LtmRequest) : List LtmRequest :=
  candidates.map fun c => { template with candidate := c }

theorem one_request_per_candidate (cs : List Nat) (t : LtmRequest) :
    (ltmRequests cs t).map (·.candidate) = cs := by
  simp [ltmRequests, Function.comp_def]

/-- Candidate answers: CSI-RS and CSI report configurations, L2 reset and TA configurations. -/
structure LtmResponse where
  admitted : Bool
  csiRsForRsrp : Option Nat := none
  csiReport : Option Nat := none
  earlyCsiReport : Option Nat := none
  l2Reset : Option Nat := none
  ueTaMeasurement : Option Nat := none
  deriving DecidableEq, Repr

/-- The candidate admits or not and returns what was asked for. -/
@[req "REQ-38300-9.2.3.5.2-005" "REQ-38300-9.2.3.5.2-007" "REQ-38300-9.2.3.5.2-008"
  "REQ-38300-9.2.3.5.2-009"]
def ltmRespond (admitted askCsiRs : Bool) (req : LtmRequest) : LtmResponse :=
  { admitted
    csiRsForRsrp := if askCsiRs then req.csiConfig else none
    l2Reset := req.l2Reset
    ueTaMeasurement := req.ueTaMeasurement }

@[req "REQ-38300-9.2.3.5.2-011" "REQ-38300-9.2.3.5.2-012"]
def withReportConfig (r : LtmResponse) (report early : Option Nat) : LtmResponse :=
  { r with csiReport := report, earlyCsiReport := early }

/-- Messages between source and candidate gNBs after preparation. -/
inductive LtmXn where
  | csiRsCoordination (activate : Bool)
  | ltmConfigurationUpdate (cells : List Nat)
  | taInformation (ta : Nat)
  | ueContextRelease
  deriving DecidableEq, Repr

@[req "REQ-38300-9.2.3.5.2-016" "REQ-38300-9.2.3.5.2-017" "REQ-38300-9.2.3.5.2-019"]
def ltmUpdates (sourceWantsCsiRs candidateUpdated : List Nat) (ta : Option Nat) : List LtmXn :=
  (if sourceWantsCsiRs.isEmpty then [] else [.csiRsCoordination true]) ++
  (if candidateUpdated.isEmpty then [] else [.ltmConfigurationUpdate candidateUpdated]) ++
  (ta.toList.map .taInformation)

/-- After the switch the new source releases the old one when it has no candidate cell left;
forwarding may continue. -/
@[req "REQ-38300-9.2.3.5.2-020" "REQ-38300-9.2.3.5.2-021"]
def releaseOldSource (candidatesInOldSource : List Nat) : Option LtmXn :=
  if candidatesInOldSource.isEmpty then some .ueContextRelease else none

theorem keep_old_source_with_candidates (c : Nat) (cs : List Nat) :
    releaseOldSource (c :: cs) = none := rfl

/-! ## Conditional LTM (9.2.3.7) -/

/-- Conditional LTM uses the same early synchronization and TCI control as LTM. -/
@[req "REQ-38300-9.2.3.7.1-001" "REQ-38300-9.2.3.7.1-002"]
def cltmTci (s : LtmUe) (tci : Nat) (activate : Bool) : LtmUe := tciCommand s tci activate

@[req "REQ-38300-9.2.3.7.1-003" "REQ-38300-9.2.3.7.1-004"]
def cltmEarlyUlSync (s : LtmUe) (cell : Nat) (triggeredByGnb ueBasedConfigured : Bool) : LtmUe :=
  earlyUlSync s cell triggeredByGnb ueBasedConfigured

theorem cltm_preamble_needs_trigger_or_config (s : LtmUe) (c : Nat) :
    cltmEarlyUlSync s c false false = s := rfl

end FiveGLean.TS38300
