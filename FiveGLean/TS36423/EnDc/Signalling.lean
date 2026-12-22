/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.SgNB

/-!
# Further UE-associated EN-DC procedures (TS 36.423 clauses 8.7.12 to 8.7.27)

RRC Transfer, activity notification, trace, cell traffic trace and SCG failure information.
-/

namespace FiveGLean.TS36423.EnDc

/-! ## RRC Transfer -/

/-- `RRC TRANSFER`: the RRC containers of the `Split SRB`, `NR UE Report` and fast MCG
recovery IEs, and the `Delivery Status`. -/
@[req "REQ-36423-8.7.12.1-001" "REQ-36423-8.7.12.1-002"]
structure RrcTransfer where
  splitSrb : Option Nat := none
  ueReport : Option Nat := none
  /-- `Fast MCG Recovery via SRB3 from MN to SN`. -/
  fastMcgFromMn : Option Nat := none
  /-- `Fast MCG Recovery via SRB3 from SN to MN`. -/
  fastMcgFromSn : Option Nat := none
  /-- `Delivery Status` in the split SRB IE: the highest NR PDCP SN delivered. -/
  deliveryStatus : Option Nat := none
  deriving DecidableEq, Repr

/-- What the en-gNB does with a received container. -/
inductive RrcAction where
  /-- Deliver a PDCP-C PDU or RRC container to the UE. -/
  | toUe (container : Nat)
  /-- Use the NR report (measurements, failure information and so on). -/
  | useReport (container : Nat)
  deriving DecidableEq, Repr

/-- The en-gNB's reaction to `RRC TRANSFER`. `announced` is whether the MeNB indicated RRC
transfer over split SRBs at bearer setup; an en-gNB may ignore split SRB messages otherwise
(`ignoresUnannounced`). -/
@[req "REQ-36423-8.7.12.2-001" "REQ-36423-8.7.12.2-002" "REQ-36423-8.7.12.2-003"
  "REQ-36423-8.7.12.2-004"]
def snReceiveRrc (fastMcgSupported announced ignoresUnannounced : Bool) (m : RrcTransfer) :
    List RrcAction :=
  if m.deliveryStatus.isSome then []
  else
    (if announced || !ignoresUnannounced then m.splitSrb.toList.map .toUe else []) ++
    (if fastMcgSupported then m.fastMcgFromMn.toList.map .toUe else []) ++
    m.ueReport.toList.map .useReport

/-- A message with a delivery status, or without any container, is ignored. -/
theorem snReceiveRrc_ignores (f a i : Bool) (m : RrcTransfer)
    (h : m.deliveryStatus.isSome ∨
      (m.splitSrb = none ∧ m.ueReport = none ∧ m.fastMcgFromMn = none)) :
    snReceiveRrc f a i m = [] := by
  rcases h with h | ⟨h₁, h₂, h₃⟩
  · simp [snReceiveRrc, h]
  · cases hd : m.deliveryStatus.isSome <;> cases f <;> cases a <;> cases i <;>
      simp [snReceiveRrc, hd, h₁, h₂, h₃]

/-- The abnormal condition: an en-gNB that ignores unannounced split SRB messages delivers
nothing from them. -/
@[req "REQ-36423-8.7.12.3-001"]
theorem snReceiveRrc_unannounced (f : Bool) (c : Nat) :
    snReceiveRrc f false true { splitSrb := some c } = [] := by
  cases f <;> rfl

/-- The MeNB's side: the RRC messages still waiting for delivery, by NR PDCP SN, and whether a
fast MCG recovery report shows an MCG link failure. -/
@[req "REQ-36423-8.7.12.2-005" "REQ-36423-8.7.12.2-006"]
def mnReceiveRrc (fastMcgSupported : Bool) (waiting : List Nat) (m : RrcTransfer) :
    List Nat × Bool :=
  (match m.deliveryStatus with
    | some sn => waiting.filter (sn < ·)
    | none => waiting,
   fastMcgSupported && m.fastMcgFromSn.isSome)

/-- Delivery status removes every message up to the indicated SN. -/
theorem mnReceiveRrc_delivered (f : Bool) (waiting : List Nat) (m : RrcTransfer) (sn x : Nat)
    (h : m.deliveryStatus = some sn) (hx : x ∈ (mnReceiveRrc f waiting m).1) : sn < x := by
  simp [mnReceiveRrc, h] at hx
  exact hx.2

/-! ## Activity notification -/

/-- The en-gNB with a UE context reports the UE context level and E-RAB level activity. -/
@[req "REQ-36423-8.7.16.2-001" "REQ-36423-8.7.16.2-002"]
theorem step_reportActivity (p : SnPolicy) (s : SnUe) (ue : Option Bool)
    (erabs : List (ErabId × Bool)) (h : s.context.isSome) :
    SnUe.step p s (.reportActivity ue erabs) =
      (s, [.send (.activityNotification ue erabs)]) := by
  simp [SnUe.step, h]

/-! ## Trace -/

/-- The trace sessions of a UE at the en-gNB, by trace ID, with the NR MDT configuration. -/
abbrev TraceSessions := List (Nat × Option Nat)

/-- `TRACE START`: initiate a session, with its MDT configuration if given. -/
@[req "REQ-36423-8.7.19.2-001" "REQ-36423-8.7.19.2-002"]
def traceStart (s : TraceSessions) (trace : Nat) (mdt : Option Nat) : TraceSessions :=
  s.filter (·.1 != trace) ++ [(trace, mdt)]

/-- `DEACTIVATE TRACE`: stop the session of the indicated trace. -/
@[req "REQ-36423-8.7.20.2-001"]
def traceStop (s : TraceSessions) (trace : Nat) : TraceSessions := s.filter (·.1 != trace)

/-- Stopping a session removes it and keeps the others. -/
theorem mem_traceStop (s : TraceSessions) (t : Nat) (x : Nat × Option Nat) :
    x ∈ traceStop s t ↔ x ∈ s ∧ x.1 ≠ t := by
  simp [traceStop, List.mem_filter]

/-- A started and then deactivated session does not remain. -/
theorem traceStop_start (s : TraceSessions) (t : Nat) (mdt : Option Nat) :
    traceStop (traceStart s t mdt) t = traceStop s t := by
  simp [traceStop, traceStart, List.filter_filter]

/-- How the MeNB handles the data of a `CELL TRAFFIC TRACE`. -/
inductive MdtData where
  | plain
  | anonymised
  deriving DecidableEq, Repr

/-- The MeNB anonymises MDT data when the privacy indicator says "Immediate MDT". -/
@[req "REQ-36423-8.7.23.2-001"]
def cellTrafficTrace (immediateMdt : Bool) : MdtData :=
  if immediateMdt then .anonymised else .plain

/-! ## SCG failure information -/

/-- `SCG FAILURE INFORMATION REPORT`. -/
structure ScgFailureReport where
  sourcePsCell : Option Nat := none
  failedPsCell : Option Nat := none
  timeScgFailure : Option Nat := none
  deriving DecidableEq, Repr

/-- The report of the MeNB: the source PSCell is included when the change was initiated by this
en-gNB. -/
@[req "REQ-36423-8.7.26.2-002" "REQ-36423-8.7.26.2-003"]
def scgFailureReport (sentByThisEnGnb : Bool) (source failed time : Option Nat) :
    ScgFailureReport :=
  { sourcePsCell := if sentByThisEnGnb then source else none
    failedPsCell := failed
    timeScgFailure := time }

/-- What the en-gNB records on reception: a PSCell change failure, with the information it
stores when supported. -/
structure ScgFailureRecord where
  pscellChangeFailed : Bool
  stored : Option ScgFailureReport
  deriving DecidableEq, Repr

/-- The en-gNB's handling of the report. -/
@[req "REQ-36423-8.7.26.2-001" "REQ-36423-8.7.26.2-004" "REQ-36423-8.7.26.2-005"
  "REQ-36423-8.7.26.2-006"]
def receiveScgFailure (supported : Bool) (r : ScgFailureReport) : ScgFailureRecord :=
  { pscellChangeFailed := true
    stored := if supported then some r else none }

/-- Whatever it supports, the en-gNB assumes that a PSCell change failure was detected. -/
theorem receiveScgFailure_detected (s : Bool) (r : ScgFailureReport) :
    (receiveScgFailure s r).pscellChangeFailed = true := rfl

end FiveGLean.TS36423.EnDc
