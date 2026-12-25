/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 tables 7.5.2.5-1 and 7.5.4.5-1: what the rates of a QER enforce

The Maximum Bitrate and Guaranteed Bitrate IEs of a QER carry a different 3GPP parameter
according to the PDRs that reference the QER: each parameter needs a QER referenced by all the
PDRs of the traffic it covers.
-/

namespace FiveGLean.TS29244.QerUsage

/-- Where the traffic matched by a PDR belongs. -/
structure Traffic where
  ue : Nat
  apn : Nat
  /-- PDN connection or PDU session. -/
  session : Nat
  tdfSession : Nat := 0
  bearer : Nat := 0
  qfi : Nat := 0
  sdf : Nat := 0
  gbr : Bool := false
  downlink : Bool := false
  /-- QoS flow of a PDU session authorized for offloading to the local part of the DN in
  the VPLMN. -/
  offloaded : Bool := false
  deriving DecidableEq, Repr

/-- A PDR with the traffic it matches and the QERs it references. -/
structure PdrView where
  traffic : Traffic
  qers : List Nat
  deriving DecidableEq, Repr

/-- The QER is referenced by all the PDRs whose traffic `covers` selects. -/
def referencedByAll (pdrs : List PdrView) (covers : Traffic → Bool) (qer : Nat) : Bool :=
  pdrs.all fun p => !covers p.traffic || p.qers.contains qer

/-! ## Maximum Bitrate -/

/-- APN-AMBR: all the non-GBR bearers of the PDN connection. -/
def apnAmbrCovers (session : Nat) (t : Traffic) : Bool := t.session == session && !t.gbr

/-- TDF session MBR: all the traffic of the TDF session. -/
def tdfSessionMbrCovers (tdf : Nat) (t : Traffic) : Bool := t.tdfSession == tdf

/-- Bearer MBR: all the traffic of the bearer. -/
def bearerMbrCovers (session bearer : Nat) (t : Traffic) : Bool :=
  t.session == session && t.bearer == bearer

/-- SDF MBR: all the traffic of the service data flow. -/
def sdfMbrCovers (session sdf : Nat) (t : Traffic) : Bool :=
  t.session == session && t.sdf == sdf

/-- Session-AMBR: all the non-GBR QoS flows of the PDU session. -/
def sessionAmbrCovers (session : Nat) (t : Traffic) : Bool := t.session == session && !t.gbr

/-- QoS Flow MBR: all the traffic of the QoS flow. -/
def qosFlowMbrCovers (session qfi : Nat) (t : Traffic) : Bool :=
  t.session == session && t.qfi == qfi

/-- Authorized DL Session-AMBR for offloading: the DL non-GBR QoS flows of the PDU session
that are authorized for offloading. -/
def offloadAmbrCovers (session : Nat) (t : Traffic) : Bool :=
  t.session == session && !t.gbr && t.downlink && t.offloaded

/-! ## Guaranteed Bitrate -/

/-- Aggregate GBR: all the traffic of the GBR bearer. -/
def aggregateGbrCovers (session bearer : Nat) (t : Traffic) : Bool :=
  t.session == session && t.bearer == bearer && t.gbr

/-- QoS Flow GBR: all the traffic of the QoS flow. -/
def qosFlowGbrCovers (session qfi : Nat) (t : Traffic) : Bool :=
  t.session == session && t.qfi == qfi && t.gbr

/-- SDF GBR: all the traffic of the service data flow. -/
def sdfGbrCovers (session sdf : Nat) (t : Traffic) : Bool :=
  t.session == session && t.sdf == sdf && t.gbr

/-! ## Packet rates and marking -/

/-- Serving PLMN Rate Control (downlink): all the PDRs of the UE in the PDN connection or
PDU session. -/
def servingPlmnRateCovers (ue session : Nat) (t : Traffic) : Bool :=
  t.ue == ue && t.session == session && t.downlink

/-- APN Rate Control (EPC): all the PDRs of the UE in all PDN connections to the APN. Small
Data Rate Control (5GC): the PDRs of the PDU session. -/
def apnOrSmallDataRateCovers (epc : Bool) (ue apn session : Nat) (t : Traffic) : Bool :=
  t.ue == ue && (if epc then t.apn == apn else t.session == session)

/-! ## The value of the IE -/

/-- The IE of a QER may be set to a parameter when the QER is referenced by all the PDRs whose
traffic the parameter covers. -/
def rateFor {α : Type} (pdrs : List PdrView) (qer : Nat) (covers : Traffic → Bool)
    (value : α) : Option α :=
  if referencedByAll pdrs covers qer then some value else none

variable {α : Type} (pdrs : List PdrView) (qer : Nat) (value : α)

/-- The Maximum Bitrate may carry the APN-AMBR. -/
@[req "REQ-29244-7.5.2.5-036" "REQ-29244-7.5.4.5-036"]
def apnAmbrMbr (session : Nat) : Option α :=
  rateFor pdrs qer (apnAmbrCovers session) value

/-- The Maximum Bitrate may carry the TDF session MBR. -/
@[req "REQ-29244-7.5.2.5-037" "REQ-29244-7.5.4.5-037"]
def tdfSessionMbr (tdf : Nat) : Option α :=
  rateFor pdrs qer (tdfSessionMbrCovers tdf) value

/-- The Maximum Bitrate may carry the bearer MBR. -/
@[req "REQ-29244-7.5.2.5-038" "REQ-29244-7.5.4.5-038"]
def bearerMbr (session bearer : Nat) : Option α :=
  rateFor pdrs qer (bearerMbrCovers session bearer) value

/-- The Maximum Bitrate may carry the SDF MBR. -/
@[req "REQ-29244-7.5.2.5-039" "REQ-29244-7.5.4.5-039" "REQ-29244-7.5.2.5-042" "REQ-29244-7.5.4.5-042"]
def sdfMbr (session sdf : Nat) : Option α :=
  rateFor pdrs qer (sdfMbrCovers session sdf) value

/-- The Maximum Bitrate may carry the Session-AMBR. -/
@[req "REQ-29244-7.5.2.5-040" "REQ-29244-7.5.4.5-040"]
def sessionAmbrMbr (session : Nat) : Option α :=
  rateFor pdrs qer (sessionAmbrCovers session) value

/-- The Maximum Bitrate may carry the QoS Flow MBR. -/
@[req "REQ-29244-7.5.2.5-041" "REQ-29244-7.5.4.5-041"]
def qosFlowMbr (session qfi : Nat) : Option α :=
  rateFor pdrs qer (qosFlowMbrCovers session qfi) value

/-- The Maximum Bitrate may carry the authorized DL Session-AMBR for offloading. -/
@[req "REQ-29244-7.5.2.5-043" "REQ-29244-7.5.4.5-043"]
def offloadAmbrMbr (session : Nat) : Option α :=
  rateFor pdrs qer (offloadAmbrCovers session) value

/-- The Guaranteed Bitrate may carry the aggregate GBR of a bearer. -/
@[req "REQ-29244-7.5.2.5-044" "REQ-29244-7.5.4.5-044"]
def aggregateGbr (session bearer : Nat) : Option α :=
  rateFor pdrs qer (aggregateGbrCovers session bearer) value

/-- The Guaranteed Bitrate may carry the QoS Flow GBR. -/
@[req "REQ-29244-7.5.2.5-045" "REQ-29244-7.5.4.5-045"]
def qosFlowGbr (session qfi : Nat) : Option α :=
  rateFor pdrs qer (qosFlowGbrCovers session qfi) value

/-- The Guaranteed Bitrate may carry the SDF GBR. -/
@[req "REQ-29244-7.5.2.5-046" "REQ-29244-7.5.4.5-046"]
def sdfGbr (session sdf : Nat) : Option α :=
  rateFor pdrs qer (sdfGbrCovers session sdf) value

/-- The Packet Rate may carry the downlink rate of Serving PLMN Rate Control, for a UE using
CIoT EPS Optimizations. -/
@[req "REQ-29244-7.5.2.5-047"]
def servingPlmnPacketRate (ciot : Bool) (ue session : Nat) : Option α :=
  if ciot then rateFor pdrs qer (servingPlmnRateCovers ue session) value else none

/-- The Packet Rate may carry the rate of APN Rate Control, or of Small Data Rate Control for
a PDU session using CIoT EPS Optimizations. -/
@[req "REQ-29244-7.5.2.5-048"]
def apnOrSmallDataPacketRate (epc ciot : Bool) (ue apn session : Nat) : Option α :=
  if epc || ciot then rateFor pdrs qer (apnOrSmallDataRateCovers epc ue apn session) value
  else none

/-- The uses of the DL Flow Level Marking and the CP function that sets each. -/
inductive MarkingUse where
  | applicationIndication
  | serviceClassIndicator
  deriving DecidableEq, Repr

inductive Marker where
  | tdfC
  | pgwC
  deriving DecidableEq, Repr

/-- The TDF-C marks for application indication, the PGW-C sets the Service Class Indicator. -/
def markedBy : MarkingUse → Marker
  | .applicationIndication => .tdfC
  | .serviceClassIndicator => .pgwC

/-! ## Properties -/

/-- A QER referenced by every PDR covers any of these parameters. -/
theorem referencedByAll_of_all (pdrs : List PdrView) (covers : Traffic → Bool) (qer : Nat)
    (h : ∀ p ∈ pdrs, qer ∈ p.qers) : referencedByAll pdrs covers qer = true := by
  simp only [referencedByAll, List.all_eq_true]
  intro p hp
  simp [h p hp]

/-- Adding a covered PDR that does not reference the QER breaks its enforcement. -/
theorem referencedByAll_cons_missing (pdrs : List PdrView) (covers : Traffic → Bool)
    (p : PdrView) (qer : Nat) (hc : covers p.traffic = true) (hm : qer ∉ p.qers) :
    referencedByAll (p :: pdrs) covers qer = false := by
  simp [referencedByAll, hc, hm]

/-- The APN-AMBR QER is not enforced on the GBR bearers. -/
theorem apnAmbr_ignores_gbr (session : Nat) (t : Traffic) (h : t.gbr = true) :
    apnAmbrCovers session t = false := by
  simp [apnAmbrCovers, h]

#guard referencedByAll [⟨{ ue := 1, apn := 1, session := 1 }, [7]⟩,
  ⟨{ ue := 1, apn := 1, session := 1, gbr := true }, []⟩] (apnAmbrCovers 1) 7
#guard !referencedByAll [⟨{ ue := 1, apn := 1, session := 1 }, []⟩] (apnAmbrCovers 1) 7

end FiveGLean.TS29244.QerUsage
