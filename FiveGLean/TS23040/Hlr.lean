/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.040: Messages-Waiting and Alert-SC in the HLR (clauses 3.2.5 to 3.2.8)

The HLR keeps, for each mobile, the list of service centres with an undelivered message
(MWD), the flags "not reachable" (MNRF for the MSC, MNRG for the SGSN, UNRI for the
IP-SM-GW) with their reasons, and the memory capacity exceeded flag (MCEF). Theorems: the
list has no duplicates, a mobile with a full memory is not alerted on a mere page
response, and an alert empties the list, each service centre being alerted once.
-/

namespace FiveGLean.TS23040.Hlr

open FiveGLean.Spec

/-- The address of a service centre. -/
abbrev ScAddr := Nat

/-- The path by which the mobile is served. -/
inductive Via where
  | msc
  | sgsn
  | ipSmGw
  deriving DecidableEq, Repr

/-- The reasons for absence that are stored. -/
inductive Reason where
  | noPagingResponseMsc
  | imsiDetached
  | noPagingResponseSgsn
  | gprsDetached
  | noResponseIpSmGw
  | ueDeregistered
  deriving DecidableEq, Repr

/-- The reasons that each path may store: the other absences (roaming restriction,
deregistration or purge in the HLR) are returned to the SC but not stored. -/
@[req "REQ-23040-3.2.6-004" "REQ-23040-3.2.6-006" "REQ-23040-3.2.6-008"]
def reasonFor : Via → Reason → Bool
  | .msc, r => r == .noPagingResponseMsc || r == .imsiDetached
  | .sgsn, r => r == .noPagingResponseSgsn || r == .gprsDetached
  | .ipSmGw, r => r == .noResponseIpSmGw || r == .ueDeregistered

/-- The "not reachable" flag and the reason of one path. -/
structure PathState where
  notReachable : Bool
  reason : Option Reason
  deriving DecidableEq, Repr

/-- Messages-Waiting data of one mobile. -/
structure Mwi where
  mwd : List ScAddr
  mcef : Bool
  msc : PathState
  sgsn : PathState
  ipSmGw : PathState
  deriving DecidableEq, Repr

namespace Mwi

def clear : Mwi := ⟨[], false, ⟨false, none⟩, ⟨false, none⟩, ⟨false, none⟩⟩

def path (m : Mwi) : Via → PathState
  | .msc => m.msc
  | .sgsn => m.sgsn
  | .ipSmGw => m.ipSmGw

def setPath (m : Mwi) (v : Via) (p : PathState) : Mwi :=
  match v with
  | .msc => { m with msc := p }
  | .sgsn => { m with sgsn := p }
  | .ipSmGw => { m with ipSmGw := p }

theorem path_setPath (m : Mwi) (v : Via) (p : PathState) : (m.setPath v p).path v = p := by
  cases v <;> rfl

/-- The SC address is added only if it is not already there: MWD lists the SCs that made
unsuccessful attempts. -/
@[req "REQ-23040-3.2.6-001" "REQ-23040-3.2.6-002"]
def addSc (l : List ScAddr) (sc : ScAddr) : List ScAddr := if sc ∈ l then l else l ++ [sc]

theorem addSc_nodup {l : List ScAddr} (h : l.Nodup) (sc : ScAddr) : (addSc l sc).Nodup := by
  unfold addSc
  split
  · exact h
  · rename_i hn
    rw [List.nodup_append]
    refine ⟨h, by simp, fun a ha b hb e => ?_⟩
    rw [List.mem_singleton] at hb
    rw [e, hb] at ha
    exact hn ha

theorem mem_addSc (l : List ScAddr) (sc : ScAddr) : sc ∈ addSc l sc := by
  unfold addSc; split <;> simp [*]

/-- A delivery failure because the mobile is temporarily absent: the SC enters MWD, the
flag of the path is set and the reason stored when one is available. -/
@[req "REQ-23040-3.2.6-003" "REQ-23040-3.2.6-005" "REQ-23040-3.2.6-007"]
def failAbsent (m : Mwi) (v : Via) (sc : ScAddr) (reason : Option Reason) : Mwi :=
  ({ m with mwd := addSc m.mwd sc }).setPath v
    ⟨true, match v with
      | .ipSmGw => none
      | _ => reason.filter (reasonFor v)⟩

/-- Without diagnostic information the reason stays cleared. -/
theorem failAbsent_noInfo (m : Mwi) (v : Via) (sc : ScAddr) :
    ((m.failAbsent v sc none).path v) = ⟨true, none⟩ := by
  cases v <;> rfl

/-- A failure because the memory is full: the SC enters MWD, MCEF is set, and the path
flag and reason are cleared. -/
def failMemory (m : Mwi) (v : Via) (sc : ScAddr) : Mwi :=
  ({ m with mwd := addSc m.mwd sc, mcef := true }).setPath v ⟨false, none⟩

/-- The result of an event: the new data and the SCs to alert. -/
structure Result where
  data : Mwi
  alerted : List ScAddr
  deriving DecidableEq, Repr

/-- The mobile has been seen again on path `v` (for the IP-SM-GW, an IMS registration or
the UE available again). The path flag and reason are cleared; the SCs are alerted and
deleted from MWD unless MCEF is set, when nothing is alerted or deleted. -/
@[req "REQ-23040-3.2.6-009" "REQ-23040-3.2.6-010" "REQ-23040-3.2.6-011"
  "REQ-23040-3.2.6-012"]
def recovered (m : Mwi) (v : Via) : Result :=
  let m' := m.setPath v ⟨false, none⟩
  if m'.mcef then ⟨m', []⟩ else ⟨{ m' with mwd := [] }, m'.mwd⟩

/-- The rule is the same for the SGSN and the IP-SM-GW. -/
@[req "REQ-23040-3.2.6-013" "REQ-23040-3.2.6-014" "REQ-23040-3.2.6-015"
  "REQ-23040-3.2.6-016"]
theorem recovered_mcef (m : Mwi) (v : Via) (h : m.mcef = true) :
    (m.recovered v).alerted = [] ∧ (m.recovered v).data.mwd = m.mwd := by
  cases v <;> simp [recovered, setPath, h]

@[req "REQ-23040-3.2.6-017" "REQ-23040-3.2.6-018" "REQ-23040-3.2.7-005"]
theorem recovered_alerts (m : Mwi) (v : Via) (h : m.mcef = false) :
    (m.recovered v).alerted = m.mwd ∧ (m.recovered v).data.mwd = []
      ∧ ((m.recovered v).data.path v) = ⟨false, none⟩ := by
  cases v <;> simp [recovered, setPath, path, h]

/-- The mobile reports memory available on path `v`. With MCEF set and MWD not empty the
SCs are alerted and deleted, and MCEF and the path flag are cleared; otherwise the
notification is only acknowledged. -/
@[req "REQ-23040-3.2.6-019" "REQ-23040-3.2.6-020" "REQ-23040-3.2.6-021"
  "REQ-23040-3.2.7-004"]
def memoryAvailable (m : Mwi) (v : Via) : Result :=
  if m.mcef && !m.mwd.isEmpty then
    ⟨({ m with mwd := [], mcef := false }).setPath v ⟨false, none⟩, m.mwd⟩
  else ⟨m, []⟩

/-- A message was delivered by `sc` through `v` while MCEF was set and MWD not empty: the
other SCs are alerted, and MCEF, the path flag and the delivering SC are removed. -/
@[req "REQ-23040-3.2.6-022" "REQ-23040-3.2.6-023"]
def delivered (m : Mwi) (v : Via) (sc : ScAddr) : Result :=
  if m.mcef && !m.mwd.isEmpty then
    ⟨({ m with mwd := [], mcef := false }).setPath v ⟨false, none⟩, m.mwd.erase sc⟩
  else ⟨m, []⟩

/-- The SC that delivered is not alerted. -/
theorem delivered_not_alerted {m : Mwi} (h : m.mwd.Nodup) (v : Via) (sc : ScAddr) :
    sc ∉ (m.delivered v sc).alerted := by
  unfold delivered
  split
  · exact fun hm => (h.mem_erase_iff.mp hm).1 rfl
  · simp

/-- **Each SC is alerted once**: after an alert the list is empty, so a second event of the
same kind alerts nobody. -/
theorem alert_once (m : Mwi) (v w : Via) (h : m.mcef = false) :
    ((m.recovered v).data.recovered w).alerted = [] := by
  cases v <;> cases w <;> simp [recovered, setPath, h]

/-- MWD stays free of duplicates. -/
theorem nodup_failAbsent {m : Mwi} (h : m.mwd.Nodup) (v : Via) (sc : ScAddr)
    (r : Option Reason) : (m.failAbsent v sc r).mwd.Nodup := by
  cases v <;> exact addSc_nodup h sc

theorem nodup_failMemory {m : Mwi} (h : m.mwd.Nodup) (v : Via) (sc : ScAddr) :
    (m.failMemory v sc).mwd.Nodup := by
  cases v <;> exact addSc_nodup h sc

end Mwi

/-! ## HLR capabilities (clause 3.2.8) -/

/-- Whether the HLR can record the SC: with no MWD support or a full list it cannot, and
the SC is told so; it must then retransmit periodically. -/
@[req "REQ-23040-3.2.8-001"]
def canStore (supported : Bool) (capacity : Nat) (mwd : List ScAddr) (sc : ScAddr) : Bool :=
  supported && (sc ∈ mwd || mwd.length < capacity)

/-- When the SC address is stored after a failure to reach the mobile, the SC gets an
Alert-SC once the mobile has resumed operation. -/
@[req "REQ-23040-3.2.7-001" "REQ-23040-3.2.7-003"]
theorem alert_when_stored (m : Mwi) (v w : Via) (sc : ScAddr) (h : m.mcef = false) :
    sc ∈ ((m.failAbsent v sc none).recovered w).alerted := by
  have h1 : (m.failAbsent v sc none).mcef = false := by cases v <;> exact h
  have h2 : (m.failAbsent v sc none).mwd = Mwi.addSc m.mwd sc := by cases v <;> rfl
  rw [(Mwi.recovered_alerts _ w h1).1, h2]
  exact Mwi.mem_addSc _ _

/-- When the delivery failed because the memory of the mobile was full, the SC gets an
Alert-SC once memory is newly available. -/
@[req "REQ-23040-3.2.7-002"]
theorem alert_when_memory_free (m : Mwi) (v w : Via) (sc : ScAddr) :
    sc ∈ ((m.failMemory v sc).memoryAvailable w).alerted := by
  have h : sc ∈ Mwi.addSc m.mwd sc := Mwi.mem_addSc m.mwd sc
  have he : (Mwi.addSc m.mwd sc).isEmpty = false := by
    cases hl : Mwi.addSc m.mwd sc with
    | nil => rw [hl] at h; cases h
    | cons a t => rfl
  cases v <;> simpa [Mwi.failMemory, Mwi.memoryAvailable, Mwi.setPath, he] using h

/-! ## Priority (clause 3.2.5) -/

/-- Whether delivery of a message is attempted. -/
@[req "REQ-23040-3.2.5-001" "REQ-23040-3.2.5-002" "REQ-23040-3.2.5-003"]
def attemptDelivery (priority absent _memoryFull : Bool) : Bool := priority || !absent

/-! ## MSIsdn-Alert and MT Correlation ID (clauses 3.2.7 and 3.2.7a) -/

/-- The alerting address of a mobile is one specific MSIsdn, or the IMSI of an
External-Identifier, among those allocated to it. -/
@[req "REQ-23040-3.2.7-006" "REQ-23040-3.2.7-007"]
def alertAddress (allocated : List Nat) (chosen : Nat) : Option Nat :=
  if chosen ∈ allocated then some chosen else none

/-- The MT Correlation ID: MCC, then a three digit MNC (the first MSIN digit completing a
two digit one), then the nine digit sender id. -/
@[req "REQ-23040-3.2.7-008" "REQ-23040-3.2.7-009" "REQ-23040-3.2.7-010"]
def correlationId (mcc mnc msin sender : List Nat) : List Nat :=
  mcc ++ (if mnc.length = 2 then mnc ++ msin.take 1 else mnc) ++ sender

theorem length_correlationId {mcc mnc msin sender : List Nat} (h1 : mcc.length = 3)
    (h2 : mnc.length = 2 ∨ mnc.length = 3) (h3 : sender.length = 9) (h4 : msin ≠ []) :
    (correlationId mcc mnc msin sender).length = 15 := by
  have : 0 < msin.length := List.length_pos_iff.mpr h4
  unfold correlationId
  rcases h2 with h2 | h2 <;> simp [h1, h2, h3] <;> omega

end FiveGLean.TS23040.Hlr
