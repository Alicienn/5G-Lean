/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Errors
import FiveGLean.TS23040.Hlr
import FiveGLean.TS23040.Sc

/-!
# TS 23.040: the transfer of a short message through the network (clauses 8 and 10)

The SMS-GMSC and its two delivery paths, the queue of the serving node, the SMS Router with
the MT Correlation ID, delivery retries for a mobile in extended idle mode DRX, and the
relay parameters of clause 9.3.2.
-/

namespace FiveGLean.TS23040.Network

open FiveGLean.Spec FiveGLean.TS23040 FiveGLean.TS23040.Errors FiveGLean.TS23040.Hlr

/-! ## Routing information -/

/-- The nodes that serve a mobile, as returned by the HLR. An SMS Router poses as an MSC
or an SGSN, so its address is not marked as such. -/
@[req "REQ-23040-10.1-004" "REQ-23040-10.1-005"]
structure Routing where
  msc : Option Nat
  sgsn : Option Nat
  deriving DecidableEq, Repr

/-- The addresses of the router stand in for both nodes. -/
def routed (router : Nat) (r : Routing) : Routing :=
  ⟨r.msc.map fun _ => router, r.sgsn.map fun _ => router⟩

/-! ## The SMS-GMSC and its two paths (clause 8.1.1) -/

/-- The result of one "forwardShortMessage". -/
inductive Outcome where
  | delivered
  /-- A failure after which the other path is tried. -/
  | retryOtherPath (error : MtError)
  /-- A failure that ends the attempt. -/
  | failed (error : MtError)
  deriving DecidableEq, Repr

/-- What the GMSC tells the HLR: success (so that the HLR alerts the waiting SCs), and the
paths that failed for absence or memory. -/
structure GmscReport where
  successNotified : Bool
  /-- Reports of failures to add the SC to MWD. -/
  failures : List MtError
  /-- `none` for a successful report to the SC, else the error. -/
  toSc : Option MtError
  deriving DecidableEq, Repr

/-- Delivery over the first path and, after a failure that allows it, over the second. A
success is notified to the HLR; a final failure is reported to the SC with the reason
when it is known. -/
@[req "REQ-23040-8.1.1-001" "REQ-23040-8.1.1-002" "REQ-23040-8.1.1-003"
  "REQ-23040-8.1.1-004"]
def gmsc (first : Outcome) (second : Option Outcome) : GmscReport :=
  match first with
  | .delivered => ⟨true, [], none⟩
  | .failed e => ⟨false, [e], some e⟩
  | .retryOtherPath e =>
    match second with
    | some .delivered => ⟨true, [e], none⟩
    | some (.retryOtherPath e') => ⟨false, [e, e'], some e'⟩
    | some (.failed e') => ⟨false, [e, e'], some e'⟩
    | none => ⟨false, [e], some e⟩

/-- A report goes to the SC in every case: success, or the reason of the failure. -/
@[req "REQ-23040-3.1-003" "REQ-23040-10.1-003" "REQ-23040-10.1-006"]
theorem gmsc_success_iff (f : Outcome) (s : Option Outcome) :
    (gmsc f s).toSc = none ↔ (gmsc f s).successNotified = true := by
  cases f with
  | delivered => simp [gmsc]
  | failed e => simp [gmsc]
  | retryOtherPath e =>
    cases s with
    | none => simp [gmsc]
    | some o => cases o <;> simp [gmsc]

/-! ## Delivery Report Status and the flags of the serving node (clause 10.1) -/

/-- The HLR flags are only updated for memory capacity exceeded when the failure is a
rejection by the mobile. -/
@[req "REQ-23040-10.1-010"]
def updatesHlrOnMemory (e : MtError) : Bool := e == .memoryCapacityExceeded

/-- A transfer refused because the mobile is detached sets the flag in the serving node
itself. -/
@[req "REQ-23040-10.1-007" "REQ-23040-10.1-009"]
def setsNotReachable (detached : Bool) : Bool := detached

/-- The answer of the serving node to a delivery with a maximum retransmission time. -/
inductive RetryAnswer where
  /-- Temporarily unreachable; retransmit at this time. -/
  | retryAt (time : Nat)
  | finalFailure
  deriving DecidableEq, Repr

/-- A node asks for a later retransmission only when the SMS-GMSC said it can retransmit up
to a maximum time, and the requested time is before that maximum. -/
@[req "REQ-23040-10.1-012"]
def answerWhenSleeping (maximum : Option Nat) (reachableAt : Nat) : RetryAnswer :=
  match maximum with
  | some m => if reachableAt < m then .retryAt reachableAt else .finalFailure
  | none => .finalFailure

/-- With a requested retransmission the node sets no flag, and the SMS-GMSC sends no
delivery report status to the HLR. -/
@[req "REQ-23040-10.1-013" "REQ-23040-10.1-014"]
def afterRetryAnswer : RetryAnswer → Bool × Bool
  | .retryAt _ => (false, false)
  | .finalFailure => (true, true)

theorem answerWhenSleeping_before {max t a : Nat}
    (h : answerWhenSleeping (some max) t = .retryAt a) : a = t ∧ a < max := by
  unfold answerWhenSleeping at h
  simp only [] at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

/-- A node may buffer a message for a mobile that will answer paging before the time the
SMS-GMSC waits for the report. -/
@[req "REQ-23040-10.1-001" "REQ-23040-10.1-002"]
def mayBuffer (reachableAt deadline : Nat) : Bool := reachableAt < deadline

/-- The alert may carry the time until which a mobile in extended DRX is reachable. -/
@[req "REQ-23040-10.3-001" "REQ-23040-10.3-002" "REQ-23040-10.3-003"]
def alertWithReachableTime (known : Option Nat) : Bool × Option Nat := (true, known)

/-! ## Queue of the serving node (clauses 8.1.2 and 8.1.3) -/

/-- Messages waiting in the MSC or SGSN with their arrival time, first in first out. -/
def enqueue {α : Type} (q : List (Nat × α)) (now : Nat) (m : α) : List (Nat × α) :=
  q ++ [(now, m)]

/-- Entries queued for longer than the permitted response delay are given up. -/
@[req "REQ-23040-8.1.2-002" "REQ-23040-8.1.3-002"]
def expire {α : Type} (maximum now : Nat) (q : List (Nat × α)) : List (Nat × α) :=
  q.filter fun p => now - p.1 ≤ maximum

theorem expire_bounded {α : Type} (m now : Nat) (q : List (Nat × α)) :
    ∀ p ∈ expire m now q, now - p.1 ≤ m := by
  intro p hp
  simpa using (List.mem_filter.mp hp).2

/-- The receiving network may check that the SC address of RP-OA and the SCCP calling
party address belong to the same PLMN. -/
@[req "REQ-23040-8.1.2-001" "REQ-23040-8.1.3-001"]
def samePlmnCheck (verify : Bool) (plmnOfSc plmnOfCaller : Nat) : Bool :=
  !verify || plmnOfSc == plmnOfCaller

/-! ## SMS Router (clause 8.1.4) -/

/-- What an SMS Router stores for an MT Correlation ID. -/
structure Correlation where
  id : Nat
  imsi : Nat
  gmsc : Nat
  msisdn : Nat
  deriving DecidableEq, Repr

/-- What the "sendRoutingInfoForShortMsg" asks for. -/
inductive Purpose where
  | delivery
  /-- Delivery not intended; only MCC+MNC, or only IMSI, are wanted. -/
  | onlyMccMnc
  | onlyImsi
  deriving DecidableEq, Repr

/-- The router may skip the interrogation of the HLR when delivery is not intended and only
MCC+MNC are wanted. -/
@[req "REQ-23040-8.1.4-001"]
def mayOmitInterrogation (p : Purpose) : Bool := p == .onlyMccMnc

/-- A correlation entry is created only for an intended delivery, keeping the address of
the SMS-GMSC and the MSISDN. -/
@[req "REQ-23040-8.1.4-002" "REQ-23040-8.1.4-003"]
def correlate (table : List Correlation) (p : Purpose) (c : Correlation) : List Correlation :=
  if p = .delivery then c :: table else table

/-- The value of the IMSI element of the answer: the correlation id for a delivery, the
IMSI or MCC+MNC with a dummy MSIN otherwise. -/
@[req "REQ-23040-8.1.4-004"]
def imsiElement (p : Purpose) (correlationId imsi plmn dummyMsin : Nat) : Nat :=
  match p with
  | .delivery => correlationId
  | .onlyImsi => imsi
  | .onlyMccMnc => plmn * 10 ^ 9 + dummyMsin

/-- An unknown id is invalid; optionally also one used by an SMS-GMSC with another country
code and network destination code. -/
@[req "REQ-23040-8.1.4-005" "REQ-23040-8.1.4-006"]
def lookupCorrelation (table : List Correlation) (checkOrigin : Bool) (ccNdc : Nat → Nat)
    (id fromGmsc : Nat) : Option Correlation :=
  match table.find? fun c => c.id == id with
  | some c => if checkOrigin && ccNdc c.gmsc != ccNdc fromGmsc then none else some c
  | none => none

theorem lookupCorrelation_unknown {t : List Correlation} {id : Nat}
    (h : ∀ c ∈ t, c.id ≠ id) (o : Bool) (f : Nat → Nat) (g : Nat) :
    lookupCorrelation t o f id g = none := by
  have : (t.find? fun c => c.id == id) = none := by
    rw [List.find?_eq_none]; simpa using h
  simp [lookupCorrelation, this]

/-- The router passes the report of the serving node on unchanged, and may replace the SC
address by one of its own PLMN when delivering to another network. -/
@[req "REQ-23040-8.1.4-007"]
def relayReport {α : Type} (report : α) : α := report

@[req "REQ-23040-8.1.4-008"]
def scAddressTowards (otherPlmn replace : Bool) (scAddress routerPlmnAddress : Nat) : Nat :=
  if otherPlmn && replace then routerPlmnAddress else scAddress

/-! ## Relay parameters (clause 9.3.2) -/

/-- Presence on the links SC to MSC, MSC to MSC or SGSN, and MSC or SGSN to MS. -/
inductive Presence where
  | mandatory
  | absent
  | optional
  deriving DecidableEq, Repr

inductive RpParameter where
  | priority
  | moreMessages
  | originator
  | destination
  | userData
  | messageType
  | smeAddress
  deriving DecidableEq, Repr

open Presence in
/-- Provision of the parameters of RP-MT-DATA on the three links. -/
@[req "REQ-23040-9.3.2.2-002"]
def mtDataPresence : RpParameter → Presence × Presence × Presence
  | .priority => (mandatory, absent, absent)
  | .moreMessages => (optional, optional, absent)
  | .originator => (mandatory, mandatory, mandatory)
  | .destination => (mandatory, mandatory, absent)
  | .userData => (mandatory, mandatory, mandatory)
  | .messageType => (optional, absent, absent)
  | .smeAddress => (optional, absent, absent)

open Presence in
/-- Provision of RP-OA, RP-DA and RP-UD in RP-MO-DATA on the three links. -/
@[req "REQ-23040-9.3.2.1-001"]
def moDataPresence : Fin 3 → Presence × Presence × Presence
  | 0 => (mandatory, mandatory, absent)  -- RP-OA
  | 1 => (absent, mandatory, mandatory)  -- RP-DA
  | 2 => (mandatory, mandatory, mandatory) -- RP-UD

/-- RP-Priority-Request: without priority the transfer is stopped when the originator SC
is already in MWD. -/
@[req "REQ-23040-9.3.2.2-001"]
def stopTransfer (priorityRequest scInMwd : Bool) : Bool := !priorityRequest && scInMwd

/-- RP-MTI and RP-SMEA may also be in the routing interrogation; RP-SMEA takes the TP-OA
value and RP-MTI says deliver (0) or status report (1), so that the HLR does not filter
status reports by originator. -/
@[req "REQ-23040-9.3.2.2-003" "REQ-23040-9.3.2.2-004" "REQ-23040-9.3.2.2-005"
  "REQ-23040-9.3.2.2-006"]
def routingInfo (statusReport : Bool) (tpOa : Nat) : Nat × Nat :=
  (statusReport.toNat, tpOa)

open Presence in
/-- RP-ERROR: the message waiting indication and the alert MSIsdn exist only towards the
SC. -/
@[req "REQ-23040-9.3.2.4-001"]
def errorPresence : Fin 4 → Presence × Presence × Presence
  | 0 => (mandatory, absent, absent)    -- RP-MSI
  | 1 => (mandatory, mandatory, mandatory) -- RP-CS
  | 2 => (mandatory, absent, absent)    -- RP-MSIsdn
  | 3 => (optional, optional, optional) -- RP-UD

/-- RP-SM-MEMORY-AVAILABLE carries the IMSI on the links HLR to VLR or SGSN and VLR to
MSC, not towards the mobile. -/
@[req "REQ-23040-9.3.2.6-001"]
def memoryAvailablePresence : Presence × Presence × Presence :=
  (.mandatory, .mandatory, .absent)

end FiveGLean.TS23040.Network
