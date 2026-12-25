/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SystemInfo
import FiveGLean.TS38331.AccessControl
import FiveGLean.TS38331.Reception

/-!
# TS 38.331 clauses 5.3 and 5.4: paging, counter check, reject and release

The parts of the connection control procedures that the state machine of
`UE` leaves out: paging reception, the counter check answer, the details of
`RRCReject`, and the conditions around release.
-/

namespace FiveGLean.TS38331.ConnMisc

open FiveGLean.Spec

/-! ## The connection in general (5.3.1) -/

/-- Before AS security, the UE may be configured to measure, but reports only
after it. -/
@[req "REQ-38331-5.3.1.1-001"]
def maySendReport (configured securityActivated : Bool) : Bool := configured && securityActivated

inductive Redirect where
  | nr (frequency : Nat)
  | eutra (frequency : Nat)
  deriving Repr, DecidableEq

/-- The release may send the UE to an NR frequency or an E-UTRA carrier; without
redirection it stays where it camps. -/
@[req "REQ-38331-5.3.1.1-004"]
def redirectTarget (r : Option Redirect) (camped : Redirect) : Redirect :=
  match r with
  | some (.nr f) => .nr f
  | some (.eutra f) => .eutra f
  | none => camped

/-- An `sk-Counter` may be given in NR-DC to a UE with an SCG, whether or not a
DRB uses the secondary key, so that SRB3 can be set up; and with SN terminated
MCG bearers even without an SCG. -/
@[req "REQ-38331-5.3.1.2-002"]
def skCounterAllowed (nrDc scgConfigured snTerminatedMcgBearers : Bool)
    (_secondaryDrbs : Nat) : Bool :=
  (nrDc && scgConfigured) || snTerminatedMcgBearers

theorem sk_counter_without_drb (n : Nat) : skCounterAllowed true true false n = true := rfl

/-! ## Paging (5.3.2) -/

structure PagingRecord where
  ueIdentity : Nat
  accessType : Bool := false
  mtSdt : Bool := false
  deriving Repr, DecidableEq

structure Paging where
  records : List PagingRecord := []
  groups : List Nat := []
  deriving Repr, DecidableEq

/-- One record for each paged UE, and group identities for the multicast
sessions. -/
@[req "REQ-38331-5.3.2.2-001" "REQ-38331-5.3.2.2-002"]
def paging (ues sessions : List Nat) : Paging :=
  ⟨ues.map fun u => { ueIdentity := u }, sessions⟩

theorem every_paged_ue_has_a_record (ues s : List Nat) (u : Nat) (h : u ∈ ues) :
    ∃ r ∈ (paging ues s).records, r.ueIdentity = u :=
  ⟨{ ueIdentity := u }, List.mem_map.mpr ⟨u, h, rfl⟩, rfl⟩

structure ToUpper where
  ueIdentity : Nat
  accessType : Bool
  cause : Option Nat
  deriving Repr, DecidableEq

/-- The records matching the identity of the UE, as forwarded to the upper
layers, with the paging cause where they support it. -/
def onPagingIdle (own : Nat) (causeSupported : Bool) (cause : Option Nat) (p : Paging) :
    List ToUpper :=
  (p.records.filter (·.ueIdentity == own)).map fun r =>
    ⟨r.ueIdentity, r.accessType, if causeSupported then cause else none⟩

/-- On a Paging message, or a `PagingRecord` from its parent relay, only a UE in
RRC_IDLE forwards the records matching its identity. -/
@[req "REQ-38331-5.3.2.3-002" "REQ-38331-5.3.2.3-003"]
def onPaging (mode : Si.Mode) (own : Nat) (causeSupported : Bool) (cause : Option Nat)
    (p : Paging) : List ToUpper :=
  if mode = .idle then onPagingIdle own causeSupported cause p else []

theorem only_own_records_forwarded (own : Nat) (c : Bool) (k : Option Nat) (p : Paging) :
    ∀ u ∈ onPagingIdle own c k p, u.ueIdentity = own := by
  intro u hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  simpa using (List.mem_filter.mp hr).2

/-! ## Counter check (5.3.6) -/

structure Drb where
  id : Nat
  txNext : Option Nat := none
  rxNext : Option Nat := none
  deriving Repr, DecidableEq

structure CountInfo where
  id : Nat
  uplink : Nat
  downlink : Nat
  deriving Repr, DecidableEq

/-- The last COUNT used in a direction, 0 for the unused direction of a
uni-directional bearer. -/
@[req "REQ-38331-5.3.6.3-002"]
def lastCount (next : Option Nat) : Nat := next.elim 0 (· - 1)

/-- A COUNT with the given most significant bits (above 7 bits) and zero
below. -/
def countFromMsb (msb : Nat) : Nat := msb * 128

/-- The answer: the established DRBs whose identity was not listed or whose
most significant bits differ, then the listed ones not established. -/
@[req "REQ-38331-5.3.6.3-003" "REQ-38331-5.3.6.3-004" "REQ-38331-5.3.6.3-005"]
def counterCheckResponse (established : List Drb) (asked : List (Nat × Nat × Nat)) :
    List CountInfo :=
  let mine := established.filter fun d =>
    match asked.find? (·.1 == d.id) with
    | none => true
    | some (_, ul, dl) => lastCount d.txNext / 128 != ul || lastCount d.rxNext / 128 != dl
  mine.map (fun d => ⟨d.id, lastCount d.txNext, lastCount d.rxNext⟩)
    ++ (asked.filter fun a => !established.any (·.id == a.1)).map
      fun a => ⟨a.1, countFromMsb a.2.1, countFromMsb a.2.2⟩

theorem unknown_drb_echoed (est : List Drb) (asked : List (Nat × Nat × Nat)) (a : Nat × Nat × Nat)
    (h : a ∈ asked) (hn : est.any (·.id == a.1) = false) :
    (⟨a.1, countFromMsb a.2.1, countFromMsb a.2.2⟩ : CountInfo)
      ∈ counterCheckResponse est asked := by
  refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨h, ?_⟩, rfl⟩))
  rw [hn]
  rfl

#guard counterCheckResponse [⟨1, some 130, some 1⟩] [(1, 1, 0)] = []
#guard counterCheckResponse [⟨1, some 130, some 1⟩] [(1, 0, 0)] = [⟨1, 129, 0⟩]

/-! ## Reject (5.3.15) -/

inductive Request where
  | setup
  | resume (sdt : Bool)
  deriving Repr, DecidableEq

/-- A radio bearer, signalling or data. -/
inductive Rb where
  | srb (id : Nat)
  | drb (id : Nat)
  deriving Repr, DecidableEq

/-- What `RRCReject` in answer to a resume request does to the radio bearers.
For a resume for SDT: discard the PDCP SDUs and re-establish RLC for SRB1 and,
if resumed, SRB2; suspend PDCP and re-establish RLC for each DRB that is not
suspended. For every resume: suspend SRB1 and the bearers configured for
SDT. `drbs` gives each DRB with whether it is suspended. -/
@[req "REQ-38331-5.3.15.2-013" "REQ-38331-5.3.15.2-015" "REQ-38331-5.3.15.2-016"
  "REQ-38331-5.3.15.2-017"]
def rejectBearerActions (forSdt srb2Resumed : Bool) (drbs : List (Nat × Bool))
    (sdtBearers : List Rb) : List (String × Rb) :=
  (if forSdt then
    (if srb2Resumed then [Rb.srb 1, Rb.srb 2] else [Rb.srb 1]).flatMap
        (fun s => [("discard PDCP SDUs", s), ("re-establish RLC", s)])
      ++ (drbs.filter (!·.2)).flatMap
        (fun d => [("indicate PDCP suspend", Rb.drb d.1), ("re-establish RLC", Rb.drb d.1)])
  else [])
    ++ (Rb.srb 1 :: sdtBearers).map (("suspend", ·))

/-- For a resume for SDT, the RLC entity is re-established for SRB1 and, if it
is resumed, for SRB2. -/
@[req "REQ-38331-5.3.15.2-014"]
theorem sdt_signalling_rlc_reestablished (srb2Resumed : Bool) (drbs : List (Nat × Bool))
    (sdtBearers : List Rb) :
    ("re-establish RLC", Rb.srb 1) ∈ rejectBearerActions true srb2Resumed drbs sdtBearers ∧
      (srb2Resumed = true →
        ("re-establish RLC", Rb.srb 2) ∈ rejectBearerActions true srb2Resumed drbs sdtBearers) := by
  cases srb2Resumed <;> simp [rejectBearerActions]

#guard rejectBearerActions false false [(1, false)] [] = [("suspend", .srb 1)]

/-- `RRCReject` in answer to a resume request sets `pendingRNA-Update` when the
resume is due to an RNA update, or is for SDT and T380 has expired. -/
@[req "REQ-38331-5.3.15.2-011"]
def rejectSetsPendingRna (dueToRnaUpdate forSdt t380Expired : Bool) : Bool :=
  dueToRnaUpdate || (forSdt && t380Expired)

/-- The AS keys that a resume derives (clause 5.3.13.3). -/
inductive AsKey where
  | kgnb | krrcEnc | krrcInt | kupInt | kupEnc
  deriving Repr, DecidableEq

structure ResumeKeys where
  /-- The keys derived in accordance with 5.3.13.3. -/
  derived : List AsKey
  /-- The keys of the stored UE Inactive AS context. -/
  stored : List AsKey
  deriving Repr, DecidableEq

/-- `RRCReject` in answer to a resume request discards the current `KgNB`,
`KRRCenc`, `KRRCint`, `KUPint` and `KUPenc` keys that the resume derived; the
stored context keeps its own. -/
@[req "REQ-38331-5.3.15.2-012"]
def discardResumeKeys (k : ResumeKeys) : ResumeKeys :=
  { k with derived := k.derived.filter (· ∉ [.kgnb, .krrcEnc, .krrcInt, .kupInt, .kupEnc]) }

/-- What upper layers are told when `RRCReject` answers a request of theirs. -/
@[req "REQ-38331-5.3.15.2-008"]
def rejectBarringNotice (requestedByUpperLayers : Bool) : Option Uac.Answer :=
  if requestedByUpperLayers then some (.barredAllExcept [0, 2]) else none

/-- What upper layers are told when an `RRCRelease` with `waitTime` sends the
UE to RRC_IDLE. -/
@[req "REQ-38331-5.3.11-007"]
def releaseBarringNotice (releaseHadWaitTime : Bool) : Option Uac.Answer :=
  if releaseHadWaitTime then some (.barredAllExcept [0, 2]) else none

/-- An inactive UE keeps monitoring paging while T302 runs. -/
@[req "REQ-38331-5.3.15.2-019"]
def monitorsPaging (inactive _t302Running : Bool) : Bool := inactive

theorem t302_does_not_stop_paging (i a b : Bool) : monitorsPaging i a = monitorsPaging i b := rfl

/-! ## Release (5.3.7.1, 5.3.8, 5.3.9) -/

inductive LinkFailureReaction where
  | reestablish
  | toIdleOther
  | toIdleConnectionFailure
  deriving Repr, DecidableEq

/-- Re-establishment needs AS security, SRB2 and a DRB or multicast MRB (SRB2
alone on IAB and NCR nodes); without them the UE goes idle, with release cause
'other' when AS security is not activated. -/
@[req "REQ-38331-5.3.7.1-001" "REQ-38331-5.3.7.1-002"]
def onFailure (security srb2 drbOrMrb iabOrNcr : Bool) : Option LinkFailureReaction :=
  if !security then some .toIdleOther
  else if srb2 && (drbOrMrb || iabOrNcr) then some .reestablish
  else some .toIdleConnectionFailure

theorem no_reestablishment_without_security (a b c : Bool) :
    onFailure false a b c = some .toIdleOther := rfl

/-- The actions of `RRCRelease` wait 60 ms, or for the acknowledgement. -/
@[req "REQ-38331-5.3.8.3-002"]
def releaseActionTime (received : Nat) (acked : Option Nat) : Nat :=
  acked.elim (received + 60) (min (received + 60))

theorem release_delayed_at_most_60 (r : Nat) (a : Option Nat) : releaseActionTime r a ≤ r + 60 := by
  cases a with
  | none => exact Nat.le_refl _
  | some a => exact Nat.min_le_left _ _

/-- Without dedicated priorities, or once T320 expired and they are discarded,
those of system information apply. -/
@[req "REQ-38331-5.3.8.4-002"]
def priorities (dedicated : Option (List (Nat × Nat))) (t320Expired : Bool)
    (broadcast : List (Nat × Nat)) : List (Nat × Nat) :=
  if t320Expired then broadcast else dedicated.getD broadcast

/-- The data inactivity timer sends a connected UE to idle with 'RRC
connection failure'. -/
@[req "REQ-38331-5.3.8.5-002"]
def onDataInactivityExpiry (connected : Bool) : Option String :=
  if connected then some "RRC connection failure" else none

/-- A release asked for by the upper layers is never used to save power. -/
def releaseRequestAllowed (forPowerSaving : Bool) : Bool := !forPowerSaving

/-- When T346g expires the UE goes to idle with release cause 'other'. -/
@[req "REQ-38331-5.3.8.6-002"]
def onT346gExpiry (expired : Bool) : Option String := if expired then some "other" else none

/-- The PCell is barred if the upper layers say so. -/
@[req "REQ-38331-5.3.9.1-001" "REQ-38331-5.3.9.2-003" "REQ-38331-5.3.9.2-004"]
def onUpperRelease (barPCell : Bool) (pcell : Nat) : String × Option Nat :=
  ("other", if barPCell then some pcell else none)

/-- After a PCell change, barring checks wait for the SIB1 of the target. -/
@[req "REQ-38331-5.3.14.1-001"]
def mayCheckBarring (pcellChanged targetSib1Acquired : Bool) : Bool :=
  !pcellChanged || targetSib1Acquired

/-! ## Handover into NR (5.4.2) and reconfiguration in general (5.3.5) -/

/-- `MAC-CellGroupConfig` of clause 9.2.2, timers in subframes. -/
structure DefaultMac where
  periodicBsr : Nat := 10
  retxBsr : Nat := 80
  phrPeriodic : Nat := 10
  phrProhibit : Nat := 10
  phrPowerChangeDb : Nat := 1
  deriving Repr, DecidableEq

/-- The default L1 parameters, those `SIB1` gives taking their place. -/
@[req "REQ-38331-5.4.2.3-002"]
def layerOneValues (sib1Values defaults : List (Nat × Nat)) : List (Nat × Nat) :=
  sib1Values ++ defaults.filter fun d => !sib1Values.any (·.1 == d.1)

structure HandoverToNr where
  layerOne : List (Nat × Nat)
  defaultMac : DefaultMac
  reconfiguration : Reception.Config × List Reception.Out

/-- A handover to NR applies the defaults and then the reconfiguration
procedure of clause 5.3.5 to the carried message. -/
@[req "REQ-38331-5.4.2.3-003" "REQ-38331-5.4.2.3-004"]
def handoverToNr (sib1Values defaults : List (Nat × Nat)) (c : Reception.Ctx)
    (m : Reception.Message) (d : Reception.Config) : HandoverToNr :=
  { layerOne := layerOneValues sib1Values defaults, defaultMac := {},
    reconfiguration := Reception.receive c m d }

end FiveGLean.TS38331.ConnMisc
