/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# Status transfer, handover success and early status transfer (clauses 8.4.6 to 8.4.10)

PDCP-SN and HFN preservation: the source eNB sends COUNT values through the MME, the target eNB
applies them.
-/

namespace FiveGLean.TS36413

/-- A COUNT value: PDCP sequence number and hyper frame number. -/
structure Count where
  sn : Nat
  hfn : Nat
  deriving DecidableEq, Repr

/-- The COUNT of the PDCP-SN and HFN. -/
def Count.value (bits : Nat) (c : Count) : Nat := c.hfn * 2 ^ bits + c.sn

/-- The length of the PDCP sequence number of a bearer. -/
inductive SnLength where
  | bits12
  | bits15
  | bits18
  deriving DecidableEq, Repr

/-- An item of the eNB Status Transfer Transparent Container. -/
structure StatusItem where
  id : ErabId
  ul : Count
  dl : Count
  ulExtended : Option Count := none
  dlExtended : Option Count := none
  ul18 : Option Count := none
  dl18 : Option Count := none
  /-- `Receive Status Of UL PDCP SDUs`, of the length matching the sequence number. -/
  receiveStatus : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- The item the source eNB builds for a bearer whose PDCP status is preserved: the basic COUNT
values, plus the extended or 18 bit ones according to the sequence number length, and the receive
status when the source accepted uplink forwarding. -/
@[req "REQ-36413-8.4.6.2-001" "REQ-36413-8.4.6.2-002"
  "REQ-36413-8.4.6.2-003" "REQ-36413-8.4.6.2-004"]
def sourceItem (id : ErabId) (len : SnLength) (ul dl : Count) (ulForwarding : Bool)
    (received : List Bool) : StatusItem :=
  { id, ul, dl,
    ulExtended := if len = .bits15 then some ul else none,
    dlExtended := if len = .bits15 then some dl else none,
    ul18 := if len = .bits18 then some ul else none,
    dl18 := if len = .bits18 then some dl else none,
    receiveStatus := if ulForwarding then some received else none }

/-- The uplink COUNT the target applies: the 18 bit or extended one when present. -/
@[req "REQ-36413-8.4.7.2-003"]
def StatusItem.ulApplied (i : StatusItem) : Count := (i.ul18.orElse fun _ => i.ulExtended).getD i.ul

/-- The downlink COUNT the target applies. -/
@[req "REQ-36413-8.4.7.2-005"]
def StatusItem.dlApplied (i : StatusItem) : Count := (i.dl18.orElse fun _ => i.dlExtended).getD i.dl

/-- What the source put in is what the target applies, whatever the sequence number length. -/
theorem applied_is_sent (id : ErabId) (len : SnLength) (ul dl : Count) (f : Bool)
    (r : List Bool) : (sourceItem id len ul dl f r).ulApplied = ul ∧
      (sourceItem id len ul dl f r).dlApplied = dl := by
  cases len <;> simp [sourceItem, StatusItem.ulApplied, StatusItem.dlApplied, Option.orElse]

/-- What the target eNB applies to one bearer. -/
structure BearerStatus where
  /-- Uplink packets with a PDCP-SN lower than this one are not delivered. -/
  ulFirstSn : Nat
  /-- COUNT of the first downlink packet without a PDCP-SN yet. -/
  dlNext : Count
  /-- The receive status may be sent to the UE in a Status Report. -/
  statusReport : Option (List Bool)
  deriving DecidableEq, Repr

/-- The target eNB applies the MME STATUS TRANSFER, unless it uses full configuration, in
which case it ignores it, or has no prepared handover for this UE. -/
@[req "REQ-36413-8.4.7.2-001" "REQ-36413-8.4.7.2-002" "REQ-36413-8.4.7.2-004"]
def applyStatus (fullConfig prepared : Bool) (items : List StatusItem) :
    Option (List (ErabId × BearerStatus)) :=
  if fullConfig || !prepared then none
  else some (items.map fun i =>
    (i.id, { ulFirstSn := i.ulApplied.sn, dlNext := i.dlApplied, statusReport := i.receiveStatus }))

/-- A target using full configuration ignores the message, and one without a prepared handover
for the UE ignores it too. -/
@[req "REQ-36413-8.4.7.4-001"]
theorem status_ignored (f p : Bool) (items : List StatusItem) (h : f = true ∨ p = false) :
    applyStatus f p items = none := by
  rcases h with h | h <;> simp [applyStatus, h]

/-- An uplink packet is delivered only from the received COUNT on. -/
def deliversUplink (s : BearerStatus) (sn : Nat) : Bool := !decide (sn < s.ulFirstSn)

@[req "REQ-36413-8.4.7.2-006"]
theorem status_report_from_source (items : List StatusItem) (i : StatusItem) (hi : i ∈ items) :
    ∃ l, applyStatus false true items = some l ∧
      (i.id, { ulFirstSn := i.ulApplied.sn, dlNext := i.dlApplied,
               statusReport := i.receiveStatus }) ∈ l :=
  ⟨_, rfl, List.mem_map.mpr ⟨i, hi, rfl⟩⟩

/-- DL COUNT semantics: the PDCP-SN and HFN the target assigns for the next downlink SDU without
a sequence number, for each sequence number length. -/
@[req "REQ-36413-9.2.1.31-001" "REQ-36413-9.2.1.31-002" "REQ-36413-9.2.1.31-003"]
def nextAfter (bits : Nat) (c : Count) : Count :=
  if c.sn + 1 < 2 ^ bits then { c with sn := c.sn + 1 } else { sn := 0, hfn := c.hfn + 1 }

theorem nextAfter_value (bits : Nat) (c : Count) (h : c.sn < 2 ^ bits) :
    (nextAfter bits c).value bits = c.value bits + 1 := by
  unfold nextAfter Count.value
  split
  · simp only
    omega
  · have : c.sn + 1 = 2 ^ bits := by omega
    simp only [Nat.add_mul, Nat.one_mul]
    omega

/-! ## Handover Success and Early Status Transfer -/

/-- A HANDOVER SUCCESS for a context that does not exist is ignored. -/
@[req "REQ-36413-8.4.8.3-001"]
def onHandoverSuccess (contexts : List Nat) (ue : Nat) : Bool := contexts.contains ue

/-- With DAPS handover the source eNB sends, per E-RAB, the COUNT of the first downlink SDU it
forwards. -/
@[req "REQ-36413-8.4.9.2-001"]
def earlyStatus (dapsErabs : List (ErabId × Count)) : List (ErabId × Count) := dapsErabs

/-- The target uses it as the COUNT of the first forwarded downlink SDU, and ignores the
message without a prepared DAPS handover for the UE. -/
@[req "REQ-36413-8.4.10.2-001" "REQ-36413-8.4.10.4-001"]
def applyEarlyStatus (prepared : Bool) (items : List (ErabId × Count)) (i : ErabId) :
    Option Count :=
  if prepared then (items.find? (·.1 == i)).map (·.2) else none

theorem early_status_ignored (items : List (ErabId × Count)) (i : ErabId) :
    applyEarlyStatus false items i = none := rfl

/-- The two lists of the eNB Early Status Transfer Transparent Container. -/
structure EarlyStatusContainer where
  earlyStatus : List (ErabId × Count) := []
  dlDiscarding : Option (List (ErabId × Count)) := none

/-- With E-RABs Subject to DL Discarding, the early status list is ignored. -/
@[req "REQ-36413-9.2.1.157-001"]
def EarlyStatusContainer.effective (c : EarlyStatusContainer) : List (ErabId × Count) :=
  if c.dlDiscarding.isSome then [] else c.earlyStatus

theorem discarding_overrides_early_status (c : EarlyStatusContainer)
    (h : c.dlDiscarding.isSome) : c.effective = [] := by
  simp [EarlyStatusContainer.effective, h]

/-- Forwarded downlink SDUs below the COUNT of the DL discarding list are discarded. -/
@[req "REQ-36413-9.2.1.157-002"
  "REQ-36413-9.2.1.157-003" "REQ-36413-9.2.1.157-004"]
def discards (bits : Nat) (discardBelow : Option Count) (c : Count) : Bool :=
  match discardBelow with
  | some d => decide (c.value bits < d.value bits)
  | none => false

theorem discards_older (bits : Nat) (c : Count) (h : c.sn < 2 ^ bits) :
    discards bits (some (nextAfter bits c)) c = true := by
  simp [discards, nextAfter_value bits c h]

end FiveGLean.TS36413
