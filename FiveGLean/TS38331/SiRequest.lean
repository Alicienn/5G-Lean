/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SystemInfo

/-!
# TS 38.331 clauses 5.2.2.3.3 to 5.2.2.3.6: requesting system information

How the UE asks for SI messages or SIB1 that are not broadcast: with dedicated
random access resources (with or without MSG1 repetition, on the normal or the
supplementary uplink), with the `RRCSystemInfoRequest` message, or with the
`DedicatedSIBRequest` message in connected state.

The criteria of TS 38.321 for selecting an uplink and for MSG1 repetition are
inputs.
-/

namespace FiveGLean.TS38331.SiRequest

open FiveGLean.Spec

/-- System information or positioning system information. -/
inductive Kind where
  | system
  | positioning
  deriving Repr, DecidableEq

/-- The uplink carrier of a random access. -/
inductive Carrier where
  | normal
  | supplementary
  deriving Repr, DecidableEq

/-- Which request configurations SIB1 contains for one kind of SI. -/
structure Config where
  sulRepetition : Bool := false
  redcapRepetition : Bool := false
  sul : Bool := false
  redcap : Bool := false
  repetition : Bool := false
  plain : Bool := false
  deriving Repr, DecidableEq

/-- The verdicts of TS 38.321. The repetition criteria are those of the
concerned configuration. -/
structure Criteria where
  selectSul : Bool := false
  selectNul : Bool := true
  sulRepetitionMet : Bool := false
  redcapRepetitionMet : Bool := false
  repetitionMet : Bool := false
  deriving Repr, DecidableEq

/-- The UE kind: (e)RedCap, and whether `initialUplinkBWP-RedCap` is
configured. -/
structure UeKind where
  redcap : Bool := false
  redcapBwp : Bool := false
  deriving Repr, DecidableEq

/-- A RedCap UE that has its own initial uplink BWP. -/
def UeKind.separateBwp (u : UeKind) : Bool := u.redcap && u.redcapBwp

/-- The way the request is made. -/
inductive Method where
  | sulRepetition
  | redcapRepetition
  | sul
  | redcap
  | repetition
  | plain
  /-- No usable random access resource: the `RRCSystemInfoRequest` message. -/
  | message
  deriving Repr, DecidableEq

/-- The first branch that applies, in the order of the specification. -/
def select (u : UeKind) (c : Config) (k : Criteria) : Method :=
  if c.sulRepetition && k.selectSul && k.sulRepetitionMet then .sulRepetition
  else if u.separateBwp && c.redcapRepetition && k.selectNul && k.redcapRepetitionMet then
    .redcapRepetition
  else if c.sul && k.selectSul then .sul
  else if u.separateBwp && c.redcap && k.selectNul then .redcap
  else if !u.separateBwp && c.repetition && k.selectNul && k.repetitionMet then .repetition
  else if !u.separateBwp && c.plain && k.selectNul then .plain
  else .message

/-- Steps of an SI request. -/
inductive Action where
  | randomAccess (carrier : Carrier) (msg1Repetition : Bool) (kind : Kind)
  /-- Acquire the requested SI messages immediately. -/
  | acquire
  | applyDefaultL1
  | applyDefaultMac
  | applyTimeAlignmentTimer
  | applyCcch
  | sendSystemInfoRequest (kind : Kind)
  | resetMac
  | releaseSrb0Rlc
  deriving Repr, DecidableEq

/-- A request on dedicated preambles; the SI is acquired once the lower layers
report the acknowledgement. -/
def raRequest (carrier : Carrier) (rep : Bool) (kind : Kind) (acked : Bool) : List Action :=
  .randomAccess carrier rep kind :: if acked then [.acquire] else []

@[req "REQ-38331-5.2.2.3.3-002" "REQ-38331-5.2.2.3.3-003" "REQ-38331-5.2.2.3.3-023"
  "REQ-38331-5.2.2.3.3-024"]
def sulRepetitionRequest (kind : Kind) (acked : Bool) : List Action :=
  raRequest .supplementary true kind acked

@[req "REQ-38331-5.2.2.3.3-004" "REQ-38331-5.2.2.3.3-005" "REQ-38331-5.2.2.3.3-025"
  "REQ-38331-5.2.2.3.3-026"]
def redcapRepetitionRequest (kind : Kind) (acked : Bool) : List Action :=
  raRequest .normal true kind acked

@[req "REQ-38331-5.2.2.3.3-006" "REQ-38331-5.2.2.3.3-007" "REQ-38331-5.2.2.3.3-027"
  "REQ-38331-5.2.2.3.3-028"]
def sulRequest (kind : Kind) (acked : Bool) : List Action :=
  raRequest .supplementary false kind acked

@[req "REQ-38331-5.2.2.3.3-008" "REQ-38331-5.2.2.3.3-009" "REQ-38331-5.2.2.3.3-029"
  "REQ-38331-5.2.2.3.3-030"]
def redcapRequest (kind : Kind) (acked : Bool) : List Action :=
  raRequest .normal false kind acked

@[req "REQ-38331-5.2.2.3.3-010" "REQ-38331-5.2.2.3.3-011" "REQ-38331-5.2.2.3.3-031"
  "REQ-38331-5.2.2.3.3-032"]
def repetitionRequest (kind : Kind) (acked : Bool) : List Action :=
  raRequest .normal true kind acked

@[req "REQ-38331-5.2.2.3.3-012" "REQ-38331-5.2.2.3.3-013" "REQ-38331-5.2.2.3.3-033"
  "REQ-38331-5.2.2.3.3-034"]
def plainRequest (kind : Kind) (acked : Bool) : List Action :=
  raRequest .normal false kind acked

/-- What is applied before an `RRCSystemInfoRequest` for SI: defaults and the
SIB1 values. -/
@[req "REQ-38331-5.2.2.3.3-014" "REQ-38331-5.2.2.3.3-015" "REQ-38331-5.2.2.3.3-016"
  "REQ-38331-5.2.2.3.3-017"]
def siDefaults : List Action :=
  [.applyDefaultL1, .applyDefaultMac, .applyTimeAlignmentTimer, .applyCcch]

/-- The same configuration for a positioning request. -/
@[req "REQ-38331-5.2.2.3.3-035" "REQ-38331-5.2.2.3.3-036" "REQ-38331-5.2.2.3.3-037"
  "REQ-38331-5.2.2.3.3-038"]
def posSiDefaults : List Action := siDefaults

@[req "REQ-38331-5.2.2.3.3-018" "REQ-38331-5.2.2.3.3-019" "REQ-38331-5.2.2.3.3-039"
  "REQ-38331-5.2.2.3.3-040"]
def messageRequest (kind : Kind) (acked : Bool) : List Action :=
  (match kind with | .system => siDefaults | .positioning => posSiDefaults)
    ++ .sendSystemInfoRequest kind :: if acked then [.acquire] else []

/-- The request procedure, only while no SDT procedure is ongoing. -/
@[req "REQ-38331-5.2.2.3.3-001" "REQ-38331-5.2.2.3.3-022"]
def request (sdtOngoing : Bool) (u : UeKind) (c : Config) (k : Criteria) (kind : Kind)
    (acked : Bool) : List Action :=
  if sdtOngoing then []
  else
    match select u c k with
    | .sulRepetition => sulRepetitionRequest kind acked
    | .redcapRepetition => redcapRepetitionRequest kind acked
    | .sul => sulRequest kind acked
    | .redcap => redcapRequest kind acked
    | .repetition => repetitionRequest kind acked
    | .plain => plainRequest kind acked
    | .message => messageRequest kind acked

/-- A cell reselection while the acknowledgement is pending. -/
@[req "REQ-38331-5.2.2.3.3-020" "REQ-38331-5.2.2.3.3-021" "REQ-38331-5.2.2.3.3-041"
  "REQ-38331-5.2.2.3.3-042"]
def reselectionWhileWaiting (m : Method) : List Action :=
  .resetMac :: if m = .message then [.releaseSrb0Rlc] else []

/-- The message is only used when no random access configuration is usable. -/
theorem message_needs_no_dedicated_resource (u : UeKind) (c : Config) (k : Criteria)
    (hs : k.selectSul = false) (hn : k.selectNul = true) (h : select u c k = .message) :
    (if u.separateBwp then c.redcap else c.plain) = false := by
  unfold select at h
  split at h <;> simp_all
  repeat' split at h
  all_goals simp_all

/-- RedCap resources are only chosen by a RedCap UE with its own initial uplink
BWP. -/
theorem redcap_resources_only_for_redcap (u : UeKind) (c : Config) (k : Criteria)
    (h : select u c k = .redcap ∨ select u c k = .redcapRepetition) : u.redcap = true := by
  have key : u.separateBwp = true := by
    cases hu : u.separateBwp
    · unfold select at h
      simp only [hu, Bool.false_and, Bool.false_eq_true, ite_false] at h
      repeat' split at h
      all_goals simp at h
    · rfl
  simp [UeKind.separateBwp] at key
  exact key.1

/-- No request leaves while SDT is ongoing. -/
theorem no_request_during_sdt (u : UeKind) (c : Config) (k : Criteria) (kind : Kind) (a : Bool) :
    request true u c k kind a = [] := rfl

/-! ## The `RRCSystemInfoRequest` contents (5.2.2.3.4) -/

/-- An SI message as `SIB1` lists it. -/
structure SiMessage where
  id : Nat
  /-- `si-BroadcastStatus` is `broadcasting`. -/
  broadcasting : Bool
  /-- Contains a block the UE needs. -/
  required : Bool
  deriving Repr, DecidableEq

/-- `requested-SI-List` (or `requestedPosSI-List`): the needed messages that are
not broadcast. -/
def requestedList (l : List SiMessage) : List Nat :=
  (l.filter fun m => m.required && !m.broadcasting).map (·.id)

/-- The `RRCSystemInfoRequest`: its list names the needed messages that are not
broadcast, and it is submitted to lower layers. -/
@[req "REQ-38331-5.2.2.3.4-002" "REQ-38331-5.2.2.3.4-003" "REQ-38331-5.2.2.3.4-004"]
def systemInfoRequest (kind : Kind) (l : List SiMessage) : Action × List Nat :=
  (.sendSystemInfoRequest kind, requestedList l)

/-- A requested message is one the UE needs and that is not broadcast. -/
theorem requested_iff (l : List SiMessage) (i : Nat) :
    i ∈ requestedList l ↔ ∃ m ∈ l, m.id = i ∧ m.required = true ∧ m.broadcasting = false := by
  simp [requestedList, and_assoc, and_comm (a := _ = i)]

/-! ## Connected mode: acquisition and `DedicatedSIBRequest` (5.2.2.3.5) -/

/-- Connected mode facts that decide how SI is requested. -/
structure ConnectedCtx where
  /-- The active BWP has `searchSpaceOtherSystemInformation`. -/
  otherSiSearchSpace : Bool
  remoteUe : Bool := false
  /-- `onDemandSIB-Request` is configured. -/
  onDemandConfigured : Bool
  t350Running : Bool := false
  deriving Repr

/-- Steps of the connected mode procedure. -/
inductive ConnAction where
  | sendDedicatedSibRequest
  | startT350
  | acquireSiMessages (ids : List Nat)
  deriving Repr, DecidableEq

/-- Send the request (submit it to lower layers) and start the prohibit timer,
if allowed. -/
@[req "REQ-38331-5.2.2.3.6-006"]
def dedicatedRequest (c : ConnectedCtx) : List ConnAction :=
  if c.onDemandConfigured && !c.t350Running then [.sendDedicatedSibRequest, .startT350] else []

/-- Without the other SI search space (or as an L2 U2N Remote UE), the needed
SI is requested by dedicated signalling. -/
@[req "REQ-38331-5.2.2.3.5-002" "REQ-38331-5.2.2.3.5-003"]
def requestWithoutSearchSpace (c : ConnectedCtx) (needed : Bool) : List ConnAction :=
  if needed then dedicatedRequest c else []

/-- A UE supporting OD-SIB1 keeps the broadcast status of its stored SIB1 as the
latest one, when SIB1 is not scheduled and `od-sib1-Config` is stored. -/
@[req "REQ-38331-5.2.2.3.5-004"]
def keepsStoredBroadcastStatus (odSib1Supported sib1Scheduled odConfigStored : Bool) : Bool :=
  odSib1Supported && !sib1Scheduled && odConfigStored

/-- With the search space, the needed SI messages (or requested posSIB
messages) that are broadcast are acquired. -/
@[req "REQ-38331-5.2.2.3.5-005" "REQ-38331-5.2.2.3.5-009"]
def acquireBroadcast (l : List SiMessage) : List ConnAction :=
  let broadcast := (l.filter fun m => m.required && m.broadcasting).map (·.id)
  if broadcast.isEmpty then [] else [.acquireSiMessages broadcast]

/-- The others are requested when the prohibit timer allows it. -/
@[req "REQ-38331-5.2.2.3.5-006" "REQ-38331-5.2.2.3.5-007" "REQ-38331-5.2.2.3.5-010"
  "REQ-38331-5.2.2.3.5-011"]
def requestNotBroadcast (c : ConnectedCtx) (l : List SiMessage) : List ConnAction :=
  if (requestedList l).isEmpty then [] else dedicatedRequest c

/-- With the search space: acquire the broadcast messages, request the others
and acquire those requested. -/
@[req "REQ-38331-5.2.2.3.5-008" "REQ-38331-5.2.2.3.5-012"]
def requestWithSearchSpace (c : ConnectedCtx) (l : List SiMessage) : List ConnAction :=
  acquireBroadcast l ++ requestNotBroadcast c l ++
    if (requestNotBroadcast c l).isEmpty then [] else [.acquireSiMessages (requestedList l)]

/-- No `DedicatedSIBRequest` leaves while T350 runs. -/
theorem no_request_while_t350 (c : ConnectedCtx) (l : List SiMessage) (h : c.t350Running = true) :
    ConnAction.sendDedicatedSibRequest ∉ requestWithSearchSpace c l := by
  have : dedicatedRequest c = [] := by simp [dedicatedRequest, h]
  have r : requestNotBroadcast c l = [] := by simp [requestNotBroadcast, this]
  unfold requestWithSearchSpace
  rw [r]
  simp [acquireBroadcast]

/-! ## The `DedicatedSIBRequest` contents (5.2.2.3.6) -/

/-- A required posSIB and what upper layers want of it. -/
structure PosWish where
  posSib : Nat
  periodic : Bool := false
  /-- Periodic delivery was requested before and is no longer needed. -/
  stopPeriodic : Bool := false
  deriving Repr, DecidableEq

/-- The fields of `DedicatedSIBRequest`. -/
structure DedicatedSibRequest where
  requestedSibs : List Nat := []
  periodicPos : List (Nat × Bool) := []
  requestedPos : List Nat := []
  deriving Repr, DecidableEq

/-- Fill the message: the SIBs asked for, and the posSIBs in the periodic list
when `onDemandPosSIB-RequestCtrlParam` allows periodic delivery. -/
@[req "REQ-38331-5.2.2.3.6-002" "REQ-38331-5.2.2.3.6-003" "REQ-38331-5.2.2.3.6-004"
  "REQ-38331-5.2.2.3.6-005"]
def dedicatedSibRequest (sibs : List Nat) (posCtrl : Bool) (pos : List PosWish) :
    DedicatedSibRequest :=
  let periodic := fun (w : PosWish) => posCtrl && (w.periodic || w.stopPeriodic)
  { requestedSibs := sibs
    periodicPos := (pos.filter periodic).map fun w => (w.posSib, w.periodic)
    requestedPos := (pos.filter fun w => !periodic w).map (·.posSib) }

/-- Without the control parameter, every posSIB goes in `requestedPosSIB-List`. -/
theorem no_periodic_without_ctrl (sibs : List Nat) (pos : List PosWish) :
    (dedicatedSibRequest sibs false pos).periodicPos = [] ∧
      (dedicatedSibRequest sibs false pos).requestedPos = pos.map (·.posSib) := by
  simp [dedicatedSibRequest, List.filter_eq_self.mpr]

/-! ## Requesting OD-SIB1 (5.2.2.3.3) -/

open Si (NsPmax UlPower selectEmission uplinkPower)

/-- One uplink of `sib1-RequestConfig` (or `sib1-RequestConfigSUL`). -/
structure OdUplink where
  /-- The UE supports one of the listed bands, and it is not downlink only. -/
  bandSupported : Bool
  pmaxList : List NsPmax
  pMax : Option Int := none
  carrierBandwidth : Nat
  /-- The bandwidth of `locationAndBandwidth`. -/
  bandwidth : Nat
  deriving Repr

/-- What the UE supports. -/
structure OdUe where
  emissions : List Nat
  /-- Supported uplink channel bandwidths. -/
  bandwidths : List Nat
  deriving Repr

/-- The UE can use an uplink when it supports a band, an emission value and a
channel bandwidth between the initial BWP and the carrier. -/
@[req "REQ-38331-5.2.2.3.3-044" "REQ-38331-5.2.2.3.3-048"]
def usable (ue : OdUe) (u : OdUplink) : Bool :=
  u.bandSupported && (selectEmission ue.emissions u.pmaxList).isSome &&
    ue.bandwidths.any fun b => decide (b ≤ u.carrierBandwidth) && decide (u.bandwidth ≤ b)

/-- Emission and power of the normal uplink. -/
@[req "REQ-38331-5.2.2.3.3-045" "REQ-38331-5.2.2.3.3-046" "REQ-38331-5.2.2.3.3-047"]
def normalUplinkPower (ue : OdUe) (u : OdUplink) : UlPower :=
  uplinkPower ue.emissions u.pmaxList u.pMax

/-- Emission and power of the supplementary uplink, if the UE can use it. -/
@[req "REQ-38331-5.2.2.3.3-049" "REQ-38331-5.2.2.3.3-050" "REQ-38331-5.2.2.3.3-051"
  "REQ-38331-5.2.2.3.3-052"]
def supplementaryPower (ue : OdUe) (sul : Option OdUplink) : Option UlPower :=
  match sul with
  | some u => if usable ue u then some (uplinkPower ue.emissions u.pmaxList u.pMax) else none
  | none => none

/-- The outcome of the preparation of an OD-SIB1 request. -/
inductive OdSetup where
  /-- The cell is barred, and `intraFreqReselection` counts as `notAllowed`. -/
  | barred
  | ready (normal : UlPower) (supplementary : Option UlPower)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.3.3-053" "REQ-38331-5.2.2.3.3-054"
  "REQ-38331-5.2.2.3.3-055"]
def odSetup (ue : OdUe) (nul : OdUplink) (sul : Option OdUplink) : OdSetup :=
  if usable ue nul then .ready (normalUplinkPower ue nul) (supplementaryPower ue sul)
  else .barred

/-- The cell is barred exactly when the normal uplink is unusable. -/
theorem odSetup_barred_iff (ue : OdUe) (nul : OdUplink) (sul : Option OdUplink) :
    odSetup ue nul sul = .barred ↔ usable ue nul = false := by
  cases h : usable ue nul <;> simp [odSetup, h]

/-- Steps of the OD-SIB1 request on random access. -/
inductive OdAction where
  | randomAccess (carrier : Carrier)
  | acquireSib1
  /-- The actions of 5.2.2.5. -/
  | unable
  | resetMac
  deriving Repr, DecidableEq

/-- What the lower layers answer. -/
inductive OdAnswer where
  | pending
  | acknowledged
  | maxAttemptsReached
  deriving Repr, DecidableEq

private def odRequest (carrier : Carrier) (a : OdAnswer) : List OdAction :=
  .randomAccess carrier ::
    match a with
    | .pending => []
    | .acknowledged => [.acquireSib1]
    | .maxAttemptsReached => [.unable]

@[req "REQ-38331-5.2.2.3.3-056" "REQ-38331-5.2.2.3.3-057" "REQ-38331-5.2.2.3.3-058"]
def odRequestNormal (k : Criteria) (a : OdAnswer) : List OdAction :=
  if k.selectNul then odRequest .normal a else []

@[req "REQ-38331-5.2.2.3.3-059" "REQ-38331-5.2.2.3.3-060" "REQ-38331-5.2.2.3.3-061"]
def odRequestSupplementary (sulConfigured : Bool) (k : Criteria) (a : OdAnswer) :
    List OdAction :=
  if sulConfigured && k.selectSul then odRequest .supplementary a else []

@[req "REQ-38331-5.2.2.3.3-062"]
def odReselectionWhileWaiting (reselected : Bool) : List OdAction :=
  if reselected then [.resetMac] else []

@[req "REQ-38331-5.2.2.3.3-063"]
def odSib1Unobtained (acquired : Bool) : List OdAction := if acquired then [] else [.unable]

/-! ## Examples -/

#guard select {} { plain := true } {} = .plain
#guard select {} { plain := true, sul := true } { selectSul := true } = .sul
#guard select { redcap := true, redcapBwp := true } { plain := true } {} = .message
#guard requestedList [⟨1, true, true⟩, ⟨2, false, true⟩, ⟨3, false, false⟩] = [2]
#guard odSetup ⟨[3], [50]⟩ ⟨true, [⟨2, none⟩, ⟨3, some 20⟩], some 23, 100, 20⟩ none
  = .ready ⟨some 3, some 20⟩ none

end FiveGLean.TS38331.SiRequest
