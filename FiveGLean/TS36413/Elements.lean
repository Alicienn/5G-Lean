/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.HandoverTarget
import FiveGLean.TS36413.Warning
import FiveGLean.TS36413.Restriction
import FiveGLean.TS36413.ErabMme
import FiveGLean.TS36413.HandoverMme
import FiveGLean.TS36413.Srvcc
import FiveGLean.RanAp.S1.Messages
import FiveGLean.ASN1.PERProofs

/-!
# Elements of procedural communication (clause 9)

Presence rules, uniqueness of E-RAB IDs, semantics of the information elements that constrain
behaviour, the IMSI coding, the RNC identity split and the message construction rules.
-/

namespace FiveGLean.TS36413

open FiveGLean.RanAp (IEDesc)

/-! ## Presence and criticality (clause 9.1.2) -/

/-- Presence of an IE in a message as the tabular format gives it: a conditional IE carries the
truth of its condition. -/
inductive Required where
  | mandatory
  | optional
  | conditional (holds : Bool)
  deriving DecidableEq, Repr

/-- Whether an IE may be in a message (`present`) given its presence rule. -/
@[req "REQ-36413-9.1.2.1-001" "REQ-36413-9.1.2.1-002"
  "REQ-36413-9.1.2.1-003" "REQ-36413-9.1.2.1-004"]
def presenceOk : Required → Bool → Bool
  | .mandatory, present => present
  | .optional, _ => true
  | .conditional c, present => present == c

theorem mandatory_included (p : Bool) (h : presenceOk .mandatory p = true) : p = true := h

theorem conditional_iff (c p : Bool) (h : presenceOk (.conditional c) p = true) : p = c := by
  simpa [presenceOk] using h

/-- Every IE of the generated S1AP message tables carries a criticality. -/
@[req "REQ-36413-9.1.2.2-001"]
def criticalityOf (ie : IEDesc) : FiveGLean.RanAp.Criticality := ie.criticality

/-! ## E-RAB ID uniqueness (clause 9.1) -/

/-- The IDs of two lists of one message are all different. -/
def UniqueIds (a b : List ErabId) : Prop := (a ++ b).Nodup

/-- The ids of a list sent by a node, without repetition. -/
@[req "REQ-36413-9.1.3.5-001" "REQ-36413-9.1.3.7-001"]
def sentIds (ids : List ErabId) : List ErabId := dedup ids

theorem sentIds_nodup (ids : List ErabId) : (sentIds ids).Nodup := nodup_dedup ids

theorem sentIds_complete (ids : List ErabId) (i : ErabId) : i ∈ sentIds ids ↔ i ∈ ids :=
  mem_dedup _ _

/-- E-RAB SETUP RESPONSE and INITIAL CONTEXT SETUP RESPONSE. -/
@[req "REQ-36413-9.1.3.2-001" "REQ-36413-9.1.4.3-001"]
theorem setup_response_unique (p : Policy) (active : List Erab) (items : List SetupItem) :
    UniqueIds (setup p active items).setup ((setup p active items).failed.map (·.1)) :=
  setup_lists_nodup p active items

/-- E-RAB MODIFY RESPONSE. -/
@[req "REQ-36413-9.1.3.4-001"]
theorem modify_response_unique (p : Policy) (table : List Erab) (items : List ModifyItem) :
    UniqueIds (modifyResult p table items).1 ((modifyResult p table items).2.map (·.1)) := by
  have key : ∀ (f : ErabId → Except Cause Erab) (l : List ErabId), l.Nodup →
      (l.filter (fun i => (f i).toOption.isSome) ++
        (l.filterMap fun i => match f i with
          | .error c => some (i, c)
          | .ok _ => none).map (·.1)).Nodup := by
    intro f l hl
    have he : (l.filterMap fun i => match f i with
          | .error c => some (i, c)
          | .ok _ => none).map (·.1) = l.filter fun i => !(f i).toOption.isSome := by
      clear hl
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.filterMap_cons, List.filter_cons]
        cases f a <;> simp [Except.toOption, ih]
    rw [he, List.nodup_append]
    refine ⟨hl.filter _, hl.filter _, fun a ha b hb hab => ?_⟩
    subst hab
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hb).2
    simp [h1] at h2
  exact key _ _ (nodup_dedup _)

/-- E-RAB RELEASE RESPONSE. -/
@[req "REQ-36413-9.1.3.6-001"]
theorem release_response_unique (table : List Erab) (ids : List ErabId) :
    UniqueIds (release table ids).released ((release table ids).failed.map (·.1)) :=
  (release_reports_once table ids).1

/-- E-RAB MODIFICATION CONFIRM: the modified and to-be-released lists have no duplicates. -/
@[req "REQ-36413-9.1.3.9-001" "REQ-36413-9.1.3.9-002"]
theorem modification_confirm_unique {context core verify m c}
    (h : confirmModification context core verify m = some c) :
    c.modified.Nodup ∧ c.toBeReleased.Nodup := confirm_modified_nodup h

/-- PATH SWITCH REQUEST ACKNOWLEDGE: the switched and released lists share nothing and have no
duplicates, because duplicated requests fail. -/
@[req "REQ-36413-9.1.5.9-001"]
theorem path_switch_unique {c ok r s t} (h : pathSwitch c ok r = .acknowledge s t) :
    UniqueIds s t := by
  unfold pathSwitch at h
  split at h
  · simp at h
  · rename_i hn
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [PathSwitchAnswer.acknowledge.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hd : r.toSwitch.Nodup := by simpa using hn
        rw [UniqueIds, List.nodup_append]
        refine ⟨hd.filter _, hd.filter _, fun a ha b hb hab => ?_⟩
        subst hab
        have h1 := (List.mem_filter.mp ha).2
        have h2 := (List.mem_filter.mp hb).2
        simp [h1] at h2

/-! ## Conditional IEs (clauses 9.1.4 and 9.1.5) -/

/-- The `Additional CS Fallback Indicator` is present exactly when the CS Fallback Indicator is
"CS Fallback High Priority". -/
@[req "REQ-36413-9.1.4.1-001" "REQ-36413-9.1.4.8-001"]
def additionalCsfbPresence (csfbHighPriority : Bool) : Required := .conditional csfbHighPriority

/-- MS Classmark 2 and 3 are present for an SRVCC handover to GERAN. -/
@[req "REQ-36413-9.1.5.1-001"]
def msClassmarkPresence (toGeran srvccIndication : Bool) : Required :=
  .conditional (toGeran && srvccIndication)

/-- The NAS Security Parameters: to the UE when leaving E-UTRAN to UTRAN or GERAN (HANDOVER
COMMAND), and towards E-UTRAN when coming from them (HANDOVER REQUEST). The eNB uses them as
TS 33.401 specifies. -/
@[req "REQ-36413-9.1.5.2-001" "REQ-36413-9.1.5.2-002"
  "REQ-36413-9.1.5.4-001" "REQ-36413-9.1.5.4-002"]
def nasSecurityPresence (leavingToCircuitRat comingFromCircuitRat inCommand : Bool) : Required :=
  .conditional (if inCommand then leavingToCircuitRat else comingFromCircuitRat)

/-! ## TAI in non-terrestrial networks -/

/-- With the LTE NTN TAI Information present, the TAI IE (the single broadcast TAC) is ignored.
The rule applies to CP RELOCATION INDICATION, HANDOVER NOTIFY, PATH SWITCH REQUEST, INITIAL UE
MESSAGE, UPLINK NAS TRANSPORT, LOCATION REPORT and User Location Information. -/
@[req "REQ-36413-9.1.4.23-001" "REQ-36413-9.1.5.7-001"
  "REQ-36413-9.1.5.8-001" "REQ-36413-9.1.7.1-001"]
def effectiveTai {α : Type} (tai : α) (ntn : Option α) : α := ntn.getD tai

@[req "REQ-36413-9.1.7.3-001" "REQ-36413-9.1.12.3-001" "REQ-36413-9.2.1.93-001"]
theorem ntn_tai_wins {α : Type} (a b : α) : effectiveTai a (some b) = b := rfl

/-! ## General rules (clauses 9.2.0 and 9.2.1) -/

/-- When the tabular format and the ASN.1 disagree, the ASN.1 wins, except for the conditions of
conditional IEs. -/
@[req "REQ-36413-9.2.0-001" "REQ-36413-9.3.0-011"]
def resolveContradiction {α : Type} (isPresenceCondition : Bool) (tabular asn1 : α) : α :=
  if isPresenceCondition then tabular else asn1

/-- An E-RAB keeps its ID when it is moved by an S1 handover: the target admits only E-RABs
with a requested ID. -/
@[req "REQ-36413-9.2.1.2-001"]
theorem erab_id_unchanged {n r a} (h : handleHandover n r = .acknowledge a) :
    ∀ i ∈ a.admitted, ∃ e ∈ r.erabs, e.id = i := by
  intro i hi
  obtain ⟨h1, _⟩ := acknowledge_fields h
  rw [h1] at hi
  have := (setup_reports_all n.policy [] (admissible n r) i).mpr (Or.inl hi)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact ⟨e, (List.mem_filter.mp he).1, rfl⟩

/-- Interfaces To Trace is a bitmap: "1" should be traced, "0" should not. -/
@[req "REQ-36413-9.2.1.4-001" "REQ-36413-9.2.1.4-002"]
def traced (bitmap : List Bool) : List Nat :=
  (List.range bitmap.length).filter fun i => bitmap.getD i false

theorem traced_iff (b : List Bool) (i : Nat) :
    i ∈ traced b ↔ i < b.length ∧ b.getD i false = true := by
  simp [traced, List.mem_filter]

/-! ## RNC identity (clauses 9.2.1.6, 9.2.1.14 and 9.2.3.25) -/

/-- The RNC-ID field and the Extended RNC-ID of a Target ID or a RIM Routing Address. -/
structure RncIdentity where
  rncId : Nat
  extended : Option Nat := none
  deriving DecidableEq, Repr

/-- Values above 4095 use the Extended RNC-ID. -/
@[req "REQ-36413-9.2.1.6-003" "REQ-36413-9.2.1.14-001" "REQ-36413-9.2.3.25-002"]
def encodeRncId (id : Nat) : RncIdentity :=
  if id > 4095 then { rncId := id % 4096, extended := some id } else { rncId := id }

/-- With the Extended RNC-ID present, the RNC-ID is ignored. -/
@[req "REQ-36413-9.2.1.6-002" "REQ-36413-9.2.3.25-001"]
def RncIdentity.value (r : RncIdentity) : Nat := r.extended.getD r.rncId

theorem rncId_round_trip (id : Nat) : (encodeRncId id).value = id := by
  unfold encodeRncId RncIdentity.value
  split <;> rfl

theorem extended_iff_large (id : Nat) : (encodeRncId id).extended.isSome = true ↔ 4095 < id := by
  unfold encodeRncId
  split <;> simp <;> omega

theorem rncId_field_in_range (id : Nat) : (encodeRncId id).rncId ≤ 4095 := by
  unfold encodeRncId
  split <;> simp <;> omega

/-- The Target ID is a global eNB ID, an RNC ID or a GERAN cell global identity according to the
target system. -/
@[req "REQ-36413-9.2.1.6-001"]
theorem targetId_form (ident rac : Nat) (ps : Bool) :
    (∃ e, targetId .eutran ident rac ps = .enb e) ∧
      (∃ r c, targetId .utran ident rac ps = .rnc r c) ∧
      (∀ d, ∃ c a, targetId (.geran d) ident rac ps = .cgi c a) :=
  ⟨⟨_, rfl⟩, ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩

/-! ## QoS and aggregate bit rates (clauses 9.2.1.15 to 9.2.1.20 and 9.2.1.60) -/

/-- The GBR QoS Information applies to GBR bearers only. -/
@[req "REQ-36413-9.2.1.15-001"]
def gbrInfoUsed (p : Policy) (q : ErabQos) : Option GbrInfo :=
  if p.gbrQci q.qci then q.gbrInfo else none

theorem non_gbr_ignores_info (p : Policy) (q : ErabQos) (h : p.gbrQci q.qci = false) :
    gbrInfoUsed p q = none := by simp [gbrInfoUsed, h]

/-- A bit rate with its extended form: the extended one replaces the plain one. -/
structure BitRate where
  base : Nat
  extended : Option Nat := none
  deriving DecidableEq, Repr

/-- The effective maximum and guaranteed bit rates, downlink and uplink. -/
@[req "REQ-36413-9.2.1.18-001" "REQ-36413-9.2.1.18-002"
  "REQ-36413-9.2.1.18-003" "REQ-36413-9.2.1.18-004"]
def BitRate.value (b : BitRate) : Nat := b.extended.getD b.base

theorem extended_bit_rate_wins (b : BitRate) (e : Nat) (h : b.extended = some e) :
    b.value = e := by simp [BitRate.value, h]

/-- UE Aggregate Maximum Bit Rate: the extended values replace the plain ones, and a zero in
both directions is a logical error. -/
@[req "REQ-36413-9.2.1.20-001" "REQ-36413-9.2.1.20-002" "REQ-36413-9.2.1.20-003"]
def ueAmbr (dl ul : BitRate) : Except Unit (Nat × Nat) :=
  if dl.value = 0 ∧ ul.value = 0 then .error () else .ok (dl.value, ul.value)

theorem ueAmbr_zero_error (dl ul : BitRate) (h : dl.value = 0) (h' : ul.value = 0) :
    ueAmbr dl ul = .error () := by simp [ueAmbr, h, h']

/-- The sidelink aggregate maximum bit rate, E-UTRA or NR: zero is a logical error. -/
@[req "REQ-36413-9.2.1.122-001" "REQ-36413-9.2.1.149-001"]
def sidelinkAmbr (value : Nat) : Except Unit Nat := if value = 0 then .error () else .ok value

theorem sidelinkAmbr_ok (v r : Nat) (h : sidelinkAmbr v = .ok r) : r = v ∧ 0 < v := by
  unfold sidelinkAmbr at h
  split at h
  · simp at h
  · rename_i hv
    simp only [Except.ok.injEq] at h
    exact ⟨h.symm, Nat.pos_of_ne_zero hv⟩

/-- Pre-emption capability and vulnerability, as the allocation and retention priority defines:
a bearer is pre-empted only by one that may pre-empt and only if it may be pre-empted. -/
@[req "REQ-36413-9.2.1.60-003" "REQ-36413-9.2.1.60-004" "REQ-36413-9.2.1.60-005"]
theorem preemption_needs_both (newArp victim : FiveGLean.TS23401.Arp)
    (h : FiveGLean.TS23401.mayPreempt newArp victim = true) :
    newArp.preemptCap = true ∧ victim.preemptVuln = true := by
  simp only [FiveGLean.TS23401.mayPreempt, Bool.and_eq_true] at h
  exact h.1

/-! ## Other information elements -/

/-- The Criticality Diagnostics IE never reports the value "ignore". -/
@[req "REQ-36413-9.2.1.21-001"]
def diagnosedCriticality (c : FiveGLean.RanAp.Criticality) :
    Option FiveGLean.RanAp.Criticality :=
  if c = .ignore then none else some c

theorem never_reports_ignore (c d : FiveGLean.RanAp.Criticality)
    (h : diagnosedCriticality c = some d) : d ≠ .ignore := by
  unfold diagnosedCriticality at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    exact h ▸ hc

/-- A received Handover Restriction List overwrites the previous one. -/
@[req "REQ-36413-9.2.1.22-001"]
theorem restriction_list_overwrites (stored : Option Restrictions) (r : Restrictions) :
    storeRestrictions stored (some r) = some r := received_overwrites stored r

/-- Cell specific information of the Last Visited (PS)Cell Information is opaque. -/
@[req "REQ-36413-9.2.1.43-001" "REQ-36413-9.2.1.161-001"]
structure VisitedCell where
  cell : Nat
  cellSpecific : List Nat := []
  deriving DecidableEq, Repr

/-- The eNB identifies a warning message by its Message Identifier (with its Serial Number). -/
@[req "REQ-36413-9.2.1.44-001"]
theorem kill_identifies_by_id (all : List CellId) (m n : Nat) (s : List Broadcast)
    (b : Broadcast) (h : b.messageId ≠ m) (hb : b ∈ s) :
    b ∈ (kill all { messageId := m, serial := n } s).1 := by
  refine List.mem_filter.mpr ⟨hb, ?_⟩
  simp [stops, h]

/-- An Emergency Area ID may stand for several cells. -/
@[req "REQ-36413-9.2.1.47-001"]
def emergencyArea (areas : List (Nat × CellId)) (area : Nat) : List CellId :=
  (areas.filter (·.1 == area)).map (·.2)

/-- Indications of the source or serving eNB to the MME: an E-RAB may be handed over by SRVCC,
the MME may release the UE resources at the gateway, and the MME should buffer a secondary RAT
data usage report sent because of a handover. -/
structure EnbIndications where
  srvccHo : Bool := false
  gwContextRelease : Bool := false
  handoverFlag : Bool := false
  deriving DecidableEq, Repr

/-- What the MME does with those indications. -/
structure IndicationEffect where
  srvccCandidate : Bool
  releaseGatewayResources : Bool
  bufferUsageReport : Bool
  deriving DecidableEq, Repr

@[req "REQ-36413-9.2.1.59-001" "REQ-36413-9.2.1.84-001" "REQ-36413-9.2.1.125-001"]
def mmeIndications (i : EnbIndications) : IndicationEffect :=
  { srvccCandidate := i.srvccHo, releaseGatewayResources := i.gwContextRelease,
    bufferUsageReport := i.handoverFlag }

/-- A release for redirection towards 1xRTT has the same cause whether the radio interface message
carries redirection information or not: it might, but need not. -/
@[req "REQ-36413-9.2.1.3-001"]
def redirectionReleaseCause (_redirectionInformation : Option Nat) : Cause :=
  .redirectionTowards1xRtt

/-- The Paging Attempt Count (1 to 16) as TS 36.300 sets it: the attempts made so far plus this
one. -/
@[req "REQ-36413-9.2.1.110-001"]
def pagingAttemptCount (previousAttempts : Nat) : Nat := min 16 (previousAttempts + 1)

theorem pagingAttemptCount_range (n : Nat) :
    1 ≤ pagingAttemptCount n ∧ pagingAttemptCount n ≤ 16 := by
  unfold pagingAttemptCount
  omega

/-! ## MDT configuration (clauses 9.2.1.81 and 9.2.1.101) -/

/-- The `Measurements to Activate` bitmap: bit 0 is M1, bit 2 M3, bit 3 M4, bit 4 M5, bit 5 the
logged M1, bit 6 M6, bit 7 M7. -/
abbrev Measurements := List Bool

def Measurements.has (m : Measurements) (i : Nat) : Bool := m.getD i false

/-- The `M1 Reporting Trigger`. -/
inductive M1Trigger where
  | periodic
  | a2
  | a2Periodic
  deriving DecidableEq, Repr

/-- The M1 Reporting Trigger is ignored unless M1 is activated; the first bit of the location
information is ignored unless M1 or the logged M1 is. -/
@[req "REQ-36413-9.2.1.81-001" "REQ-36413-9.2.1.81-002"]
def usedFields (m : Measurements) (trigger : M1Trigger) (gnssBit : Bool) :
    Option M1Trigger × Bool :=
  (if m.has 0 then some trigger else none, gnssBit && (m.has 0 || m.has 5))

theorem trigger_ignored (m : Measurements) (t : M1Trigger) (g : Bool) (h : m.has 0 = false) :
    (usedFields m t g).1 = none := by simp [usedFields, h]

/-- The A2 threshold and periodic reporting configurations are conditional on the trigger. -/
@[req "REQ-36413-9.2.1.81-003" "REQ-36413-9.2.1.81-004"]
def m1Presence (m : Measurements) (t : M1Trigger) : Required × Required :=
  (.conditional (m.has 0 && (t == .a2 || t == .a2Periodic)),
    .conditional (t == .periodic || t == .a2Periodic))

/-- The M3, M4, M5, M6 and M7 configurations are present when the corresponding bit is set. -/
@[req "REQ-36413-9.2.1.81-005" "REQ-36413-9.2.1.81-006"
  "REQ-36413-9.2.1.81-007" "REQ-36413-9.2.1.81-008"]
def mConfigPresence (m : Measurements) : List Required :=
  [2, 3, 4, 6].map fun i => .conditional (m.has i)

@[req "REQ-36413-9.2.1.81-009"]
def m7Presence (m : Measurements) : Required := .conditional (m.has 7)

/-- The delay threshold of M6 is present when uplink links are logged. -/
@[req "REQ-36413-9.2.1.101-001"]
def m6DelayPresence (uplinkLogged : Bool) : Required := .conditional uplinkLogged

/-! ## Subscription based UE differentiation (clause 9.2.1.140) -/

structure Schedule where
  /-- Monday first; `none` when Day-Of-Week is absent. -/
  days : Option (List Bool) := none
  start : Option Nat := none
  stop : Option Nat := none
  deriving DecidableEq, Repr

/-- The schedule with its defaults: every day, from the start of the day. -/
@[req "REQ-36413-9.2.1.140-001" "REQ-36413-9.2.1.140-002"]
def Schedule.effective (s : Schedule) : List Bool × Nat × Nat :=
  (s.days.getD (List.replicate 7 true), s.start.getD 0, s.stop.getD 86399)

theorem default_schedule :
    ({} : Schedule).effective = (List.replicate 7 true, 0, 86399) := rfl

/-- The end time should be later than the start time. -/
@[req "REQ-36413-9.2.1.140-003"]
def Schedule.wellFormed (s : Schedule) : Bool := decide (s.effective.2.1 < s.effective.2.2)

/-! ## Inter-system measurement, addresses, forwarding (clauses 9.2.1.151 to 9.2.3.15) -/

/-- The inter-system measurement configuration: for each target the frequency band of the SSB and
the SSB frequencies (ARFCN) the UE may be asked to measure. -/
@[req "REQ-36413-9.2.1.151-001" "REQ-36413-9.2.1.151-002"]
structure NrSsbConfig where
  band : Nat
  ssbFrequencies : List Nat
  deriving DecidableEq, Repr

/-- The Transport Layer Address is passed to the transport layer without interpretation. -/
@[req "REQ-36413-9.2.2.1-001"]
def toTransportLayer (address : List Bool) : List Bool := address

/-- The source eNB determines whether a direct forwarding path exists; for an inter-system
handover to NG-RAN, the path between source SN and target NG-RAN node is determined by the
target. -/
@[req "REQ-36413-9.2.3.15-001" "REQ-36413-9.2.3.15-002"]
def forwardingDetermination (toNgRan secondaryNode : Bool) (atSource atTarget : Bool) : Bool :=
  if toNgRan && secondaryNode then atTarget else atSource

/-! ## IMSI coding (clause 9.2.3.11) -/

/-- Two digits per octet, the first in bits 4 to 1; an odd number of digits ends with the filler
`1111` in bits 8 to 5. -/
@[req "REQ-36413-9.2.3.11-002" "REQ-36413-9.2.3.11-003"]
def encodeImsi : List (Fin 10) → List Nat
  | [] => []
  | [d] => [d.val + 16 * 15]
  | a :: b :: t => (a.val + 16 * b.val) :: encodeImsi t

def decodeImsi : List Nat → Option (List (Fin 10))
  | [] => some []
  | o :: t =>
    if h : o % 16 < 10 then
      if h' : o / 16 < 10 then (decodeImsi t).map fun l => ⟨o % 16, h⟩ :: ⟨o / 16, h'⟩ :: l
      else if o / 16 = 15 ∧ t = [] then some [⟨o % 16, h⟩] else none
    else none

theorem imsi_round_trip : ∀ ds, decodeImsi (encodeImsi ds) = some ds
  | [] => rfl
  | [d] => by
    have h1 : (d.val + 16 * 15) % 16 = d.val := by omega
    have h2 : (d.val + 16 * 15) / 16 = 15 := by omega
    simp [encodeImsi, decodeImsi, h1, h2, d.isLt]
  | a :: b :: t => by
    have h1 : (a.val + 16 * b.val) % 16 = a.val := by omega
    have h2 : (a.val + 16 * b.val) / 16 = b.val := by omega
    simp [encodeImsi, decodeImsi, h1, h2, a.isLt, b.isLt, imsi_round_trip t]

theorem encodeImsi_length : ∀ ds, (encodeImsi ds).length = (ds.length + 1) / 2
  | [] => rfl
  | [_] => by simp [encodeImsi]
  | _ :: _ :: t => by
    simp only [encodeImsi, List.length_cons, encodeImsi_length t]
    omega

/-- An IMSI has 6 to 15 digits, which the octet string of size 3 to 8 holds. -/
@[req "REQ-36413-9.2.3.11-001"]
theorem imsi_octets_in_range (ds : List (Fin 10)) (h : 6 ≤ ds.length) (h' : ds.length ≤ 15) :
    3 ≤ (encodeImsi ds).length ∧ (encodeImsi ds).length ≤ 8 := by
  rw [encodeImsi_length]
  omega

/-! ## SON information and muting (clauses 9.2.3.26 and 9.2.3.41) -/

/-- The request carried in a SON Information Request. -/
inductive SonRequest where
  | x2TnlConfiguration
  | activateMuting
  | deactivateMuting
  | other
  deriving DecidableEq, Repr

/-- The X2 TNL information, and the muting information, are present for the corresponding
request. -/
@[req "REQ-36413-9.2.3.26-001" "REQ-36413-9.2.3.26-002" "REQ-36413-9.2.3.26-004"]
def sonConditional (request : Option SonRequest) : Required × Required :=
  (.conditional (request == some .x2TnlConfiguration),
    .conditional (request == some .activateMuting))

/-- The MME may ignore the SON Configuration Transfer IE when the EN-DC container names its
target (Target eNB-ID, Associated TAI or Broadcast 5GS TAI). -/
@[req "REQ-36413-9.2.3.26-003"]
def mayIgnoreSonContainer (endcTargetEnb endcTai endcBroadcastTai : Bool) : Bool :=
  endcTargetEnb || endcTai || endcBroadcastTai

/-- Without a muting pattern offset, the requested offset may be considered accepted. -/
@[req "REQ-36413-9.2.3.41-001"]
def mutingOffset (answered : Option Nat) (requested : Nat) : Nat := answered.getD requested

/-! ## Message construction and transfer syntax (clauses 9.3 and 9.4) -/

/-- The IE names of a received message respect the object set: the order of the set, mandatory
IEs exactly once, others at most once, and nothing outside the set. -/
@[req "REQ-36413-9.3.0-001" "REQ-36413-9.3.0-002" "REQ-36413-9.3.0-003" "REQ-36413-9.3.0-004"]
def conformsToObjectSet : List IEDesc → List String → Bool
  | [], [] => true
  | [], _ :: _ => false
  | d :: ds, [] => decide (d.presence ≠ .mandatory) && conformsToObjectSet ds []
  | d :: ds, r :: rs =>
    if r = d.name then conformsToObjectSet ds rs
    else decide (d.presence ≠ .mandatory) && conformsToObjectSet ds (r :: rs)

/-- A conforming message contains only IEs of the object set, in its order, each at most as
often as the set lists it. -/
@[req "REQ-36413-9.3.0-005"]
theorem conforms_sublist : ∀ (spec : List IEDesc) (recv : List String),
    conformsToObjectSet spec recv = true → recv.Sublist (spec.map (·.name))
  | [], [], _ => List.Sublist.slnil
  | [], _ :: _, h => by simp [conformsToObjectSet] at h
  | d :: ds, [], _ => List.nil_sublist _
  | d :: ds, r :: rs, h => by
    unfold conformsToObjectSet at h
    split at h
    · rename_i hr
      subst hr
      exact (conforms_sublist ds rs h).cons_cons _
    · simp only [Bool.and_eq_true] at h
      exact (conforms_sublist ds (r :: rs) h.2).cons _

/-- A message violating the construction rules is an abstract syntax error, handled as clause
10.3.6 defines. -/
@[req "REQ-36413-9.3.0-010"]
def constructionError (spec : List IEDesc) (recv : List String) : Option Cause :=
  if conformsToObjectSet spec recv then none
  else some .abstractSyntaxErrorFalselyConstructedMessage

/-- An IE container list: all its elements are of one kind, and the list is an IE of its own. -/
@[req "REQ-36413-9.3.0-006" "REQ-36413-9.3.0-007" "REQ-36413-9.3.0-008" "REQ-36413-9.3.0-009"]
structure ContainerList (α : Type) where
  elementId : String
  elements : List α
  deriving Repr

/-- The private message mechanism may serve vendor research; it shall not carry basic
functionality, which has to be standardised. -/
@[req "REQ-36413-9.3.1-001" "REQ-36413-9.3.1-002" "REQ-36413-9.3.1-003" "REQ-36413-9.3.1-004"]
def privateMessageAllowed (basicFunctionality research : Bool) : Bool :=
  !basicFunctionality && research

/-- S1AP values are encoded with ALIGNED PER, and decoding gives the value back. -/
@[req "REQ-36413-9.4-001"]
theorem s1ap_aligned_per (env : FiveGLean.ASN1.Env) (fuel : Nat) (t : FiveGLean.ASN1.Ty)
    (v : FiveGLean.ASN1.Val) (os : List UInt8)
    (h : FiveGLean.ASN1.PER.encodeBytes env true fuel t v = some os) :
    FiveGLean.ASN1.PER.decodeBytes env true fuel t os = some v :=
  FiveGLean.ASN1.PER.roundTrip_bytes env true fuel t v os h

end FiveGLean.TS36413
