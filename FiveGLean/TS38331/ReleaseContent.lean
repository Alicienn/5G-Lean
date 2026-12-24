/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.8.3: actions on reception of RRCRelease

The actions come in the order of the clause: timers, the unprotected case,
redirection and priorities, idle measurements, then either suspension to
RRC_INACTIVE or release to RRC_IDLE. The 60 ms delay is handled elsewhere.
-/

namespace FiveGLean.TS38331.ReleaseContent

open FiveGLean.Spec

inductive Act where
  | stop (timer : String)
  | start (timer : String)
  /-- Start a timer with the value that the message gives. -/
  | startFor (timer : String) (value : Nat)
  | store (what : String)
  | release (what : String)
  | remove (what : String)
  | apply (what : String)
  | indicate (what : String)
  | suspend (what : String)
  | reestablish (what : String)
  | goIdle (cause : String)
  | enterInactive (relaySelection : Bool)
  deriving Repr, DecidableEq

def when_ (c : Bool) (l : List Act) : List Act := if c then l else []

/-! ## Timers -/

structure Timers where
  t316 : Bool := false
  fastMcgReporting : Bool := false
  hasPScellGlobalId : Bool := false
  /-- The other timers that are running. -/
  t380 : Bool := false
  t320 : Bool := false
  t350 : Bool := false
  t346g : Bool := false
  t348 : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.8.3-003" "REQ-38331-5.3.8.3-004"]
def inactivityTimers (t : Timers) : List Act :=
  when_ t.t380 [.stop "T380"] ++ when_ t.t320 [.stop "T320"]

/-- A running T316 is stopped; its elapsed time and the PSCell are recorded for
the fast recovery report, or the report is cleared. -/
@[req "REQ-38331-5.3.8.3-005" "REQ-38331-5.3.8.3-006" "REQ-38331-5.3.8.3-007"
  "REQ-38331-5.3.8.3-008"]
def fastRecovery (t : Timers) : List Act :=
  when_ t.t316 (.stop "T316" ::
    (if t.fastMcgReporting then
      [.store "elapsedTimeT316",
        .store (if t.hasPScellGlobalId then "pSCellId: global identity"
          else "pSCellId: physical identity and frequency")]
    else [.remove "VarRLF-Report"]))

@[req "REQ-38331-5.3.8.3-009" "REQ-38331-5.3.8.3-010" "REQ-38331-5.3.8.3-011"]
def otherTimers (t : Timers) : List Act :=
  when_ t.t350 [.stop "T350"] ++ when_ t.t346g [.stop "T346g"] ++ when_ t.t348 [.stop "T348"]

/-! ## Without AS security -/

/-- An unprotected release is honoured only for `waitTime`: the UE goes to
idle with cause `other`. -/
def unprotected : List Act := [.goIdle "other"]

/-! ## Redirection and priorities -/

structure Redirect where
  toEutra : Bool := false
  cnType : Option String := none
  voiceFallback : Bool := false
  priorities : Bool := false
  t320 : Option Nat := none
  /-- `deprioritisationTimer` of `deprioritisationReq`. -/
  deprioritisation : Option Nat := none
  supportsDeprioritisation : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.8.3-014" "REQ-38331-5.3.8.3-015"]
def redirection (r : Redirect) : List Act :=
  when_ r.toEutra
    (when_ r.cnType.isSome [.indicate "available CN types and cnType"]
      ++ when_ r.voiceFallback [.indicate "release for EPS fallback"])

/-- Dedicated priorities are stored, else the broadcast ones apply. -/
@[req "REQ-38331-5.3.8.3-016" "REQ-38331-5.3.8.3-017" "REQ-38331-5.3.8.3-018"]
def priorities (r : Redirect) : List Act :=
  if r.priorities then
    .store "cellReselectionPriorities" ::
      (r.t320.map fun v => Act.startFor "T320" v).toList
  else [.apply "broadcast reselection priorities"]

@[req "REQ-38331-5.3.8.3-019" "REQ-38331-5.3.8.3-020"]
def deprioritise (r : Redirect) : List Act :=
  when_ r.supportsDeprioritisation
    (match r.deprioritisation with
      | some v => [.startFor "T325" v, .store "deprioritisationReq"]
      | none => [])

/-! ## Idle measurement configuration -/

structure IdleConfig where
  t331Running : Bool := false
  setup : Bool := false
  measIdleDuration : Nat := 0
  /-- The optional fields present, by name. -/
  fields : List String := []
  deriving Repr, DecidableEq

def idleFields : List String :=
  ["measIdleCarrierListNR", "measIdleCarrierListEUTRA", "validityAreaList",
    "measReselectionCarrierListNR", "measReselectionValidityDuration", "measIdleValidityDuration"]

@[req "REQ-38331-5.3.8.3-021" "REQ-38331-5.3.8.3-022" "REQ-38331-5.3.8.3-023"
  "REQ-38331-5.3.8.3-024"]
def idleMeasurements (c : IdleConfig) : List Act :=
  when_ c.t331Running [.stop "T331", .apply "5.7.8.3"]
    ++ when_ c.setup ([.store "measIdleDuration", .startFor "T331" c.measIdleDuration]
      ++ (idleFields.filter c.fields.contains).map .store)

@[req "REQ-38331-5.3.8.3-025" "REQ-38331-5.3.8.3-026" "REQ-38331-5.3.8.3-027"
  "REQ-38331-5.3.8.3-028"]
theorem present_field_stored (c : IdleConfig) (f : String) (h : c.setup = true)
    (k : f ∈ idleFields) (p : f ∈ c.fields) : .store f ∈ idleMeasurements c := by
  unfold idleMeasurements when_
  simp [h, k, p]

@[req "REQ-38331-5.3.8.3-029" "REQ-38331-5.3.8.3-030"]
theorem validity_durations_stored (c : IdleConfig) (h : c.setup = true)
    (p : "measReselectionValidityDuration" ∈ c.fields)
    (q : "measIdleValidityDuration" ∈ c.fields) :
    .store "measReselectionValidityDuration" ∈ idleMeasurements c ∧
      .store "measIdleValidityDuration" ∈ idleMeasurements c :=
  ⟨present_field_stored c _ h (by decide) p, present_field_stored c _ h (by decide) q⟩

theorem nothing_stored_without_setup (c : IdleConfig) (f : String) (h : c.setup = false) :
    .store f ∉ idleMeasurements c := by
  unfold idleMeasurements when_
  cases c.t331Running <;> simp [h]

/-! ## Suspension -/

inductive SetupRelease where
  | absent
  | setup
  | release
  deriving Repr, DecidableEq

/-- An RLC bearer as the re-establishment for small data sees it. -/
structure RlcRef where
  id : Nat
  /-- It belongs to a broadcast or multicast MRB. -/
  mrb : Bool := false
  suspended : Bool := false
  deriving Repr, DecidableEq

structure Suspend where
  sdtDrbs : List Nat := []
  sdtSrb2 : Bool := false
  sdtConfigured : Bool := false
  rlcBearers : List RlcRef := []
  cgSdt : Bool := false
  srsPosInactive : Bool := false
  srsPosTxHopping : Bool := false
  srsValidityNonPreconfig : SetupRelease := .absent
  srsValidityPreconfig : SetupRelease := .absent
  deriving Repr, DecidableEq

/-- What the UE holds that a suspension releases or keeps. -/
structure Held where
  defaultMacGroup : Bool := false
  condReconfig : Bool := false
  securityCellSetId : Bool := false
  csiLogConfig : Bool := false
  loggedDataAssistance : Bool := false
  /-- Application layer report containers not confirmed as transmitted. -/
  reportContainers : List Nat := []
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.8.3-031" "REQ-38331-5.3.8.3-032"]
def macAndConfig (h : Held) : List Act :=
  .apply "MAC reset" :: when_ h.defaultMacGroup [.release "default MAC cell group"]
    ++ [.apply "suspendConfig except nextHopChainingCount"]

@[req "REQ-38331-5.3.8.3-033" "REQ-38331-5.3.8.3-034" "REQ-38331-5.3.8.3-035"
  "REQ-38331-5.3.8.3-036"]
def smallData (s : Suspend) : List Act :=
  when_ s.sdtConfigured
    (s.sdtDrbs.map (fun d => .apply s!"SDT on DRB {d}")
      ++ when_ s.sdtSrb2 [.apply "SDT on SRB2"]
      ++ (s.rlcBearers.filter fun b => !b.mrb && !b.suspended).map
        (fun b => .reestablish s!"RLC bearer {b.id}")
      ++ .apply "PDCP SDU discard on SRB1"
        :: when_ s.sdtSrb2 [.apply "PDCP SDU discard on SRB2"])

@[req "REQ-38331-5.3.8.3-037" "REQ-38331-5.3.8.3-038" "REQ-38331-5.3.8.3-039"
  "REQ-38331-5.3.8.3-040"]
def resources (s : Suspend) : List Act :=
  when_ (s.sdtConfigured && s.cgSdt)
      [.apply "CG-SDT resources", .start "cg-SDT-TimeAlignmentTimer"]
    ++ when_ (s.srsPosInactive || s.srsPosTxHopping)
      [.apply "inactive positioning SRS", .start "inactivePosSRS-TimeAlignmentTimer"]
    ++ (match s.srsValidityNonPreconfig with
      | .setup => [.apply "validity area SRS", .start "inactivePosSRS-ValidityAreaTAT"]
      | .release => [.release "validity area SRS"]
      | .absent => [])

@[req "REQ-38331-5.3.8.3-041" "REQ-38331-5.3.8.3-042"]
def preconfiguredAreas (s : Suspend) : List Act :=
  match s.srsValidityPreconfig with
  | .setup => [.store "preconfigured SRS validity areas", .apply "5.7.20"]
  | .release => [.remove "preconfigured SRS validity areas"]
  | .absent => []

@[req "REQ-38331-5.3.8.3-043" "REQ-38331-5.3.8.3-044" "REQ-38331-5.3.8.3-045"]
def mobilityCleanup (h : Held) : List Act :=
  .apply "LTM configuration release (5.3.5.18.7)" ::
    when_ h.condReconfig [.remove "VarConditionalReconfig entries"]
    ++ when_ h.securityCellSetId [.remove "servingSecurityCellSetId"]

/-! ### Conditional measurement identities -/

structure MeasId where
  id : Nat
  object : Nat
  report : Nat
  condTrigger : Bool
  deriving Repr, DecidableEq

/-- Measurement identities for conditional triggers go with their report
configurations, and with objects nothing else uses. -/
@[req "REQ-38331-5.3.8.3-048"]
def keptIds (ids : List MeasId) : List MeasId := ids.filter (!·.condTrigger)

@[req "REQ-38331-5.3.8.3-046"]
def removedReports (ids : List MeasId) : List Nat := (ids.filter (·.condTrigger)).map (·.report)

@[req "REQ-38331-5.3.8.3-047"]
def removedObjects (ids : List MeasId) : List Nat :=
  (ids.filter fun m => m.condTrigger &&
    ids.all fun k => k.object != m.object || k.condTrigger).map (·.object)

theorem no_conditional_left (ids : List MeasId) : ∀ m ∈ keptIds ids, m.condTrigger = false := by
  intro m h
  simpa using (List.mem_filter.mp h).2

theorem used_object_survives (ids : List MeasId) (m : MeasId) (h : m ∈ ids)
    (k : m.condTrigger = false) : m.object ∉ removedObjects ids := by
  unfold removedObjects
  intro c
  obtain ⟨x, hx, e⟩ := List.mem_map.mp c
  have hp := (List.mem_filter.mp hx).2
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  have := hp.2 m h
  simp [e, k] at this

/-! ### Relay, NCR and application layer -/

structure Roles where
  /-- The UE is an NCR-MT. -/
  ncr : Bool := false
  ncrFwdConfigured : Bool := false
  ncrPeriodic : Bool := false
  remoteUeNoMp : Bool := false
  pc5Released : Bool := false
  idleInactiveAppConfigs : List Nat := []
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.8.3-049" "REQ-38331-5.3.8.3-050"]
def ncrForwarding (r : Roles) : List Act :=
  when_ (r.ncr && r.ncrFwdConfigured) [.indicate (if r.ncrPeriodic then "NCR-Fwd: continue periodic sets only"
    else "NCR-Fwd: cease forwarding")]

@[req "REQ-38331-5.3.8.3-051" "REQ-38331-5.3.8.3-052" "REQ-38331-5.3.8.3-053"]
def srb1 (r : Roles) : List Act :=
  if r.remoteUeNoMp then
    if r.pc5Released then [.indicate "PC5 unicast link release"]
    else [.reestablish "sidelink RLC for SRB1"]
  else [.reestablish "RLC for SRB1"]

@[req "REQ-38331-5.3.8.3-054" "REQ-38331-5.3.8.3-055" "REQ-38331-5.3.8.3-056"]
def appLayer (r : Roles) : List Act :=
  r.idleInactiveAppConfigs.flatMap fun i =>
    [.indicate s!"release of RAN visible configuration {i}",
      .remove s!"RAN visible reports of {i}", .apply "5.5b.1.2"]

/-! ### The stored context -/

structure Context where
  kgnb : Nat
  kRrcInt : Nat
  ncc : Nat
  cellIdentity : Nat
  pci : Nat
  cRnti : Nat
  deriving Repr, DecidableEq

structure ResumeReply where
  /-- The release answers a resume request. -/
  answersResume : Bool := false
  kgnb : Nat := 0
  kRrcInt : Nat := 0
  receivedNcc : Nat := 0
  cellIdentity : Nat := 0
  cellPci : Nat := 0
  cellCRnti : Nat := 0
  /-- Present for a remote UE: its relay identity and the relay's cell. -/
  remote : Option (Nat × Nat) := none
  /-- The chaining count associated with the current KgNB. -/
  currentNcc : Nat := 0
  t319 : Bool := false
  t319a : Bool := false
  deriving Repr, DecidableEq

/-- In reply to a resume the stored context takes the current keys, chaining
count, cell and identity; a remote UE takes those of its relay. -/
@[req "REQ-38331-5.3.8.3-058" "REQ-38331-5.3.8.3-059" "REQ-38331-5.3.8.3-060"
  "REQ-38331-5.3.8.3-061"]
def refresh (m : ResumeReply) : Context :=
  { kgnb := m.kgnb, kRrcInt := m.kRrcInt, ncc := m.receivedNcc, cellIdentity := m.cellIdentity,
    pci := m.remote.elim m.cellPci (·.2), cRnti := m.remote.elim m.cellCRnti (·.1) }

@[req "REQ-38331-5.3.8.3-063" "REQ-38331-5.3.8.3-064"]
theorem direct_ue_takes_cell_identity (m : ResumeReply) (h : m.remote = none) :
    (refresh m).cRnti = m.cellCRnti ∧ (refresh m).pci = m.cellPci := by
  simp [refresh, h]

/-- A remote UE takes the identity and the cell of its relay. -/
@[req "REQ-38331-5.3.8.3-062"]
theorem remote_ue_takes_relay_cell (m : ResumeReply) (ue pci : Nat) (h : m.remote = some (ue, pci)) :
    (refresh m).pci = pci ∧ (refresh m).cRnti = ue := by
  simp [refresh, h]

/-- The stored chaining count ends up as the one of the current KgNB. -/
@[req "REQ-38331-5.3.8.3-065"]
def storedAfterReply (m : ResumeReply) : Context := { refresh m with ncc := m.currentNcc }

@[req "REQ-38331-5.3.8.3-057" "REQ-38331-5.3.8.3-066"]
def resumeReplyActions (m : ResumeReply) : List Act :=
  when_ m.t319 [.stop "T319"] ++ when_ m.t319a [.stop "T319a"]
    ++ [.store "SDT procedure not ongoing"]

def notInContext : List String :=
  ["reconfigurationWithSync of the PCell", "reconfigurationWithSync of the PSCell",
    "mobilityControlInfoSCG of the E-UTRA PSCell", "servingCellConfigCommonSIB",
    "sl-L2RelayUE-Config", "sl-L2RemoteUE-Config", "aerial-Config", "cellDTX-DRX-Config"]

/-- What goes in the Inactive AS context out of the current configuration. -/
@[req "REQ-38331-5.3.8.3-069" "REQ-38331-5.3.8.3-070" "REQ-38331-5.3.8.3-071"
  "REQ-38331-5.3.8.3-072"]
def storedParameters (configured : List String) : List String :=
  configured.filter (!notInContext.contains ·)

@[req "REQ-38331-5.3.8.3-073" "REQ-38331-5.3.8.3-074" "REQ-38331-5.3.8.3-075"
  "REQ-38331-5.3.8.3-076"]
theorem excluded_not_stored (cfg : List String) (p : String) (h : p ∈ notInContext) :
    p ∉ storedParameters cfg := by
  simp [storedParameters, h]

@[req "REQ-38331-5.3.8.3-067" "REQ-38331-5.3.8.3-068" "REQ-38331-5.3.8.3-077"]
def freshContext (h : Held) : List Act :=
  when_ h.csiLogConfig [.release "CSI logged measurement configuration"]
    ++ when_ h.loggedDataAssistance [.release "loggedDataCollectionAssistanceConfig"]
    ++ h.reportContainers.map fun i => .store s!"application layer report container {i}"

/-! ### Bearers, relaying and state -/

structure Paths where
  uuRelayChannels : Bool := false
  pc5RelayChannels : Bool := false
  srap : Bool := false
  slIndirect : Bool := false
  n3cIndirect : Bool := false
  n3cRelay : Bool := false
  deriving Repr, DecidableEq

inductive BearerKind where
  | srb0
  | srb
  | drb
  | broadcastMrb
  /-- With whether its multicast session is configured for reception in
  `RRC_INACTIVE`. -/
  | multicastMrb (inactiveReception : Bool)
  deriving Repr, DecidableEq

structure Bearer where
  id : Nat
  kind : BearerKind
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.8.3-078" "REQ-38331-5.3.8.3-079" "REQ-38331-5.3.8.3-080"]
def suspendBearers (bearers : List Bearer) : List Act :=
  bearers.flatMap fun b =>
    match b.kind with
    | .srb => [.suspend s!"SRB {b.id}"]
    | .drb => [.suspend s!"DRB {b.id}", .indicate s!"PDCP suspend of DRB {b.id}"]
    | .multicastMrb false =>
      [.suspend s!"multicast MRB {b.id}", .indicate s!"PDCP suspend of MRB {b.id}"]
    | _ => []

theorem srb0_and_broadcast_stay (i : Nat) :
    suspendBearers [⟨i, .srb0⟩, ⟨i, .broadcastMrb⟩, ⟨i, .multicastMrb true⟩] = [] := rfl

@[req "REQ-38331-5.3.8.3-081" "REQ-38331-5.3.8.3-082" "REQ-38331-5.3.8.3-083"]
def relayResources (p : Paths) : List Act :=
  when_ p.uuRelayChannels [.release "Uu relay RLC channels"]
    ++ when_ p.pc5RelayChannels [.release "PC5 relay RLC channels"]
    ++ when_ p.srap [.release "SRAP entity"]

@[req "REQ-38331-5.3.8.3-084" "REQ-38331-5.3.8.3-085" "REQ-38331-5.3.8.3-086"
  "REQ-38331-5.3.8.3-087"]
def indirectPaths (p : Paths) : List Act :=
  when_ p.slIndirect
      [.release "cell identity and relay UE ID", .indicate "PC5 unicast link release"]
    ++ when_ p.n3cIndirect
      [.release "n3c-IndirectPathAddChange", .indicate "non-3GPP connection not used"]

@[req "REQ-38331-5.3.8.3-088" "REQ-38331-5.3.8.3-089"]
def n3cRelaying (p : Paths) : List Act :=
  when_ p.n3cRelay
    [.release "n3c-IndirectPathConfigRelay", .indicate "non-3GPP connection not used"]

structure Final where
  t380 : Option Nat := none
  waitTime : Option Nat := none
  t390 : Bool := false
  remoteCapable : Bool := false
  resumeIndication : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.8.3-090" "REQ-38331-5.3.8.3-091" "REQ-38331-5.3.8.3-092"]
def waiting (f : Final) : List Act :=
  (f.t380.map fun v => Act.startFor "T380" v).toList
    ++ (match f.waitTime with
      | some v => [.startFor "T302" v,
          .indicate "barring for all access categories but 0 and 2"]
      | none => [])

@[req "REQ-38331-5.3.8.3-093" "REQ-38331-5.3.8.3-094" "REQ-38331-5.3.8.3-095"]
def barringEnd (f : Final) : List Act :=
  when_ f.t390 [.stop "T390", .apply "5.3.14.4"] ++ [.indicate "RRC connection suspended"]

/-- A remote-capable UE may also select a relay. -/
@[req "REQ-38331-5.3.8.3-096" "REQ-38331-5.3.8.3-097" "REQ-38331-5.3.8.3-098"]
def enter (f : Final) : List Act :=
  .enterInactive f.remoteCapable ::
    when_ f.resumeIndication [.apply "paging with the stored full I-RNTI (5.3.2.3)"]

structure Multicast where
  setup : Bool := false
  ptmForListenedSession : Bool := false
  sameCell : Bool := false
  mcch : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.8.3-099" "REQ-38331-5.3.8.3-100" "REQ-38331-5.3.8.3-101"]
def multicast (m : Multicast) : List Act :=
  when_ (m.setup && m.ptmForListenedSession && m.sameCell)
      (.apply "multicast PTM configuration (5.10.3)"
        :: when_ m.mcch [.apply "monitor multicast MCCH-RNTI (5.10.1.2)"])
    ++ [.remove "logged CSI measurement entries"]

/-- Without `suspendConfig` the release goes to idle. -/
@[req "REQ-38331-5.3.8.3-102"]
def withoutSuspend (suspendIncluded : Bool) : List Act :=
  when_ (!suspendIncluded) [.goIdle "other"]

theorem suspend_does_not_go_idle : withoutSuspend true = [] := rfl

/-! ## The clause as a whole -/

/-- What the parts of a release with `suspendConfig` depend on. -/
structure Inactive where
  cfg : Suspend := {}
  roles : Roles := {}
  reply : ResumeReply := {}
  paths : Paths := {}
  final : Final := {}
  multicast : Multicast := {}
  held : Held := {}
  bearers : List Bearer := []
  deriving Repr, DecidableEq

structure Release where
  securityActivated : Bool := true
  timers : Timers := {}
  redirect : Redirect := {}
  /-- `measIdleConfig`, when the message has it. -/
  idle : Option IdleConfig := none
  /-- Present when the message includes `suspendConfig`. -/
  suspend : Option Inactive := none
  deriving Repr, DecidableEq

def timerActions (t : Timers) : List Act :=
  inactivityTimers t ++ fastRecovery t ++ otherTimers t

def suspendActions (s : Inactive) : List Act :=
  macAndConfig s.held ++ smallData s.cfg ++ resources s.cfg ++ preconfiguredAreas s.cfg
    ++ mobilityCleanup s.held ++ ncrForwarding s.roles ++ srb1 s.roles ++ appLayer s.roles
    ++ (if s.reply.answersResume then resumeReplyActions s.reply else freshContext s.held)
    ++ suspendBearers s.bearers ++ relayResources s.paths ++ indirectPaths s.paths ++ n3cRelaying s.paths
    ++ waiting s.final ++ barringEnd s.final ++ enter s.final ++ multicast s.multicast

/-- All actions on a `RRCRelease`, in the order of the clause. -/
def actions (m : Release) : List Act :=
  timerActions m.timers ++
    if !m.securityActivated then unprotected
    else redirection m.redirect ++ priorities m.redirect ++ deprioritise m.redirect
      ++ (match m.idle with
        | none => []
        | some c => idleMeasurements c)
      ++ (match m.suspend with
        | none => withoutSuspend false
        | some s => suspendActions s)

/-- The actions that take the UE out of `RRC_CONNECTED`. -/
def Act.isExit : Act → Bool
  | .goIdle _ => true
  | .enterInactive _ => true
  | _ => false

private theorem countP_when (c : Bool) (l : List Act) (h : l.countP Act.isExit = 0) :
    (when_ c l).countP Act.isExit = 0 := by
  cases c <;> simp [when_, h]

private theorem exits_timers (t : Timers) : (timerActions t).countP Act.isExit = 0 := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl

private theorem exits_redirect (r : Redirect) :
    (redirection r ++ priorities r ++ deprioritise r).countP Act.isExit = 0 := by
  obtain ⟨a, b, c, d, e, f, g⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl

private theorem exits_idle (c : IdleConfig) : (idleMeasurements c).countP Act.isExit = 0 := by
  simp only [idleMeasurements, List.countP_append]
  rw [countP_when _ _ (by decide), countP_when]
  simp [List.countP_eq_zero, Act.isExit]

private theorem exits_smallData (s : Suspend) : (smallData s).countP Act.isExit = 0 := by
  unfold smallData
  refine countP_when _ _ ?_
  obtain ⟨_, a, _, _, _, _, _, _, _⟩ := s
  cases a <;> simp [List.countP_eq_zero, Act.isExit, when_]

private theorem exits_resources (s : Suspend) :
    (resources s ++ preconfiguredAreas s).countP Act.isExit = 0 := by
  obtain ⟨_, _, a, _, b, c, c', d, e⟩ := s
  cases a <;> cases b <;> cases c <;> cases c' <;> cases d <;> cases e <;> rfl

private theorem exits_roles (r : Roles) :
    (ncrForwarding r ++ srb1 r ++ appLayer r).countP Act.isExit = 0 := by
  obtain ⟨a, a', b, c, d, l⟩ := r
  have h : (appLayer ⟨a, a', b, c, d, l⟩).countP Act.isExit = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    simp only [appLayer, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨i, -, rfl | rfl | rfl⟩ := hx <;> simp [Act.isExit]
  rw [List.countP_append, h]
  cases a <;> cases a' <;> cases b <;> cases c <;> cases d <;> rfl

private theorem exits_paths (p : Paths) :
    (relayResources p ++ indirectPaths p ++ n3cRelaying p).countP Act.isExit = 0 := by
  obtain ⟨a, a', b, c, d, e⟩ := p
  cases a <;> cases a' <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem exits_final (f : Final) :
    (waiting f ++ barringEnd f).countP Act.isExit = 0 ∧ (enter f).countP Act.isExit = 1 := by
  obtain ⟨a, b, c, d, e⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> exact ⟨rfl, rfl⟩

private theorem exits_multicast (m : Multicast) : (multicast m).countP Act.isExit = 0 := by
  obtain ⟨a, b, c, d⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem exits_held (s : Inactive) :
    (macAndConfig s.held).countP Act.isExit = 0 ∧ (mobilityCleanup s.held).countP Act.isExit = 0 ∧
      (if s.reply.answersResume then resumeReplyActions s.reply
        else freshContext s.held).countP Act.isExit = 0 ∧
      (suspendBearers s.bearers).countP Act.isExit = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h : s.held.defaultMacGroup <;> simp [macAndConfig, when_, h, Act.isExit]
  · cases h : s.held.condReconfig <;> cases k : s.held.securityCellSetId <;>
      simp [mobilityCleanup, when_, h, k, Act.isExit]
  · rw [List.countP_eq_zero]
    intro x hx
    split at hx
    · simp only [resumeReplyActions, when_, List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · split at hx <;> simp at hx
        subst hx; simp [Act.isExit]
      · split at hx <;> simp at hx
        subst hx; simp [Act.isExit]
      · simp [Act.isExit]
    · simp only [freshContext, List.mem_append, List.mem_map] at hx
      rcases hx with (hx | hx) | ⟨_, _, rfl⟩
      · cases h : s.held.csiLogConfig <;> simp [when_, h] at hx
        subst hx; simp [Act.isExit]
      · cases h : s.held.loggedDataAssistance <;> simp [when_, h] at hx
        subst hx; simp [Act.isExit]
      · simp [Act.isExit]
  · rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, k⟩ := b
    cases k with
    | multicastMrb r => cases r <;> simp at hb; rcases hb with rfl | rfl <;> simp [Act.isExit]
    | srb0 => simp at hb
    | broadcastMrb => simp at hb
    | srb => simp at hb; subst hb; simp [Act.isExit]
    | drb => simp at hb; rcases hb with rfl | rfl <;> simp [Act.isExit]

private theorem exits_suspend (s : Inactive) : (suspendActions s).countP Act.isExit = 1 := by
  have h1 := exits_resources s.cfg
  have h2 := exits_roles s.roles
  have h3 := exits_paths s.paths
  have h4 := exits_final s.final
  obtain ⟨h5, h6, h7, h8⟩ := exits_held s
  simp only [List.countP_append] at h1 h2 h3 h4
  simp only [suspendActions, List.countP_append, exits_smallData, exits_multicast, h4.2, h5, h6,
    h7, h8]
  omega

/-- Whatever it carries, a release takes the UE out of `RRC_CONNECTED` exactly
once. -/
theorem leaves_connected_once (m : Release) : (actions m).countP Act.isExit = 1 := by
  have h1 := exits_redirect m.redirect
  simp only [List.countP_append] at h1
  unfold actions
  rw [List.countP_append, exits_timers]
  cases m.securityActivated
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.countP_append]
    have h2 : (match m.idle with
        | none => []
        | some c => idleMeasurements c).countP Act.isExit = 0 := by
      cases m.idle with
      | none => rfl
      | some c => exact exits_idle c
    have h3 : (match m.suspend with
        | none => withoutSuspend false
        | some s => suspendActions s).countP Act.isExit = 1 := by
      cases m.suspend with
      | none => rfl
      | some s => exact exits_suspend s
    omega

/-- Without activated security every field but the timers is ignored. -/
@[req "REQ-38331-5.3.8.3-012" "REQ-38331-5.3.8.3-013"]
theorem unprotected_ignores_content (m : Release) (h : m.securityActivated = false) :
    actions m = timerActions m.timers ++ [.goIdle "other"] := by
  simp [actions, h, unprotected]

/-! ## Examples -/

#guard fastRecovery {} = []
#guard srb1 { remoteUeNoMp := true } = [.reestablish "sidelink RLC for SRB1"]
#guard priorities {} = [.apply "broadcast reselection priorities"]
#guard removedObjects [{ id := 1, object := 1, report := 1, condTrigger := true },
  { id := 2, object := 1, report := 2, condTrigger := false }] = []
#guard storedParameters ["drx-Config", "aerial-Config"] = ["drx-Config"]
#guard (actions {}).getLast? = some (.goIdle "other")
#guard .enterInactive false ∈ actions { suspend := some {} }

end FiveGLean.TS38331.ReleaseContent
