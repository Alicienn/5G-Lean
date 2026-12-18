/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.PduSession.Views
import FiveGLean.Core.Spec

/-!
# PDU session management procedures (TS 38.413 clause 8.2): behaviour of the NG-RAN node

The pure decision functions behind the NG-RAN machines of `Machine.lean`:

* the configuration of the node (`GnbCfg`: which optional functions it supports,
  the causes it reports, its choices where the specification says "either");
* the UE context (`Sess`: what is stored for each PDU session);
* the checks done on arrival of a request (abnormal conditions of clauses
  8.2.1.4 and 8.2.3.4, feature support, IMS voice fallback, user plane
  security);
* the settlement of the answer of the environment (resources, DRBs,
  pre-emption) into a response, which respects what the request asked for.

Resource decisions (are resources available? which DRB? which transport
layer information? which victims to pre-empt?) belong to the implementation:
they are inputs of the machines (`SetupAns`, `ModAns`), never fixed here. The
functions below only enforce what the specification requires of such an answer.
-/

namespace FiveGLean.TS38413.PduSession

open FiveGLean.Spec FiveGLean.ASN1

/-! ## Configuration -/

/-- The causes the node reports. The specification asks for "an appropriate
cause value"; the defaults are the closest radio network causes. -/
structure Causes where
  duplicateId : Cause := .radioNetwork crnMultiplePduSessionIdInstances
  activeId : Cause := .radioNetwork crnMultiplePduSessionIdInstances
  unknownId : Cause := .radioNetwork crnUnknownPduSessionId
  undecodable : Cause := .protocol .semanticError
  invalidQos : Cause := .radioNetwork crnInvalidQosCombination
  conflictingFlow : Cause := .radioNetwork crnMultipleQosFlowIdInstances
  noResources : Cause := .radioNetwork crnRadioResourcesNotAvailable
  imsFallback : Cause := .radioNetwork crnImsVoiceFallbackTriggered
  upIntegrity : Cause := .radioNetwork crnUpIntegrityProtectionNotPossible
  upConfidentiality : Cause := .radioNetwork crnUpConfidentialityProtectionNotPossible
  deriving Repr, Inhabited, BEq

/-- What the node does with a PDU session or QoS flow whose modification the
AMF/SMF refused (clause 8.2.5.2: "either ... or"). -/
inductive FailAct where
  | release  -- de-associate the DRB / release the PDU session
  | keep     -- keep the previous transport layer information
  deriving DecidableEq, Repr, Inhabited

/-- Static parameters of an NG-RAN node. -/
structure GnbCfg where
  codec : Codec
  /-- Which optional IEs ("if supported") the node supports. -/
  supports : ReqIe → Bool := fun _ => true
  supportsUli : Bool := true
  supportsImsVoice : Bool := true
  canIntegrity : Bool := true
  canCipher : Bool := true
  /-- The node supports the UE slice maximum bit rate list. -/
  supportsSliceAmbr : Bool := true
  /-- The location of the UE reported in the User Location Information IE. -/
  uli : Val := .null
  causes : Causes := {}
  onFlowFail : PsId → Qfi → FailAct := fun _ _ => .release
  onSessFail : PsId → FailAct := fun _ => .release

/-! ## UE context -/

/-- A QoS flow of the UE context. -/
structure FlowCtx where
  qfi : Qfi
  drb : Option Nat
  arp : Arp
  gbr : Bool
  mbs : Bool
  /-- Optional request IEs stored for the flow (those the node supports). -/
  stored : List ReqIe
  /-- The Maximum Data Burst Volume of the Dynamic 5QI Descriptor is used. -/
  mdbvDynamic : Bool
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A PDU session of the UE context. -/
structure Sess where
  id : PsId
  ulTnl : Tnl
  pduType : PduType
  /-- A PDU Session Aggregate Maximum Bit Rate is stored. -/
  aggMbr : Bool
  security : Option SecInd
  integrityOn : Bool
  cipherOn : Bool
  snssai : Option Val
  flows : List FlowCtx
  /-- The NG-U transport bearers (DL transport layer information, QoS flows). -/
  bearers : List Bearer
  stored : List ReqIe
  deriving Repr, Inhabited, BEq

/-- Maximum integrity protected data rates are enforced only when integrity
protection is performed (clause 8.2.1.2). -/
def Sess.enforcesMaxInt (s : Sess) : Bool :=
  s.integrityOn && (match s.security with | some k => k.maxIntDl || k.maxIntUl | none => false)

/-! ## Helpers -/

def dupIds (ids : List Nat) : List Nat :=
  ids.filter fun i => (ids.filter (· == i)).length > 1

def dedup (l : List Nat) : List Nat := l.eraseDups

/-- `[x]` when the condition holds, else `[]`. -/
def onlyIf {α : Type} (c : Bool) (x : α) : List α := if c then [x] else []

/-- Pre-emption rules of clause 8.2.1.2: the request may trigger pre-emption,
every victim is "pre-emptable" and of lower priority (numerically greater
priority level) than the requesting flow, and victims are taken in ascending
order of priority (lowest priority first). -/
def preemptionOk (req : Arp) (victims : List Arp) : Bool :=
  victims.isEmpty ||
    (req.mayTrigger && victims.all (fun v => v.preemptable && req.prio < v.prio) &&
      (victims.zip victims.tail).all fun (a, b) => b.prio ≤ a.prio)

/-- Optional IEs of a request that the node supports. -/
def keptIes (cfg : GnbCfg) (l : List ReqIe) : List ReqIe := l.filter cfg.supports

/-- The fault, if any, that makes the NG-RAN node report a flow as failed on
arrival (clauses 8.2.1.4, 8.2.3.4 and the IMS voice fallback). -/
@[req "REQ-38413-8.2.1.4-004" "REQ-38413-8.2.3.4-003" "REQ-38413-8.2.3.4-004"
  "REQ-38413-8.2.1.2-065" "REQ-38413-8.2.3.2-060" "REQ-38413-8.2.1.2-032"
  "REQ-38413-8.2.3.2-014"]
def flowFault (cfg : GnbCfg) (f : QosFlow) : Option Cause :=
  if f.gbr && !f.gbrInfo then some cfg.causes.invalidQos
  else if f.delayCritical && !f.mdbvDyn then some cfg.causes.invalidQos
  else if f.imsVoice && !cfg.supportsImsVoice then some cfg.causes.imsFallback
  else none

/-- When "delay critical" is set and the alternative parameter sets lack the
Maximum Data Burst Volume, the one of the Dynamic 5QI Descriptor is used. -/
@[req "REQ-38413-8.2.1.2-032" "REQ-38413-8.2.3.2-014"]
def usesDynamicMdbv (f : QosFlow) : Bool := f.delayCritical && !f.mdbvAlt && f.mdbvDyn

def QosFlow.ctx (cfg : GnbCfg) (f : QosFlow) (drb : Option Nat) : FlowCtx :=
  ⟨f.qfi, drb, f.arp, f.gbr, f.mbs, keptIes cfg f.ies, usesDynamicMdbv f⟩

/-! ## PDU Session Resource Setup (clause 8.2.1) -/

/-- Result of the checks on one PDU session item of a Setup Request. -/
inductive SetupPre where
  /-- The PDU session is reported as failed. -/
  | rejected (c : Cause)
  /-- The session is handed to the environment with the flows that passed the
  checks and the flows already reported as failed. -/
  | admitted (t : SetupTransfer) (preFailed : List (Qfi × Cause))
  deriving Repr, Inhabited, BEq

/-- Checks on arrival of a Setup Request item. `dups` are the PDU session IDs
that occur several times in the request, `active` the established sessions. -/
@[req "REQ-38413-8.2.1.4-001" "REQ-38413-8.2.1.4-002" "REQ-38413-8.2.1.4-003"
  "REQ-38413-8.2.1.2-022" "REQ-38413-8.2.1.2-021" "REQ-38413-8.2.1.2-023"
  "REQ-38413-8.2.1.2-065" "REQ-38413-8.2.1.2-062" "REQ-38413-8.2.1.2-063"
  "REQ-38413-8.2.1.2-026" "REQ-38413-8.2.1.2-027" "REQ-38413-8.2.1.2-028"]
def precheckSetup (cfg : GnbCfg) (active dups : List PsId) (it : Item) : SetupPre :=
  if dups.contains it.id then .rejected cfg.causes.duplicateId
  else if active.contains it.id then .rejected cfg.causes.activeId
  else match cfg.codec.decSetup it.transfer with
  | none => .rejected cfg.causes.undecodable
  | some t =>
    if !t.aggMbr && t.flows.any (fun f => !f.gbr) then .rejected cfg.causes.invalidQos
    else match t.security with
    | some s =>
      if s.integrity == .required && !cfg.canIntegrity then .rejected cfg.causes.upIntegrity
      else if s.confidentiality == .required && !cfg.canCipher then
        .rejected cfg.causes.upConfidentiality
      else adm cfg t
    | none => adm cfg t
where
  adm (cfg : GnbCfg) (t : SetupTransfer) : SetupPre :=
    let bad := t.flows.filterMap fun f => (flowFault cfg f).map (f.qfi, ·)
    let ok := t.flows.filter fun f => (flowFault cfg f).isNone
    if ok.isEmpty && bad.any (fun p => p.2 == cfg.causes.imsFallback) then
      .rejected cfg.causes.imsFallback
    else .admitted { t with flows := ok } bad

/-- The environment's answer for one PDU session of a Setup Request. Whether to
accept a flow under notification control with one of the alternative QoS
parameter sets is the implementation's choice (`ies` carries the index). -/
@[req "REQ-38413-8.2.1.2-030"]
structure SetupOk where
  /-- NG-U transport bearers; the first one is the *QoS Flow per TNL
  Information*, the others the *Additional DL QoS Flow per TNL Information*. -/
  bearers : List Bearer
  failed : List (Qfi × Cause) := []
  drb : List (Qfi × Nat) := []
  /-- Victims (in order) pre-empted for each flow. -/
  preempt : List (Qfi × List Arp) := []
  /-- Optional response IEs the node wishes to report. -/
  ies : List RespIe := []
  deriving Repr, Inhabited, BEq

inductive SetupAns where
  | ok (o : SetupOk)
  | fail (c : Cause)
  deriving Repr, Inhabited, BEq

/-- The verdict on one requested flow. -/
def flowVerdict (cfg : GnbCfg) (assigned : List Qfi) (failed : List (Qfi × Cause))
    (drb : Qfi → Option Nat) (preempt : List (Qfi × List Arp)) (f : QosFlow) : Option Cause :=
  match failed.lookup f.qfi with
  | some c => some c
  | none =>
    if !assigned.contains f.qfi then some cfg.causes.noResources
    else if !f.mbs && (drb f.qfi).isNone then some cfg.causes.noResources
    else if !preemptionOk f.arp ((preempt.lookup f.qfi).getD []) then some cfg.causes.noResources
    else none

/-- The bearers kept from the environment's proposal: extra bearers only when
the request offers an additional UL NG-U UP TNL, each flow at most once and
only if it was requested; empty bearers disappear. -/
def keepBearers (allowExtra : Bool) (requested : List Qfi) (bs : List Bearer) : List Bearer :=
  let bs := if allowExtra then bs else bs.take 1
  let step := fun (acc : List Qfi × List Bearer) (b : Bearer) =>
    let fl := (dedup b.flows).filter fun q => requested.contains q && !acc.1.contains q
    (acc.1 ++ fl, if fl.isEmpty then acc.2 else acc.2 ++ [⟨b.tnl, fl⟩])
  (bs.foldl step ([], [])).2

def Bearer.restrict (b : Bearer) (keep : Qfi → Bool) : Bearer := ⟨b.tnl, b.flows.filter keep⟩

def restrictBearers (bs : List Bearer) (keep : Qfi → Bool) : List Bearer :=
  (bs.map (·.restrict keep)).filter fun b => !b.flows.isEmpty

def ReqIe.ofFlows (fs : List QosFlow) (p : ReqIe) : Bool := fs.any fun f => f.ies.contains p

/-- The response IEs: the mandatory ones forced, the optional ones kept only
when the request makes them meaningful (clause 4.1: an optional IE not asked
for by the procedure text is not included). `allowed` lists the IEs the
procedure text allows for this request, `forced` those it requires. -/
def respIes (allowed forced : List RespIe) (wanted : List RespIe) : List RespIe :=
  forced ++ (wanted.filter fun r => allowed.contains r && !forced.contains r)

def nodup (l : List RespIe) : List RespIe := l.eraseDups

/-- Response IEs of a Setup Response transfer. -/
@[req "REQ-38413-8.2.1.2-013" "REQ-38413-8.2.1.2-018" "REQ-38413-8.2.1.2-019"
  "REQ-38413-8.2.1.2-024" "REQ-38413-8.2.1.2-031" "REQ-38413-8.2.1.2-038"
  "REQ-38413-8.2.1.2-039" "REQ-38413-8.2.1.2-056" "REQ-38413-8.2.1.2-066"
  "REQ-38413-8.2.1.2-071" "REQ-38413-8.2.1.2-072" "REQ-38413-8.2.1.2-073"
  "REQ-38413-8.2.1.2-078"]
def setupRespIes (cfg : GnbCfg) (t : SetupTransfer) (wanted : List RespIe) : List RespIe :=
  let fl := ReqIe.ofFlows t.flows
  let sec := t.security
  let forced :=
    (if t.ies.contains .redundantUlTnl && cfg.supports .redundantUlTnl then
      [RespIe.redundantDlQosFlowPerTnl] else []) ++
    (match sec with
     | some s => (if s.integrity == .preferred then [RespIe.integrityProtectionResult] else []) ++
         (if s.confidentiality == .preferred then [RespIe.confidentialityProtectionResult] else [])
     | none => []) ++
    (if t.ies.contains .dlTlContainer && cfg.supports .dlTlContainer then
      [RespIe.uplinkTlContainer] else []) ++
    (if (fl .pduSetQosParams || t.ies.contains .dlPduSetMarkingSupport) &&
        cfg.supports .pduSetQosParams then [RespIe.pduSetBasedHandlingIndicator] else [])
  let allowed :=
    onlyIf (fl .burstArrival) RespIe.anPdbUplink ++
    onlyIf (t.ies.contains .tscTraffic || fl .tscTraffic) RespIe.tscFeedback ++
    onlyIf (fl .altQosParamSet) RespIe.currentQosParaSetIndex ++
    onlyIf (fl .ecnRequest || t.ies.contains .ecnRequest) RespIe.ecnStatus ++
    onlyIf (t.pduType == .ethernet && t.ies.contains .redundantPduSession) RespIe.globalRanNodeIdSecondary ++
    onlyIf (t.ies.contains .redundantUlTnl) RespIe.redundantDlQosFlowPerTnl
  nodup (respIes allowed forced wanted)

/-- What settling a Setup answer produced for one PDU session. -/
inductive SetupSettled where
  | success (res : SetupRes) (sess : Sess) (victims : List Arp)
  | failure (c : Cause)
  deriving Repr, Inhabited, BEq

/-- Settle the environment's answer for an admitted session into the response
transfer content and the new session context. -/
@[req "REQ-38413-8.2.1.2-002" "REQ-38413-8.2.1.2-004" "REQ-38413-8.2.1.2-008"
  "REQ-38413-8.2.1.2-009" "REQ-38413-8.2.1.2-010" "REQ-38413-8.2.1.2-014"
  "REQ-38413-8.2.1.2-015" "REQ-38413-8.2.1.2-025" "REQ-38413-8.2.1.2-028"
  "REQ-38413-8.2.1.2-029" "REQ-38413-8.2.1.2-033" "REQ-38413-8.2.1.2-034"
  "REQ-38413-8.2.1.2-035" "REQ-38413-8.2.1.2-036" "REQ-38413-8.2.1.2-037"
  "REQ-38413-8.2.1.2-040" "REQ-38413-8.2.1.2-041" "REQ-38413-8.2.1.2-042"
  "REQ-38413-8.2.1.2-043" "REQ-38413-8.2.1.2-044" "REQ-38413-8.2.1.2-045"
  "REQ-38413-8.2.1.2-046" "REQ-38413-8.2.1.2-047" "REQ-38413-8.2.1.2-048"
  "REQ-38413-8.2.1.2-049" "REQ-38413-8.2.1.2-050" "REQ-38413-8.2.1.2-051"
  "REQ-38413-8.2.1.2-052" "REQ-38413-8.2.1.2-053" "REQ-38413-8.2.1.2-054"
  "REQ-38413-8.2.1.2-055" "REQ-38413-8.2.1.2-057" "REQ-38413-8.2.1.2-058"
  "REQ-38413-8.2.1.2-059" "REQ-38413-8.2.1.2-060" "REQ-38413-8.2.1.2-061"
  "REQ-38413-8.2.1.2-062" "REQ-38413-8.2.1.2-063" "REQ-38413-8.2.1.2-011"
  "REQ-38413-8.2.1.2-012" "REQ-38413-8.2.1.2-016" "REQ-38413-8.2.1.2-017"
  "REQ-38413-8.2.1.2-020" "REQ-38413-8.2.1.2-024" "REQ-38413-8.2.1.2-074"
  "REQ-38413-8.2.1.2-075" "REQ-38413-8.2.1.2-069"]
def settleSetup (cfg : GnbCfg) (id : PsId) (snssai : Option Val) (t : SetupTransfer)
    (preFailed : List (Qfi × Cause)) (a : SetupAns) : SetupSettled :=
  match a with
  | .fail c => .failure c
  | .ok o =>
    let reqd := t.flows.map (·.qfi)
    let bs := keepBearers (t.ies.contains .addUlTnl) reqd o.bearers
    let assigned := bs.flatMap (·.flows)
    let verdict := flowVerdict cfg assigned o.failed (fun q => o.drb.lookup q) o.preempt
    let okFlows := t.flows.filter fun f => (verdict f).isNone
    let bad := t.flows.filterMap fun f => (verdict f).map (f.qfi, ·)
    let okq := okFlows.map (·.qfi)
    let bs' := restrictBearers bs okq.contains
    match okFlows with
    | [] => .failure ((bad.head?.map (·.2)).getD cfg.causes.noResources)
    | _ =>
      let sec := t.security
      let res : SetupRes := ⟨bs', preFailed ++ bad, setupRespIes cfg t o.ies⟩
      let ses : Sess := ⟨id, t.ulTnl, t.pduType, t.aggMbr, sec,
        (match sec with | some s => s.integrity == .required ||
          (s.integrity == .preferred && cfg.canIntegrity) | none => false),
        (match sec with | some s => s.confidentiality == .required ||
          (s.confidentiality == .preferred && cfg.canCipher) | none => false),
        snssai,
        okFlows.map fun f => f.ctx cfg (o.drb.lookup f.qfi), bs',
        keptIes cfg t.ies⟩
      let victims := okFlows.flatMap fun f => (o.preempt.lookup f.qfi).getD []
      .success res ses victims

/-! ## PDU Session Resource Modify (clause 8.2.3) -/

/-- Why a user plane failure was handled the way it was (clause 8.2.3.2). -/
inductive UpAct where
  | release    -- Notify procedure: release the tunnel and its flows
  | move       -- Modify Indication procedure: move the flows to another tunnel
  | newTunnel  -- establish a new NG-U tunnel
  deriving DecidableEq, Repr, Inhabited

@[req "REQ-38413-8.2.3.2-012"]
structure ModOk where
  bearers : List Bearer := []
  accepted : List Qfi := []
  failed : List (Qfi × Cause) := []
  drb : List (Qfi × Nat) := []
  preempt : List (Qfi × List Arp) := []
  ies : List RespIe := []
  upAct : Option UpAct := none
  deriving Repr, Inhabited, BEq

inductive ModAns where
  | ok (o : ModOk)
  | fail (c : Cause)
  deriving Repr, Inhabited, BEq

/-- Result of the checks on a Modify Request item. -/
inductive ModPre where
  | rejected (c : Cause)
  | admitted (t : ModTransfer) (preFailed : List (Qfi × Cause))
  deriving Repr, Inhabited, BEq

/-- Checks on arrival of a Modify Request item. A flow present in both the add
or modify list and the release list is reported as failed and is not released
(clause 8.2.3.4). -/
@[req "REQ-38413-8.2.3.4-001" "REQ-38413-8.2.3.4-002" "REQ-38413-8.2.3.4-003"
  "REQ-38413-8.2.3.4-004" "REQ-38413-8.2.3.4-005" "REQ-38413-8.2.3.4-006"
  "REQ-38413-8.2.3.2-060" "REQ-38413-8.2.3.2-014" "REQ-38413-8.2.3.2-037"]
def precheckModify (cfg : GnbCfg) (known dups : List PsId) (it : Item) : ModPre :=
  if dups.contains it.id then .rejected cfg.causes.duplicateId
  else if !known.contains it.id then .rejected cfg.causes.unknownId
  else match cfg.codec.decMod it.transfer with
  | none => .rejected cfg.causes.undecodable
  | some t =>
    let both := t.add.filter fun f => t.release.contains f.qfi
    let bad := t.add.filterMap fun f =>
      if t.release.contains f.qfi then some (f.qfi, cfg.causes.conflictingFlow)
      else (flowFault cfg f).map (f.qfi, ·)
    let ok := t.add.filter fun f =>
      !(t.release.contains f.qfi) && (flowFault cfg f).isNone
    .admitted { t with add := ok, release := t.release.filter fun q => !both.any (·.qfi == q) } bad

/-- Response IEs of a Modify Response transfer. -/
@[req "REQ-38413-8.2.3.2-009" "REQ-38413-8.2.3.2-011" "REQ-38413-8.2.3.2-013"
  "REQ-38413-8.2.3.2-019" "REQ-38413-8.2.3.2-020" "REQ-38413-8.2.3.2-025"
  "REQ-38413-8.2.3.2-056" "REQ-38413-8.2.3.2-062" "REQ-38413-8.2.3.2-063"
  "REQ-38413-8.2.3.2-072" "REQ-38413-8.2.3.2-073" "REQ-38413-8.2.3.2-041"
  "REQ-38413-8.2.3.2-036" "REQ-38413-8.2.3.2-034" "REQ-38413-8.2.3.2-068"
  "REQ-38413-8.2.3.2-067"]
def modRespIes (cfg : GnbCfg) (t : ModTransfer) (hasBearers : Bool) (o : ModOk) : List RespIe :=
  let fl := ReqIe.ofFlows t.add
  let upOk := t.ies.contains .userPlaneFailureIndication && cfg.supports .userPlaneFailureIndication
  let upAct := if upOk && (o.upAct != some .newTunnel || hasBearers) then o.upAct else none
  let forced :=
    (if t.ies.contains .dlTlContainer || fl .dlTlContainer then
      (if cfg.supports .dlTlContainer then [RespIe.uplinkTlContainer] else []) else []) ++
    (if (fl .pduSetQosParams || t.ies.contains .dlPduSetMarkingSupport) &&
        cfg.supports .pduSetQosParams then [RespIe.pduSetBasedHandlingIndicator] else []) ++
    (match upAct with
     | some .release => [RespIe.upFailureReportReleased]
     | some .move => [RespIe.upFailureReportMoved]
     | some .newTunnel => [RespIe.upFailureReportNewAddress]
     | none => [])
  let allowed :=
    onlyIf (fl .burstArrival || t.ies.contains .burstArrival) RespIe.anPdbUplink ++
    onlyIf (t.ies.contains .tscTraffic) RespIe.tscFeedback ++
    onlyIf (fl .altQosParamSet) RespIe.currentQosParaSetIndex ++
    onlyIf (fl .ecnRequest || t.ies.contains .ecnRequest) RespIe.ecnStatus ++
    onlyIf (t.ies.contains .redundantUlTnl) RespIe.redundantDlQosFlowPerTnl
  nodup (respIes allowed forced o.ies)

/-- The user plane failure action actually taken (clause 8.2.3.2). -/
def upActOf (cfg : GnbCfg) (t : ModTransfer) (hasBearers : Bool) (o : ModOk) : Option UpAct :=
  if t.ies.contains .userPlaneFailureIndication && cfg.supports .userPlaneFailureIndication &&
      (o.upAct != some .newTunnel || hasBearers) then o.upAct else none

inductive ModSettled where
  | success (res : ModRes) (sess : Sess) (victims : List Arp) (up : Option UpAct)
  | failure (c : Cause)
  deriving Repr, Inhabited, BEq

/-- Move flows into the bearers proposed by the environment: a flow leaves its
old bearer, bearers left without flows are removed (clause 8.2.3.2). -/
def mergeBearers (old new : List Bearer) : List Bearer :=
  let moved := new.flatMap (·.flows)
  let kept := restrictBearers old fun q => !moved.contains q
  -- a new bearer with the TNL of an old one replaces it
  let kept := kept.filter fun b => !new.any (·.tnl == b.tnl)
  kept ++ new

/-- Settle the environment's answer for a Modify Request item. On failure the
session keeps the configuration it had (the caller keeps the old context). -/
@[req "REQ-38413-8.2.3.2-002" "REQ-38413-8.2.3.2-004" "REQ-38413-8.2.3.2-005"
  "REQ-38413-8.2.3.2-006" "REQ-38413-8.2.3.2-007" "REQ-38413-8.2.3.2-008"
  "REQ-38413-8.2.3.2-010" "REQ-38413-8.2.3.2-012" "REQ-38413-8.2.3.2-015"
  "REQ-38413-8.2.3.2-016" "REQ-38413-8.2.3.2-017" "REQ-38413-8.2.3.2-018"
  "REQ-38413-8.2.3.2-021" "REQ-38413-8.2.3.2-022" "REQ-38413-8.2.3.2-023"
  "REQ-38413-8.2.3.2-024" "REQ-38413-8.2.3.2-027" "REQ-38413-8.2.3.2-028"
  "REQ-38413-8.2.3.2-029" "REQ-38413-8.2.3.2-030" "REQ-38413-8.2.3.2-031"
  "REQ-38413-8.2.3.2-032" "REQ-38413-8.2.3.2-033" "REQ-38413-8.2.3.2-035"
  "REQ-38413-8.2.3.2-037" "REQ-38413-8.2.3.2-038" "REQ-38413-8.2.3.2-039"
  "REQ-38413-8.2.3.2-040" "REQ-38413-8.2.3.2-042" "REQ-38413-8.2.3.2-043"
  "REQ-38413-8.2.3.2-044" "REQ-38413-8.2.3.2-045" "REQ-38413-8.2.3.2-046"
  "REQ-38413-8.2.3.2-047" "REQ-38413-8.2.3.2-048" "REQ-38413-8.2.3.2-049"
  "REQ-38413-8.2.3.2-050" "REQ-38413-8.2.3.2-051" "REQ-38413-8.2.3.2-052"
  "REQ-38413-8.2.3.2-053" "REQ-38413-8.2.3.2-054" "REQ-38413-8.2.3.2-055"
  "REQ-38413-8.2.3.2-059" "REQ-38413-8.2.3.2-061" "REQ-38413-8.2.3.2-064"
  "REQ-38413-8.2.3.2-065" "REQ-38413-8.2.3.2-001"]
def settleModify (cfg : GnbCfg) (old : Sess) (snssai : Option Val) (t : ModTransfer)
    (preFailed : List (Qfi × Cause)) (a : ModAns) : ModSettled :=
  match a with
  | .fail c => .failure c
  | .ok o =>
    let allowBearer := fun (f : QosFlow) => f.ies.contains .flowUlTnl || t.ies.contains .addUlTnl ||
      o.upAct == some .newTunnel
    let movable := t.add.filter allowBearer |>.map (·.qfi)
    let bs := keepBearers (t.ies.contains .addUlTnl || o.upAct == some .newTunnel) movable o.bearers
    let existing := fun q => old.flows.find? (·.qfi == q)
    let drbOf := fun q => match o.drb.lookup q with
      | some d => some d | none => (existing q).bind (·.drb)
    let verdict := fun (f : QosFlow) =>
      match o.failed.lookup f.qfi with
      | some c => some c
      | none =>
        if !o.accepted.contains f.qfi then some cfg.causes.noResources
        else if !f.mbs && (drbOf f.qfi).isNone then some cfg.causes.noResources
        else if !preemptionOk f.arp ((o.preempt.lookup f.qfi).getD []) then
          some cfg.causes.noResources
        else none
    let okFlows := t.add.filter fun f => (verdict f).isNone
    let bad := t.add.filterMap fun f => (verdict f).map (f.qfi, ·)
    let okq := okFlows.map (·.qfi)
    let bs' := restrictBearers bs okq.contains
    let nothingElse := t.release.isEmpty && !t.aggMbr && t.security.isNone && t.ies.isEmpty
    if okFlows.isEmpty && (!t.add.isEmpty || !preFailed.isEmpty) && nothingElse then
      .failure (((preFailed ++ bad).head?.map (·.2)).getD cfg.causes.noResources)
    else
      let flows' := (old.flows.filter fun c => !okq.contains c.qfi && !t.release.contains c.qfi) ++
        okFlows.map fun f => f.ctx cfg (drbOf f.qfi)
      let rel := restrictBearers old.bearers fun q => !t.release.contains q
      let bearers := mergeBearers rel bs'
      let hasB := !bs'.isEmpty
      let res : ModRes := ⟨bs', okq, preFailed ++ bad, nodup (modRespIes cfg t hasB o)⟩
      let sec := match t.security, old.security with
        | some s, some p => some { p with maxIntDl := s.maxIntDl, maxIntUl := s.maxIntUl }
        | _, p => p
      let up := upActOf cfg t hasB o
      let bearers := if up == some .release then [] else bearers
      let flows' := if up == some .release then [] else flows'
      let ses : Sess := { old with
        ulTnl := t.ulTnlNew.getD old.ulTnl, aggMbr := old.aggMbr || t.aggMbr, security := sec,
        snssai := snssai.orElse fun _ => old.snssai, flows := flows', bearers := bearers,
        stored := old.stored ++ (keptIes cfg t.ies).filter fun i => !old.stored.contains i }
      .success res ses ((okFlows.flatMap fun f => (o.preempt.lookup f.qfi).getD [])) up

/-! ## PDU Session Resource Notify (clause 8.2.4) -/

/-- Remove released QoS flows from a session; bearers left without flows
disappear (clause 8.2.4.2: the NG-U UP TNL information is available again). -/
@[req "REQ-38413-8.2.4.2-004" "REQ-38413-8.2.3.2-023" "REQ-38413-8.2.3.2-032"]
def Sess.dropFlows (s : Sess) (qs : List Qfi) : Sess :=
  { s with flows := s.flows.filter (fun c => !qs.contains c.qfi),
           bearers := restrictBearers s.bearers fun q => !qs.contains q }

/-- Content of a Notify Transfer cleaned up as the procedure text requires: the
notification list only for GBR flows of the session; the alternative parameter
set index and the TSC feedback only for flows that are not fulfilled
anymore. -/
@[req "REQ-38413-8.2.4.2-002" "REQ-38413-8.2.4.2-003" "REQ-38413-8.2.4.2-005"
  "REQ-38413-8.2.4.2-006" "REQ-38413-8.2.4.2-007" "REQ-38413-8.2.4.2-008"]
def cleanNotify (s : Sess) (n : NotifyTr) : NotifyTr :=
  let nl := n.notify.filter fun f => s.flows.any fun c => c.qfi == f.qfi && c.gbr
  { released := n.released.filter fun p => s.flows.any (·.qfi == p.1),
    notify := nl.map fun f =>
      if f.fulfilled then { f with altIndex := false, tscFeedback := false } else f,
    feedback := n.feedback }

def NotifyTr.isEmpty (n : NotifyTr) : Bool :=
  n.released.isEmpty && n.notify.isEmpty && n.feedback.isEmpty

/-! ## PDU Session Resource Modify Indication (clause 8.2.5) -/

/-- The Modify Indication transfer: only bearers with at least one flow are
included (clause 8.2.5.2). -/
@[req "REQ-38413-8.2.5.2-004"]
def cleanModInd (t : ModIndTr) : ModIndTr :=
  { t with bearers := t.bearers.filter fun b => !b.flows.isEmpty }

end FiveGLean.TS38413.PduSession
