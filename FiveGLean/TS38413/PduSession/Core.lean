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

/-- How the NG-RAN node reports a PDU session of which no QoS flow could be established, although
the session as such is not refused (the contested reading of clauses 8.2.1.4 and 8.2.3.4, see
`ambiguities.md` AMB-6301 and AMB-6302).
* `sessionFailure`: the session is reported as failed, with the Unsuccessful Transfer IE and a cause
  (`REQ-38413-8.2.1.2-063`, `REQ-38413-8.2.3.2-049`).
* `responseTransfer`: the session is reported with the Response Transfer IE that lists each requested
  QoS flow in its failed list (`REQ-38413-8.2.1.4-004`: "report the establishment of the
  corresponding QoS flow as failed in the PDU Session Resource Setup Response Transfer IE";
  `REQ-38413-8.2.1.2-065`, `REQ-38413-8.2.3.4-003`). The Setup Response Transfer then has no QoS flow
  per TNL information, which the ASN.1 module does not allow (`SIZE(1..maxnoofQosFlows)`); the
  `Codec` is responsible for the encoding of that content. -/
@[req "REQ-38413-8.2.1.4-004" "REQ-38413-8.2.1.2-063" "REQ-38413-8.2.1.2-065"
  "REQ-38413-8.2.3.2-049" "REQ-38413-8.2.3.4-003" "REQ-38413-8.2.3.4-004"]
inductive NoFlowReport where
  | sessionFailure
  | responseTransfer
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
  /-- Report of a session of a Setup Request in which no QoS flow is established (AMB-6301). -/
  noFlowSetup : NoFlowReport := .sessionFailure
  /-- Report of a session of a Modify Request in which no QoS flow could be added or modified and
  which has nothing else to modify (AMB-6302). -/
  noFlowModify : NoFlowReport := .sessionFailure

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
  /-- The UL NG-U UP TNL information of each transport bearer, as pairs
  (DL transport layer information of the bearer, UL transport layer information). -/
  ulOf : List (Tnl × Tnl) := []
  /-- The redundant NG-U transport bearers and their UL transport layer information. -/
  redBearers : List Bearer := []
  redUlOf : List (Tnl × Tnl) := []
  /-- The stored maximum integrity protected data rates (downlink, uplink). -/
  maxIntDl : Option Nat := none
  maxIntUl : Option Nat := none
  deriving Repr, Inhabited, BEq

/-- Maximum integrity protected data rates are enforced only when integrity
protection is performed (clause 8.2.1.2). -/
def Sess.enforcesMaxInt (s : Sess) : Bool :=
  s.integrityOn && (s.maxIntDl.isSome || s.maxIntUl.isSome)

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
  "REQ-38413-8.2.1.4-004" "REQ-38413-8.2.1.2-022" "REQ-38413-8.2.1.2-021" "REQ-38413-8.2.1.2-023"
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
    if cfg.noFlowSetup == .sessionFailure && ok.isEmpty &&
        bad.any (fun p => p.2 == cfg.causes.imsFallback) then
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
  /-- Redundant NG-U transport bearers (first: *Redundant QoS Flow per TNL
  Information*, others: *Additional Redundant DL QoS Flow per TNL Information*). -/
  redBearers : List Bearer := []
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

/-- The bearers kept from the environment's proposal: at most `max` bearers
(one per UL NG-U UP TNL information offered by the request), each flow at most
once and only if it was requested; empty bearers disappear. -/
def keepBearers (max : Nat) (requested : List Qfi) (bs : List Bearer) : List Bearer :=
  let bs := bs.take max
  let step := fun (acc : List Qfi × List Bearer) (b : Bearer) =>
    let fl := (dedup b.flows).filter fun q => requested.contains q && !acc.1.contains q
    (acc.1 ++ fl, if fl.isEmpty then acc.2 else acc.2 ++ [⟨b.tnl, fl⟩])
  (bs.foldl step ([], [])).2

def Bearer.restrict (b : Bearer) (keep : Qfi → Bool) : Bearer := ⟨b.tnl, b.flows.filter keep⟩

def restrictBearers (bs : List Bearer) (keep : Qfi → Bool) : List Bearer :=
  (bs.map (·.restrict keep)).filter fun b => !b.flows.isEmpty

/-- Pair the bearers with the UL NG-U UP TNL information they use: the one of a
QoS flow of the bearer if some flow carries it, else the next one of `pool`. -/
def assignUl (flowUl : Qfi → Option Tnl) : List Tnl → List Bearer → List (Tnl × Tnl)
  | _, [] => []
  | pool, b :: bs =>
    match b.flows.findSome? flowUl with
    | some u => (b.tnl, u) :: assignUl flowUl pool bs
    | none =>
      match pool with
      | [] => assignUl flowUl [] bs
      | u :: p => (b.tnl, u) :: assignUl flowUl p bs

/-- Integrity protection is performed for a session (clause 8.2.1.2): when
required, or when preferred and the node can. -/
def integrityPerformed (cfg : GnbCfg) (s : SecInd) : Bool :=
  s.integrity == .required || (s.integrity == .preferred && cfg.canIntegrity)

def cipherPerformed (cfg : GnbCfg) (s : SecInd) : Bool :=
  s.confidentiality == .required || (s.confidentiality == .preferred && cfg.canCipher)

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
    (match sec with
     | some s =>
         (if s.integrity == .preferred then
           [RespIe.integrityProtectionResult (integrityPerformed cfg s)] else []) ++
         (if s.confidentiality == .preferred then
           [RespIe.confidentialityProtectionResult (cipherPerformed cfg s)] else [])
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
    onlyIf (t.pduType == .ethernet && t.ies.contains .redundantPduSession) RespIe.globalRanNodeIdSecondary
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
  "REQ-38413-8.2.1.2-075" "REQ-38413-8.2.1.2-069" "REQ-38413-8.2.1.4-004"
  "REQ-38413-8.2.1.2-065" "REQ-38413-8.2.1.2-061"]
def settleSetup (cfg : GnbCfg) (id : PsId) (snssai : Option Val) (t : SetupTransfer)
    (preFailed : List (Qfi × Cause)) (a : SetupAns) : SetupSettled :=
  match a with
  | .fail c => .failure c
  | .ok o =>
    let reqd := t.flows.map (·.qfi)
    let bs := keepBearers (1 + t.addUl.length) reqd o.bearers
    let assigned := bs.flatMap (·.flows)
    let verdict := flowVerdict cfg assigned o.failed (fun q => o.drb.lookup q) o.preempt
    let okFlows := t.flows.filter fun f => (verdict f).isNone
    let bad := t.flows.filterMap fun f => (verdict f).map (f.qfi, ·)
    let okq := okFlows.map (·.qfi)
    let bs' := restrictBearers bs okq.contains
    -- redundant transmission (8.2.1.2-013, -014): the NG-RAN node shall include the
    -- Redundant QoS Flow per TNL Information, and may add additional redundant bearers
    let redOn := t.redUl.isSome && cfg.supports .redundantUlTnl
    let redMax := (if redOn then 1 else 0) +
      (if cfg.supports .addRedundantUlTnl then t.addRedUl.length else 0)
    let rbs := restrictBearers (keepBearers redMax reqd o.redBearers) okq.contains
    let sec := t.security
    let res : SetupRes := ⟨bs', preFailed ++ bad, setupRespIes cfg t o.ies, rbs⟩
    let ses : Sess := {
      id := id, ulTnl := t.ulTnl, pduType := t.pduType, aggMbr := t.aggMbr, security := sec,
      integrityOn := (match sec with | some s => integrityPerformed cfg s | none => false),
      cipherOn := (match sec with | some s => cipherPerformed cfg s | none => false),
      snssai := snssai,
      flows := okFlows.map fun f => f.ctx cfg (o.drb.lookup f.qfi), bearers := bs',
      stored := keptIes cfg t.ies,
      ulOf := assignUl (fun _ => none) (t.ulTnl :: t.addUl) bs',
      redBearers := rbs,
      redUlOf := assignUl (fun _ => none) (t.redUl.toList ++ t.addRedUl) rbs,
      maxIntDl := sec.bind (·.maxIntDl), maxIntUl := sec.bind (·.maxIntUl) }
    let victims := okFlows.flatMap fun f => (o.preempt.lookup f.qfi).getD []
    if okFlows.isEmpty then
      -- no QoS flow established: the two readings of AMB-6301
      match cfg.noFlowSetup with
      | .sessionFailure =>
        .failure (((preFailed ++ bad).head?.map (·.2)).getD cfg.causes.noResources)
      | .responseTransfer => .success res ses victims
    else if redOn && rbs.isEmpty then .failure cfg.causes.noResources
    else .success res ses victims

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
  /-- Redundant NG-U transport bearers allocated (clause 8.2.3.2). -/
  redBearers : List Bearer := []
  accepted : List Qfi := []
  failed : List (Qfi × Cause) := []
  drb : List (Qfi × Nat) := []
  preempt : List (Qfi × List Arp) := []
  ies : List RespIe := []
  /-- The alternative the node takes on a *User Plane Failure Indication* IE
  (clause 8.2.3.2: "perform one of the below actions"). An alternative that is not
  possible (a new tunnel without any DL NG-U UP TNL information, moving the flows
  without another existing tunnel) is replaced by `release`. -/
  upAct : UpAct := .release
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
def modRespIes (cfg : GnbCfg) (t : ModTransfer) (up : Option UpAct) (o : ModOk) : List RespIe :=
  let fl := ReqIe.ofFlows t.add
  let forced :=
    (if t.ies.contains .dlTlContainer || fl .dlTlContainer then
      (if cfg.supports .dlTlContainer then [RespIe.uplinkTlContainer] else []) else []) ++
    (if (fl .pduSetQosParams || t.ies.contains .dlPduSetMarkingSupport) &&
        cfg.supports .pduSetQosParams then [RespIe.pduSetBasedHandlingIndicator] else []) ++
    (match up with
     | some .release => [RespIe.upFailureReportReleased]
     | some .move => [RespIe.upFailureReportMoved]
     | some .newTunnel => [RespIe.upFailureReportNewAddress]
     | none => [])
  let allowed :=
    onlyIf (fl .burstArrival || t.ies.contains .burstArrival) RespIe.anPdbUplink ++
    onlyIf (t.ies.contains .tscTraffic) RespIe.tscFeedback ++
    onlyIf (fl .altQosParamSet) RespIe.currentQosParaSetIndex ++
    onlyIf (fl .ecnRequest || t.ies.contains .ecnRequest) RespIe.ecnStatus
  nodup (respIes allowed forced o.ies)

/-- The user plane failure action actually taken (clause 8.2.3.2): when the
*User Plane Failure Indication* IE is included and supported, the node performs
one of the three alternatives; `newTunnel` needs a new DL NG-U UP TNL
Information (`hasNew`) and `move` another existing tunnel (`hasOther`). -/
@[req "REQ-38413-8.2.3.2-038" "REQ-38413-8.2.3.2-040" "REQ-38413-8.2.3.2-041"]
def upActOf (cfg : GnbCfg) (t : ModTransfer) (hasNew hasOther : Bool) (o : ModOk) :
    Option UpAct :=
  match t.upFail with
  | none => none
  | some _ =>
    if !cfg.supports .userPlaneFailureIndication then none
    else some (match o.upAct with
      | .newTunnel => if hasNew then .newTunnel else .release
      | .move => if hasOther then .move else .release
      | .release => .release)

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

/-- Replace the UL transport layer information of the bearers identified by the
DL transport layer information of the pairs (UL, DL) of a modify list. -/
def updUl (m mods : List (Tnl × Tnl)) : List (Tnl × Tnl) :=
  m.map fun (dl, ul) => match mods.find? (·.2 == dl) with
    | some (u, _) => (dl, u)
    | none => (dl, ul)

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
  "REQ-38413-8.2.3.2-065" "REQ-38413-8.2.3.2-001" "REQ-38413-8.2.3.4-003"
  "REQ-38413-8.2.3.4-004" "REQ-38413-8.2.3.2-049" "REQ-38413-8.2.3.2-060"]
def settleModify (cfg : GnbCfg) (old : Sess) (snssai : Option Val) (t : ModTransfer)
    (preFailed : List (Qfi × Cause)) (a : ModAns) : ModSettled :=
  match a with
  | .fail c => .failure c
  | .ok o =>
    let wantsNew := t.upFail.isSome && cfg.supports .userPlaneFailureIndication &&
      o.upAct == .newTunnel
    let allowBearer := fun (f : QosFlow) => f.ulTnl.isSome || !t.addUl.isEmpty || wantsNew
    -- a new tunnel replaces the failed one and takes over its QoS flows
    let failedFlows := match t.upFail with
      | some uf => (old.bearers.filter (·.tnl == uf.dl)).flatMap (·.flows)
      | none => []
    let movable := (t.add.filter allowBearer |>.map (·.qfi)) ++ (if wantsNew then failedFlows else [])
    let bs := keepBearers (1 + t.addUl.length) movable o.bearers
    let assigned := bs.flatMap (·.flows)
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
        -- 8.2.3.2-024: the DL NG-U UP TNL Information is included for a flow that
        -- carries an UL NG-U UP TNL Information
        else if f.ulTnl.isSome && cfg.supports .flowUlTnl && !assigned.contains f.qfi then
          some cfg.causes.noResources
        else none
    let okFlows := t.add.filter fun f => (verdict f).isNone
    let bad := t.add.filterMap fun f => (verdict f).map (f.qfi, ·)
    let okq := okFlows.map (·.qfi)
    let bs' := restrictBearers bs fun q => okq.contains q || (wantsNew && failedFlows.contains q)
    -- redundant transport bearers (8.2.3.2-034, -036)
    let redMax := (if t.redUl.isSome && cfg.supports .redundantUlTnl then 1 else 0) +
      (if cfg.supports .addRedundantUlTnl then t.addRedUl.length else 0)
    let rbs := restrictBearers (keepBearers redMax (t.add.map (·.qfi)) o.redBearers) okq.contains
    let nothingElse := t.release.isEmpty && !t.aggMbr && t.security.isNone && t.ies.isEmpty &&
      t.upFail.isNone && t.ulTnlMod.isEmpty && t.redUlTnlMod.isEmpty
    if okFlows.isEmpty && (!t.add.isEmpty || !preFailed.isEmpty) && nothingElse &&
        cfg.noFlowModify == .sessionFailure then
      .failure (((preFailed ++ bad).head?.map (·.2)).getD cfg.causes.noResources)
    else
      let flows' := (old.flows.filter fun c => !okq.contains c.qfi && !t.release.contains c.qfi) ++
        okFlows.map fun f => f.ctx cfg (drbOf f.qfi)
      let rel := restrictBearers old.bearers fun q => !t.release.contains q
      let bearers := mergeBearers rel bs'
      let redBearers := mergeBearers (restrictBearers old.redBearers fun q => !t.release.contains q) rbs
      let hasB := !bs'.isEmpty
      let failDl := t.upFail.map (·.dl)
      let hasOther := old.bearers.any fun b => some b.tnl != failDl
      let up := upActOf cfg t hasB hasOther o
      let res : ModRes := ⟨bs', okq, preFailed ++ bad, nodup (modRespIes cfg t up o), rbs⟩
      -- UL transport layer information (8.2.3.2-029, -033, -035)
      let pool := (if up == some .newTunnel then (t.upFail.map (·.ul)).toList else []) ++ t.addUl
      let fresh := bs'.filter fun b => !old.ulOf.any (·.1 == b.tnl)
      let ulOf := updUl old.ulOf t.ulTnlMod ++
        assignUl (fun q => (t.add.find? (·.qfi == q)).bind (·.ulTnl)) pool fresh
      let freshR := rbs.filter fun b => !old.redUlOf.any (·.1 == b.tnl)
      let redUlOf := updUl old.redUlOf t.redUlTnlMod ++
        assignUl (fun _ => none) (t.redUl.toList ++ t.addRedUl) freshR
      let primary := old.bearers.head?.map (·.tnl)
      let ulTnl :=
        if up == some .newTunnel && primary == failDl && failDl.isSome then
          ((t.upFail.map (·.ul)).getD old.ulTnl)
        else match primary with
          | some d => ((t.ulTnlMod.find? (·.2 == d)).map (·.1)).getD old.ulTnl
          | none => old.ulTnl
      -- user plane failure (8.2.3.2-039): the failed tunnel is identified by its
      -- DL NG-U UP TNL information; its QoS flows are released with it
      let gone : List Tnl := if up == some .release || up == some .newTunnel then failDl.toList else []
      let goneFlows := if up == some .release then
        (bearers.filter fun b => gone.contains b.tnl).flatMap (·.flows) else []
      let bearers := bearers.filter fun b => !gone.contains b.tnl
      let redBearers := redBearers.filter fun b => !gone.contains b.tnl
      let flows' := flows'.filter fun c => !goneFlows.contains c.qfi
      -- Security Indication: only the maximum integrity protected data rates are updated
      let upd := t.security.isSome && cfg.canIntegrity
      let ses : Sess := { old with
        ulTnl := ulTnl, aggMbr := old.aggMbr || t.aggMbr,
        maxIntDl := if upd then (t.security.bind (·.maxIntDl)).orElse fun _ => old.maxIntDl
          else old.maxIntDl,
        maxIntUl := if upd then (t.security.bind (·.maxIntUl)).orElse fun _ => old.maxIntUl
          else old.maxIntUl,
        snssai := snssai.orElse fun _ => old.snssai, flows := flows', bearers := bearers,
        ulOf := ulOf.filter fun p => bearers.any (·.tnl == p.1),
        redBearers := redBearers,
        redUlOf := redUlOf.filter fun p => redBearers.any (·.tnl == p.1),
        stored := old.stored ++ (keptIes cfg t.ies).filter fun i => !old.stored.contains i }
      .success res ses ((okFlows.flatMap fun f => (o.preempt.lookup f.qfi).getD [])) up

/-! ## PDU Session Resource Notify (clause 8.2.4) -/

/-- Remove released QoS flows from a session; bearers left without flows
disappear (clause 8.2.4.2: the NG-U UP TNL information is available again). -/
@[req "REQ-38413-8.2.4.2-004" "REQ-38413-8.2.3.2-023" "REQ-38413-8.2.3.2-032"]
def Sess.dropFlows (s : Sess) (qs : List Qfi) : Sess :=
  { s with flows := s.flows.filter (fun c => !qs.contains c.qfi),
           bearers := restrictBearers s.bearers fun q => !qs.contains q }

/-- Clause 8.2.5.2: the NG-RAN node de-associates the DRB of the QoS flows whose
modification failed. The QoS flows stay in the UE context, without DRB and
without NG-U transport bearer. -/
@[req "REQ-38413-8.2.5.2-016"]
def Sess.deassociateDrb (s : Sess) (qs : List Qfi) : Sess :=
  { s with flows := s.flows.map fun c => if qs.contains c.qfi then { c with drb := none } else c,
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
