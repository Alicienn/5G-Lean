/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelCore

/-!
# TS 24.501 clauses 6.4.2.4.2 and 6.4.2.4.3: back-off timers after a PDU SESSION MODIFICATION
# REJECT

The congestion control causes #26, #67 and #69 start the timers T3396 (per DNN), T3584 (per
S-NSSAI and DNN) and T3585 (per S-NSSAI) (clause 6.4.2.4.2); the other causes with a Back-off
timer value IE start a back-off timer for the PDU session modification procedure per
[PLMN or SNPN, DNN, S-NSSAI] combination (clause 6.4.2.4.3). The three clauses repeat the same
pattern for the three timers, so one generic model covers them:

* `BoEntry` is a running or deactivated back-off timer with its `BoKind`, the identification of
  the PDU session it applies to (`SessKey`, projected to the components the timer is
  associated with), its scope (all PLMNs or equivalent SNPNs, or the registered one, with the
  network identity), the access (T3585) and the radio access technologies it applies to.
* Timers are not counted down here (NOTE 5 and NOTE 6 of clause 6.4.2.4.3: the back-off timer
  is a logical model; the 5GMM sublayer or the UE runs the real timers): `BoEvent.expired`
  removes a running entry.
* `onReject` is the reaction of the UE to the cause and the back-off value of a reject (or of
  the equivalent indications that the message was not forwarded); `blocks` says whether a new
  PDU SESSION ESTABLISHMENT REQUEST, PDU SESSION MODIFICATION REQUEST or CIoT user data over
  the control plane may be sent; `applyEvent` is the effect of the events that end a timer.
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.Spec

/-- The back-off timers. `generic` is "the back-off timer" of clause 6.4.2.4.3 (T3396 or a
different packet system specific timer, NOTE 6). -/
inductive BoKind where
  | t3396 | t3584 | t3585 | generic
  deriving DecidableEq, Repr

/-- The part of the session identification a timer is associated with: T3396 a DNN, T3584 an
[S-NSSAI, DNN] combination, T3585 an S-NSSAI, the generic back-off timer both. -/
def BoKind.proj : BoKind → SessKey → SessKey
  | .t3396, k => { dnn := k.dnn, emergency := k.emergency }
  | .t3585, k => { snssai := k.snssai, emergency := k.emergency }
  | _, k => k

/-- A timer is associated with a missing DNN or S-NSSAI only if the request type was not an
emergency one. -/
def BoKind.keyValid : BoKind → SessKey → Bool
  | .t3396, k => k.dnn.isSome || !k.emergency
  | .t3584, k => k.dnn.isSome || !k.emergency
  | .t3585, k => !k.emergency
  | .generic, _ => true

/-- All PLMNs (or all equivalent SNPNs) or the registered PLMN (or SNPN). -/
inductive BoScope where
  | allNets | registered
  deriving DecidableEq, Repr

inductive BoStatus where
  | running | deactivated
  deriving DecidableEq, Repr

/-- The radio access technologies a back-off timer applies to. -/
inductive Rats where
  | n1Only | s1Only | both
  deriving DecidableEq, Repr

inductive Rat where
  | n1 | s1
  deriving DecidableEq, Repr

def Rats.allows : Rats → Rat → Bool
  | .both, _ => true
  | .n1Only, .n1 => true
  | .s1Only, .s1 => true
  | _, _ => false

/-- A back-off timer. `net` identifies the PLMN, or the SNPN with the selected entry of the
"list of subscriber data" or the selected PLMN subscription. -/
structure BoEntry where
  kind : BoKind
  key : SessKey
  scope : BoScope
  net : Nat
  access : Option Access := none
  status : BoStatus
  rats : Rats := .both
  /-- Started upon #32 or #33 without Re-attempt indicator IE (the implementation option of
  clause 6.4.2.4.3 applies). -/
  sticky : Bool := false
  /-- Started in S1 mode with "re-attempt in N1 mode not allowed": it covers the same DNN with
  any S-NSSAI. -/
  dnnOnly : Bool := false
  secs : Nat := 0
  deriving DecidableEq, Repr

abbrev Table := List BoEntry

/-- The back-off timer value: zero, deactivated, or a value in seconds (neither zero nor
deactivated). -/
inductive BoVal where
  | zero
  | deactivated
  | secs (n : Nat)
  deriving DecidableEq, Repr

/-- A configured value of zero seconds is "zero", other values are timer values. -/
def BoVal.ofSecs (n : Nat) : BoVal := if n = 0 then .zero else .secs n

/-- The situation of the UE when the reject (or the indication) is received. -/
structure Ctx where
  key : SessKey
  net : Nat
  equivNets : List Nat := []
  snpn : Bool := false
  supportsEqSnpn : Bool := false
  access : Access := .threeGpp
  deriving DecidableEq, Repr

/-- The back-off related contents of the reject. -/
structure Reject where
  cause : Nat
  /-- The Back-off timer value IE, or the value received from the 5GMM sublayer. -/
  value : Option BoVal := none
  /-- The ABO bit of the 5GSM congestion re-attempt indicator IE. -/
  abo : Bool := false
  hasReattemptInd : Bool := false
  /-- The Re-attempt indicator IE: re-attempt in an equivalent PLMN or SNPN not allowed. -/
  eplmnNotAllowed : Bool := false
  /-- The Re-attempt indicator IE: re-attempt in S1 mode allowed. -/
  s1Allowed : Bool := false
  /-- The access T3585 applies to (`none`: both accesses; clause 6.2.8). -/
  t3585Access : Option Access := none
  /-- The UE operates in SNPN access operation mode. -/
  snpnMode : Bool := false
  /-- Registered in the HPLMN or in a PLMN of the EHPLMN list. -/
  inHomePlmn : Bool := false
  /-- The SM Retry Timer value that applies (ME or USIM configuration), if configured. -/
  smRetry : Option Nat := none
  deriving DecidableEq, Repr

/-- How a reject cause is handled. -/
inductive Reaction where
  | congestion (k : BoKind)
  | ladn
  | ignoreBackoff
  | generic
  deriving DecidableEq, Repr

/-- The cases of clauses 6.4.2.4.2 and 6.4.2.4.3 by cause. -/
@[req "REQ-24501-6.4.2.4.3-001" "REQ-24501-6.4.2.4.3-041" "REQ-24501-6.4.2.4.3-044"
  "REQ-24501-6.4.2.4.3-046"]
def classify (c : Nat) : Reaction :=
  if c = 26 then .congestion .t3396
  else if c = 67 then .congestion .t3584
  else if c = 69 then .congestion .t3585
  else if c = 46 then .ladn
  else if c = 87 || c = 37 || c = 44 || c = 45 || c = 59 || c = 83 || c = 84 then .ignoreBackoff
  else .generic

/-- Clause 6.4.2.4.3: the back-off timer value for the causes #32 and #33: the configured SM
Retry Timer value when the UE is in SNPN access operation mode or registered in the HPLMN or
the EHPLMN list and a value is configured, 12 minutes otherwise. -/
@[req "REQ-24501-6.4.2.4.3-022" "REQ-24501-6.4.2.4.3-023" "REQ-24501-6.4.2.4.3-024"
  "REQ-24501-6.4.2.4.3-025" "REQ-24501-6.4.2.4.3-026" "REQ-24501-6.4.2.4.3-027"]
def retryTimerValue (snpnMode inHome : Bool) (configured : Option Nat) : Nat :=
  match configured with
  | some n => if snpnMode || inHome then n else 720
  | none => 720

/-- The value the back-off is started with in the generic case: the value of the reject, or for
the causes #32 and #33 without a Back-off timer value IE the SM Retry Timer value. -/
@[req "REQ-24501-6.4.2.4.3-021" "REQ-24501-6.4.2.4.3-022" "REQ-24501-6.4.2.4.3-023"
  "REQ-24501-6.4.2.4.3-024" "REQ-24501-6.4.2.4.3-025" "REQ-24501-6.4.2.4.3-026"
  "REQ-24501-6.4.2.4.3-027"]
def genericValue (r : Reject) : Option BoVal :=
  match r.value with
  | some v => some v
  | none =>
    if r.cause = 32 || r.cause = 33 then
      some (BoVal.ofSecs (retryTimerValue r.snpnMode r.inHomePlmn r.smRetry))
    else none

/-- The scope of a new timer. T3396 applies to all equivalent SNPNs when the UE supports them
(clause 6.4.2.4.2, T3396 items 030 and 031), T3584 and T3585 to all PLMNs or equivalent SNPNs
when the ABO bit says so. -/
@[req "REQ-24501-6.4.2.4.2-030" "REQ-24501-6.4.2.4.2-031" "REQ-24501-6.4.2.4.2-091"
  "REQ-24501-6.4.2.4.2-092" "REQ-24501-6.4.2.4.2-128" "REQ-24501-6.4.2.4.2-129"]
def scopeOf (c : Ctx) (r : Reject) : BoKind → BoScope
  | .t3396 => if c.snpn && c.supportsEqSnpn then .allNets else .registered
  | .t3584 | .t3585 => if r.abo then .allNets else .registered
  | .generic => .registered

/-- Does stopping the timer `kind` for the session of `c` include this entry (all PLMNs or the
registered one, and for T3585 the access of the reject or both accesses)? -/
def BoEntry.hits (c : Ctx) (kind : BoKind) (e : BoEntry) : Bool :=
  e.kind == kind && e.key == kind.proj c.key && (e.scope == .allNets || e.net == c.net)
    && (kind != .t3585 || e.access.isNone || e.access == some c.access)

/-- Stop the timer `kind` associated with the session of `c`. -/
def stopFor (c : Ctx) (kind : BoKind) (t : Table) : Table := t.filter fun e => !(e.hits c kind)

/-- The new entry of a congestion timer (T3396, T3584, T3585) for a value that is not zero. -/
def congestionEntry (c : Ctx) (r : Reject) (kind : BoKind) : BoVal → Option BoEntry
  | .zero => none
  | v =>
    if kind.keyValid c.key then
      some { kind := kind, key := kind.proj c.key, scope := scopeOf c r kind, net := c.net
             access := if kind == .t3585 then r.t3585Access else none
             status := if v == .deactivated then .deactivated else .running
             secs := match v with | .secs n => n | _ => 0 }
    else none

/-- The entries of the generic back-off timer: one for the current PLMN or SNPN, or one for
each network of the equivalent list when the Re-attempt indicator IE says that re-attempt in an
equivalent PLMN or SNPN is not allowed; for N1 mode only when re-attempt in S1 mode is
allowed in that case, for S1 and N1 mode otherwise. -/
@[req "REQ-24501-6.4.2.4.3-002" "REQ-24501-6.4.2.4.3-003" "REQ-24501-6.4.2.4.3-005"
  "REQ-24501-6.4.2.4.3-007" "REQ-24501-6.4.2.4.3-008" "REQ-24501-6.4.2.4.3-010"
  "REQ-24501-6.4.2.4.3-036" "REQ-24501-6.4.2.4.3-037" "REQ-24501-6.4.2.4.3-038"
  "REQ-24501-6.4.2.4.3-039"]
def genericEntries (c : Ctx) (r : Reject) : BoVal → List BoEntry
  | .zero => []
  | v =>
    let nets := if r.eplmnNotAllowed then (c.net :: c.equivNets).eraseDups else [c.net]
    nets.map fun n =>
      { kind := .generic, key := c.key, scope := .registered, net := n
        status := if v == .deactivated then .deactivated else .running
        rats := if r.eplmnNotAllowed && !r.s1Allowed then .both else .n1Only
        sticky := (r.cause == 32 || r.cause == 33) && !r.hasReattemptInd
        secs := match v with | .secs n => n | _ => 0 }

/-- What the UE does with a reject: the new table, whether the UE passes the cause to the
upper layers, and whether it waits for new LADN information. -/
structure Result where
  table : Table
  passCauseUp : Bool := false
  ladnWait : Bool := false
  deriving DecidableEq, Repr

/-- The reaction to a reject or to the indication that the message was not forwarded due to
congestion control (clauses 6.4.2.4.2 and 6.4.2.4.3). The Re-attempt indicator IE is ignored
for the congestion causes (T3585: its RATC and EPLMNC bits). A value that is neither zero nor
deactivated or a deactivated value stops the timer associated with the session first and
starts or deactivates it; the value zero stops it and the UE may send again; without value the
UE may send again. The causes #46, #87 and the QoS causes ignore the back-off value and the
re-attempt indicator. -/
@[req "REQ-24501-6.4.2.4.2-001" "REQ-24501-6.4.2.4.2-002" "REQ-24501-6.4.2.4.2-003"
  "REQ-24501-6.4.2.4.2-004" "REQ-24501-6.4.2.4.2-012" "REQ-24501-6.4.2.4.2-013"
  "REQ-24501-6.4.2.4.2-020" "REQ-24501-6.4.2.4.2-024" "REQ-24501-6.4.2.4.2-038"
  "REQ-24501-6.4.2.4.2-039" "REQ-24501-6.4.2.4.2-040" "REQ-24501-6.4.2.4.2-041"
  "REQ-24501-6.4.2.4.2-042" "REQ-24501-6.4.2.4.2-047" "REQ-24501-6.4.2.4.2-061"
  "REQ-24501-6.4.2.4.2-065" "REQ-24501-6.4.2.4.2-069" "REQ-24501-6.4.2.4.2-073"
  "REQ-24501-6.4.2.4.2-077" "REQ-24501-6.4.2.4.2-079" "REQ-24501-6.4.2.4.2-083"
  "REQ-24501-6.4.2.4.2-087" "REQ-24501-6.4.2.4.2-099" "REQ-24501-6.4.2.4.2-100"
  "REQ-24501-6.4.2.4.2-101" "REQ-24501-6.4.2.4.2-104" "REQ-24501-6.4.2.4.2-112"
  "REQ-24501-6.4.2.4.2-113" "REQ-24501-6.4.2.4.2-120" "REQ-24501-6.4.2.4.2-124"
  "REQ-24501-6.4.2.4.3-001" "REQ-24501-6.4.2.4.3-002" "REQ-24501-6.4.2.4.3-007"
  "REQ-24501-6.4.2.4.3-012" "REQ-24501-6.4.2.4.3-015" "REQ-24501-6.4.2.4.3-018"
  "REQ-24501-6.4.2.4.3-021" "REQ-24501-6.4.2.4.3-041" "REQ-24501-6.4.2.4.3-044"
  "REQ-24501-6.4.2.4.3-045" "REQ-24501-6.4.2.4.3-046" "REQ-24501-6.4.2.4.3-047"]
def onReject (c : Ctx) (r : Reject) (t : Table) : Result :=
  match classify r.cause with
  | .congestion k =>
    match r.value with
    | none => { table := t }
    | some v =>
      let t' := stopFor c k t
      { table := match congestionEntry c r k v with
                 | some e => e :: t'
                 | none => t' }
  | .ladn => { table := t, ladnWait := true }
  | .ignoreBackoff => { table := t, passCauseUp := true }
  | .generic =>
    match genericValue r with
    | none => { table := t }
    | some v =>
      let keep := t.filter fun e => !(e.kind == .generic && e.key == c.key && e.net == c.net)
      { table := genericEntries c r v ++ keep }

/-! ## What the UE may send -/

/-- A message or data the UE considers sending. `modReq exempt`: `exempt` for the requests
"identified in clause 6.4.2.1" (the indication of a change of 3GPP PS data off UE status). -/
inductive OutMsg where
  | estReq
  | modReq (exempt : Bool)
  | ciot
  deriving DecidableEq, Repr

/-- An attempt to send, in the network `net` over `rat`. -/
structure Attempt where
  key : SessKey
  msg : OutMsg
  net : Nat
  rat : Rat := .n1
  access : Access := .threeGpp
  deriving DecidableEq, Repr

/-- Does the timer `e` prevent this attempt? The congestion timers prevent PDU SESSION
ESTABLISHMENT REQUEST messages (except for emergency services), modification requests (except
the exempt ones) and CIoT user data; the generic back-off timer prevents modification requests.
A timer applies in its network (or in all of them), for its access and technologies, and with
the implementation option of clause 6.4.2.4.3 (`sticky`, `eqNet`) in an equivalent network. -/
@[req "REQ-24501-6.4.2.4.2-005" "REQ-24501-6.4.2.4.2-006" "REQ-24501-6.4.2.4.2-007"
  "REQ-24501-6.4.2.4.2-008" "REQ-24501-6.4.2.4.2-009" "REQ-24501-6.4.2.4.2-010"
  "REQ-24501-6.4.2.4.2-014" "REQ-24501-6.4.2.4.2-015" "REQ-24501-6.4.2.4.2-016"
  "REQ-24501-6.4.2.4.2-017" "REQ-24501-6.4.2.4.2-018" "REQ-24501-6.4.2.4.2-019"
  "REQ-24501-6.4.2.4.2-021" "REQ-24501-6.4.2.4.2-022" "REQ-24501-6.4.2.4.2-023"
  "REQ-24501-6.4.2.4.2-025" "REQ-24501-6.4.2.4.2-026" "REQ-24501-6.4.2.4.2-027"
  "REQ-24501-6.4.2.4.2-028" "REQ-24501-6.4.2.4.2-029" "REQ-24501-6.4.2.4.2-032"
  "REQ-24501-6.4.2.4.2-043" "REQ-24501-6.4.2.4.2-044" "REQ-24501-6.4.2.4.2-045"
  "REQ-24501-6.4.2.4.2-046" "REQ-24501-6.4.2.4.2-048" "REQ-24501-6.4.2.4.2-049"
  "REQ-24501-6.4.2.4.2-050" "REQ-24501-6.4.2.4.2-051" "REQ-24501-6.4.2.4.2-052"
  "REQ-24501-6.4.2.4.2-053" "REQ-24501-6.4.2.4.2-054" "REQ-24501-6.4.2.4.2-055"
  "REQ-24501-6.4.2.4.2-056" "REQ-24501-6.4.2.4.2-057" "REQ-24501-6.4.2.4.2-058"
  "REQ-24501-6.4.2.4.2-059" "REQ-24501-6.4.2.4.2-062" "REQ-24501-6.4.2.4.2-063"
  "REQ-24501-6.4.2.4.2-064" "REQ-24501-6.4.2.4.2-066" "REQ-24501-6.4.2.4.2-067"
  "REQ-24501-6.4.2.4.2-068" "REQ-24501-6.4.2.4.2-070" "REQ-24501-6.4.2.4.2-071"
  "REQ-24501-6.4.2.4.2-072" "REQ-24501-6.4.2.4.2-074" "REQ-24501-6.4.2.4.2-075"
  "REQ-24501-6.4.2.4.2-076" "REQ-24501-6.4.2.4.2-078" "REQ-24501-6.4.2.4.2-080"
  "REQ-24501-6.4.2.4.2-081" "REQ-24501-6.4.2.4.2-082" "REQ-24501-6.4.2.4.2-084"
  "REQ-24501-6.4.2.4.2-085" "REQ-24501-6.4.2.4.2-086" "REQ-24501-6.4.2.4.2-088"
  "REQ-24501-6.4.2.4.2-089" "REQ-24501-6.4.2.4.2-090" "REQ-24501-6.4.2.4.2-102"
  "REQ-24501-6.4.2.4.2-103" "REQ-24501-6.4.2.4.2-105" "REQ-24501-6.4.2.4.2-106"
  "REQ-24501-6.4.2.4.2-107" "REQ-24501-6.4.2.4.2-108" "REQ-24501-6.4.2.4.2-109"
  "REQ-24501-6.4.2.4.2-110" "REQ-24501-6.4.2.4.2-114" "REQ-24501-6.4.2.4.2-115"
  "REQ-24501-6.4.2.4.2-116" "REQ-24501-6.4.2.4.2-117" "REQ-24501-6.4.2.4.2-118"
  "REQ-24501-6.4.2.4.2-119" "REQ-24501-6.4.2.4.2-121" "REQ-24501-6.4.2.4.2-122"
  "REQ-24501-6.4.2.4.2-123" "REQ-24501-6.4.2.4.2-125" "REQ-24501-6.4.2.4.2-126"
  "REQ-24501-6.4.2.4.2-127" "REQ-24501-6.4.2.4.3-004" "REQ-24501-6.4.2.4.3-006"
  "REQ-24501-6.4.2.4.3-009" "REQ-24501-6.4.2.4.3-011" "REQ-24501-6.4.2.4.3-013"
  "REQ-24501-6.4.2.4.3-014" "REQ-24501-6.4.2.4.3-016" "REQ-24501-6.4.2.4.3-017"
  "REQ-24501-6.4.2.4.3-019" "REQ-24501-6.4.2.4.3-020" "REQ-24501-6.4.2.4.3-029"
  "REQ-24501-6.4.2.4.3-030" "REQ-24501-6.4.2.4.3-031" "REQ-24501-6.4.2.4.3-032"
  "REQ-24501-6.4.2.4.3-033" "REQ-24501-6.4.2.4.3-034" "REQ-24501-6.4.2.4.3-040"]
def BoEntry.blocks (stickyOn : Bool) (eqNet : Nat → Nat → Bool) (e : BoEntry) (a : Attempt) :
    Bool :=
  let netOk := e.scope == .allNets || e.net == a.net || (stickyOn && e.sticky && eqNet e.net a.net)
  let keyOk := if e.dnnOnly then e.key.dnn == a.key.dnn else e.key == e.kind.proj a.key
  let msgOk :=
    match e.kind, a.msg with
    | .generic, .modReq exempt => !exempt
    | .generic, _ => false
    | _, .estReq => !a.key.emergency
    | _, .modReq exempt => !exempt
    | _, .ciot => true
  netOk && keyOk && msgOk && e.rats.allows a.rat && (e.kind != .t3585 || e.access.isNone ||
    e.access == some a.access) && e.kind.keyValid a.key

/-- The UE is blocked from the attempt by some timer of the table. -/
def blocks (stickyOn : Bool) (eqNet : Nat → Nat → Bool) (t : Table) (a : Attempt) : Bool :=
  t.any fun e => e.blocks stickyOn eqNet a

/-! ## Events -/

/-- The events that end or keep a back-off timer. `recv` is the receipt of a PDU SESSION
MODIFICATION COMMAND, PDU SESSION AUTHENTICATION COMMAND or PDU SESSION RELEASE COMMAND without
Back-off timer value IE, or of a DL NAS TRANSPORT with a CIoT user data container without a
5GMM cause, for the session `key`. -/
inductive BoEvent where
  | expired (e : BoEntry)
  | switchOff
  | usimRemoved
  | snpnEntryUpdated (net : Nat)
  | recv (key : SessKey)
  | plmnChange
  | interSystemChange
  | otherAccessRegistration
  deriving DecidableEq, Repr

/-- The effect of an event on the table. A running timer expires; a deactivated timer ends when
the UE is switched off, the USIM is removed, the SNPN entry is updated, or the corresponding
message is received. The PLMN or SNPN change, the inter-system change and the registration
over another access do not stop any timer. Running congestion timers survive a switch off
(`restoreAfterPowerOff` gives the value); the generic back-off timers do not. -/
@[req "REQ-24501-6.4.2.4.2-011" "REQ-24501-6.4.2.4.2-034" "REQ-24501-6.4.2.4.2-060"
  "REQ-24501-6.4.2.4.2-111" "REQ-24501-6.4.2.4.3-028"]
def applyEvent (t : Table) : BoEvent → Table
  | .expired e => t.erase e
  | .switchOff => t.filter fun e => e.kind != .generic && e.status == .running
  | .usimRemoved => []
  | .snpnEntryUpdated n => t.filter fun e => e.net != n
  | .recv k => t.filter fun e => !(e.status == .deactivated && e.kind != .generic &&
      e.key == e.kind.proj k)
  | .plmnChange | .interSystemChange | .otherAccessRegistration => t

/-- The value a timer is restarted with after the UE was switched off and on again, when the
USIM and the SNPN entry did not change: with `t1` the time remaining at switch off and `t` the
time elapsed between switch off and switch on (`none` if the UE cannot determine it), the timer
is restarted with `t1 - t` if `t1 > t`; if `t1 ≤ t` it need not be restarted; if `t` is
unknown it is restarted with `t1`. -/
@[req "REQ-24501-6.4.2.4.2-033" "REQ-24501-6.4.2.4.2-034" "REQ-24501-6.4.2.4.2-035"
  "REQ-24501-6.4.2.4.2-036" "REQ-24501-6.4.2.4.2-094" "REQ-24501-6.4.2.4.2-095"
  "REQ-24501-6.4.2.4.2-096" "REQ-24501-6.4.2.4.2-097" "REQ-24501-6.4.2.4.2-131"
  "REQ-24501-6.4.2.4.2-132" "REQ-24501-6.4.2.4.2-133" "REQ-24501-6.4.2.4.2-134"]
def restoreAfterPowerOff (t1 : Nat) : Option Nat → Option Nat
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

/-- After a failed modification of a PDN connection established in S1 mode (the UE operates in
single-registration mode in a network supporting N26), the UE re-initiates the modification
after the expiry of the timer associated with the session. -/
@[req "REQ-24501-6.4.2.4.2-037" "REQ-24501-6.4.2.4.2-098" "REQ-24501-6.4.2.4.2-135"]
def reinitAfterExpiry (s1Pdn : Bool) (kind : BoKind) : Bool :=
  s1Pdn && kind != .generic

/-- The PDU session of a LADN, outside the LADN service area, after a reject with cause #46:
no modification request (except the PS data off indication) and no establishment request for
the LADN DNN while the UE waits for LADN information. -/
@[req "REQ-24501-6.4.2.4.3-042"]
def ladnMaySend (waiting outside : Bool) (exemptPsDataOff : Bool) : Bool :=
  !(waiting && outside) || exemptPsDataOff

/-- The UE does not indicate the PDU sessions for the LADN DNN in the Uplink data status IE
of a SERVICE REQUEST until the LADN information is provided. -/
@[req "REQ-24501-6.4.2.4.3-043"]
def ladnMayIndicate (waiting outside : Bool) : Bool := !(waiting && outside)

/-- After a back-off timer was started in S1 mode (NOTE 4, item b of the re-attempt rules):
when registered in the HPLMN or the EHPLMN list the UE applies the configured SM_RetryAtRATChange
value, if available, to decide whether it may attempt an EPS bearer resource procedure in S1
mode; otherwise the behaviour is unspecified (`none`). -/
@[req "REQ-24501-6.4.2.4.3-035"]
def s1AttemptAllowed (inHome : Bool) (smRetryAtRatChange : Option Bool) : Option Bool :=
  if inHome then smRetryAtRatChange else none

end FiveGLean.TS24501.SM.ModRel
