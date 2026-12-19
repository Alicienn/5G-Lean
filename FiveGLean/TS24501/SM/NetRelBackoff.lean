/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetRelCore

/-!
# TS 24.501 clause 6.3.3.3: back-off timers and the PDU SESSION RELEASE COMMAND

What the UE does to its back-off timers when the PDU SESSION RELEASE COMMAND arrives, on the
table `ModRel.Table` of clause 6.4.2 (T3396, T3584, T3585) and on the extra timers of cause #29
(`AuthEntry`):

* a command without Back-off timer value IE, or with #39 (the value is then ignored), stops the
  timers T3585, T3396 and T3584 of the PDU session (`stopT`); for an emergency PDU session a timer
  associated with "no DNN" or "no S-NSSAI" is never stopped (`exempt`);
* #26, #67 and #69 with a Back-off timer value IE: the associated timer is stopped, then started
  (neither zero nor deactivated), deactivated, or left stopped (zero) (`onCommand`), with the
  scope of `scopeOf` (all PLMNs or equivalent SNPNs, or the registered one);
* #29 with a Back-off timer value IE: a timer for the PDU session establishment procedure per
  [PLMN or SNPN, DNN, (mapped) S-NSSAI] combination, as provided by the UE (`onAuth`,
  `authBlocks`);
* no timer is stopped by a PLMN or SNPN change, an inter-system change or the registration over
  another access (`event`).

The S-NSSAI of `Ctx.key` is the (mapped) S-NSSAI that identifies the PDU session (the mapped
HPLMN or subscribed SNPN S-NSSAI where the clause says so); `Ctx.net` is the PLMN, or the SNPN
together with the selected entry of the "list of subscriber data" or the selected PLMN
subscription.
-/

namespace FiveGLean.TS24501.SM.NetRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- The back-off related part of a command as a `ModRel.Reject`. -/
def Cmd.reject (c : Cmd) : Reject :=
  { cause := c.cause, value := c.backoff, abo := c.congestionAbo.getD false }

/-- The timer `k` of the PDU session of `c` has the same DNN, S-NSSAI or both as the entry key. -/
def compEq (k : BoKind) (e c : SessKey) : Bool :=
  match k with
  | .t3396 => e.dnn == c.dnn
  | .t3585 => e.snssai == c.snssai
  | .t3584 => e.dnn == c.dnn && e.snssai == c.snssai
  | .generic => false

/-- For an emergency PDU session the timers associated with no DNN (T3396, T3584) or no S-NSSAI
(T3585) are not stopped. -/
def exempt (k : BoKind) (c : SessKey) : Bool :=
  c.emergency && (match k with
    | .t3396 | .t3584 => c.dnn.isNone
    | .t3585 => c.snssai.isNone
    | .generic => false)

/-- Does stopping the timer `k` associated with the session of `c` include the entry `e`: same
components, applied for all networks or the registered one, and for T3585 the access of the
command or both accesses? -/
def hit (c : Ctx) (k : BoKind) (e : ModRel.BoEntry) : Bool :=
  e.kind == k && compEq k e.key c.key && (e.scope == .allNets || e.net == c.net) &&
    (k != .t3585 || e.access.isNone || e.access == some c.access)

/-- Stop the timer `k` associated with the PDU session of `c` (running or deactivated). -/
def stopT (c : Ctx) (k : BoKind) (t : Table) : Table :=
  if exempt k c.key then t else t.filter fun e => !hit c k e

/-- Stop T3585, T3396 and T3584 of the PDU session. -/
@[req "REQ-24501-6.3.3.3-019" "REQ-24501-6.3.3.3-020" "REQ-24501-6.3.3.3-021"
  "REQ-24501-6.3.3.3-022" "REQ-24501-6.3.3.3-023" "REQ-24501-6.3.3.3-024"
  "REQ-24501-6.3.3.3-025" "REQ-24501-6.3.3.3-026" "REQ-24501-6.3.3.3-027"
  "REQ-24501-6.3.3.3-028" "REQ-24501-6.3.3.3-029" "REQ-24501-6.3.3.3-030"
  "REQ-24501-6.3.3.3-032" "REQ-24501-6.3.3.3-033" "REQ-24501-6.3.3.3-034"
  "REQ-24501-6.3.3.3-035" "REQ-24501-6.3.3.3-040" "REQ-24501-6.3.3.3-041"
  "REQ-24501-6.3.3.3-044" "REQ-24501-6.3.3.3-046" "REQ-24501-6.3.3.3-057"
  "REQ-24501-6.3.3.3-058" "REQ-24501-6.3.3.3-059" "REQ-24501-6.3.3.3-060"
  "REQ-24501-6.3.3.3-061" "REQ-24501-6.3.3.3-062" "REQ-24501-6.3.3.3-063"
  "REQ-24501-6.3.3.3-064" "REQ-24501-6.3.3.3-071" "REQ-24501-6.3.3.3-073"
  "REQ-24501-6.3.3.3-075" "REQ-24501-6.3.3.3-077" "REQ-24501-6.3.3.3-079"
  "REQ-24501-6.3.3.3-081" "REQ-24501-6.3.3.3-083" "REQ-24501-6.3.3.3-085"
  "REQ-24501-6.3.3.3-095" "REQ-24501-6.3.3.3-096" "REQ-24501-6.3.3.3-097"
  "REQ-24501-6.3.3.3-098" "REQ-24501-6.3.3.3-103" "REQ-24501-6.3.3.3-104"
  "REQ-24501-6.3.3.3-107" "REQ-24501-6.3.3.3-109"]
def stopAll (c : Ctx) (t : Table) : Table := stopT c .t3584 (stopT c .t3396 (stopT c .t3585 t))

/-- The reaction of the congestion timers `k` (#26: T3396, #67: T3584, #69: T3585) to the value:
the timer is stopped, and started or deactivated unless the value is zero. -/
@[req "REQ-24501-6.3.3.3-031" "REQ-24501-6.3.3.3-036" "REQ-24501-6.3.3.3-048"
  "REQ-24501-6.3.3.3-049" "REQ-24501-6.3.3.3-055" "REQ-24501-6.3.3.3-065"
  "REQ-24501-6.3.3.3-087" "REQ-24501-6.3.3.3-088" "REQ-24501-6.3.3.3-099"
  "REQ-24501-6.3.3.3-111" "REQ-24501-6.3.3.3-112" "REQ-24501-6.3.3.3-056"
  "REQ-24501-6.3.3.3-094"]
def congestion (c : Ctx) (r : Reject) (k : BoKind) (v : BoVal) (t : Table) : Table :=
  let t' := stopT c k t
  match congestionEntry c r k v with
  | some e => if exempt k c.key then t' else e :: t'
  | none => t'

/-- The table after a PDU SESSION RELEASE COMMAND (T3396, T3584, T3585): without Back-off timer
value IE or with #39 the three timers of the session are stopped (the value is ignored); with
the value, the timer of the cause is stopped and restarted as the value says. -/
def onCommand (c : Ctx) (cmd : Cmd) (t : Table) : Table :=
  let r := cmd.reject
  if cmd.cause == ModRel.Cause.reactivationRequested then stopAll c t
  else
    match cmd.backoff with
    | none => stopAll c t
    | some v =>
      match classify cmd.cause with
      | .congestion k => congestion c r k v t
      | _ => t

/-! ## Cause #29 -/

/-- A back-off timer started after cause #29: for the PDU session establishment procedure, per
[network, DNN, S-NSSAI] combination as provided by the UE (`none`: not provided). -/
structure AuthEntry where
  net : Nat
  dnn : Option Nat
  snssai : Option Nat
  status : BoStatus
  secs : Nat := 0
  deriving DecidableEq, Repr

/-- Cause #29 with a Back-off timer value IE: a value that is neither zero nor deactivated
starts the timer, a deactivated value starts it deactivated, zero starts nothing (the UE may
send again). A timer of the same combination is replaced. -/
@[req "REQ-24501-6.3.3.3-118" "REQ-24501-6.3.3.3-119" "REQ-24501-6.3.3.3-120"
  "REQ-24501-6.3.3.3-122" "REQ-24501-6.3.3.3-124" "REQ-24501-6.3.3.3-125"
  "REQ-24501-6.3.3.3-127" "REQ-24501-6.3.3.3-129" "REQ-24501-6.3.3.3-130"
  "REQ-24501-6.3.3.3-132" "REQ-24501-6.3.3.3-134" "REQ-24501-6.3.3.3-135"
  "REQ-24501-6.3.3.3-137" "REQ-24501-6.3.3.3-139" "REQ-24501-6.3.3.3-140"
  "REQ-24501-6.3.3.3-141" "REQ-24501-6.3.3.3-142" "REQ-24501-6.3.3.3-143"
  "REQ-24501-6.3.3.3-144" "REQ-24501-6.3.3.3-145" "REQ-24501-6.3.3.3-146"
  "REQ-24501-6.3.3.3-147" "REQ-24501-6.3.3.3-148" "REQ-24501-6.3.3.3-149"
  "REQ-24501-6.3.3.3-150" "REQ-24501-6.3.3.3-151" "REQ-24501-6.3.3.3-152"
  "REQ-24501-6.3.3.3-153"]
def onAuth (c : Ctx) (cmd : Cmd) (a : List AuthEntry) : List AuthEntry :=
  match cmd.cause == ModRel.Cause.authFailed, cmd.backoff with
  | true, some v =>
    let mk : BoVal → Option AuthEntry
      | .zero => none
      | .deactivated => some ⟨c.net, c.key.dnn, c.key.snssai, .deactivated, 0⟩
      | .secs n => some ⟨c.net, c.key.dnn, c.key.snssai, .running, n⟩
    match mk v with
    | some e => e :: a.filter fun x => !(x.net == c.net && x.dnn == c.key.dnn && x.snssai == c.key.snssai)
    | none => a
  | _, _ => a

/-- A timer of cause #29 prevents a PDU SESSION ESTABLISHMENT REQUEST for the same DNN and
S-NSSAI combination in the same network, as long as it is running or deactivated. -/
@[req "REQ-24501-6.3.3.3-121" "REQ-24501-6.3.3.3-123" "REQ-24501-6.3.3.3-126"
  "REQ-24501-6.3.3.3-128" "REQ-24501-6.3.3.3-131" "REQ-24501-6.3.3.3-133"
  "REQ-24501-6.3.3.3-136" "REQ-24501-6.3.3.3-138" "REQ-24501-6.3.3.3-139"
  "REQ-24501-6.3.3.3-140" "REQ-24501-6.3.3.3-141" "REQ-24501-6.3.3.3-142"
  "REQ-24501-6.3.3.3-143" "REQ-24501-6.3.3.3-144" "REQ-24501-6.3.3.3-145"
  "REQ-24501-6.3.3.3-146" "REQ-24501-6.3.3.3-147" "REQ-24501-6.3.3.3-148"
  "REQ-24501-6.3.3.3-149" "REQ-24501-6.3.3.3-150"]
def authBlocks (a : List AuthEntry) (net : Nat) (dnn snssai : Option Nat) : Bool :=
  a.any fun x => x.net == net && x.dnn == dnn && x.snssai == snssai

/-! ## Establishment and modification requests -/

/-- May the UE send the attempt? The back-off timers of the table, the timers of cause #29 (for
establishment requests) are checked; the exceptions of clause 6.4.2.1 are in `ModRel.Attempt`. -/
@[req "REQ-24501-6.3.3.3-037" "REQ-24501-6.3.3.3-038" "REQ-24501-6.3.3.3-042"
  "REQ-24501-6.3.3.3-043" "REQ-24501-6.3.3.3-066" "REQ-24501-6.3.3.3-067"
  "REQ-24501-6.3.3.3-068" "REQ-24501-6.3.3.3-069" "REQ-24501-6.3.3.3-072"
  "REQ-24501-6.3.3.3-074" "REQ-24501-6.3.3.3-076" "REQ-24501-6.3.3.3-078"
  "REQ-24501-6.3.3.3-100" "REQ-24501-6.3.3.3-101" "REQ-24501-6.3.3.3-105"
  "REQ-24501-6.3.3.3-106"]
def attemptBlocked (stickyOn : Bool) (eqNet : Nat → Nat → Bool) (t : Table) (a : List AuthEntry)
    (att : Attempt) : Bool :=
  blocks stickyOn eqNet t att ||
    (att.msg == .estReq && authBlocks a att.net att.key.dnn att.key.snssai)

/-- Without a Back-off timer value IE, or with a zero value, the UE may send again. -/
@[req "REQ-24501-6.3.3.3-045" "REQ-24501-6.3.3.3-047" "REQ-24501-6.3.3.3-050"
  "REQ-24501-6.3.3.3-080" "REQ-24501-6.3.3.3-082" "REQ-24501-6.3.3.3-084"
  "REQ-24501-6.3.3.3-086" "REQ-24501-6.3.3.3-089" "REQ-24501-6.3.3.3-108"
  "REQ-24501-6.3.3.3-110" "REQ-24501-6.3.3.3-113"]
def mayResend (cmd : Cmd) : Bool :=
  match cmd.backoff with
  | none => true
  | some .zero => true
  | some _ => false

/-! ## Events -/

/-- The events that act on the timers of cause #29: expiry, switch off, USIM removal, update of the
SNPN entry; the PLMN or SNPN change, the inter-system change and the registration over another
access stop nothing. -/
def applyAuth (a : List AuthEntry) : BoEvent → List AuthEntry
  | .expired _ => a
  | .switchOff => []
  | .usimRemoved => []
  | .snpnEntryUpdated n => a.filter fun e => e.net != n
  | .recv _ => a
  | .plmnChange | .interSystemChange | .otherAccessRegistration => a

/-- The expiry of one timer of cause #29. -/
def expireAuth (a : List AuthEntry) (e : AuthEntry) : List AuthEntry := a.erase e

/-- The effect of an event on both tables. -/
@[req "REQ-24501-6.3.3.3-039" "REQ-24501-6.3.3.3-070" "REQ-24501-6.3.3.3-102"
  "REQ-24501-6.3.3.3-154"]
def event (t : Table) (a : List AuthEntry) (e : BoEvent) : Table × List AuthEntry :=
  (applyEvent t e, applyAuth a e)

/-- The value of a timer restarted after switch off and on, with the USIM and the SNPN entry
unchanged (`t1`: time remaining at switch off, `t`: time elapsed, `none` if unknown). -/
@[req "REQ-24501-6.3.3.3-051" "REQ-24501-6.3.3.3-052" "REQ-24501-6.3.3.3-053"
  "REQ-24501-6.3.3.3-054" "REQ-24501-6.3.3.3-090" "REQ-24501-6.3.3.3-091"
  "REQ-24501-6.3.3.3-092" "REQ-24501-6.3.3.3-093" "REQ-24501-6.3.3.3-114"
  "REQ-24501-6.3.3.3-115" "REQ-24501-6.3.3.3-116" "REQ-24501-6.3.3.3-117"]
def restoreTimer (t1 : Nat) (t : Option Nat) : Option Nat := restoreAfterPowerOff t1 t

end FiveGLean.TS24501.SM.NetRel
