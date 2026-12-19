/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstAbnUe

/-!
# TS 24.501 clauses 6.4.1.4.2 and 6.4.1.4.3: back-off timers of the UE after a reject

After a PDU SESSION ESTABLISHMENT REJECT (or an indication of the 5GMM sublayer) the UE keeps
back-off timers that forbid new requests:

* T3396 per DNN (cause #26, or DNN based congestion control);
* T3584 per [S-NSSAI, DNN] (cause #67);
* T3585 per S-NSSAI (cause #69);
* the general back-off timer per [PLMN or SNPN, DNN, S-NSSAI] for the other causes
  (clause 6.4.1.4.3), whose value is the Back-off timer value IE, or, for some causes without
  the IE, the SM Retry Timer value or 12 minutes.

All timers are entries of a `Store` (one entry per key). `tick` counts them down. Entries apply
to a set of networks (the registered one, all equivalent ones, or all). The events that stop
them are `switchOff` / `switchOn` (T3396, T3584 and T3585 are restarted with the remaining
time), `usimRemoved`, `snpnEntryUpdated`, `networkCommand`; a PLMN or SNPN change and an
inter-system change do not stop them (`plmnChange`).
-/

namespace FiveGLean.TS24501.SM.EstAbn

open FiveGLean.Spec FiveGLean.TS24501.IE.Sm

/-- The kind of a back-off timer. -/
inductive Kind where
  | t3396 | t3584 | t3585 | general
  deriving DecidableEq, Repr

/-- A network: a PLMN, or an SNPN with the selected entry of the "list of subscriber data" or
selected PLMN subscription. -/
inductive Net where
  | plmn (id : Nat)
  | snpn (id : Nat) (subscription : Nat)
  deriving DecidableEq, Repr

/-- The access types a timer applies to (T3585, CATBO bit). -/
inductive Access where
  | both | only3gpp | onlyNon3gpp
  deriving DecidableEq, Repr

/-- The state of a back-off timer. -/
inductive Status where
  | running (remaining : Nat)
  | deactivated
  deriving DecidableEq, Repr

/-- A back-off timer. `none` for a component of the key means "not provided". -/
structure Entry where
  kind : Kind
  dnn : Option Nat := none
  snssai : Option Nat := none
  /-- The networks the timer applies to; `none`: all. -/
  nets : Option (List Net) := some []
  access : Access := .both
  /-- Started or deactivated for N1 mode only (S1 mode re-attempt allowed). -/
  n1Only : Bool := false
  status : Status
  deriving DecidableEq, Repr

/-- The back-off timers of the UE. -/
abbrev Store := List Entry

/-- The request a timer is checked against. -/
structure Req where
  net : Net
  dnn : Option Nat := none
  snssai : Option Nat := none
  /-- The request type is "initial emergency request" or "existing emergency PDU session". -/
  emergency : Bool := false
  /-- The message is a PDU SESSION MODIFICATION REQUEST (otherwise an establishment request). -/
  modification : Bool := false
  /-- The modification is one of the exceptions of clause 6.4.2.1. -/
  exception : Bool := false
  access3gpp : Bool := true
  /-- The message is sent in N1 mode. -/
  n1 : Bool := true
  deriving Repr

/-- Same key: kind, DNN and S-NSSAI. -/
def Entry.sameKey (a b : Entry) : Bool :=
  a.kind == b.kind && a.dnn == b.dnn && a.snssai == b.snssai

/-- Does the timer apply in the network of the request? -/
def Entry.appliesTo (e : Entry) (n : Net) : Bool :=
  match e.nets with
  | none => true
  | some l => decide (n ∈ l)

/-- Does the timer apply to the access of the request? -/
def Entry.accessOk (e : Entry) (r : Req) : Bool :=
  match e.access with
  | .both => true
  | .only3gpp => r.access3gpp
  | .onlyNon3gpp => !r.access3gpp

/-- Does the timer (running or deactivated) forbid the request? The rules of the clauses: T3396
on the same DNN; T3584 on the same [S-NSSAI, DNN]; T3585 on the same S-NSSAI; the general timer
on the same DNN and S-NSSAI in an establishment request. Where the key has no DNN or no S-NSSAI,
emergency request types are not forbidden; the exceptions of clause 6.4.2.1 are not forbidden. -/
@[req "REQ-24501-6.4.1.4.2-007" "REQ-24501-6.4.1.4.2-008" "REQ-24501-6.4.1.4.2-012"
  "REQ-24501-6.4.1.4.2-013" "REQ-24501-6.4.1.4.2-035" "REQ-24501-6.4.1.4.2-036"
  "REQ-24501-6.4.1.4.2-037" "REQ-24501-6.4.1.4.2-038" "REQ-24501-6.4.1.4.2-041"
  "REQ-24501-6.4.1.4.2-043" "REQ-24501-6.4.1.4.2-045" "REQ-24501-6.4.1.4.2-047"
  "REQ-24501-6.4.1.4.2-067" "REQ-24501-6.4.1.4.2-068" "REQ-24501-6.4.1.4.2-072"
  "REQ-24501-6.4.1.4.2-073" "REQ-24501-6.4.1.4.3-004" "REQ-24501-6.4.1.4.3-006"
  "REQ-24501-6.4.1.4.3-009" "REQ-24501-6.4.1.4.3-011" "REQ-24501-6.4.1.4.3-014"
  "REQ-24501-6.4.1.4.3-016" "REQ-24501-6.4.1.4.3-019" "REQ-24501-6.4.1.4.3-021"
  "REQ-24501-6.4.1.4.3-023" "REQ-24501-6.4.1.4.3-024" "REQ-24501-6.4.1.4.3-026"
  "REQ-24501-6.4.1.4.3-027" "REQ-24501-6.4.1.4.3-029" "REQ-24501-6.4.1.4.3-030"
  "REQ-24501-6.4.1.4.3-032" "REQ-24501-6.4.1.4.3-033" "REQ-24501-6.4.1.4.3-048"
  "REQ-24501-6.4.1.4.3-050" "REQ-24501-6.4.1.4.3-053" "REQ-24501-6.4.1.4.3-055"
  "REQ-24501-6.4.1.4.3-114" "REQ-24501-6.4.1.4.3-117" "REQ-24501-6.4.1.4.3-120"]
def Entry.blocks (e : Entry) (r : Req) : Bool :=
  let emergencyExempt (missing : Bool) := r.emergency && missing
  let keyOk : Bool :=
    match e.kind with
    | .t3396 => e.dnn == r.dnn && !emergencyExempt e.dnn.isNone
    | .t3584 => e.dnn == r.dnn && e.snssai == r.snssai
        && !emergencyExempt (e.dnn.isNone || e.snssai.isNone)
    | .t3585 => e.snssai == r.snssai && !emergencyExempt e.snssai.isNone
    | .general => e.dnn == r.dnn && e.snssai == r.snssai && !r.modification
  keyOk && e.appliesTo r.net && e.accessOk r &&
    !(r.modification && r.exception) && !(e.n1Only && !r.n1)

/-- Is the request blocked by some timer of the store? -/
def Store.blocked (st : Store) (r : Req) : Bool := st.any (fun e => e.blocks r)

/-- The UE may send the request when no timer blocks it (the "may send another request" cases of
the clauses: timer stopped, zero, other DNN, S-NSSAI, network or key; emergency services allowed). -/
@[req "REQ-24501-6.4.1.4.2-015" "REQ-24501-6.4.1.4.2-017" "REQ-24501-6.4.1.4.2-020"
  "REQ-24501-6.4.1.4.2-049" "REQ-24501-6.4.1.4.2-051" "REQ-24501-6.4.1.4.2-053"
  "REQ-24501-6.4.1.4.2-055" "REQ-24501-6.4.1.4.2-058" "REQ-24501-6.4.1.4.2-075"
  "REQ-24501-6.4.1.4.2-077" "REQ-24501-6.4.1.4.2-082" "REQ-24501-6.4.1.4.3-035"
  "REQ-24501-6.4.1.4.3-037" "REQ-24501-6.4.1.4.3-038" "REQ-24501-6.4.1.4.3-058"
  "REQ-24501-6.4.1.4.3-059"]
def Store.mayRequest (st : Store) (r : Req) : Bool := !st.blocked r

/-! ## Starting, stopping, counting down -/

/-- Stop the timers with the key of `e` (running or deactivated). -/
def Store.stopKey (st : Store) (e : Entry) : Store := st.filter (fun x => !x.sameKey e)

/-- Start `e`: stop the timers of the same key first, then add it. -/
@[req "REQ-24501-6.4.1.4.2-002" "REQ-24501-6.4.1.4.2-003" "REQ-24501-6.4.1.4.2-006"
  "REQ-24501-6.4.1.4.2-026" "REQ-24501-6.4.1.4.2-027" "REQ-24501-6.4.1.4.2-028"
  "REQ-24501-6.4.1.4.2-029" "REQ-24501-6.4.1.4.2-030" "REQ-24501-6.4.1.4.2-031"
  "REQ-24501-6.4.1.4.2-034" "REQ-24501-6.4.1.4.2-064" "REQ-24501-6.4.1.4.2-065"
  "REQ-24501-6.4.1.4.2-066" "REQ-24501-6.4.1.4.2-004" "REQ-24501-6.4.1.4.2-005"
  "REQ-24501-6.4.1.4.2-032" "REQ-24501-6.4.1.4.2-033"]
def Store.start (st : Store) (e : Entry) : Store := st.stopKey e ++ [e]

/-- Deactivate: stop the same key and add a deactivated timer. -/
@[req "REQ-24501-6.4.1.4.2-010" "REQ-24501-6.4.1.4.2-011" "REQ-24501-6.4.1.4.2-070"
  "REQ-24501-6.4.1.4.2-071"]
def Store.deactivate (st : Store) (e : Entry) : Store :=
  st.stopKey e ++ [{ e with status := .deactivated }]

/-- The value of a Back-off timer value IE (or of the value given by the 5GMM sublayer) applied to
an entry template: zero stops the timers of the key (the UE may send again), deactivated deactivates
and any other value starts it. The value is in ticks. -/
inductive Value where
  | zero | deactivated | ticks (n : Nat)
  deriving DecidableEq, Repr

/-- Apply a timer value. -/
@[req "REQ-24501-6.4.1.4.3-034" "REQ-24501-6.4.1.4.3-036" "REQ-24501-6.4.1.4.3-123"]
def Store.apply (st : Store) (e : Entry) : Value → Store
  | .zero => st.stopKey e
  | .deactivated => st.deactivate e
  | .ticks n => st.start { e with status := .running n }

/-- One tick: running timers count down and expire at zero. -/
def Store.tick (st : Store) : Store :=
  st.filterMap fun e =>
    match e.status with
    | .running n => if n ≤ 1 then none else some { e with status := .running (n - 1) }
    | .deactivated => some e

/-- A PLMN change, an SNPN change or an inter-system change does not stop any back-off timer. -/
@[req "REQ-24501-6.4.1.4.2-009" "REQ-24501-6.4.1.4.2-039" "REQ-24501-6.4.1.4.2-069"
  "REQ-24501-6.4.1.4.3-056" "REQ-24501-6.4.1.4.3-057"]
def Store.networkChange (st : Store) : Store := st

/-! ## Events that stop timers -/

/-- The USIM is removed: all timers are stopped. -/
@[req "REQ-24501-6.4.1.4.3-023" "REQ-24501-6.4.1.4.3-084" "REQ-24501-6.4.1.4.3-088"]
def Store.usimRemoved (_ : Store) : Store := []

/-- The entry of the list of subscriber data (or selected PLMN subscription) of an SNPN is updated:
timers of that SNPN subscription are stopped. -/
@[req "REQ-24501-6.4.1.4.3-089" "REQ-24501-6.4.1.4.3-107"]
def Store.snpnEntryUpdated (st : Store) (id sub : Nat) : Store :=
  st.filter fun e => !(e.nets == some [Net.snpn id sub])

/-- A PDU SESSION MODIFICATION COMMAND or PDU SESSION AUTHENTICATION COMMAND for the same DNN
and S-NSSAI stops the timers of the key (T3396, T3584, T3585). -/
@[req "REQ-24501-6.4.1.4.2-014" "REQ-24501-6.4.1.4.2-016" "REQ-24501-6.4.1.4.2-040"
  "REQ-24501-6.4.1.4.2-042" "REQ-24501-6.4.1.4.2-044" "REQ-24501-6.4.1.4.2-046"
  "REQ-24501-6.4.1.4.2-048" "REQ-24501-6.4.1.4.2-050" "REQ-24501-6.4.1.4.2-052"
  "REQ-24501-6.4.1.4.2-054" "REQ-24501-6.4.1.4.2-074" "REQ-24501-6.4.1.4.2-076"]
def Store.networkCommand (st : Store) (dnn snssai : Option Nat) : Store :=
  st.filter fun e =>
    !((e.kind == .t3396 && e.dnn == dnn) || (e.kind == .t3584 && e.dnn == dnn && e.snssai == snssai)
      || (e.kind == .t3585 && e.snssai == snssai))

/-- Switch off: running T3396, T3584 and T3585 are saved with their remaining time; every other
timer is lost. -/
def Store.switchOff (st : Store) : List Entry :=
  st.filter fun e => e.kind != .general && match e.status with
    | .running _ => true
    | .deactivated => false

/-- The remaining time of a saved timer. -/
def Entry.remaining (e : Entry) : Nat :=
  match e.status with
  | .running n => n
  | .deactivated => 0

/-- Switch on: if the USIM is the same and the entry of the list of subscriber data is not
updated, each saved timer with remaining time `t1` is restarted with `t1 - t` when `t1 > t`
(`t` the time elapsed), or with `t1` when the UE cannot determine `t` (`elapsed = none`). -/
@[req "REQ-24501-6.4.1.4.2-021" "REQ-24501-6.4.1.4.2-022" "REQ-24501-6.4.1.4.2-023"
  "REQ-24501-6.4.1.4.2-024" "REQ-24501-6.4.1.4.2-059" "REQ-24501-6.4.1.4.2-060"
  "REQ-24501-6.4.1.4.2-061" "REQ-24501-6.4.1.4.2-062" "REQ-24501-6.4.1.4.2-083"
  "REQ-24501-6.4.1.4.2-084" "REQ-24501-6.4.1.4.2-085"]
def Store.switchOn (saved : List Entry) (elapsed : Option Nat) (usimSame : Bool)
    (entryUpdated : Entry → Bool) : Store :=
  if !usimSame then [] else
  saved.filterMap fun e =>
    if entryUpdated e then none else
    match elapsed with
    | none => some e
    | some t => if e.remaining > t then some { e with status := .running (e.remaining - t) }
        else none

/-- Inter-system change in the HPLMN or an EHPLMN: the configured SM_RetryAtRATChange value
(`allow`, per timer) tells whether a running general timer does not prevent the request in the other
system; such timers are stopped. -/
@[req "REQ-24501-6.4.1.4.3-066"]
def Store.interSystemChange (st : Store) (inHplmnOrEhplmn : Bool) (allow : Entry → Bool) : Store :=
  if inHplmnOrEhplmn then st.filter (fun e => !(e.kind == .general && allow e)) else st

/-- After a reject without Re-attempt indicator for #8, #32, #33, #70 or #27, the UE may decide
(implementation option, `choice`) not to automatically send the request in a new equivalent PLMN
or SNPN with the same PDU session type. -/
@[req "REQ-24501-6.4.1.4.3-060" "REQ-24501-6.4.1.4.3-061" "REQ-24501-6.4.1.4.3-062"
  "REQ-24501-6.4.1.4.3-063" "REQ-24501-6.4.1.4.3-064" "REQ-24501-6.4.1.4.3-065"]
def mayWithholdInEquivalent (cs : Cause5GSM) (hasReattemptIe : Bool) (choice : Bool) : Bool :=
  decide (cs.num ∈ [8, 32, 33, 70, 27]) && !hasReattemptIe && choice

/-! ## Reject handling -/

/-- Facts about the rejected request that the timers depend on. -/
structure RejInfo where
  net : Net
  /-- The networks of the equivalent PLMN or SNPN list (including `net`). -/
  equivalents : List Net := []
  dnn : Option Nat := none
  snssai : Option Nat := none
  emergency : Bool := false
  isMa : Bool := false
  access3gpp : Bool := true
  /-- The reject message includes the 5GSM congestion re-attempt indicator with ABO / CATBO. -/
  abo : Bool := false
  catbo : Bool := false
  /-- The Re-attempt indicator IE: allowed in S1 mode (RATC = 0) and in equivalent PLMNs
  (EPLMNC = 0). -/
  ratc : Bool := false
  eplmnc : Bool := false
  /-- The UE is registered in its HPLMN or in an EHPLMN. -/
  inHplmnOrEhplmn : Bool := true
  /-- A configured SM Retry Timer value (ticks), if any. -/
  smRetry : Option Nat := none
  /-- The UE operates in SNPN access operation mode. -/
  snpnMode : Bool := false
  deriving Repr

/-- The default back-off value of 12 minutes, in ticks of `tickSeconds` seconds. -/
def defaultBackoff (tickSeconds : Nat) : Nat := 720 / tickSeconds

/-- The value used when the reject carries no Back-off timer value IE for #8, #32, #33 (not MA),
#70 and #27: the configured SM Retry Timer value when the UE is in its HPLMN or an EHPLMN (not
in SNPN mode) or has one for the SNPN, otherwise 12 minutes. -/
@[req "REQ-24501-6.4.1.4.3-040" "REQ-24501-6.4.1.4.3-041" "REQ-24501-6.4.1.4.3-042"
  "REQ-24501-6.4.1.4.3-043" "REQ-24501-6.4.1.4.3-044" "REQ-24501-6.4.1.4.3-045"
  "REQ-24501-6.4.1.4.3-046" "REQ-24501-6.4.1.4.3-047" "REQ-24501-6.4.1.4.3-049"
  "REQ-24501-6.4.1.4.3-051" "REQ-24501-6.4.1.4.3-052" "REQ-24501-6.4.1.4.3-054"]
def smRetryValue (tickSeconds : Nat) (r : RejInfo) : Nat :=
  match r.smRetry with
  | some v => if r.snpnMode || r.inHplmnOrEhplmn then v else defaultBackoff tickSeconds
  | none => defaultBackoff tickSeconds

/-- Does the cause use the SM Retry Timer when the Back-off timer value IE is absent? -/
def usesSmRetry (cs : Cause5GSM) (isMa : Bool) : Bool :=
  decide (cs.num ∈ [8, 32, 70, 27]) || (cs.num == 33 && !isMa)

/-- The timer kind of a cause: #26 T3396, #67 T3584, #69 T3585, others the general timer. -/
def kindOf (cs : Cause5GSM) : Kind :=
  match cs.num with
  | 26 => .t3396
  | 67 => .t3584
  | 69 => .t3585
  | _ => .general

/-- The entry template for a reject: key components per kind, the networks it applies to (all, the
equivalent networks, or the registered network), the access type and the mode. -/
def entryFor (cs : Cause5GSM) (r : RejInfo) : Entry :=
  let k := kindOf cs
  let nets : Option (List Net) :=
    match k with
    | .t3584 | .t3585 => if r.abo then none else some [r.net]
    | .t3396 => some (if r.equivalents.isEmpty then [r.net] else r.equivalents)
    | .general => some (if r.eplmnc then [r.net] else (if r.equivalents.isEmpty then [r.net] else r.equivalents))
  { kind := k
    dnn := if k == .t3585 then none else r.dnn
    snssai := if k == .t3396 then none else r.snssai
    nets := nets
    access := if k == .t3585 && r.catbo then (if r.access3gpp then .only3gpp else .onlyNon3gpp) else .both
    n1Only := k == .general && !r.ratc
    status := .deactivated }

/-- The effect of a reject on the store: nothing when the directive says to ignore the Back-off
timer value IE; otherwise the timer for the value of the IE (`bo`), or for the SM Retry Timer value
or 12 minutes for the causes that use it when the IE is absent. Emergency requests without a DNN
(T3396), without an S-NSSAI (T3585), or without either (T3584) do not touch the timers of the
corresponding no-component key. -/
@[req "REQ-24501-6.4.1.4.2-001" "REQ-24501-6.4.1.4.2-025" "REQ-24501-6.4.1.4.2-063"
  "REQ-24501-6.4.1.4.2-056" "REQ-24501-6.4.1.4.2-057" "REQ-24501-6.4.1.4.2-078"
  "REQ-24501-6.4.1.4.2-079" "REQ-24501-6.4.1.4.2-080" "REQ-24501-6.4.1.4.2-081"
  "REQ-24501-6.4.1.4.2-018" "REQ-24501-6.4.1.4.2-019" "REQ-24501-6.4.1.4.3-001"
  "REQ-24501-6.4.1.4.3-002" "REQ-24501-6.4.1.4.3-003" "REQ-24501-6.4.1.4.3-005"
  "REQ-24501-6.4.1.4.3-007" "REQ-24501-6.4.1.4.3-008" "REQ-24501-6.4.1.4.3-010"
  "REQ-24501-6.4.1.4.3-012" "REQ-24501-6.4.1.4.3-013" "REQ-24501-6.4.1.4.3-015"
  "REQ-24501-6.4.1.4.3-017" "REQ-24501-6.4.1.4.3-018" "REQ-24501-6.4.1.4.3-020"
  "REQ-24501-6.4.1.4.3-067" "REQ-24501-6.4.1.4.3-068" "REQ-24501-6.4.1.4.3-069"
  "REQ-24501-6.4.1.4.3-070" "REQ-24501-6.4.1.4.3-022" "REQ-24501-6.4.1.4.3-025"
  "REQ-24501-6.4.1.4.3-028" "REQ-24501-6.4.1.4.3-031"]
def Store.onReject (st : Store) (tickSeconds : Nat) (cs : Cause5GSM) (r : RejInfo)
    (d : Directive) (bo : Option Value) : Store :=
  if d.ignoreBackoff then st else
  let e := entryFor cs r
  let missing := match e.kind with
    | .t3396 => e.dnn.isNone
    | .t3585 => e.snssai.isNone
    | .t3584 => e.dnn.isNone || e.snssai.isNone
    | .general => false
  if r.emergency && missing then st else
  let v : Option Value :=
    match bo with
    | some v => some v
    | none => if usesSmRetry cs r.isMa then some (.ticks (smRetryValue tickSeconds r)) else none
  match v with
  | none => st
  | some v =>
    let st' := if e.kind == .t3585 && !(r.catbo) then
        -- both accesses: stop any T3585 of the other access for the same S-NSSAI
        st.filter (fun x => !(x.kind == .t3585 && x.snssai == e.snssai && x.access != .both))
      else st
    Store.apply st' e v

/-- The 5GMM sublayer reports the request as not forwarded because the DNN is not supported or not
subscribed in a slice; `v` is the timer value it provides (`none`: no value). A missing value or a
deactivated one deactivates the timer; zero lets the UE send again. -/
@[req "REQ-24501-6.4.1.4.3-111" "REQ-24501-6.4.1.4.3-112" "REQ-24501-6.4.1.4.3-113"
  "REQ-24501-6.4.1.4.3-115" "REQ-24501-6.4.1.4.3-116" "REQ-24501-6.4.1.4.3-118"
  "REQ-24501-6.4.1.4.3-119" "REQ-24501-6.4.1.4.3-121" "REQ-24501-6.4.1.4.3-122"
  "REQ-24501-6.4.1.4.3-124" "REQ-24501-6.4.1.4.3-125"]
def Store.onDnnNotInSlice (st : Store) (r : RejInfo) (v : Option Value) : Store :=
  let e : Entry := { kind := .general, dnn := r.dnn, snssai := r.snssai, nets := some [r.net],
                     status := .deactivated }
  match v with
  | none => Store.deactivate st e
  | some v => Store.apply st e v

end FiveGLean.TS24501.SM.EstAbn
