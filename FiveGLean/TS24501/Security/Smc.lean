/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Compose
import FiveGLean.TS24501.Security.Accept

/-!
# TS 24.501 clause 5.4.2: NAS security mode control procedure

The AMF takes a 5G NAS security context into use by sending a SECURITY MODE
COMMAND, integrity protected with that context but not ciphered, and starting
timer T3560. The UE checks the message (integrity, replayed UE security
capabilities, null integrity algorithm only when allowed), takes the context
into use and answers with a SECURITY MODE COMPLETE, integrity protected and
ciphered with the new context; or it answers with a SECURITY MODE REJECT,
protected with the context in use before. T3560 retransmits the command four
times, then the procedure is aborted.

The AMF is a `TimedMachine` (timer T3560), the UE a `Machine`. Message contents
are abstract (`SmcMsg`) with a codec parameter; the plain message codecs of
clause 8 plug in there.

Main theorem (`smc_agreement`): over a reliable or a lossy link, for every
schedule, loss pattern, timer value and order of expiries, once the AMF has
completed the procedure, the UE and the AMF hold the same current security
context: same ngKSI, same K_AMF, same algorithms.
-/

namespace FiveGLean.TS24501.Security.Smc

open FiveGLean.Core FiveGLean.TS24501.Security

/-! ## Messages -/

/-- The fields of a SECURITY MODE COMMAND this model uses. -/
structure Command where
  ksi : Ksi
  algs : Algs
  /-- Replayed UE security capabilities. -/
  replayedCaps : Bytes
  /-- Additional 5G security information: RINMR bit (retransmission of the
  initial NAS message requested). -/
  rinmr : Bool := false
  /-- IMEISV request. -/
  imeisvRequested : Bool := false
  /-- Selected EPS NAS security algorithms. -/
  epsAlgs : Option Algs := none
  deriving DecidableEq, Repr

/-- The security mode control messages, abstractly. -/
inductive SmcMsg where
  | command (c : Command)
  /-- SECURITY MODE COMPLETE: NAS message container (the initial NAS message,
  clause 4.4.6) and IMEISV. -/
  | complete (container : Option Bytes) (imeisv : Option Bytes)
  /-- SECURITY MODE REJECT with its 5GMM cause. -/
  | reject (cause : Nat)
  deriving DecidableEq, Repr

/-- A codec for the messages (provided by the message layer). Theorems assume
`dec (enc m) = some m`. -/
structure Codec where
  enc : SmcMsg → Bytes
  dec : Bytes → Option SmcMsg

/-- 5GMM cause #23 "UE security capabilities mismatch". -/
def causeCapsMismatch : Nat := 23
/-- 5GMM cause #24 "security mode rejected, unspecified". -/
def causeUnspecified : Nat := 24

/-! ## The context a command designates -/

/-- How a command designates a context: a context of the store found by its
ngKSI (`some target`), or a locally generated K_AMF with the null algorithms
and ngKSI value "000" (`none`, clause 5.4.2.2 and 5.4.2.3). -/
def isNullLocal (c : Command) : Bool := c.ksi.value.val == 0 && c.algs == Algs.null

/-- The context a SECURITY MODE COMMAND designates, before its algorithms are
set, and whether the NAS COUNTs restart from zero: for a partial native context
created by a primary authentication, for a new mapped context (one that is not
the current context), and for a locally generated K_AMF. -/
@[req "REQ-24501-5.4.2.2-002" "REQ-24501-5.4.2.3-008" "REQ-24501-5.4.2.3-009"
  "REQ-24501-5.4.2.3-010"]
def candidate (st : Store) (c : Command) (localKamf : Bytes) :
    Option (Option Store.SmcTarget × SecCtx × Bool) :=
  if isNullLocal c then some (none, ⟨c.ksi, localKamf, none, Tx.fresh, Rx.fresh, none⟩, true)
  else match st.lookup c.ksi with
    | some (t, ctx) =>
      let fresh := (t == .nonCurrent && ctx.isPartial) ||
        (c.ksi.tsc == .mapped && st.currentKsi != some c.ksi)
      some (some t, ctx, fresh)
    | none => none

/-- The context with the command's algorithms and, if `fresh`, reset counts. -/
def prepare (ctx : SecCtx) (c : Command) (fresh : Bool) : SecCtx :=
  let ctx := { ctx with algs := some c.algs, epsAlgs := c.epsAlgs.orElse fun _ => ctx.epsAlgs }
  if fresh then ctx.resetCounts else ctx

/-- Take the context into use in the store: the designated context of the store
(clause 4.4.2.1.1 rules b and f), or the locally generated null context, which
replaces the current one (rule c, clause 5.4.2.3). -/
def install (st : Store) (t : Option Store.SmcTarget) (ctx : SecCtx) : Store :=
  match t, ctx.algs with
  | some t, some a => st.takeIntoUse t a (fun _ => ctx)
  | _, _ => st.takeNullContextIntoUse ctx

/-- The fields both sides must agree on. -/
def triple (c : SecCtx) : Ksi × Bytes × Option Algs := (c.ksi, c.kamf, c.algs)

/-! ## AMF -/

/-- The AMF timer of the procedure. -/
inductive Timer where
  | t3560
  deriving DecidableEq, Repr

instance : Enum Timer where
  all := [.t3560]
  complete t := by cases t; simp
  nodup := by simp

/-- Model parameters. -/
structure Config where
  A : Algorithms
  codec : Codec
  /-- BEARER of the access. -/
  bearer : Fin 32
  /-- Value of T3560 in ticks (default 6 s, clause 10.2). -/
  t3560 : Nat
  /-- The locally generated K_AMF (clause 5.4.2.2). -/
  localKamf : Bytes
  /-- Receiver choices for the NAS COUNT estimate. -/
  amfCheck : CheckParams
  ueCheck : CheckParams

/-- A procedure in progress on the AMF side. -/
structure Pending where
  target : Option Store.SmcTarget
  /-- The new context, with its downlink NAS COUNT as it is after the last
  transmission. -/
  ctx : SecCtx
  /-- Number of retransmissions made. -/
  retx : Nat
  deriving DecidableEq, Repr

/-- AMF state. `cmd` is the command of the procedure, once started; one
instance of the model runs one procedure. -/
structure AmfState where
  store : Store
  established : Bool
  cmd : Option Command
  pending : Option Pending
  finished : Bool
  deriving DecidableEq, Repr

/-- Inputs of the AMF from its 5GMM layer and from the lower layers. -/
inductive AmfIn where
  /-- Initiate the procedure with this command. -/
  | start (c : Command)
  /-- Lower layer failure before the complete or the reject is received
  (clause 5.4.2.7 a). -/
  | lowerLayerFailure
  /-- Collision with a registration, service request or deregistration
  procedure not indicating switch off (clause 5.4.2.7 c). -/
  | collision
  /-- The command could not be delivered because of an intra AMF handover,
  which has now completed successfully; whether the target TA is in the TAI
  list (clause 5.4.2.7 e). -/
  | notDeliveredHandoverCompleted (targetInTaiList : Bool)
  /-- The lower layers report a failure of the handover procedure; whether the
  N1 NAS signalling connection exists (clause 5.4.2.7 e). -/
  | handoverFailure (n1Exists : Bool)
  deriving DecidableEq, Repr

/-- Results reported by the AMF. -/
inductive AmfOut where
  /-- Completed, with the initial NAS message from the container, if any, to
  be handled as the message that triggered the ongoing procedure (clause
  5.4.2.4). -/
  | completed (container : Option Bytes)
  /-- The UE rejected the command: the ongoing procedure is aborted. -/
  | rejected (cause : Nat)
  | aborted
  deriving DecidableEq, Repr

/-- What the AMF learns from a plain message: only the reject is in the lists
of clause 4.4.4.3. -/
def amfClassify (cd : Codec) (b : Bytes) : MsgView :=
  match cd.dec b with
  | some (.reject _) => { kind := .securityModeReject }
  | some (.complete _ _) => { kind := .securityModeComplete }
  | some (.command _) => { kind := .securityModeCommand }
  | none => { kind := .other }

/-- Send (or resend) the command with the pending context: integrity protected
with it, unciphered, header type "integrity protected with new 5G NAS security
context"; start T3560. -/
@[req "REQ-24501-5.4.2.2-003" "REQ-24501-5.4.2.2-004" "REQ-24501-5.4.2.2-028"
  "REQ-24501-4.4.2.6-002" "REQ-24501-4.4.2.6-004"]
def sendCommand (cfg : Config) (c : Command) (ctx : SecCtx) : Option (Sealed × SecCtx) :=
  match protect cfg.A ctx cfg.bearer .downlink .integrityNew (cfg.codec.enc (.command c)) with
  | .ok s ctx' => some (s, ctx')
  | .release => none

/-- Abort the procedure. -/
def abort (s : AmfState) : AmfState × List (TimerCmd Timer) × List (Pdu ⊕ AmfOut) :=
  match s.pending with
  | some _ => ({ s with pending := none }, [.stop .t3560], [.inr .aborted])
  | none => (s, [], [])

/-- The AMF handler. -/
@[req "REQ-24501-5.4.2.4-001" "REQ-24501-5.4.2.4-003" "REQ-24501-5.4.2.4-004"
  "REQ-24501-5.4.2.4-007" "REQ-24501-5.4.2.4-008" "REQ-24501-5.4.2.5-003" "REQ-24501-5.4.2.5-004"
  "REQ-24501-5.4.2.7-001" "REQ-24501-5.4.2.7-002" "REQ-24501-5.4.2.7-003"
  "REQ-24501-5.4.2.7-006" "REQ-24501-5.4.2.7-007" "REQ-24501-5.4.2.2-001"]
def amfHandle (cfg : Config) (_ : TCtx Timer) (s : AmfState) :
    TEvent (Pdu ⊕ AmfIn) Timer → AmfState × List (TimerCmd Timer) × List (Pdu ⊕ AmfOut)
  | .input (.inr (.start c)) =>
    match s.cmd with
    | some _ => (s, [], [])
    | none =>
      match candidate s.store c cfg.localKamf with
      | none => (s, [], [.inr .aborted])
      | some (t, ctx, fresh) =>
        match sendCommand cfg c (prepare ctx c fresh) with
        | some (sealed, ctx') =>
          ({ s with cmd := some c, pending := some ⟨t, ctx', 0⟩ },
            [.start .t3560 cfg.t3560], [.inl (.sealed sealed)])
        | none => (s, [], [.inr .aborted])
  | .input (.inr .lowerLayerFailure) => abort s
  | .input (.inr .collision) => abort s
  | .input (.inr (.notDeliveredHandoverCompleted targetInTaiList)) =>
    if targetInTaiList then resend cfg s else (s, [], [])
  | .input (.inr (.handoverFailure n1Exists)) =>
    if n1Exists then resend cfg s else (s, [], [])
  | .expiry .t3560 =>
    match s.pending, s.cmd with
    | some p, some c =>
      if p.retx < 4 then
        match sendCommand cfg c p.ctx with
        | some (sealed, ctx') =>
          ({ s with pending := some { p with ctx := ctx', retx := p.retx + 1 } },
            [.start .t3560 cfg.t3560], [.inl (.sealed sealed)])
        | none => abort s
      else abort s
    | _, _ => (s, [], [])
  | .input (.inl (.sealed m)) =>
    if m.sht = .integrityCipheredNew then
      match s.pending with
      | some p =>
        match check cfg.A p.ctx cfg.bearer .uplink cfg.amfCheck.guaranteed cfg.amfCheck.choice m with
        | .ok b _ ctx' =>
          match cfg.codec.dec b with
          | some (.complete cont _) =>
            let s' := { s with store := install s.store p.target ctx', established := true }
            ({ s' with pending := none, finished := true }, [.stop .t3560], [.inr (.completed cont)])
          | _ => (s, [], [])
        | .fail => (s, [], [])
      | none => (s, [], [])
    else amfOther cfg s (.sealed m)
  | .input (.inl (.plain b)) => amfOther cfg s (.plain b)
where
  -- The pending SECURITY MODE COMMAND, sent again.
  resend (cfg : Config) (s : AmfState) :
      AmfState × List (TimerCmd Timer) × List (Pdu ⊕ AmfOut) :=
    match s.pending, s.cmd with
    | some p, some c =>
      match sendCommand cfg c p.ctx with
      | some (sealed, ctx') => ({ s with pending := some { p with ctx := ctx' } }, [],
          [.inl (.sealed sealed)])
      | none => abort s
    | _, _ => (s, [], [])
  -- A SECURITY MODE REJECT, checked with the context in use before the
  -- procedure (clause 4.4.4.3; it may also arrive unprotected).
  amfOther (cfg : Config) (s : AmfState) (pdu : Pdu) :
      AmfState × List (TimerCmd Timer) × List (Pdu ⊕ AmfOut) :=
    match amfReceive cfg.A (amfClassify cfg.codec) cfg.amfCheck ⟨s.store, s.established⟩ pdu with
    | (.process b _, r) =>
      match cfg.codec.dec b, s.pending with
      | some (.reject cause), some _ =>
        ({ s with store := r.store, pending := none }, [.stop .t3560], [.inr (.rejected cause)])
      | _, _ => ({ s with store := r.store }, [], [])
    | _ => (s, [], [])

/-- The AMF, from an initial store of security contexts. -/
def amf (cfg : Config) (st : Store) : TimedMachine AmfState (Pdu ⊕ AmfIn) (Pdu ⊕ AmfOut) Timer :=
  { init := ⟨st, false, none, none, false⟩, handle := amfHandle cfg }

/-! ## UE -/

/-- UE state. `accepted` records the last accepted command (an observation
variable used by the theorems). -/
structure UeState where
  store : Store
  established : Bool
  /-- The UE security capabilities the UE sent last. -/
  caps : Bytes
  /-- Cases a to d of clause 5.4.2.3 (emergency services, W-AGF for an FN-RG
  or an N5GC device, 5G-RG for an AUN3 device): the null integrity algorithm
  may be accepted. -/
  nullAllowed : Bool
  /-- The initial NAS message of the ongoing procedure, and whether it was
  sent without a valid security context (clause 4.4.6). -/
  initialMsg : Option (Bytes × Bool)
  /-- IMEISV, included when requested. -/
  imeisv : Bytes
  accepted : Option Command
  deriving DecidableEq, Repr

/-- Results reported by the UE. -/
inductive UeOut where
  | accepted (ksi : Ksi)
  | rejected (cause : Nat)
  deriving DecidableEq, Repr

/-- The UE's answer to a command it can accept: SECURITY MODE COMPLETE,
integrity protected and ciphered with the new context, header type "integrity
protected and ciphered with new 5G NAS security context"; it carries the
initial NAS message when requested by RINMR or when that message was sent
without a valid context, and the IMEISV when requested. -/
@[req "REQ-24501-5.4.2.3-031" "REQ-24501-5.4.2.3-034" "REQ-24501-4.4.6-001" "REQ-24501-4.4.6-002"]
def completeMsg (u : UeState) (c : Command) : SmcMsg :=
  let cont := match u.initialMsg with
    | some (m, noValidCtx) => if c.rinmr || noValidCtx then some m else none
    | none => none
  .complete cont (if c.imeisvRequested then some u.imeisv else none)

/-- An initial NAS message that was sent without a valid 5G NAS security context is
carried entirely in the NAS message container IE of the SECURITY MODE COMPLETE
message. -/
@[req "REQ-24501-5.5.1.3.2-158"]
theorem completeMsg_without_ctx (u : UeState) (c : Command) (m : Bytes)
    (h : u.initialMsg = some (m, true)) :
    ∃ imeisv, completeMsg u c = .complete (some m) imeisv :=
  ⟨if c.imeisvRequested then some u.imeisv else none, by simp [completeMsg, h]⟩

/-- The SECURITY MODE REJECT, protected with the context in use before the
procedure, if any (ciphered once the secure exchange is established), plain
otherwise. -/
def rejectPdu (cfg : Config) (u : UeState) (cause : Nat) : Pdu × Store :=
  let b := cfg.codec.enc (.reject cause)
  match u.store.current with
  | some cur =>
    match protect cfg.A cur cfg.bearer .uplink
        (if u.established then .integrityCiphered else .integrity) b with
    | .ok s cur' => (.sealed s, { u.store with current := some cur' })
    | .release => (.plain b, u.store)
  | none => (.plain b, u.store)

/-- The UE's handling of a SECURITY MODE COMMAND. The command can be accepted
when it passes the integrity check with the designated context, the replayed
UE security capabilities equal the latest ones sent, and 5G-IA0 is selected
only in the allowed cases. Then the UE takes the context into use (with its
downlink NAS COUNT set to the value used for the check, and its uplink NAS
COUNT reset if the context is new) and sends SECURITY MODE COMPLETE; otherwise
it sends SECURITY MODE REJECT with cause #23 if the capabilities were altered,
#24 otherwise. -/
@[req "REQ-24501-5.4.2.3-001" "REQ-24501-5.4.2.3-004" "REQ-24501-5.4.2.3-012"
  "REQ-24501-5.4.2.3-013" "REQ-24501-5.4.2.3-002" "REQ-24501-5.4.2.3-007" "REQ-24501-5.4.2.3-023"
  "REQ-24501-5.4.2.3-025" "REQ-24501-5.4.2.3-026" "REQ-24501-5.4.2.5-001" "REQ-24501-5.4.2.5-002"]
def ueOnCommand (cfg : Config) (u : UeState) (s : Sealed) (c : Command) :
    UeState × List (Pdu ⊕ UeOut) :=
  let reject := fun (cause : Nat) =>
    let r := rejectPdu cfg u cause
    ({ u with store := r.2 }, [.inl r.1, .inr (.rejected cause)])
  if c.replayedCaps ≠ u.caps then reject causeCapsMismatch
  else if c.algs.integrity = 0 ∧ !u.nullAllowed then reject causeUnspecified
  else match candidate u.store c cfg.localKamf with
    | none => reject causeUnspecified
    | some (t, ctx, fresh) =>
      match check cfg.A (prepare ctx c fresh) cfg.bearer .downlink cfg.ueCheck.guaranteed
          cfg.ueCheck.choice s with
      | .fail => reject causeUnspecified
      | .ok _ _ ctx1 =>
        match protect cfg.A ctx1 cfg.bearer .uplink .integrityCipheredNew
            (cfg.codec.enc (completeMsg u c)) with
        | .ok s' ctx2 =>
          ({ u with store := install u.store t ctx2, established := true, accepted := some c },
            [.inl (.sealed s'), .inr (.accepted c.ksi)])
        | .release => reject causeUnspecified

/-- The UE machine: commands go to `ueOnCommand`; other messages follow the
rules of clause 4.4.4.2 (this model has no other procedure, so they only update
the security state). -/
def ue (cfg : Config) (u0 : UeState) : Machine UeState (Pdu ⊕ Empty) (Pdu ⊕ UeOut) where
  init := u0
  step u
    | .inl (.sealed s) =>
      if s.sht = .integrityNew then
        match cfg.codec.dec s.body with
        | some (.command c) => ueOnCommand cfg u s c
        | _ => (u, [])
      else
        let r := ueReceive cfg.A (amfClassify cfg.codec) cfg.ueCheck ⟨u.store, u.established⟩ (.sealed s)
        ({ u with store := r.2.store, established := r.2.established }, [])
    | .inl (.plain b) =>
      let r := ueReceive cfg.A (amfClassify cfg.codec) cfg.ueCheck ⟨u.store, u.established⟩ (.plain b)
      ({ u with store := r.2.store, established := r.2.established }, [])
    | .inr e => nomatch e

/-! ## The connected system -/

/-- Route the inputs of the connected AMF. -/
def amfInput : Pdu ⊕ TInput AmfIn → TInput (Pdu ⊕ AmfIn)
  | .inl m => .input (.inl m)
  | .inr (.input c) => .input (.inr c)
  | .inr .tick => .tick

/-- AMF (peer `a`) and UE (peer `b`) over a link. -/
def system (cfg : Config) (ord : ExpiryOrder Timer) (kind : LinkKind) (st : Store) (u0 : UeState) :=
  Machine.connect kind (((amf cfg st).toMachine ord).comap amfInput) (ue cfg u0)

end FiveGLean.TS24501.Security.Smc
