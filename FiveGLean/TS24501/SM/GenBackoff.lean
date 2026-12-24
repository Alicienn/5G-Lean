/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24501.IE.SmE
import FiveGLean.TS24501.SM.GenLadn

/-!
# TS 24.501 clauses 6.2.7, 6.2.8 and 6.2.12: 5GSM back-off timers

The network regulates the UE's retries of 5GSM procedures with back-off timers carried by 5GSM
reject messages:

* T3396 (clause 6.2.7), cause #26 "insufficient resources": DNN based congestion control;
* T3584 (clause 6.2.8), cause #67: S-NSSAI and DNN based congestion control;
* T3585 (clause 6.2.8), cause #69: S-NSSAI based congestion control;
* the back-off timer of the other causes (clause 6.2.12), per procedure, for the
  [network, DNN, S-NSSAI] combination, for cause #27 per [network, DNN].

This module is one back-off table of the UE (`BoTable`) with the operations the clauses
define:

* association of a timer with its key from the DNN and S-NSSAI memorized at PDU session
  establishment (`Memo`, `assocKey`), including mapped S-NSSAIs, PDN connections established
  in S1 mode, emergency PDU sessions (`neverStartedForEmergency`);
* scope: registered network only, with equivalent networks, or all networks (`NetScope`), access
  type for T3585 (CATBO), S1 mode applicability (RATC) (`startBackoff`);
* the blocking rule (`blocked`): the UE is not allowed to initiate the procedures of the
  combination while the timer runs or is deactivated, except high priority access (and, for the
  congestion timers, a report of a change of the 3GPP PS data off UE status);
* time (`tickTable`) and the local back-off timer used when the network provides none
  (`localBackoffTimer`, `expBackoff`).

A PLMN, an SNPN (together with the selected entry of the "list of subscriber data" or the selected
PLMN subscription) is one opaque network identifier `NetId`.
-/

namespace FiveGLean.TS24501.SM.Gen

open FiveGLean.TS24501.IE.Sm

abbrev NetId := Nat

/-- The back-off timers: T3396, T3584, T3585 and the back-off timer of clause 6.2.12. -/
inductive BoKind where
  | t3396 | t3584 | t3585 | other
  deriving DecidableEq, Repr

/-- The 5GSM procedures a back-off timer concerns. -/
inductive SmProc where
  | establishment | modification | ciotUserData | release
  deriving DecidableEq, Repr

inductive Access where
  | gpp3 | non3gpp
  deriving DecidableEq, Repr

def Access.other : Access → Access
  | .gpp3 => .non3gpp
  | .non3gpp => .gpp3

/-- The networks a timer applies to: only the registered one, it and its equivalent networks, or
all networks. -/
inductive NetScope where
  | registered | withEquivalents | allNets
  deriving DecidableEq, Repr

/-- The S-NSSAI component of the key: any (the [network, DNN] combination of cause #27), or the
given S-NSSAI, `none` being "no S-NSSAI". -/
inductive SKey where
  | any
  | is (s : Option SnssaiId)
  deriving DecidableEq, Repr

/-- The value of a received back-off timer: deactivated, or a number of ticks. -/
inductive BoValue where
  | deactivated
  | ticks (n : Nat)
  deriving DecidableEq, Repr

/-- One back-off timer of the UE. `remaining = none` is a deactivated timer (it never expires on
its own). `nets` is the registered network followed by its equivalent networks at the time the
message was received; `s1Applies` says that the timer also applies to the EPS session
management in S1 mode; `proc` is the rejected procedure for the timers of clause 6.2.12;
`access` is the access type of a T3585 timer (`none`: both). -/
structure BoEntry where
  kind : BoKind
  nets : List NetId
  scope : NetScope
  dnn : Option Dnn
  snssai : SKey
  proc : Option SmProc
  access : Option Access
  s1Applies : Bool
  remaining : Option Nat
  deriving DecidableEq, Repr

/-- The back-off timers of the UE. -/
abbrev BoTable := List BoEntry

/-! ## Association with the DNN and S-NSSAI -/

/-- What the UE memorizes of a PDU session at establishment: the DNN and the S-NSSAI it provided,
the mapped S-NSSAI, and whether the PDN connection was established in S1 mode. -/
structure Memo where
  dnn : Option Dnn
  snssai : Option SnssaiId
  mapped : Option SnssaiId
  s1Established : Bool
  deriving DecidableEq, Repr

/-- The registration context: the network, its equivalent networks, SNPN or PLMN, and whether the
mapped S-NSSAI is the one that identifies the session (UE registered in a VPLMN, in an
unsubscribed SNPN, or in an EHPLMN where mapped S-NSSAIs are provided). -/
structure RegCtx where
  net : NetId
  equivalents : List NetId
  isSnpn : Bool
  mappedProvided : Bool
  deriving DecidableEq, Repr

/-- The cause values: #26 insufficient resources, #27 missing or unknown DNN, #67 insufficient
resources for specific slice and DNN, #69 insufficient resources for specific slice. -/
def BoKind.ofCause : Nat → BoKind
  | 26 => .t3396
  | 67 => .t3584
  | 69 => .t3585
  | _ => .other

/-- The key a timer is associated with: the DNN memorized and the S-NSSAI memorized (the mapped
one in a VPLMN or alike); a timer provided in a modification or release procedure of a PDN
connection established in S1 mode is associated with no S-NSSAI; for cause #27 only the DNN. -/
def assocKey (cause : Nat) (m : Memo) (reg : RegCtx) (fromEstablishment : Bool) :
    Option Dnn × SKey :=
  let s := if !fromEstablishment && m.s1Established then none
           else if reg.mappedProvided then m.mapped else m.snssai
  if cause == 27 then (m.dnn, .any) else (m.dnn, .is s)

/-- A back-off timer without DNN that an emergency PDU session procedure never starts:
[no DNN] for T3396, [no DNN, S-NSSAI] for T3584, [no DNN, no S-NSSAI] and [no DNN] for the timer
of clause 6.2.12. No such timer affects an emergency PDU session request, and no timer forbids
an establishment for emergency services (see `blocked`). -/
def neverStartedForEmergency (k : BoKind) (dnn : Option Dnn) (s : SKey) : Bool :=
  dnn.isNone &&
    match k, s with
    | .t3396, _ => true
    | .t3584, .is (some _) => true
    | .other, .any => true
    | .other, .is none => true
    | _, _ => false

/-! ## Starting a timer -/

/-- A request to start the timer after a 5GSM reject message. -/
structure BoStart where
  cause : Nat
  value : BoValue
  /-- The 5GSM congestion re-attempt indicator IE (T3584 and T3585). -/
  congestion : Option CongestionReattemptIndicator
  /-- The re-attempt indicator IE (the other causes). -/
  reattempt : Option ReattemptIndicator
  /-- The re-attempt in S1 mode derived by the UE when the network provides no indicator
  (clauses 6.4.1.4.3 and 6.4.2.4.3; from SM_RetryAtRATChange); `true`: allowed. -/
  derivedS1Allowed : Bool
  proc : SmProc
  access : Access
  /-- The procedure is related to an emergency PDU session. -/
  emergency : Bool
  isLadnDnn : Bool
  supportsEquivalentSnpn : Bool
  memo : Memo
  reg : RegCtx
  fromEstablishment : Bool

/-- The scope of a timer. T3396: per DNN in every PLMN, except for an LADN DNN, where it is the
registered PLMN and its equivalent PLMNs; in an SNPN, the registered SNPN or the equivalent
SNPNs when supported. T3584 and T3585: all networks if the
ABO bit says so, else the registered one. Others: the equivalent networks if the re-attempt
indicator says so (the PLMN and SNPN variants of clause 6.2.12). -/
def BoStart.scope (b : BoStart) : NetScope :=
  match BoKind.ofCause b.cause with
  | .t3396 =>
    if b.reg.isSnpn then (if b.supportsEquivalentSnpn then .withEquivalents else .registered)
    -- per DNN in a PLMN, whatever the PLMN, except for an LADN DNN
    else if b.isLadnDnn then .withEquivalents else .allNets
  | .t3584 | .t3585 =>
    match b.congestion with
    | some c => if c.abo then .allNets else .registered
    | none => .registered
  | .other =>
    match b.reattempt with
    | some r => if r.eplmnc then .withEquivalents else .registered
    | none => .registered

/-- Does the timer also apply to the EPS session management? "If re-attempt in S1 mode is
allowed ... the back-off timer is applicable only to N1 mode"; if not allowed, to both. The RATC
bit of the re-attempt indicator (not allowed when set) is not applicable in an SNPN. The causes
of the congestion timers #26, #67, #69 carry no re-attempt indicator: N1 mode only. -/
@[req "REQ-24501-6.2.12-009"]
def BoStart.s1Applies (b : BoStart) : Bool :=
  match BoKind.ofCause b.cause with
  | .other =>
    if b.reg.isSnpn then false
    else match b.reattempt with
      | some r => r.ratc
      | none => !b.derivedS1Allowed
  | _ => false

/-- The access of a T3585 timer: the current access with CATBO, both accesses otherwise. -/
def BoStart.accessOf (b : BoStart) : Option Access :=
  match BoKind.ofCause b.cause, b.congestion with
  | .t3585, some c => if c.catbo then some b.access else none
  | _, _ => none

/-- The entry to insert, if any: a zero value is a stop (clauses 6.3 and 6.4), and the timers
that an emergency procedure never starts are not started. -/
def BoStart.entry (b : BoStart) : Option BoEntry :=
  let k := BoKind.ofCause b.cause
  let key := assocKey b.cause b.memo b.reg b.fromEstablishment
  if neverStartedForEmergency k key.1 key.2 && b.emergency then none
  else if b.value = .ticks 0 then none
  else
    some ⟨k, b.reg.net :: b.reg.equivalents, b.scope, key.1, key.2,
      (if k = .other then some b.proc else none), b.accessOf, b.s1Applies,
      match b.value with | .deactivated => none | .ticks n => some n⟩

/-- Same key: same kind, DNN, S-NSSAI, procedure and access. A new timer replaces the one of the
same key. -/
def BoEntry.sameKey (a b : BoEntry) : Bool :=
  a.kind == b.kind && a.dnn == b.dnn && a.snssai == b.snssai && a.proc == b.proc &&
    a.access == b.access && a.nets.head? == b.nets.head?

/-- Start (or restart) a timer: the timer of the same key is replaced; when a T3585 timer applies to
both accesses, the T3585 timer of the other access for the same S-NSSAI is stopped. The timers of
another PLMN or SNPN (the first entry of `nets`) are kept. -/
@[req "REQ-24501-6.2.8-002"]
def startBackoff (t : BoTable) (b : BoStart) : BoTable :=
  match b.entry with
  | none => t
  | some e =>
    let t1 := t.filter fun x => !x.sameKey e
    let t2 := if e.kind = .t3585 && e.access.isNone then
        t1.filter fun x => !(x.kind = .t3585 && x.snssai == e.snssai && x.access.isSome &&
          x.nets.head? == e.nets.head?)
      else t1
    e :: t2

/-! ## Blocking -/

/-- A 5GSM request that the UE wants to send. `snssai` is the S-NSSAI, or the mapped S-NSSAI in a VPLMN
or alike, provided at establishment. -/
structure BoRequest where
  net : NetId
  dnn : Option Dnn
  snssai : Option SnssaiId
  proc : SmProc
  access : Access
  s1Mode : Bool
  emergency : Bool
  highPriority : Bool
  /-- The modification reports a change of the 3GPP PS data off UE status. -/
  dataOffReport : Bool

/-- Does the timer apply to the network of the request? -/
def BoEntry.coversNet (e : BoEntry) (n : NetId) : Bool :=
  match e.scope with
  | .allNets => true
  | .withEquivalents => e.nets.contains n
  | .registered => e.nets.head? == some n

/-- Does the timer of this entry block the request (ignoring the exemptions)? T3396: the
procedures establishment, modification and CIoT user data for the DNN or no DNN; T3584: the same
for the [S-NSSAI, DNN] combination; T3585: for the S-NSSAI (on the access of the timer); the
timer of clause 6.2.12: the same procedure for the [DNN, S-NSSAI] (or [DNN]) combination. A timer
applies to S1 mode only if `s1Applies`. -/
def BoEntry.matches (e : BoEntry) (r : BoRequest) : Bool :=
  e.coversNet r.net &&
  (!r.s1Mode || e.s1Applies) &&
  (match e.kind with
   | .t3396 => e.dnn == r.dnn && r.proc != .release
   | .t3584 => e.dnn == r.dnn && e.snssai == .is r.snssai && r.proc != .release
   | .t3585 => e.snssai == .is r.snssai && r.proc != .release &&
       (e.access.isNone || e.access == some r.access)
   | .other =>
     e.dnn == r.dnn && e.proc == some r.proc &&
       (match e.snssai with | .any => true | .is s => s == r.snssai))

/-- The timer is running or deactivated. -/
def BoEntry.active (e : BoEntry) : Bool :=
  match e.remaining with
  | none => true
  | some n => 0 < n

/-- The UE is not allowed to initiate the request when a matching timer is running or
deactivated, unless it is a UE configured for high priority access, or (T3396, T3584, T3585)
the request reports a change of the 3GPP PS data off UE status. No timer forbids an
establishment for emergency services, and a timer that has no DNN does not affect any other
emergency PDU session request. -/
def blocked (t : BoTable) (r : BoRequest) : Bool :=
  !r.highPriority &&
  t.any fun e =>
    e.active && e.matches r &&
    !(e.kind != .other && r.dataOffReport) &&
    !(r.emergency && (r.proc == .establishment || e.dnn.isNone))

/-! ## Time and local back-off timers -/

/-- One tick: running timers count down and are removed when they reach zero; deactivated
timers stay. -/
def tickTable (t : BoTable) : BoTable :=
  (t.filter fun e => match e.remaining with | none => true | some n => 1 < n).map
    fun e => { e with remaining := e.remaining.map (· - 1) }

/-- Stop the running timers of a kind, DNN and network (the LADN DNN case of clause 6.2.7: only
the timer of the PLMN, and its equivalent PLMNs, where it was started is stopped). -/
def stopLadn (t : BoTable) (k : BoKind) (d : Option Dnn) (n : NetId) : BoTable :=
  t.filter fun e => !(e.kind == k && e.dnn == d && e.nets.contains n)

/-- An exponential back-off value: `base * 2 ^ attempt` ticks. -/
def expBackoff (base attempt : Nat) : Nat := base * 2 ^ attempt

/-- The causes for which the network may include a back-off timer value: all but #26, #28, #39,
#46, #50, #51, #54, #57, #58, #61, #67, #68, #69. -/
@[req "REQ-24501-6.2.12-001"]
def networkMayIncludeBackoff (cause : Nat) : Bool :=
  ![26, 28, 39, 46, 50, 51, 54, 57, 58, 61, 67, 68, 69].contains cause

/-- The causes for which the network may include the re-attempt indicator: all but #26, #28, #39,
#46, #54, #67, #68, #69 and #86. -/
@[req "REQ-24501-6.2.12-002"]
def networkMayIncludeReattempt (cause : Nat) : Bool :=
  ![26, 28, 39, 46, 54, 67, 68, 69, 86].contains cause

/-- The causes for which the UE may use a local back-off timer when the network provides none:
#26 (T3396), #67 (T3584), #69 (T3585), #29, #31 and #38 (the rejected procedure). -/
def localBackoffCause (cause : Nat) : Bool := [26, 67, 69, 29, 31, 38].contains cause

/-- The timer value to use: the one of the network; when it provides none, for the causes of
`localBackoffCause`, a local back-off timer with an exponential or default value provisioned by
implementation-specific means (`loc`, `none`: the UE sends the procedure again right away),
that prevents the procedure for the DNN (or S-NSSAI) until its expiry and allows it after. -/
@[req "REQ-24501-6.2.7-003" "REQ-24501-6.2.8-004" "REQ-24501-6.2.8-007" "REQ-24501-6.2.12-010"]
def effectiveValue (cause : Nat) (network loc : Option BoValue) : Option BoValue :=
  match network with
  | some v => some v
  | none => if localBackoffCause cause then loc else none

/-! ## Theorems -/

/-- The network's value always wins over the local one. -/
theorem effectiveValue_network (c : Nat) (v : BoValue) (l : Option BoValue) :
    effectiveValue c (some v) l = some v := rfl

/-- Without a network value, a cause outside the list gets no local timer. -/
theorem effectiveValue_other (c : Nat) (l : Option BoValue) (h : localBackoffCause c = false) :
    effectiveValue c none l = none := by simp [effectiveValue, h]

theorem expBackoff_mono (base a : Nat) : expBackoff base a ≤ expBackoff base (a + 1) := by
  unfold expBackoff
  have : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mul_le_mul_left base this

/-- When the re-attempt indicator says that the command to back off also applies to the
equivalent networks, the timer of clause 6.2.12 covers exactly the PLMN or SNPN in which the
reject was received and those of the equivalent list at that time. -/
@[req "REQ-24501-6.2.12-007" "REQ-24501-6.2.12-008"]
theorem entry_covers_equivalents (b : BoStart) (e : BoEntry) (r : ReattemptIndicator)
    (he : b.entry = some e) (hk : BoKind.ofCause b.cause = .other) (hr : b.reattempt = some r)
    (h : r.eplmnc = true) (n : NetId) :
    e.coversNet n = true ↔ n ∈ b.reg.net :: b.reg.equivalents := by
  simp only [BoStart.entry] at he
  split at he
  · simp at he
  · split at he
    · simp at he
    · simp only [Option.some.injEq] at he
      subst he
      simp [BoEntry.coversNet, BoStart.scope, hk, hr, h]

/-- A high priority UE is never blocked. -/
theorem blocked_highPriority (t : BoTable) (r : BoRequest) (h : r.highPriority = true) :
    blocked t r = false := by simp [blocked, h]

/-- The report of a change of the 3GPP PS data off UE status is not blocked by the congestion
timers T3396, T3584 and T3585. -/
theorem blocked_dataOff_congestion (t : BoTable) (r : BoRequest) (h : r.dataOffReport = true)
    (hk : ∀ e ∈ t, e.kind ≠ .other) : blocked t r = false := by
  simp only [blocked, Bool.and_eq_false_iff, Bool.not_eq_false']
  right
  simp only [List.any_eq_false]
  intro e he
  have := hk e he
  cases hk' : e.kind <;> simp_all

/-- A timer without DNN does not affect an emergency PDU session request. -/
theorem blocked_emergency_noDnn (t : BoTable) (r : BoRequest) (h : r.emergency = true)
    (hd : ∀ e ∈ t, e.dnn.isNone = true) : blocked t r = false := by
  simp only [blocked, Bool.and_eq_false_iff, Bool.not_eq_false']
  right
  simp only [List.any_eq_false]
  intro e he
  simp [h, hd e he]

/-- A timer that is not running and not deactivated does not block. -/
theorem blocked_expired (e : BoEntry) (r : BoRequest) (h : e.remaining = some 0) :
    blocked [e] r = false := by
  simp [blocked, BoEntry.active, h]

/-- A deactivated timer blocks every matching request of an ordinary UE until it is stopped. -/
theorem deactivated_blocks (e : BoEntry) (r : BoRequest) (hd : e.remaining = none)
    (hm : e.matches r = true) (hp : r.highPriority = false) (hk : e.kind = .other)
    (he : (r.emergency && (r.proc == .establishment || e.dnn.isNone)) = false) :
    blocked [e] r = true := by
  simp [blocked, BoEntry.active, hd, hm, hp, hk]
  cases hE : r.emergency <;> cases hD : e.dnn <;> simp_all

/-- The timers after a tick: a deactivated timer is unchanged, and no timer reaches zero. -/
theorem tickTable_pos (t : BoTable) : ∀ e ∈ tickTable t, e.active = true := by
  intro e he
  simp only [tickTable, List.mem_map, List.mem_filter] at he
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := he
  cases hr : x.remaining with
  | none => simp [BoEntry.active]
  | some n => simp [hr] at hx; simp [BoEntry.active]; omega

/-- A started timer blocks a matching request (ordinary UE, no exemption). -/
theorem start_blocks (t : BoTable) (b : BoStart) (e : BoEntry) (he : b.entry = some e)
    (r : BoRequest) (hm : e.matches r = true) (hp : r.highPriority = false)
    (hk : e.kind = .other)
    (hnd : (r.emergency && (r.proc == .establishment || e.dnn.isNone)) = false)
    (ha : e.active = true) : blocked (startBackoff t b) r = true := by
  simp only [startBackoff, he, blocked, hp, Bool.not_false, Bool.true_and, List.any_cons,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  left
  simp [ha, hm, hk, hnd]

/-- A zero timer value or an emergency-only key never creates a timer. -/
theorem entry_zero (b : BoStart) (h : b.value = .ticks 0) : b.entry = none := by
  simp [BoStart.entry, h]

/-- A T3585 timer that applies to both accesses removes the one of the other access: after
starting, no access-specific T3585 timer for the same S-NSSAI and PLMN or SNPN is left. -/
theorem start_t3585_both (t : BoTable) (b : BoStart) (e : BoEntry) (he : b.entry = some e)
    (hk : e.kind = .t3585) (ha : e.access = none) :
    ∀ x ∈ startBackoff t b, x ≠ e → ¬ (x.kind = .t3585 ∧ x.snssai = e.snssai ∧ x.access.isSome = true ∧
      x.nets.head? = e.nets.head?) := by
  intro x hx hne ⟨h3, h4, h5, h6⟩
  simp [startBackoff, he, hk, ha, h3, h4, h6] at hx
  rcases hx with h | ⟨_, h, _⟩
  · exact hne h
  · simp [h] at h5

/-! ## Tests -/

private def mem : Memo := ⟨some "internet", some 1, some 11, false⟩
private def hplmn : RegCtx := ⟨100, [101], false, false⟩
private def vplmn : RegCtx := ⟨200, [], false, true⟩
private def st (cause : Nat) (v : BoValue) : BoStart :=
  ⟨cause, v, none, none, true, .establishment, .gpp3, false, false, false, mem, hplmn, true⟩
private def req : BoRequest :=
  ⟨100, some "internet", some 1, .establishment, .gpp3, false, false, false, false⟩

#guard assocKey 31 mem hplmn true = (some "internet", .is (some 1))
#guard assocKey 31 mem vplmn true = (some "internet", .is (some 11))
#guard assocKey 27 mem vplmn true = (some "internet", .any)
#guard assocKey 67 { mem with s1Established := true } hplmn false = (some "internet", .is none)
#guard assocKey 67 { mem with s1Established := true } hplmn true = (some "internet", .is (some 1))
#guard BoKind.ofCause 26 = .t3396 && BoKind.ofCause 67 = .t3584 && BoKind.ofCause 69 = .t3585
  && BoKind.ofCause 29 = .other

-- generic back-off (cause #29) blocks the same procedure for the same combination
#guard blocked (startBackoff [] (st 29 (.ticks 10))) req
#guard !blocked (startBackoff [] (st 29 (.ticks 10))) { req with proc := .modification }
#guard !blocked (startBackoff [] (st 29 (.ticks 10))) { req with snssai := some 2 }
#guard !blocked (startBackoff [] (st 29 (.ticks 10))) { req with highPriority := true }
#guard !blocked (startBackoff [] (st 29 (.ticks 10))) { req with net := 101 }   -- not an equivalent scope
-- T3396 is per DNN in any PLMN, but per registered and equivalent PLMNs for an LADN DNN
#guard blocked (startBackoff [] (st 26 (.ticks 10))) { req with net := 999 }
#guard !blocked (startBackoff [] { st 26 (.ticks 10) with isLadnDnn := true }) { req with net := 999 }
#guard blocked (startBackoff [] { st 29 (.ticks 10) with reattempt := some ⟨false, true⟩ }) { req with net := 101 }
-- cause #27: the [network, DNN] combination, whatever the S-NSSAI
#guard blocked (startBackoff [] (st 27 (.ticks 10))) { req with snssai := some 5 }
-- T3396 blocks establishment, modification, not release; the data off report passes
#guard blocked (startBackoff [] (st 26 (.ticks 10))) { req with proc := .modification }
#guard !blocked (startBackoff [] (st 26 (.ticks 10))) { req with proc := .release }
#guard !blocked (startBackoff [] (st 26 (.ticks 10))) { req with proc := .modification, dataOffReport := true }
#guard !blocked (startBackoff [] (st 26 (.ticks 10))) { req with dnn := some "ims" }
#guard blocked (startBackoff [] (st 26 (.ticks 10))) { req with dnn := some "internet", snssai := none }
-- T3584 is per S-NSSAI and DNN; T3585 per S-NSSAI only
#guard blocked (startBackoff [] (st 67 (.ticks 10))) req && !blocked (startBackoff [] (st 67 (.ticks 10))) { req with snssai := some 2 }
#guard blocked (startBackoff [] (st 69 (.ticks 10))) { req with dnn := some "ims" }
-- T3585 and the access type: CATBO restricts to the current access, otherwise both
#guard !blocked (startBackoff [] { st 69 (.ticks 10) with congestion := some ⟨false, true⟩ }) { req with access := .non3gpp }
#guard blocked (startBackoff [] { st 69 (.ticks 10) with congestion := some ⟨false, false⟩ }) { req with access := .non3gpp }
#guard (startBackoff (startBackoff [] { st 69 (.ticks 10) with congestion := some ⟨false, true⟩, access := .non3gpp })
  { st 69 (.ticks 20) with congestion := some ⟨false, false⟩ }).length = 1
-- ABO: all networks
#guard blocked (startBackoff [] { st 67 (.ticks 10) with congestion := some ⟨true, false⟩ }) { req with net := 999 }
#guard !blocked (startBackoff [] (st 67 (.ticks 10))) { req with net := 999 }
-- a timer started in another PLMN does not replace the one of the first PLMN
#guard blocked (startBackoff (startBackoff [] (st 26 (.ticks 10))) { st 26 (.ticks 10) with reg := vplmn }) req
-- S1 mode: RATC set means the timer applies to S1 mode too
#guard blocked (startBackoff [] { st 29 (.ticks 10) with reattempt := some ⟨true, false⟩ }) { req with s1Mode := true }
#guard !blocked (startBackoff [] { st 29 (.ticks 10) with reattempt := some ⟨false, false⟩ }) { req with s1Mode := true }
#guard blocked (startBackoff [] { st 29 (.ticks 10) with reattempt := none, derivedS1Allowed := false }) { req with s1Mode := true }
#guard !blocked (startBackoff [] { st 29 (.ticks 10) with reg := { hplmn with isSnpn := true }, reattempt := some ⟨true, false⟩ }) { req with s1Mode := true }
-- deactivated timers block until stopped; zero value stops (no entry)
#guard blocked (tickTable (tickTable (startBackoff [] (st 29 .deactivated)))) req
#guard (startBackoff [] (st 29 (.ticks 0))).isEmpty
-- expiry after exactly the value
#guard blocked (tickTable (startBackoff [] (st 29 (.ticks 2)))) req
#guard !blocked (tickTable (tickTable (startBackoff [] (st 29 (.ticks 2))))) req
-- emergency
#guard (startBackoff [] { st 26 (.ticks 10) with memo := { mem with dnn := none }, emergency := true }).isEmpty
#guard !(startBackoff [] { st 26 (.ticks 10) with memo := { mem with dnn := none }, emergency := false }).isEmpty
#guard !blocked (startBackoff [] { st 26 (.ticks 10) with memo := { mem with dnn := none } })
  { req with dnn := none, emergency := true }
#guard blocked (startBackoff [] { st 26 (.ticks 10) with memo := { mem with dnn := none } })
  { req with dnn := none }
-- an establishment for emergency services is never forbidden, a modification with a DNN is
#guard !blocked (startBackoff [] (st 29 (.ticks 10))) { req with emergency := true }
#guard !blocked (startBackoff [] (st 26 (.ticks 10))) { req with emergency := true }
#guard blocked (startBackoff [] (st 26 (.ticks 10)))
  { req with emergency := true, proc := .modification }
-- LADN DNN: the timer is stopped only where it was started
#guard (stopLadn (startBackoff [] { st 26 (.ticks 10) with isLadnDnn := true }) .t3396 (some "internet") 101).isEmpty
#guard !(stopLadn (startBackoff [] { st 26 (.ticks 10) with isLadnDnn := true }) .t3396 (some "internet") 300).isEmpty
-- local back-off timers
#guard effectiveValue 26 none (some (.ticks (expBackoff 4 2))) = some (.ticks 16)
#guard effectiveValue 26 (some (.ticks 5)) (some (.ticks 16)) = some (.ticks 5)
#guard effectiveValue 33 none (some (.ticks 16)) = none
#guard networkMayIncludeBackoff 29 && !networkMayIncludeBackoff 26 && !networkMayIncludeBackoff 61
#guard networkMayIncludeReattempt 50 && !networkMayIncludeReattempt 86

end FiveGLean.TS24501.SM.Gen
