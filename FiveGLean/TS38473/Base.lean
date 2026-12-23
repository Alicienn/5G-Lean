/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.ASN1.PERProofs
import FiveGLean.TS38423.Rule
import FiveGLean.RanAp.ErrorHandling

/-!
# F1AP foundations (TS 38.473 clauses 4, 5, 6, 9.1, 9.4, 9.5 and 10)

The rules that every elementary procedure relies on: the reading of "shall" and "shall, if
supported" (clause 4.1, with the rule vocabulary of the XnAP model), one ongoing procedure per
UE or MBS session (clause 5), the signalling connection (clause 6), message construction and
transfer syntax (clause 9) and the additions of clause 10 to the shared error handling
(`FiveGLean.RanAp.ErrorHandling`).
-/

namespace FiveGLean.TS38473

open FiveGLean.TS38423 (Rule SendRule Policy Content Action Strength binds actions compliant)

/-! ## Clause 4.1: procedure specification principles -/

/-- What the receiver answers to a Class 1 request. -/
inductive Answer where
  | successful
  | unsuccessful (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- A "shall" sentence applies to every receiver, a "shall, if supported" sentence only to a
receiver that supports the function (clause 4.1). -/
@[req "REQ-38473-4.1-002" "REQ-38473-4.1-003" "REQ-38473-4.1-005" "REQ-38473-4.1-006"]
def applies (p : Policy) (r : Rule) : Bool := binds p r.strength r.action r.obj

/-- A supporting receiver of a "shall, if supported" sentence performs the function, a
non supporting one does not. -/
theorem applies_shallIfSupported (p : Policy) (r : Rule) (h : r.strength = .shallIfSupported) :
    applies p r = p.supports r.obj := by
  simp [applies, binds, h]

/-- A receiver of a Class 1 request that supports the procedure but cannot perform a
function it has to perform answers with the unsuccessful outcome and a cause. A function it
merely does not support (not a "shall" function) does not stop the procedure. -/
@[req "REQ-38473-4.1-004" "REQ-38473-4.1-007"]
def answerClass1 (rules : List Rule) (capable : String → Bool) (cause : String)
    (c : Content) : Answer :=
  if rules.all (fun r => !(r.triggered c && r.strength == .shall) || capable r.obj) then
    .successful
  else .unsuccessful cause

/-- The procedure succeeds whatever the optional support is, when every "shall" function
of the request can be performed. -/
theorem answerClass1_successful (rules : List Rule) (capable : String → Bool)
    (cause : String) (c : Content) :
    answerClass1 rules capable cause c = .successful ↔
      ∀ r ∈ rules, r.triggered c = true → r.strength = .shall → capable r.obj = true := by
  unfold answerClass1
  split
  · rename_i h
    rw [List.all_eq_true] at h
    refine ⟨fun _ r hr ht hs => ?_, fun _ => rfl⟩
    have := h r hr
    simpa [ht, hs] using this
  · rename_i h
    refine ⟨fun hc => (nomatch hc), fun hall => absurd ?_ h⟩
    rw [List.all_eq_true]
    intro r hr
    cases ht : r.triggered c
    · simp
    · by_cases hs : r.strength = .shall
      · simp [hall r hr ht hs]
      · simp [hs]

/-- Anything an originator is required to do is visible in the message it sends: a sending
rule is decided from the message content alone (clause 4.1). -/
@[req "REQ-38473-4.1-001"]
def verifiable (p : Policy) (rules : List SendRule) (c : Content) : Bool := compliant p rules c

/-- An optional IE that no sentence requires in a response is not put there: the response
IEs are exactly those of the "include" sentences (clause 4.1). -/
@[req "REQ-38473-4.1-008"]
def responseIEs (p : Policy) (rules : List Rule) (c : Content) : List String :=
  FiveGLean.TS38423.responseIEs p rules c

theorem responseIEs_required (p : Policy) (rules : List Rule) (c : Content) (ie : String)
    (h : ie ∈ responseIEs p rules c) :
    ∃ r ∈ rules, r.action = .include ∧ r.obj = ie := by
  obtain ⟨r, hr, ha, ho, -⟩ := FiveGLean.TS38423.responseIEs_required p rules c ie h
  exact ⟨r, hr, ha, ho⟩

/-! ## Clause 5: one ongoing procedure per UE and per MBS session -/

/-- What a protocol endpoint has a procedure running for. -/
inductive Key where
  | ue (id : Nat)
  | mbs (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Start a procedure for `k`: refused while another one is ongoing for the same UE or MBS
session, unless the procedure specification explicitly allows it. -/
@[req "REQ-38473-5-001" "REQ-38473-5-002"]
def startProc (ongoing : List Key) (k : Key) (allowedInParallel : Bool := false) :
    Option (List Key) :=
  if ongoing.contains k && !allowedInParallel then none else some (k :: ongoing)

/-- Finish the procedure of `k`. -/
def finishProc (ongoing : List Key) (k : Key) : List Key := ongoing.erase k

/-- Without an explicit exception, never two procedures at once for the same UE or MBS
session. -/
theorem startProc_nodup {s s' : List Key} {k : Key} (hs : s.Nodup)
    (h : startProc s k = some s') : s'.Nodup := by
  unfold startProc at h
  split at h
  · cases h
  · rename_i hk
    cases h
    simp only [List.contains_eq_mem, Bool.not_false, Bool.and_true, decide_eq_true_eq] at hk
    exact List.nodup_cons.mpr ⟨hk, hs⟩

/-! ## Clause 6: the signalling connection -/

/-- One direction of the signalling connection. -/
structure Conn (α : Type) where
  queue : List α := []
  up : Bool := true
  /-- F1AP has been told that the connection broke. -/
  notified : Bool := false
  deriving Repr

/-- Send a message on an operating connection. -/
def Conn.send {α} (c : Conn α) (m : α) : Conn α :=
  if c.up then { c with queue := c.queue ++ [m] } else c

/-- Deliver the next message. -/
def Conn.recv {α} (c : Conn α) : Option α × Conn α :=
  match c.queue with
  | [] => (none, c)
  | m :: q => (some m, { c with queue := q })

/-- The connection breaks: what was in flight is lost and F1AP is notified. -/
@[req "REQ-38473-6-002"]
def Conn.break_ {α} (_c : Conn α) : Conn α := { queue := [], up := false, notified := true }

/-- Deliver `n` messages. -/
def Conn.drain {α} : Nat → Conn α → List α
  | 0, _ => []
  | n + 1, c =>
    match c.recv with
    | (none, _) => []
    | (some m, c') => m :: Conn.drain n c'

/-- Messages are delivered in the order they were sent: what is received is a prefix of
what was queued. -/
@[req "REQ-38473-6-001"]
theorem Conn.drain_prefix {α} (n : Nat) (c : Conn α) : (Conn.drain n c) <+: c.queue := by
  induction n generalizing c with
  | zero => simp [Conn.drain]
  | succ n ih =>
    unfold Conn.drain Conn.recv
    cases h : c.queue with
    | nil => simp
    | cons m q =>
      simp only
      exact List.cons_prefix_cons.mpr ⟨rfl, ih { c with queue := q }⟩

theorem Conn.break_notifies {α} (c : Conn α) : c.break_.notified = true ∧ c.break_.queue = [] :=
  ⟨rfl, rfl⟩

/-! ## Failure with a Time To Wait -/

/-- A node may start the same procedure again towards the same peer only once the Time To
Wait of the last failure has elapsed. -/
def mayReinitiate (failedAt timeToWait now : Nat) : Bool := failedAt + timeToWait ≤ now

/-! ## Clause 9: construction, precedence, transfer syntax -/

/-- A contradiction between the tabular format and the ASN.1: the ASN.1 takes precedence,
except for conditional IEs, where the tabular format does. -/
@[req "REQ-38473-9.1-001"]
def definitionOf {α} (tabular asn1 : α) (conditionalIe : Bool) : α :=
  if conditionalIe then tabular else asn1

/-- A message is built as the PDU definitions say: its IEs come in the order of the object
set, none twice, and every mandatory one is there. -/
@[req "REQ-38473-9.4.1-001" "REQ-38473-9.4.1-002" "REQ-38473-9.4.1-003"]
def wellConstructed (d : RanAp.MsgDesc) (ids : List Nat) : Bool :=
  ids.isSublist (d.ies.map (·.id)) && decide ids.Nodup &&
    (d.ies.filter (·.presence == .mandatory)).all fun ie => ids.contains ie.id

/-- A mandatory IE of a properly constructed message appears exactly once. -/
@[req "REQ-38473-9.4.1-004"]
theorem mandatory_once (d : RanAp.MsgDesc) (ids : List Nat) (h : wellConstructed d ids = true)
    {ie : RanAp.IEDesc} (hie : ie ∈ d.ies) (hm : ie.presence = .mandatory) :
    ids.count ie.id = 1 := by
  simp only [wellConstructed, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmem : ie.id ∈ ids := by
    have := List.all_eq_true.mp h.2 ie (List.mem_filter.mpr ⟨hie, by simp [hm]⟩)
    simpa using this
  have := List.nodup_iff_count.mp h.1.2 ie.id
  have := List.count_pos_iff.mpr hmem
  omega

/-- An IE that is optional or conditional appears at most once. -/
@[req "REQ-38473-9.4.1-005"]
theorem at_most_once (d : RanAp.MsgDesc) (ids : List Nat) (h : wellConstructed d ids = true)
    (i : Nat) : ids.count i ≤ 1 := by
  simp only [wellConstructed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact List.nodup_iff_count.mp h.1.2 i

/-- A received message that is not constructed as above is an Abstract Syntax Error. -/
@[req "REQ-38473-9.4.1-010"]
def abstractSyntaxError (d : RanAp.MsgDesc) (ids : List Nat) : Bool := !wellConstructed d ids

/-- An IE container list is an IE of its own holding list elements of one kind: the first
component is the list element identifier of the list, the others those of the elements. -/
@[req "REQ-38473-9.4.1-006" "REQ-38473-9.4.1-007" "REQ-38473-9.4.1-008" "REQ-38473-9.4.1-009"]
def containerOk (elementId : Nat) (elements : List Nat) : Bool := elements.all (· == elementId)

/-- The private message is for non-standard use only, such as research by vendors: it must
not carry basic functionality. -/
@[req "REQ-38473-9.4.2-001" "REQ-38473-9.4.2-002" "REQ-38473-9.4.2-003" "REQ-38473-9.4.2-004"]
def privateMessageAllowed (basicFunctionality : Bool) : Bool := !basicFunctionality

/-- F1AP messages are encoded with the ALIGNED variant of BASIC-PER. -/
@[req "REQ-38473-9.5-001"]
def encodeF1AP (env : FiveGLean.ASN1.Env) (fuel : Nat) (ty : FiveGLean.ASN1.Ty)
    (v : FiveGLean.ASN1.Val) : Option (List UInt8) :=
  FiveGLean.ASN1.PER.encodeBytes env true fuel ty v

/-- An encoded F1AP message decodes back to the same value. -/
theorem encodeF1AP_roundTrip (env : FiveGLean.ASN1.Env) (fuel : Nat) (ty : FiveGLean.ASN1.Ty)
    (v : FiveGLean.ASN1.Val) (os : List UInt8) (h : encodeF1AP env fuel ty v = some os) :
    FiveGLean.ASN1.PER.decodeBytes env true fuel ty os = some v :=
  FiveGLean.ASN1.PER.roundTrip_bytes env true fuel ty v os h

/-! ## Clause 10: additions to the error handling -/

/-- The content of a Criticality Diagnostics IE relevant here. -/
structure Diagnostics where
  transactionId : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- In an Abstract Syntax Error (not comprehended or missing IEs) and in a Logical Error,
a reported Criticality Diagnostics carries the Transaction ID of the message at fault. -/
@[req "REQ-38473-10-001" "REQ-38473-10-002"]
def diagnostics (messageTxn : Nat) : Diagnostics := ⟨some messageTxn⟩

/-- A response of a Class 1 procedure has a Logical Error, or its Transaction ID cannot be
understood: the procedure ends unsuccessfully and the node handles the error locally. -/
@[req "REQ-38473-10-003"]
def responseUnusable (logicalError txnUnderstood : Bool) : Option Answer :=
  if logicalError || !txnUnderstood then some (.unsuccessful "local error handling") else none

end FiveGLean.TS38473
