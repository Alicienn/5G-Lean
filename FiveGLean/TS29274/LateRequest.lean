/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Cause

/-!
# Late arriving and overlapping requests (clause 13) and bearer context
# synchronisation (clause 14.3)

Times are absolute times on NTP synchronised clocks, in an abstract unit.
-/

namespace FiveGLean.TS29274.LateRequest

open FiveGLean.Spec FiveGLean.TS29274

/-- "Late Overlapping Request" of Table 8.4-1. -/
def lateOverlappingCause : Nat := 121

/-- "Timed out Request" of Table 8.4-1. -/
def timedOutCause : Nat := 122

/-! ## Conditions of use -/

/-- Whether the originating timestamp procedure may be used: clause 13.3 only
together with clause 13.2. -/
@[req "REQ-29274-13.1-002" "REQ-29274-13.1-003"]
def configurationOk (useTimeStamp useMaxWait : Bool) : Bool := useTimeStamp || !useMaxWait

/-- Parameters a node of the originating side inserts; none after a detected
NTP failure. -/
structure Stamps where
  origination : Option Nat := none
  maxWait : Option Nat := none
  deriving DecidableEq, Repr

/-- The originating entity puts its time of initiation and the time allowed in a
Create Session Request, unless NTP failed. -/
@[req "REQ-29274-13.2.2-002" "REQ-29274-13.2.2-007" "REQ-29274-13.3.2-002"
  "REQ-29274-13.3.2-010"]
def originate (ntpFailed : Bool) (now : Nat) (maxWait : Option Nat) : Stamps :=
  if ntpFailed then {} else { origination := some now, maxWait }

/-- The wait time is at most `(N3 + 1) × T3` of the SGW. -/
@[req "REQ-29274-13.3.2-003"]
def clampMaxWait (requested n3 t3 : Nat) : Nat := min requested ((n3 + 1) * t3)

theorem clampMaxWait_le (r n3 t3 : Nat) : clampMaxWait r n3 t3 ≤ (n3 + 1) * t3 :=
  Nat.min_le_right _ _

/-- The SGW forwards what it received over S5/S8. -/
@[req "REQ-29274-13.2.2-003" "REQ-29274-13.3.2-004" "REQ-29274-13.3.2-005"]
def forward (received : Stamps) : Stamps := received

/-- An SGW does not change its T3 and N3 because of the wait time of the
originator. -/
@[req "REQ-29274-13.3.1-003" "REQ-29274-13.3.1-004"]
def retransmissionParams (own : Nat × Nat) (_originatorWait : Option Nat) : Nat × Nat := own

/-! ## Colliding session establishment -/

/-- A request colliding with a session is accepted if it is more recent, or if
either side lacks a timestamp. -/
@[req "REQ-29274-13.2.2-001" "REQ-29274-13.2.2-004" "REQ-29274-13.2.2-005"]
def moreRecent (incoming existing : Option Nat) : Bool :=
  match incoming, existing with
  | some a, some b => decide (b < a)
  | _, _ => true

/-- A less recent request is rejected with "Late Overlapping Request". -/
@[req "REQ-29274-13.2.2-006"]
def collisionCause (incoming existing : Option Nat) : Option Nat :=
  if moreRecent incoming existing then none else some lateOverlappingCause

theorem collisionCause_without_stamp (e : Option Nat) : collisionCause none e = none := by
  simp [collisionCause, moreRecent]

/-! ## Timed out requests -/

/-- The request has timed out at the originator. A receiver with a detected NTP
failure ignores the wait time. -/
@[req "REQ-29274-13.3.2-001" "REQ-29274-13.3.2-006" "REQ-29274-13.3.2-007"
  "REQ-29274-13.3.2-011"]
def timedOut (ntpFailed : Bool) (s : Stamps) (now : Nat) : Bool :=
  match s.origination, s.maxWait with
  | some o, some w => !ntpFailed && decide (o + w < now)
  | _, _ => false

/-- What to do with a request: reject it with "Timed Out Request", or drop it;
a session already created upstream is released. -/
inductive Outcome where
  | process
  | reject (cause : Nat) (releaseUpstream : Bool)
  deriving DecidableEq, Repr

/-- Outcome for a request at time `now`. -/
@[req "REQ-29274-13.3.2-008" "REQ-29274-13.3.2-009"]
def outcome (ntpFailed : Bool) (s : Stamps) (now : Nat) (createdUpstream : Bool) : Outcome :=
  if timedOut ntpFailed s now then .reject timedOutCause createdUpstream
  else .process

theorem outcome_ntp_failure (s : Stamps) (now : Nat) (c : Bool) :
    outcome true s now c = .process := by
  unfold outcome timedOut
  split
  · split at * <;> simp_all
  · rfl

/-! ## Bearer context synchronisation (clause 14.3) -/

/-- Bearer contexts stored for a PDN connection and those named by a request. -/
structure Mismatch where
  /-- Stored but absent from the request. -/
  missing : List Nat
  /-- Named by the request but not stored. -/
  unknown : List Nat
  deriving DecidableEq, Repr

/-- Compare the stored and the received dedicated bearers. -/
def compare (stored received : List Nat) : Mismatch :=
  { missing := stored.filter (!received.contains ·),
    unknown := received.filter (!stored.contains ·) }

/-- A response reporting "Context Not Found" for a bearer makes the receiver
delete it. -/
@[req "REQ-29274-14.3.1-001" "REQ-29274-14.3.1-002"]
def onContextNotFound (stored : List Nat) (reported : List Nat) : List Nat :=
  stored.filter (!reported.contains ·)

theorem onContextNotFound_removes (s r : List Nat) (b : Nat) (h : b ∈ r) :
    b ∉ onContextNotFound s r := by
  simp [onContextNotFound, h]

/-- A Modify (Access) Bearer Request with missing bearers is accepted and they
are deleted locally; unknown ones get "Context Not Found" at bearer level. The
PGW does the same when the request names bearer contexts. -/
@[req "REQ-29274-14.3.1-003" "REQ-29274-14.3.1-005" "REQ-29274-14.3.1-007"
  "REQ-29274-14.3.1-008"]
def onModify (stored received : List Nat) : List Nat × List (Nat × Nat) :=
  let m := compare stored received
  (stored.filter (received.contains ·),
    m.unknown.map (·, CauseValue.contextNotFound))

/-- The PGW applies the same when the request names bearer contexts, and leaves
its bearers alone otherwise. -/
@[req "REQ-29274-14.3.1-004" "REQ-29274-14.3.1-006"]
def onModifyPgw (stored : List Nat) (received : Option (List Nat)) : List Nat :=
  match received with
  | some r => (onModify stored r).1
  | none => stored

/-- A mismatch during dedicated bearer creation is not resolved by deleting: the
missing bearers are kept. -/
@[req "REQ-29274-14.3.2-001" "REQ-29274-14.3.2-002" "REQ-29274-14.3.2-003"]
def onModifyDuringCreation (stored received : List Nat) (creating : Bool) : List Nat :=
  if creating then stored else (onModify stored received).1

theorem onModifyDuringCreation_keeps (s r : List Nat) :
    onModifyDuringCreation s r true = s := rfl

/-- During a network triggered service request started by a bearer creation,
the MME names only the bearers that existed before. -/
@[req "REQ-29274-14.3.2-004" "REQ-29274-14.3.2-005"]
def bearersToName (existing justCreated : List Nat) : List Nat :=
  existing.filter (!justCreated.contains ·)

#guard collisionCause (some 3) (some 5) = some lateOverlappingCause
#guard outcome false { origination := some 10, maxWait := some 5 } 20 true =
  .reject timedOutCause true

end FiveGLean.TS29274.LateRequest
