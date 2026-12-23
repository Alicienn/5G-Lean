/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.2.3: reception of paging

The records matched in RRC_IDLE and RRC_INACTIVE, the information forwarded to
upper layers and the system information and warning acquisitions.
-/

namespace FiveGLean.TS36331.PagingReception

inductive State
  | idle
  | inactive
  deriving Repr, DecidableEq

structure Record where
  upperIdentity : Option Nat
  fullIRnti : Option Nat
  deriving Repr, DecidableEq

structure Ue where
  state : State
  identities : List Nat
  storedIRnti : Nat
  priorityAccessIdentity : Bool
  causeSupported : Bool
  deriving Repr, DecidableEq

inductive Effect
  /-- Forwarded to upper layers, with the paging cause when supported. -/
  | forward (withCause : Bool)
  | storeMtEdt
  | resumeHighPriority
  | resumeMtAccess
  | leaveInactive
  deriving Repr, DecidableEq

private def matchesUpper (u : Ue) (r : Record) : Bool :=
  r.upperIdentity.any u.identities.contains

/-- The effects of one record. -/
@[req "REQ-36331-5.3.2.3-002" "REQ-36331-5.3.2.3-003" "REQ-36331-5.3.2.3-004"
  "REQ-36331-5.3.2.3-005"]
def record (u : Ue) (r : Record) : List Effect :=
  match u.state with
  | .idle => if matchesUpper u r then [.forward u.causeSupported, .storeMtEdt] else []
  | .inactive =>
    if r.fullIRnti = some u.storedIRnti then
      [if u.priorityAccessIdentity then .resumeHighPriority else .resumeMtAccess]
    else if matchesUpper u r then [.forward u.causeSupported, .leaveInactive]
    else []

/-- Records are handled in order. -/
@[req "REQ-36331-5.3.2.3-001"]
def receive (u : Ue) (rs : List Record) : List Effect := rs.flatMap (record u)

/-- A match on a stored I-RNTI resumes; a match on an upper layer identity
forwards and leaves RRC_INACTIVE. -/
@[req "REQ-36331-5.3.2.3-006" "REQ-36331-5.3.2.3-007" "REQ-36331-5.3.2.3-008"
  "REQ-36331-5.3.2.3-009"]
theorem inactive_upper_match (u : Ue) (r : Record) (hs : u.state = .inactive)
    (h : matchesUpper u r = true) (hi : r.fullIRnti ≠ some u.storedIRnti) :
    record u r = [.forward u.causeSupported, .leaveInactive] := by
  simp [record, hs, h, hi]

/-- A record for someone else has no effect. -/
theorem unmatched_ignored (u : Ue) (r : Record) (h : matchesUpper u r = false)
    (hi : r.fullIRnti ≠ some u.storedIRnti) : record u r = [] := by
  cases hs : u.state <;> simp [record, hs, h, hi]

/-! ## Indications in the same message -/

structure Indications where
  siModification : Bool
  siModificationEdrx : Bool
  longDrx : Bool
  etws : Bool
  cmas : Bool
  eabModification : Bool
  uacModification : Bool
  redistribution : Bool
  deriving Repr, DecidableEq

structure Caps where
  etws : Bool
  cmas : Bool
  eab : Bool
  blOrCe5gc : Bool
  redistribution : Bool
  sib10 : Bool
  sib11 : Bool
  sib12 : Bool
  deriving Repr, DecidableEq

inductive Acquire
  | required
  | sib1Now
  | sib (number : Nat)
  | invalidate (number : Nat)
  | redistribute
  deriving Repr, DecidableEq

private def when_ (b : Bool) (a : List Acquire) : List Acquire := if b then a else []

@[req "REQ-36331-5.3.2.3-010" "REQ-36331-5.3.2.3-011" "REQ-36331-5.3.2.3-012"
  "REQ-36331-5.3.2.3-013"]
def etwsAndSi (i : Indications) (c : Caps) : List Acquire :=
  when_ (if i.longDrx then i.siModificationEdrx else i.siModification) [.required] ++
  when_ (i.etws && c.etws)
    ([.sib1Now] ++ when_ c.sib10 [.sib 10] ++ when_ c.sib11 [.sib 11])

@[req "REQ-36331-5.3.2.3-014" "REQ-36331-5.3.2.3-015" "REQ-36331-5.3.2.3-016"
  "REQ-36331-5.3.2.3-017"]
def cmasAndEab (i : Indications) (c : Caps) (idle : Bool) : List Acquire :=
  when_ (i.cmas && c.cmas) ([.sib1Now] ++ when_ c.sib12 [.sib 12]) ++
  when_ (idle && i.eabModification && c.eab) [.invalidate 14, .sib1Now, .sib 14]

@[req "REQ-36331-5.3.2.3-019" "REQ-36331-5.3.2.3-020" "REQ-36331-5.3.2.3-021"]
def uac (i : Indications) (c : Caps) (idle : Bool) : List Acquire :=
  when_ (idle && i.uacModification && c.blOrCe5gc) [.invalidate 25, .sib1Now, .sib 25]

/-- A changed access barring configuration is read again. -/
@[req "REQ-36331-5.3.2.3-018"]
theorem eab_reread (i : Indications) (c : Caps) (hm : i.eabModification = true)
    (hc : c.eab = true) : .sib 14 ∈ cmasAndEab i c true := by
  simp [cmasAndEab, when_, hm, hc]

@[req "REQ-36331-5.3.2.3-022"]
def redistribution (i : Indications) (c : Caps) (idle : Bool) : List Acquire :=
  when_ (idle && i.redistribution && c.redistribution) [.redistribute]

theorem connected_keeps_eab (i : Indications) (c : Caps) :
    .invalidate 25 ∉ uac i c false := by
  simp [uac, when_]

end FiveGLean.TS36331.PagingReception
