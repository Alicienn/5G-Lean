/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.Keys

/-!
# TS 33.220: GBA user security settings, HSS and the reference points Zh and Zh'

The GUSS of clause 4.2.3, its retrieval over Zh with the timestamp option of
clause 4.5.2, and the fall-back to Zh' towards an HLR (clauses 4.4.5 and
4.4.12). The HSS and the HLR answer a request with a pure function of their data,
so they keep no bootstrapping state.
-/

namespace FiveGLean.TS33220

/-- Which of the two GBA_U keys protects Ua. -/
inductive KeyChoice where
  | ext | int
  deriving DecidableEq, Repr

/-- An application-specific user security setting: key selection indication and
identification or authorisation data of the application. -/
@[req "REQ-33220-4.2.3-006"]
structure Uss where
  app : Nat
  /-- The NAF Group attribute. -/
  group : Option Nat := none
  /-- The key selection indication of GBA_U. -/
  keyChoice : Option KeyChoice := none
  /-- Identification or authorisation data of the application. -/
  data : Octets := []
  deriving DecidableEq, Repr

/-- The GBA user security settings: the USSs and the parameters for the BSF. -/
@[req "REQ-33220-4.2.3-007" "REQ-33220-4.2.3-009"]
structure Guss where
  usses : List Uss := []
  /-- The issued UICC is GBA_U aware. -/
  gbaU : Bool := false
  /-- Subscriber specific key lifetime. -/
  lifetime : Option Nat := none
  /-- Time of the last modification by the HSS. -/
  timestamp : Option Nat := none
  deriving DecidableEq, Repr

/-- The HSS subscription data: private identities and GUSSs. A private identity has
at most one GUSS (the assignment is looked up as a function), and one GUSS can be
assigned to several identities of the same subscriber. -/
structure Hss where
  /-- Private identity (IMPI or IMSI) to GUSS identifier. -/
  assign : List (Octets × Nat)
  store : List (Nat × Guss)
  deriving Repr

/-- The only persistent storage of GUSSs. -/
@[req "REQ-33220-4.2.3-001" "REQ-33220-4.2.3-002" "REQ-33220-4.2.3-003"]
def Hss.guss (h : Hss) (impi : Octets) : Option Guss :=
  (h.assign.lookup impi).bind fun g => h.store.lookup g

/-- Two private identities assigned to the same GUSS get the same settings. -/
theorem Hss.guss_shared (h : Hss) (a b : Octets) (e : h.assign.lookup a = h.assign.lookup b) :
    h.guss a = h.guss b := by
  simp [Hss.guss, e]

/-- The NAF Group an HSS or a BSF of the operator knows for each NAF. -/
abbrev NafGroups := List (Octets × Nat)

/-- NAF Group definitions are equal in the HSS and every connected BSF. -/
@[req "REQ-33220-4.2.3-012" "REQ-33220-I.2.3-010" "REQ-33220-M.3.4-010"]
def groupsConsistent (hss : NafGroups) (bsfs : List NafGroups) : Prop := ∀ b ∈ bsfs, b = hss

/-- With consistent definitions every BSF maps a NAF to the group the HSS meant. -/
theorem groups_same_lookup (hss : NafGroups) (bsfs : List NafGroups)
    (h : groupsConsistent hss bsfs) (b : NafGroups) (hb : b ∈ bsfs) (naf : Octets) :
    b.lookup naf = hss.lookup naf := by
  rw [h b hb]

/-- The USSs of an application for a NAF of group `g`: the group-less ones and
those assigned to that group, so different groups can get different USSs. -/
@[req "REQ-33220-4.2.3-010" "REQ-33220-4.2.3-011" "REQ-33220-I.2.3-008" "REQ-33220-I.2.3-009"]
def Guss.forGroup (g : Guss) (grp : Option Nat) (app : Nat) : List Uss :=
  g.usses.filter fun u => u.app == app && (u.group == none || u.group == grp)

@[req "REQ-33220-M.3.4-008" "REQ-33220-M.3.4-009"]
theorem Guss.forGroup_sound (g : Guss) (grp : Option Nat) (app : Nat) (u : Uss)
    (h : u ∈ g.forGroup grp app) : u ∈ g.usses ∧ u.app = app ∧ (u.group = none ∨ u.group = grp) := by
  simpa [Guss.forGroup, List.mem_filter, Bool.and_eq_true] using h

/-! ## The timestamp option (clause 4.5.2) -/

/-- What the HSS returns about the GUSS. -/
inductive GussReply where
  /-- "GUSS TIMESTAMP EQUAL". -/
  | timestampEqual
  /-- The GUSS, if available. -/
  | full (guss : Option Guss)
  deriving DecidableEq, Repr

/-- The HSS says "equal" if and only if it implements the option, has compared the
two timestamps and they are equal; in any other case it sends the GUSS. -/
@[req "REQ-33220-4.5.2-006" "REQ-33220-4.5.2-007" "REQ-33220-4.5.2-008"]
def hssReply (implements : Bool) (sent : Option Nat) (stored : Option Guss) : GussReply :=
  match sent, stored.bind Guss.timestamp with
  | some a, some b => if implements = true ∧ a = b then .timestampEqual else .full stored
  | _, _ => .full stored

theorem hssReply_equal_iff (implements : Bool) (sent : Option Nat) (stored : Option Guss) :
    hssReply implements sent stored = .timestampEqual ↔
      implements = true ∧ ∃ t, sent = some t ∧ stored.bind Guss.timestamp = some t := by
  unfold hssReply
  cases sent with
  | none => simp
  | some a =>
    cases e : stored.bind Guss.timestamp with
    | none => simp
    | some b =>
      by_cases c : implements = true ∧ a = b
      · obtain ⟨c1, c2⟩ := c
        simp [c1, c2]
      · simp only [c, ite_false, reduceCtorEq, false_iff]
        rintro ⟨hi, t, h1, h2⟩
        exact c ⟨hi, by cases h1; cases h2; rfl⟩

/-- The timestamp the BSF may put in its request: that of its local copy. -/
@[req "REQ-33220-4.5.2-005"]
def bsfTimestamp (implements : Bool) (copy : Option Guss) : Option Nat :=
  if implements then copy.bind Guss.timestamp else none

/-- On "equal" the BSF keeps its local copy; otherwise it deletes it and stores
what it received. -/
@[req "REQ-33220-4.5.2-009" "REQ-33220-4.5.2-010"]
def bsfUpdateCopy (copy : Option Guss) : GussReply → Option Guss
  | .timestampEqual => copy
  | .full g => g

/-- If a timestamp identifies the content of the GUSS (the HSS changes the
timestamp with every modification), the BSF copy equals the HSS GUSS after the
exchange, with or without the option. -/
theorem guss_synchronised (bsfImpl hssImpl : Bool) (copy stored : Option Guss)
    (hts : ∀ c s, copy = some c → stored = some s → c.timestamp = s.timestamp → c = s) :
    bsfUpdateCopy copy (hssReply hssImpl (bsfTimestamp bsfImpl copy) stored) = stored := by
  by_cases h : hssReply hssImpl (bsfTimestamp bsfImpl copy) stored = .timestampEqual
  · rw [h]
    obtain ⟨-, t, h1, h2⟩ := (hssReply_equal_iff _ _ _).1 h
    have hc : copy.bind Guss.timestamp = some t := by
      cases bsfImpl <;> simp [bsfTimestamp] at h1
      exact h1
    cases copy with
    | none => simp at hc
    | some c =>
      cases stored with
      | none => simp at h2
      | some s =>
        simp only [Option.bind_some] at hc h2
        simp [bsfUpdateCopy, hts c s rfl rfl (by rw [hc, h2])]
  · have e : hssReply hssImpl (bsfTimestamp bsfImpl copy) stored = .full stored := by
      revert h
      unfold hssReply
      split <;> (try split) <;> simp
    rw [e]
    rfl

/-! ## Zh or Zh' -/

/-- The reference point towards the subscription data. -/
inductive HomePoint where
  | zh | zhPrime
  deriving DecidableEq, Repr

/-- If Zh is available in the HSS and the migration has happened, Zh is used;
otherwise the BSF gets vectors over Zh' from an HLR or an HSS. -/
@[req "REQ-33220-4.2.1-006"]
def homePoint (hssHasZh migrated : Bool) : HomePoint :=
  if hssHasZh && migrated then .zh else .zhPrime

/-- What one BSF request yields: exactly one authentication vector, and the GUSS
only over Zh. Zh' carries no other GBA function. -/
structure HomeAnswer (Av : Type) where
  av : Av
  guss : GussReply

/-- The home network answers a request initiated by the BSF. It is a function of
its data only: no bootstrapping state is required in the HSS or the HLR. -/
@[req "REQ-33220-4.4.5-002" "REQ-33220-4.4.5-004" "REQ-33220-4.4.5-007" "REQ-33220-4.4.5-008"]
def homeAnswer {Av : Type} (p : HomePoint) (vector : Octets → Av) (hss : Hss)
    (hssImpl : Bool) (impi : Octets) (sent : Option Nat) : HomeAnswer Av :=
  { av := vector impi
    guss := match p with
      | .zh => hssReply hssImpl sent (hss.guss impi)
      | .zhPrime => .full none }

/-- Over Zh' the BSF receives no GUSS, only the vector. -/
@[req "REQ-33220-4.4.12-003" "REQ-33220-4.4.12-004" "REQ-33220-4.4.12-005" "REQ-33220-4.2.6-001"]
theorem zhPrime_vector_only {Av : Type} (vector : Octets → Av) (hss : Hss) (i : Bool)
    (impi : Octets) (sent : Option Nat) :
    (homeAnswer .zhPrime vector hss i impi sent).av = vector impi ∧
      (homeAnswer .zhPrime vector hss i impi sent).guss = .full none :=
  ⟨rfl, rfl⟩

/-- Over Zh without the timestamp option the complete GUSS is sent. -/
@[req "REQ-33220-4.4.5-005" "REQ-33220-4.2.1-004"]
theorem zh_complete_guss {Av : Type} (vector : Octets → Av) (hss : Hss) (impi : Octets) :
    (homeAnswer .zh vector hss false impi none).guss = .full (hss.guss impi) := rfl

end FiveGLean.TS33220
