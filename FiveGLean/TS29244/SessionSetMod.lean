/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Session.Table

/-!
# TS 29.244 clause 7.4.7: PFCP Session Set Modification

The CP function moves the reports of a set of PFCP sessions, selected by
FQ-CSID, Group Id or CP IP address, to an alternative SMF or PGW-C.
-/

namespace FiveGLean.TS29244.SessionSetMod

open FiveGLean.TS29244

/-- Selector of PFCP sessions. -/
inductive Selector where
  | fqCsid (csid : List UInt8)
  | groupId (group : List UInt8)
  | cpIp (address : List UInt8)
  deriving DecidableEq, Repr

/-- One Session Set Modification information element. -/
structure Move where
  selectors : List Selector
  /-- Alternative SMF or PGW-C address, IPv4 and/or IPv6. -/
  alternative : List (List UInt8)
  deriving DecidableEq, Repr

/-- A request: the sending node and the moves. -/
structure Request where
  nodeId : List UInt8
  moves : List Move
  deriving DecidableEq, Repr

/-- Each move has selectors and at least one IPv4 (4 octets) or IPv6 (16 octets) address of
the alternative SMF. -/
def Request.valid (r : Request) : Bool :=
  r.moves.all fun m => !m.selectors.isEmpty && !m.alternative.isEmpty &&
    m.alternative.all fun a => a.length == 4 || a.length == 16

/-- The request is sent on Sxb or N4 by the CP function, only when the UP
function supports RESPS. -/
@[req "REQ-29244-7.4.7.1-002"]
def mayRequest (i : Session.Iface) (upSupportsResps : Bool) : Bool :=
  (i == .sxb || i == .n4) && upSupportsResps

/-- A session known to the UP function. -/
structure PfcpSession where
  keys : List Selector
  reportTo : List (List UInt8)
  deriving DecidableEq, Repr

/-- Later Session Report Requests of selected sessions go to the alternative address. -/
@[req "REQ-29244-7.4.7.1-004" "REQ-29244-7.4.7.1-006" "REQ-29244-7.4.7.1-008"
  "REQ-29244-7.4.7.1-010"]
def PfcpSession.apply (s : PfcpSession) : List Move → PfcpSession
  | [] => s
  | m :: ms =>
    let s' := if m.selectors.any s.keys.contains then { s with reportTo := m.alternative } else s
    s'.apply ms

/-- A session that a move selects by FQ-CSID, Group Id or CP IP address sends its later Session
Report Requests to the alternative address, and keeps its selectors. -/
@[req "REQ-29244-5.22.4-008"]
theorem PfcpSession.apply_selected (s : PfcpSession) (m : Move)
    (h : m.selectors.any s.keys.contains = true) :
    (s.apply [m]).reportTo = m.alternative ∧ (s.apply [m]).keys = s.keys := by
  simp [PfcpSession.apply, h]

/-- A session that no move selects keeps its report destination. -/
theorem PfcpSession.apply_unselected (s : PfcpSession) (moves : List Move)
    (h : ∀ m ∈ moves, m.selectors.any s.keys.contains = false) : s.apply moves = s := by
  induction moves generalizing s with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m (List.mem_cons_self ..)
    simp only [PfcpSession.apply, hm, Bool.false_eq_true, ite_false]
    exact ih s fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Response of the UP function. -/
structure Response where
  nodeId : List UInt8
  accepted : Bool
  offendingIe : Option Nat
  deriving DecidableEq, Repr

/-- The response reports the offending IE exactly when a rejection is due to one. -/
@[req "REQ-29244-7.4.7.2-002" "REQ-29244-7.4.7.2-003" "REQ-29244-7.4.7.2-004"]
def answer (nodeId : List UInt8) (faultyIe : Option Nat) : Response :=
  { nodeId := nodeId, accepted := faultyIe.isNone, offendingIe := faultyIe }

theorem answer_offending (n : List UInt8) (f : Option Nat) :
    (answer n f).offendingIe.isSome = !(answer n f).accepted := by
  cases f <;> rfl

/-- IE type of PFCP Session Change Info. -/
def ieTypeSessionChangeInfo : Nat := 290

/-- The UP function moves the reports of the selected sessions when the request is valid, and
otherwise changes nothing and names the faulty information element. -/
def receive (nodeId : List UInt8) (sessions : List PfcpSession) (r : Request) :
    List PfcpSession × Response :=
  if r.valid then (sessions.map (·.apply r.moves), answer nodeId none)
  else (sessions, answer nodeId (some ieTypeSessionChangeInfo))

/-- An accepted request carries, in each PFCP Session Change Info, an alternative address of
IPv4 (4 octets) or IPv6 (16 octets) size, and the UP function applies the moves. -/
@[req "REQ-29244-7.4.7.1-012" "REQ-29244-7.4.7.1-013"]
theorem receive_accepted_addresses (nodeId : List UInt8) (sessions : List PfcpSession)
    (r : Request) (h : (receive nodeId sessions r).2.accepted = true) :
    (∀ m ∈ r.moves, m.alternative ≠ [] ∧ ∀ a ∈ m.alternative, a.length = 4 ∨ a.length = 16) ∧
      (receive nodeId sessions r).1 = sessions.map (·.apply r.moves) := by
  unfold receive at h ⊢
  split at h
  · rename_i hv
    refine ⟨fun m hm => ?_, by simp [hv]⟩
    simp only [Request.valid, List.all_eq_true, Bool.and_eq_true] at hv
    obtain ⟨⟨_, hne⟩, hlen⟩ := hv m hm
    refine ⟨by simpa using hne, fun a ha => ?_⟩
    simpa using hlen a ha
  · simp [answer] at h

end FiveGLean.TS29244.SessionSetMod
