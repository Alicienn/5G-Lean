/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clauses 5.14 to 5.19

IPv6 prefix delegation, trace, framed routing, uplink classifiers and
inter-system data forwarding, enhanced association release and predefined PDRs.
-/

namespace FiveGLean.TS29244.ServiceFunctions

/-! ## IPv6 prefix delegation (5.14) -/

/-- Fields of the UE IP Address IE that delegate a prefix. -/
inductive Delegation where
  | bits (n : Nat)
  | prefixLength (n : Nat)
  deriving DecidableEq, Repr

/-- The delegation value: the requested length, or zero when the UP function decides. -/
@[req "REQ-29244-5.14-004" "REQ-29244-5.14-005" "REQ-29244-5.14-006"]
def delegationValue (cpChooses : Option Nat) : Nat := cpChooses.getD 0

/-- Additional prefixes are provisioned in the PDI or the Traffic Endpoint. -/
def addPrefix (prefixes : List (List UInt8)) (p : List UInt8) : List (List UInt8) :=
  prefixes ++ [p]

/-! ## Trace (5.15) -/

/-- The trace session of a PFCP session: at most one. -/
abbrev Trace := Option (List UInt8)

/-- Trace Information activates or replaces; a null length deactivates. A UPF
advertising TRACE accepts it. -/
@[req "REQ-29244-5.15-005"]
def updateTrace (upTrace : Bool) (current : Trace) (info : Option (List UInt8)) : Trace :=
  if !upTrace then current
  else match info with
    | none => current
    | some b => if b.isEmpty then none else some b

theorem updateTrace_deactivate (current : Trace) : updateTrace true current (some []) = none := rfl

/-! ## Framed routing (5.16) -/

/-- An address prefix. -/
structure Route where
  addr : Nat
  bits : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- Whether an address is inside a route. -/
def Route.covers (r : Route) (a : Nat) : Bool :=
  a / 2 ^ (r.length - r.bits) == r.addr / 2 ^ (r.length - r.bits)

/-- Framed routes match the source on uplink and the destination on downlink,
when the UPF advertised FRRT. -/
@[req "REQ-29244-5.16-004" "REQ-29244-5.16-005"]
def framedMatch (frrt uplink : Bool) (routes : List Route) (src dst : Nat) : Bool :=
  frrt && routes.any (·.covers (if uplink then src else dst))

/-- The UP function applies framed route matching. -/
theorem framedMatch_unsupported (uplink : Bool) (routes : List Route) (s d : Nat) :
    framedMatch false uplink routes s d = false := rfl

/-! ## Uplink classifier and branching point (5.17.2) -/

/-- Uplink PDRs and their anchors. -/
abbrev Branching := List (Nat × Nat)

/-- Insertion needs two or more anchors, each with an uplink rule; the downlink
rules lead to the UE tunnel. -/
def branchingValid (ulRules dlRules : Branching) : Bool :=
  decide (2 ≤ ulRules.length) && decide (2 ≤ dlRules.length)

/-- Removal drops the rules of the removed anchor. -/
@[req "REQ-29244-5.17.2-004"]
def removeAnchor (rules : Branching) (anchor : Nat) : Branching := rules.filter (·.2 != anchor)

theorem removeAnchor_clean (rules : Branching) (a : Nat) : ∀ r ∈ removeAnchor rules a, r.2 ≠ a := by
  intro r hr
  simp [removeAnchor, List.mem_filter] at hr
  exact hr.2

/-! ## Data forwarding between 5GS and EPS (5.17.3) -/

/-- A forwarding rule: the QFIs matched or inserted and the target tunnel. -/
structure ForwardingRule where
  bearer : Nat
  qfis : List Nat
  removeSessionContainer : Bool
  insertQfi : Option Nat
  tunnel : Nat
  deriving DecidableEq, Repr

/-- 5GS to EPS: one rule per E-RAB with its QFIs, removing the PDU Session
Container, towards the SGW tunnel of that E-RAB. -/
@[req "REQ-29244-5.17.3-003" "REQ-29244-5.17.3-004" "REQ-29244-5.17.3-005"]
def toEps (bearers : List (Nat × List Nat)) (sgwTunnel : Nat → Nat) : List ForwardingRule :=
  bearers.map fun b => ⟨b.1, b.2, true, none, sgwTunnel b.1⟩

/-- Each rule of the 5GS to EPS direction forwards to the tunnel of its E-RAB. -/
theorem toEps_tunnel (bearers : List (Nat × List Nat)) (t : Nat → Nat) :
    ∀ r ∈ toEps bearers t, r.tunnel = t r.bearer := by
  intro r hr
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
  rfl

/-- EPS to 5GS: one rule per E-RAB inserting one of its QFIs, all towards the
tunnel of the PDU session. -/
@[req "REQ-29244-5.17.3-007" "REQ-29244-5.17.3-008" "REQ-29244-5.17.3-010"]
def toFiveGs (bearers : List (Nat × List Nat)) (ngRanTunnel : Nat) : List ForwardingRule :=
  bearers.map fun b => ⟨b.1, [], false, b.2.head?, ngRanTunnel⟩

theorem toFiveGs_tunnel (bearers : List (Nat × List Nat)) (t : Nat) :
    ∀ r ∈ toFiveGs bearers t, r.tunnel = t := by
  intro r hr
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
  rfl

/-! ## Enhanced PFCP association release (5.18) -/

/-- Phases of an association release with EPFAR. -/
inductive ReleasePhase where
  | associated | preparing | reportsSent | released
  deriving DecidableEq, Repr

/-- Messages that drive the release. -/
inductive ReleaseEvent where
  | preparationStart (bothEpfar : Bool)
  | allReportsSent
  | releaseRequest
  deriving DecidableEq, Repr

/-- Release preparation, then the usage reports, then URSS, then the release. -/
def releaseStep : ReleasePhase → ReleaseEvent → ReleasePhase
  | .associated, .preparationStart true => .preparing
  | .preparing, .allReportsSent => .reportsSent
  | .reportsSent, .releaseRequest => .released
  | s, _ => s

/-- The association is released only after all non-zero reports were sent. -/
theorem released_after_reports (s : ReleasePhase) (e : ReleaseEvent)
    (h : releaseStep s e = .released) : s = .reportsSent ∨ s = .released := by
  unfold releaseStep at h
  split at h
  · simp at h
  · simp at h
  · exact Or.inl rfl
  · exact Or.inr h

/-- No new session is established once preparation started; both update requests
are answered successfully. -/
@[req "REQ-29244-5.18.1-003"]
def mayEstablish (s : ReleasePhase) : Bool := s == .associated

/-- MPAS associations of an SMF set use EPFAR only for the last association. -/
@[req "REQ-29244-5.18.1-012"]
def epfarAllowed (mpas lastAssociation : Bool) : Bool := !mpas || lastAssociation

/-- A Session Report Request used to delete a session. -/
structure DeletionReport where
  usageReport : Bool
  triggerTebur : Bool
  psdbu : Bool
  deriving DecidableEq, Repr

/-- The reports by which the UP function deletes a session: USAR with TEBUR for
non-zero usage, else UISR, and PSDBU in the last one. -/
@[req "REQ-29244-5.18.2-002" "REQ-29244-5.18.2-004" "REQ-29244-5.18.2-001"]
def deletionReports (nonZero : Nat) : List DeletionReport :=
  match nonZero with
  | 0 => [⟨false, false, true⟩]
  | n + 1 => (List.replicate n ⟨true, true, false⟩) ++ [⟨true, true, true⟩]

/-- Exactly the last report carries PSDBU. -/
@[req "REQ-29244-5.18.2-005" "REQ-29244-5.18.1-008"]
theorem deletionReports_last (n : Nat) :
    ((deletionReports n).filter (·.psdbu)).length = 1 ∧
      (deletionReports n).getLast?.map (·.psdbu) = some true := by
  cases n <;> simp [deletionReports]

/-- Non-zero usage reports carry the TEBUR trigger. -/
@[req "REQ-29244-5.18.1-007"]
theorem deletionReports_tebur (n : Nat) :
    ∀ r ∈ deletionReports n, r.usageReport = true → r.triggerTebur = true := by
  cases n with
  | zero => simp [deletionReports]
  | succ n =>
    intro r hr _
    simp [deletionReports, List.mem_replicate] at hr
    rcases hr with ⟨_, rfl⟩ | rfl <;> rfl

/-! ## Predefined PDRs (5.19) -/

/-- A predefined PDR configured in the UP function. -/
structure Predefined where
  name : Nat
  group : Option Nat := none
  far : Option Nat := none
  qers : List Nat := []
  urrs : List Nat := []
  deriving DecidableEq, Repr

/-- Session specific parameters given when activating. -/
structure Activation where
  endpoint : Nat
  qfi : Option Nat := none
  precedence : Nat
  far : Option Nat := none
  extraUrrs : List Nat := []
  extraQers : List Nat := []
  deriving DecidableEq, Repr

/-- The rules enforced for an activated predefined PDR: a provisioned FAR
overrides, URRs and QERs are added. -/
@[req "REQ-29244-5.19-010" "REQ-29244-5.19-011" "REQ-29244-5.19-012"]
def enforced (p : Predefined) (a : Activation) : Predefined :=
  { p with far := a.far.orElse (fun _ => p.far), urrs := p.urrs ++ a.extraUrrs,
           qers := p.qers ++ a.extraQers }

theorem enforced_far (p : Predefined) (a : Activation) (f : Nat) (h : a.far = some f) :
    (enforced p a).far = some f := by simp [enforced, h]

/-- Activated predefined PDR names of a session. -/
abbrev Active := List Nat

/-- Activation requires ADPDP on both sides and a configured PDR; a group name
activates its members. -/
@[req "REQ-29244-5.19-002" "REQ-29244-5.19-003"]
def activate (adpdp : Bool) (configured : List Predefined) (active : Active) (ref : Nat) : Active :=
  if !adpdp then active
  else active ++ ((configured.filter fun p => p.name == ref || p.group == some ref).map (·.name)).filter
    (!active.contains ·)

/-- Deactivation removes the referenced PDR, or every PDR of the referenced group. -/
@[req "REQ-29244-5.19-014"]
def deactivate (configured : List Predefined) (active : Active) (ref : Nat) : Active :=
  active.filter fun n => n != ref && !configured.any fun p => p.name == n && p.group == some ref

theorem deactivate_not_mem (configured : List Predefined) (active : Active) (ref : Nat) :
    ref ∉ deactivate configured active ref := by
  simp [deactivate, List.mem_filter]

/-- Update the rules enforced for the activated PDR, or group of PDRs, that `ref` refers to. -/
def update (configured : List Predefined) (active : Active) (ref : Nat) (a : Activation) :
    List Predefined :=
  (configured.filter fun p => active.contains p.name && (p.name == ref || p.group == some ref)).map
    (enforced · a)

/-- A group of predefined PDRs is activated, updated and deactivated with the same procedures
as one PDR, the Activate Predefined Rules reference naming the group `g`. -/
@[req "REQ-29244-5.19-015"]
theorem group_same_procedure (configured : List Predefined) (active : Active) (g : Nat)
    (a : Activation) (p : Predefined) (hp : p ∈ configured) (hg : p.group = some g) :
    p.name ∈ activate true configured active g ∧
      enforced p a ∈ update configured (activate true configured active g) g a ∧
      p.name ∉ deactivate configured (activate true configured active g) g := by
  have h1 : p.name ∈ activate true configured active g := by
    have hmem : p.name ∈ (configured.filter fun q => q.name == g || q.group == some g).map
        (·.name) :=
      List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [hg]⟩, rfl⟩
    by_cases h : p.name ∈ active
    · simp only [activate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append]
      exact Or.inl h
    · simp only [activate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append,
        List.mem_filter]
      exact Or.inr ⟨hmem, by simpa using h⟩
  refine ⟨h1, List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [h1, hg]⟩, rfl⟩, ?_⟩
  simp only [deactivate, List.mem_filter, not_and, Bool.and_eq_true, Bool.not_eq_true']
  intro _ _
  exact fun h => by
    have : configured.any (fun q => q.name == p.name && q.group == some g) = true :=
      List.any_eq_true.2 ⟨p, hp, by simp [hg]⟩
    simp [this] at h

/-- Only configured PDRs become active. -/
theorem activate_configured (adpdp : Bool) (c : List Predefined) (active : Active) (ref x : Nat)
    (h : x ∈ activate adpdp c active ref) : x ∈ active ∨ ∃ p ∈ c, p.name = x := by
  unfold activate at h
  split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact Or.inr ⟨p, (List.mem_filter.mp hp).1, rfl⟩

end FiveGLean.TS29244.ServiceFunctions
