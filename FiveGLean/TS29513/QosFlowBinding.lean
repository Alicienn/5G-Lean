/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.513 clauses 6.4 and 6.5.3: QoS flow binding in the SMF and MB-SMF

A state is the list of QoS flows of one PDU session, each with its binding parameters and the
PCC rules bound to it. `bind` places a rule, `remove` removes one and `rebind` re-evaluates a
binding. The main theorem is that a rule that requires a dedicated QoS flow is never sharing
one, whatever sequence of operations is applied.

The default QoS flow is the flow with the identifier `defaultQfi`. Local policies that force
a new flow are the `forceNew` argument of `bind`.
-/

namespace FiveGLean.TS29513.FlowBinding

open FiveGLean.Spec

/-- The QoS flow binding parameters. -/
@[req "REQ-29513-6.4-001"]
structure Params where
  fiveQi : Nat
  arp : Nat
  qnc : Option Bool := none
  priorityLevel : Option Nat := none
  averagingWindow : Option Nat := none
  maxDataBurstVolume : Option Nat := none
  deriving DecidableEq, Repr

/-- A PCC rule, with the properties that restrict its binding. -/
structure Rule where
  id : Nat
  params : Params
  /-- "defQosFlowIndication" of the referred QoS data decision, if received. -/
  defQosFlow : Option Bool := none
  tscai : Bool := false
  alternativeQos : Bool := false
  qosMonitoring : Bool := false
  trafficParameters : Bool := false
  pduSetControl : Bool := false
  dataBurstHandling : Bool := false
  /-- Indication of support of ECN marking for L4S ("l4sInd"). -/
  l4s : Bool := false
  gbr : Bool := false
  /-- The access on which the flow is allowed (MA PDU session). -/
  access : Option Nat := none
  /-- The PDU session anchor, when a dynamic CN packet delay budget is used. -/
  anchor : Option Nat := none
  /-- The UE requested this rule with the Segregation bit set. -/
  segregation : Bool := false
  deriving DecidableEq, Repr

/-- The rule has to be alone on its QoS flow. -/
@[req "REQ-29513-6.4-018"]
def Rule.exclusive (r : Rule) : Bool :=
  r.tscai || r.alternativeQos || r.qosMonitoring || r.trafficParameters || r.pduSetControl ||
    r.dataBurstHandling

structure Flow where
  qfi : Nat
  params : Params
  rules : List Rule
  deriving DecidableEq, Repr

/-- The identifier this model gives to the flow associated with the default QoS rule. -/
def defaultQfi : Nat := 1

/-- Two rules may share a flow: same ECN marking support, GBR rules allowed on different
access apart, and different PDU session anchors apart. -/
@[req "REQ-29513-6.4-017" "REQ-29513-6.4-020" "REQ-29513-6.4-021"]
def Rule.compatible (a b : Rule) : Bool :=
  !a.exclusive && !b.exclusive && a.l4s == b.l4s &&
    !(a.gbr && b.gbr && a.access != b.access) &&
    !(a.anchor.isSome && b.anchor.isSome && a.anchor != b.anchor)

/-- An existing flow can take the rule: same binding parameters and compatible rules. -/
def Flow.accepts (f : Flow) (r : Rule) : Bool :=
  f.params == r.params && !r.exclusive && f.rules.all (r.compatible ·)

/-- A QFI not used by any flow and different from the default one. -/
def freshQfi (fs : List Flow) : Nat :=
  (fs.map (·.qfi)).foldr Nat.max defaultQfi + 1

def newFlow (fs : List Flow) (r : Rule) : Flow :=
  { qfi := freshQfi fs, params := r.params, rules := [r] }

/-- Add the rule to the first flow satisfying `p`. -/
def addFirst (p : Flow → Bool) (r : Rule) : List Flow → Option (List Flow)
  | [] => none
  | f :: fs =>
    if p f then some ({ f with rules := r :: f.rules } :: fs)
    else (addFirst p r fs).map (f :: ·)

/-- The rule goes to the default QoS flow. -/
def toDefault (fs : List Flow) (r : Rule) : Bool :=
  r.defQosFlow == some true && !r.exclusive &&
    fs.any (fun f => f.qfi == defaultQfi && f.rules.all (r.compatible ·))

/-- QoS flow binding. A rule with "defQosFlowIndication" goes to the default flow; otherwise
an existing flow with the same binding parameters is used when allowed; otherwise, and when
the SMF decides so (local policy or segregation request), a new flow is created. -/
@[req "REQ-29513-6.4-003" "REQ-29513-6.4-004" "REQ-29513-6.4-005" "REQ-29513-6.4-007"]
def bind (forceNew : Bool) (fs : List Flow) (r : Rule) : List Flow :=
  if toDefault fs r then
    (addFirst (fun f => f.qfi == defaultQfi && f.rules.all (r.compatible ·)) r fs).getD fs
  else if forceNew || r.segregation then
    fs ++ [newFlow fs r]
  else
    (addFirst (fun f => f.qfi != defaultQfi && f.accepts r) r fs).getD (fs ++ [newFlow fs r])

/-- The values of the enforced session rule's "authDefQos" for the default QoS flow. -/
structure DefaultQos where
  gbrType : Bool
  fiveQi : Nat
  arp : Nat
  priorityLevel : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether a rule may be on the default flow: for a non-GBR default flow its 5QI, ARP and
priority level are those of "authDefQos"; for a GBR one it carries "defQosFlowIndication". -/
@[req "REQ-29513-6.4-002"]
def allowedOnDefault (d : DefaultQos) (r : Rule) : Bool :=
  if d.gbrType then r.defQosFlow == some true
  else r.params.fiveQi == d.fiveQi && r.params.arp == d.arp &&
    (d.priorityLevel.isNone || r.params.priorityLevel == d.priorityLevel)

/-- Remove a rule. A flow without rules is deleted, except the default flow. -/
@[req "REQ-29513-6.4-013" "REQ-29513-6.4-014"]
def remove (fs : List Flow) (ruleId : Nat) : List Flow :=
  (fs.map fun f => { f with rules := f.rules.filter (·.id != ruleId) }).filter
    fun f => !f.rules.isEmpty || f.qfi == defaultQfi

/-- When a flow is removed, the PCF is told which rules went with it. -/
@[req "REQ-29513-6.4-015"]
def removeFlow (fs : List Flow) (qfi : Nat) : List Flow × List Nat :=
  (fs.filter (·.qfi != qfi), (fs.filter (·.qfi == qfi)).flatMap (·.rules.map (·.id)))

/-- A change to an installed rule. -/
structure Change where
  old : Rule
  new : Rule
  deriving Repr

/-- A binding is re-evaluated when the binding parameters or the default flow indication
change, but not for a change of the TSC assistance container or PDU set control content
alone (which this model does not see as a binding parameter). -/
@[req "REQ-29513-6.4-010" "REQ-29513-6.4-019" "REQ-29513-6.4-022"]
def needsReevaluation (c : Change) : Bool :=
  c.old.params != c.new.params || c.old.defQosFlow != c.new.defQosFlow

/-- Re-evaluate the binding of a rule: remove it and bind the new version. -/
@[req "REQ-29513-6.4-008" "REQ-29513-6.4-011"]
def rebind (fs : List Flow) (r : Rule) : List Flow :=
  bind false (remove fs r.id) r

/-- The same parameter change for every rule of a flow modifies the flow instead of
re-evaluating the bindings. -/
@[req "REQ-29513-6.4-012"]
def modifyFlow (f : Flow) (p : Params) : Flow :=
  { f with params := p, rules := f.rules.map fun r => { r with params := p } }

/-- What the SMF does when the PCF changes the parameters of rules of one flow. -/
def changeParams (fs : List Flow) (qfi : Nat) (changes : List Change) (p : Params) :
    List Flow :=
  let target := fs.find? (·.qfi == qfi)
  let wholeFlow := target.any fun f =>
    f.rules.all fun r => changes.any fun c => c.old.id == r.id && c.new.params == p
  if wholeFlow then fs.map fun f => if f.qfi == qfi then modifyFlow f p else f
  else changes.foldl (fun acc c => rebind acc c.new) fs

/-- The PCC rules the PCF supplies to the SMF. -/
@[req "REQ-29513-6.4-006"]
inductive PcfOperation where
  | install (r : Rule)
  | modify (r : Rule)
  | remove (ruleId : Nat)
  deriving Repr

/-- Apply one PCF operation. A UE requested segregation is honoured through `Rule.segregation`,
which `bind` turns into a new, dedicated flow. -/
@[req "REQ-29513-6.4-009"]
def apply (fs : List Flow) : PcfOperation → List Flow
  | .install r => bind false fs r
  | .modify r => rebind fs r
  | .remove i => remove fs i

/-! ### Invariant: dedicated flows stay dedicated -/

/-- A flow is well formed: an exclusive rule is the only rule of its flow. -/
def Flow.Dedicated (f : Flow) : Prop :=
  ∀ r ∈ f.rules, r.exclusive = true → f.rules.length = 1

def Dedicated (fs : List Flow) : Prop := ∀ f ∈ fs, f.Dedicated

theorem dedicated_of_shared {f : Flow} (h : ∀ r ∈ f.rules, r.exclusive = false) :
    f.Dedicated := by
  intro r hr he
  simp [h r hr] at he

theorem compatible_not_exclusive {a b : Rule} (h : a.compatible b = true) :
    a.exclusive = false ∧ b.exclusive = false := by
  simp only [Rule.compatible, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2⟩

theorem addFirst_dedicated {p : Flow → Bool} {r : Rule} (hr : r.exclusive = false)
    (hp : ∀ f, p f = true → f.rules.all (r.compatible ·) = true) :
    ∀ fs gs, addFirst p r fs = some gs → Dedicated fs → Dedicated gs := by
  intro fs
  induction fs with
  | nil => simp [addFirst]
  | cons f rest ih =>
    intro gs h hd
    simp only [addFirst] at h
    split at h
    · rename_i hpf
      cases h
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · apply dedicated_of_shared
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hr
        · have := List.all_eq_true.1 (hp f hpf) x hx
          exact (compatible_not_exclusive this).2
      · exact hd g (List.mem_cons_of_mem _ hg)
    · cases hrest : addFirst p r rest with
      | none => simp [hrest] at h
      | some ts =>
        simp [hrest] at h
        subst h
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hd g List.mem_cons_self
        · exact ih ts hrest (fun x hx => hd x (List.mem_cons_of_mem _ hx)) g hg

theorem getD_addFirst_dedicated {p : Flow → Bool} {r : Rule} (hr : r.exclusive = false)
    (hp : ∀ f, p f = true → f.rules.all (r.compatible ·) = true) {fs ds : List Flow}
    (hfs : Dedicated fs) (hds : Dedicated ds) : Dedicated ((addFirst p r fs).getD ds) := by
  cases h : addFirst p r fs with
  | none => exact hds
  | some gs => exact addFirst_dedicated hr hp fs gs h hfs

theorem append_new_dedicated {fs : List Flow} (r : Rule) (h : Dedicated fs) :
    Dedicated (fs ++ [newFlow fs r]) := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact h f hf
  · simp only [List.mem_singleton] at hf
    subst hf
    intro x _ _
    rfl

theorem bind_dedicated (b : Bool) {fs : List Flow} (r : Rule) (h : Dedicated fs) :
    Dedicated (bind b fs r) := by
  unfold bind
  split
  · rename_i hd
    simp only [toDefault, Bool.and_eq_true, Bool.not_eq_true'] at hd
    exact getD_addFirst_dedicated hd.1.2
      (fun f hf => (Bool.and_eq_true _ _ ▸ hf).2) h h
  · split
    · exact append_new_dedicated r h
    · cases hx : r.exclusive with
      | false =>
        refine getD_addFirst_dedicated hx (fun f hf => ?_) h (append_new_dedicated r h)
        simp only [Flow.accepts, Bool.and_eq_true] at hf
        exact hf.2.2
      | true =>
        have : ∀ gs : List Flow,
            addFirst (fun f => f.qfi != defaultQfi && f.accepts r) r gs = none := by
          intro gs
          induction gs with
          | nil => rfl
          | cons g rest ih =>
            have hg : g.accepts r = false := by simp [Flow.accepts, hx]
            simp [addFirst, hg, ih]
        rw [this]
        exact append_new_dedicated r h

theorem remove_dedicated {fs : List Flow} (i : Nat) (h : Dedicated fs) :
    Dedicated (remove fs i) := by
  intro f hf
  obtain ⟨hf, _⟩ := List.mem_filter.1 hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  intro r hr he
  have hr' := (List.mem_filter.1 hr).1
  have hlen := h g hg r hr' he
  have hle := List.length_filter_le (fun x : Rule => x.id != i) g.rules
  have hpos := List.length_pos_of_mem hr
  simp only at hr hpos ⊢
  omega

/-- A rule that needs a dedicated QoS flow never shares it, after any PCF operation. -/
@[req "REQ-29513-6.4-016"]
theorem apply_dedicated {fs : List Flow} (op : PcfOperation) (h : Dedicated fs) :
    Dedicated (apply fs op) := by
  cases op with
  | install r => exact bind_dedicated _ r h
  | modify r => exact bind_dedicated _ r (remove_dedicated _ h)
  | remove i => exact remove_dedicated i h

/-- Starting from the default flow alone, every sequence of PCF operations keeps it. -/
theorem run_dedicated (ops : List PcfOperation) (p : Params) :
    Dedicated (ops.foldl apply [⟨defaultQfi, p, []⟩]) := by
  have step : ∀ (ops : List PcfOperation) (fs : List Flow), Dedicated fs →
      Dedicated (ops.foldl apply fs) := by
    intro ops
    induction ops with
    | nil => exact fun _ h => h
    | cons o rest ih => exact fun fs h => ih _ (apply_dedicated o h)
  apply step
  intro f hf
  simp only [List.mem_singleton] at hf
  subst hf
  intro r hr
  cases hr

/-- After removal, no flow but the default one is empty, and the rule is gone. -/
theorem remove_spec (fs : List Flow) (i : Nat) :
    ∀ f ∈ remove fs i, (f.rules ≠ [] ∨ f.qfi = defaultQfi) ∧ ∀ r ∈ f.rules, r.id ≠ i := by
  intro f hf
  obtain ⟨hm, hk⟩ := List.mem_filter.1 hf
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 hm
  constructor
  · simpa [List.isEmpty_iff] using hk
  · intro r hr
    simpa using (List.mem_filter.1 hr).2

/-! ### MBS QoS flow binding, clause 6.5.3

The MBS binding parameters are the 5QI, ARP, priority level, averaging window and maximum
data burst volume (no QNC), so the model is the one above with `qnc := none` and none of the
restrictions that are specific to unicast rules. -/

/-- An MBS PCC rule as a binding rule without QNC and without unicast restrictions. -/
@[req "REQ-29513-6.5.3-001"]
def mbsRule (id fiveQi arp : Nat) (priorityLevel averagingWindow mdbv : Option Nat) : Rule :=
  { id, params := ⟨fiveQi, arp, none, priorityLevel, averagingWindow, mdbv⟩ }

@[req "REQ-29513-6.5.3-002" "REQ-29513-6.5.3-003"]
def mbsApply (fs : List Flow) : PcfOperation → List Flow := apply fs

@[req "REQ-29513-6.5.3-004" "REQ-29513-6.5.3-005" "REQ-29513-6.5.3-006"]
def mbsChangeParams := changeParams

@[req "REQ-29513-6.5.3-007" "REQ-29513-6.5.3-008"]
def mbsRemove (fs : List Flow) (ruleId : Nat) : List Flow := remove fs ruleId

@[req "REQ-29513-6.5.3-009"]
def mbsRemoveFlow := removeFlow

/-! ### Examples -/

private def voice : Params := { fiveQi := 1, arp := 2 }
private def start : List Flow := [⟨defaultQfi, { fiveQi := 9, arp := 8 }, []⟩]
private def r1 : Rule := { id := 1, params := voice }
private def r2 : Rule := { id := 2, params := voice }
private def r3 : Rule := { id := 3, params := voice, qosMonitoring := true }

#guard (bind false (bind false start r1) r2).length == 2
#guard (bind false (bind false start r1) r3).length == 3
#guard (bind false start { r1 with defQosFlow := some true }).length == 1
#guard (remove (bind false start r1) 1) == start

end FiveGLean.TS29513.FlowBinding
