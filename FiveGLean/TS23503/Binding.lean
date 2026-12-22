/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29513.SessionBinding
import FiveGLean.TS29513.Bsf
import FiveGLean.TS29513.QosFlowBinding

/-!
# TS 23.503 clauses 6.1.1.2 and 6.1.3.2: binding and authorization

The stage 2 statements on session binding, the Binding Support Function and QoS flow binding,
tied to the stage 3 models of TS 29.513 (`FiveGLean.TS29513`): the architecture requirements are
proved of those models rather than modelled a second time.
-/

namespace FiveGLean.TS23503.Binding

open FiveGLean.Spec
open FiveGLean.TS29513

/-! ## Information the PCF needs for session binding (6.1.1.2.1) -/

/-- The events of a PDU session that the PCF has to learn. -/
inductive AddressEvent where
  | ipAllocated (addr : Nat) | ipReleased (addr : Nat)
  | dsTtMac (mac : Nat)
  | macDetected (mac : Nat)
  deriving DecidableEq, Repr

/-- The addresses the PCF knows of a PDU session. -/
structure Addresses where
  ips : List Nat := []
  dsTt : Option Nat := none
  macs : List Nat := []
  deriving DecidableEq, Repr

/-- The PCF updates its view of the session: IP address allocation and release, the DS-TT
port MAC address for TSN, and detected UE MAC addresses for Ethernet sessions. -/
@[req "REQ-23503-6.1.1.2.1-001" "REQ-23503-6.1.1.2.1-002" "REQ-23503-6.1.1.2.1-003"]
def Addresses.apply (a : Addresses) : AddressEvent → Addresses
  | .ipAllocated x => { a with ips := x :: a.ips }
  | .ipReleased x => { a with ips := a.ips.filter (· != x) }
  | .dsTtMac m => { a with dsTt := some m }
  | .macDetected m => { a with macs := m :: a.macs }

theorem release_removes (a : Addresses) (x : Nat) : x ∉ (a.apply (.ipReleased x)).ips := by
  simp [Addresses.apply]

/-- Two PDU sessions of one UE with the same private IPv4 address, in different slices. -/
def sessionSliceA : Binding.PduSession :=
  { id := 1, pduType := .ip, ipv4 := some 0x0a000001#32, dnn := "internet", snssai := "1" }

/-- The second session: same address and DNN, another slice. -/
def sessionSliceB : Binding.PduSession := { sessionSliceA with id := 2, snssai := "2" }

/-- A third session: same address and slice, another DNN. -/
def sessionDnnB : Binding.PduSession := { sessionSliceA with id := 3, dnn := "enterprise" }

/-- With private addresses the same IPv4 address may be allocated to PDU sessions of the same
DNN and different S-NSSAI, or of the same S-NSSAI and different DNN: the address alone does
not identify the session. -/
@[req "REQ-23503-6.1.1.2.1-004" "REQ-23503-6.1.1.2.1-005" "REQ-23503-6.1.1.2.1-006"]
theorem private_ipv4_ambiguous :
    let p : Binding.AfParams := { ueIpv4 := some 0x0a000001#32 }
    Binding.paramsMatch false p sessionSliceA = true ∧
      Binding.paramsMatch false p sessionSliceB = true ∧
      Binding.paramsMatch false p sessionDnnB = true := by
  decide

/-- The AF or the NEF may send the DNN and S-NSSAI in addition, which selects one session. -/
@[req "REQ-23503-6.1.1.2.1-007"]
theorem dnn_snssai_disambiguates :
    let p : Binding.AfParams :=
      { ueIpv4 := some 0x0a000001#32, dnn := some "internet", snssai := some "2" }
    Binding.bindSession false p [sessionSliceA, sessionSliceB, sessionDnnB] =
      some sessionSliceB := by
  simp [Binding.bindSession, Binding.eligible, Binding.paramsMatch, Binding.bindingApplies,
    Binding.ifProvided, Binding.ipv4Matches, sessionSliceA, sessionSliceB, sessionDnnB,
    Binding.best]

/-! ## The Binding Support Function (6.1.1.2.2) -/

/-- Which combinations of UE identity, slice and DNN the operator wants served by one PCF. -/
@[req "REQ-23503-6.1.1.2.2-001" "REQ-23503-6.1.1.2.2-002"]
inductive SamePcfPolicy where
  | ueSnssaiDnn | ueSnssai | none
  deriving DecidableEq, Repr

/-- The part of an SM policy association that identifies it for PCF selection. -/
structure SmKey where
  ue : Nat
  snssai : String
  dnn : String
  deriving DecidableEq, Repr

/-- Whether two associations have to use the same PCF. -/
def SamePcfPolicy.together (p : SamePcfPolicy) (a b : SmKey) : Bool :=
  match p with
  | .ueSnssaiDnn => a == b
  | .ueSnssai => a.ue == b.ue && a.snssai == b.snssai
  | .none => false

/-- Registered associations and the PCF serving each. -/
abbrev Registrations := List (SmKey × Nat)

/-- What the PCF does with a new association: register itself, or redirect to the PCF that
already serves the combination. -/
inductive PcfChoice where
  | registerSelf (pcf : Nat)
  | redirect (existing : Nat)
  deriving DecidableEq, Repr

/-- If no PCF is found for the combination the PCF registers itself, else it returns the
existing PCF with a redirection indication. -/
@[req "REQ-23503-6.1.1.2.2-003" "REQ-23503-6.1.1.2.2-004"]
def choosePcf (p : SamePcfPolicy) (regs : Registrations) (self : Nat) (k : SmKey) : PcfChoice :=
  match regs.find? (fun r => p.together r.1 k) with
  | some r => .redirect r.2
  | none => .registerSelf self

/-- Register the choice. -/
def register (p : SamePcfPolicy) (regs : Registrations) (self : Nat) (k : SmKey) :
    Registrations :=
  match choosePcf p regs self k with
  | .registerSelf s => (k, s) :: regs
  | .redirect e => (k, e) :: regs

/-- All associations that must be served together are served by one PCF. -/
def Consistent (p : SamePcfPolicy) (regs : Registrations) : Prop :=
  ∀ a ∈ regs, ∀ b ∈ regs, p.together a.1 b.1 = true → a.2 = b.2

theorem together_symm (p : SamePcfPolicy) (a b : SmKey) : p.together a b = p.together b a := by
  cases p
  · simp [SamePcfPolicy.together, Bool.beq_comm]
  · simp [SamePcfPolicy.together, Bool.beq_comm]
  · rfl

theorem together_trans (p : SamePcfPolicy) {a b c : SmKey} (h1 : p.together a b = true)
    (h2 : p.together b c = true) : p.together a c = true := by
  cases p
  · simp_all [SamePcfPolicy.together]
  · simp_all [SamePcfPolicy.together]
  · simp [SamePcfPolicy.together] at h1

/-- Following the procedure, the operator's choice of one PCF per combination holds after
every new association. -/
theorem register_consistent (p : SamePcfPolicy) (regs : Registrations) (self : Nat) (k : SmKey)
    (h : Consistent p regs) : Consistent p (register p regs self k) := by
  unfold register choosePcf
  cases hf : regs.find? (fun r => p.together r.1 k) with
  | none =>
    have hn : ∀ r ∈ regs, p.together r.1 k = false := fun r hr => by
      simpa using List.find?_eq_none.1 hf r hr
    intro a ha b hb hab
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · rw [together_symm] at hab; simp [hn b hb] at hab
    · simp [hn a ha] at hab
    · exact h a ha b hb hab
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    have hk : p.together r.1 k = true :=
      List.find?_some (p := fun x : SmKey × Nat => p.together x.1 k) hf
    have old : ∀ x ∈ regs, p.together x.1 k = true → x.2 = r.2 := fun x hx hxk =>
      h x hx r hr (together_trans p hxk (by rw [together_symm]; exact hk))
    intro a ha b hb hab
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · rw [together_symm] at hab; exact (old b hb hab).symm
    · exact old a ha hab
    · exact h a ha b hb hab

/-- The query of a consumer to the BSF. -/
structure BsfQuery where
  userId : Option Nat := none
  ueAddress : Option Nat := none
  dnnSnssai : Option (String × String) := none
  deriving DecidableEq, Repr

/-- Which PCF the BSF answers with. -/
inductive BsfTarget where
  | pcfForUe | pcfForPduSession | invalid
  deriving DecidableEq, Repr

/-- With only the user identity the BSF gives the PCF for the UE; with the user identity and
a (DNN, S-NSSAI), or with a UE address, a PCF for the PDU session. -/
@[req "REQ-23503-6.1.1.2.2-005" "REQ-23503-6.1.1.2.2-006" "REQ-23503-6.1.1.2.2-007"]
def bsfTarget (q : BsfQuery) : BsfTarget :=
  match q.ueAddress, q.userId, q.dnnSnssai with
  | some _, _, _ => .pcfForPduSession
  | none, some _, some _ => .pcfForPduSession
  | none, some _, none => .pcfForUe
  | none, none, _ => .invalid

theorem bsfTarget_identity_only (u : Nat) : bsfTarget { userId := some u } = .pcfForUe := rfl

theorem bsfTarget_address (a : Nat) (q : BsfQuery) (h : q.ueAddress = some a) :
    bsfTarget q = .pcfForPduSession := by
  simp [bsfTarget, h]

/-- The NF finds the BSF through the NRF or in its configuration: the TS 29.513 lookup. -/
@[req "REQ-23503-6.1.1.2.2-008"]
theorem bsf_found_by_either (nrf cfg : Option String) :
    (Bsf.findBsf nrf cfg).isSome = (nrf.isSome || cfg.isSome) := by
  cases nrf <;> cases cfg <;> rfl

/-- What the BSF may give the NRF in its profile: the address ranges and optionally the DNN,
S-NSSAI and IP domain lists, the latter as used for discovery. -/
@[req "REQ-23503-6.1.1.2.2-009"]
structure BsfProfile where
  ipv4Ranges : List (Nat × Nat) := []
  ipv6Prefixes : List (Nat × Nat) := []
  dnns : List String := []
  snssais : List String := []
  ipDomains : List String := []
  deriving DecidableEq, Repr

/-- The level of a binding and where requests go. -/
inductive Route where
  | set (setId : String)
  | instanceId (id : String)
  | nrfInSet (setId : String)
  | nrfInPcf (instanceId : String)
  | address (a : String)
  deriving DecidableEq, Repr

/-- A binding indication of the BSF answer: the PCF set or instance and the level. -/
structure BindingInfo where
  level : Bsf.SbaLevel
  id : String
  addresses : List String := []
  deriving DecidableEq, Repr

/-- The NF uses a received PCF set or instance identifier with its level as binding
indication; if it cannot reach the addresses and uses direct discovery it asks the NRF for
another instance of the set, or another service instance of the PCF. -/
@[req "REQ-23503-6.1.1.2.2-010" "REQ-23503-6.1.1.2.2-011" "REQ-23503-6.1.1.2.2-012"]
def routeByBsf (b : BindingInfo) (reachable directDiscovery : Bool) : List Route :=
  let level : Route := match b.level with
    | .nfSet => .set b.id
    | .nfInstance => .instanceId b.id
  if reachable || !directDiscovery then [level]
  else match b.level with
    | .nfSet => [.nrfInSet b.id]
    | .nfInstance => [.nrfInPcf b.id]

/-- The routing binding indication the NF puts in requests to the PCF. -/
@[req "REQ-23503-6.1.1.2.2-013"]
def requestRouting (b : BindingInfo) : Bsf.SbaLevel × String := (b.level, b.id)

/-- For an ongoing service session the PCF may give a binding indication, which is then used
instead of the BSF information. -/
@[req "REQ-23503-6.1.1.2.2-014" "REQ-23503-6.1.1.2.2-015"]
theorem pcf_indication_wins (p : Bsf.SbaLevel × String) (b : Option (Bsf.SbaLevel × String)) :
    Bsf.routingIndication (some p) b = some p := rfl

/-- A new PCF instance updates the binding in the BSF, after which discovery finds it. -/
@[req "REQ-23503-6.1.1.2.2-016"]
theorem update_binding_discovers (b : Bsf.Bsf) (x : Bsf.Binding) (a : List String)
    (p : Bsf.PcfInfo) (h : b.bindings = [x]) :
    Bsf.discover (Bsf.update b x.id a p).1 x.key = .ok p := by
  simp [Bsf.update, Bsf.discover, h]

/-- The BSF may be standalone or collocated with the PCF, UDR, NRF or SMF. -/
@[req "REQ-23503-6.1.1.2.2-017"]
theorem bsf_deployments :
    ∀ h : Bsf.Host, h ∈ Bsf.deployments := by
  intro h; cases h <;> decide

/-- A binding the BSF holds, with the expiry of its registration and the status of its
PCF. -/
structure Registration where
  binding : Nat
  expiresAt : Option Nat := none
  pcfRecoveredAt : Nat := 0
  registeredAt : Nat := 0
  deriving DecidableEq, Repr

/-- The BSF may watch the PCF status and recovery time and a configured expiry, and then ask
the PCF about a binding's validity. -/
@[req "REQ-23503-6.1.1.2.2-018" "REQ-23503-6.1.1.2.2-019"]
def needsValidityQuery (r : Registration) (now : Nat) : Bool :=
  decide (r.registeredAt < r.pcfRecoveredAt) || r.expiresAt.any (· ≤ now)

/-- A subscription of a consumer to be told when a PCF is registered. -/
structure BsfSubscription where
  supiOrGpsi : Nat
  forPduSession : Bool
  expiry : Option Nat := none
  deriving DecidableEq, Repr

/-- A consumer can subscribe for a PCF for the PDU session of a SUPI, and for a PCF for the
UE of a SUPI or GPSI. -/
@[req "REQ-23503-6.1.1.2.2-020" "REQ-23503-6.1.1.2.2-023"]
def subscribedFor (s : BsfSubscription) (supi : Nat) (pduSession : Bool) : Bool :=
  s.supiOrGpsi == supi && s.forPduSession == pduSession

/-- A subscription may carry an expiry time, and is no longer active once it is reached. -/
@[req "REQ-23503-6.1.1.2.2-021" "REQ-23503-6.1.1.2.2-024"]
def BsfSubscription.active (s : BsfSubscription) (now : Nat) : Bool :=
  s.expiry.all (now < ·)

/-- A consumer that still wants notifications after expiry creates a new subscription. -/
@[req "REQ-23503-6.1.1.2.2-022" "REQ-23503-6.1.1.2.2-025"]
def renew (s : BsfSubscription) (now : Nat) (newExpiry : Option Nat) (wanted : Bool) :
    Option BsfSubscription :=
  if s.active now then some s
  else if wanted then some { s with expiry := newExpiry } else none

theorem renew_active (s : BsfSubscription) (now : Nat) :
    renew s now none true = some s ∨ ∃ t, renew s now none true = some t ∧ t.active now = true := by
  unfold renew
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl, rfl⟩

/-! ## Session binding (6.1.3.2.1 and 6.1.3.2.2) -/

/-- For a service data flow of an AF session the AF session information is associated with
the QoS flow selected to carry it. -/
@[req "REQ-23503-6.1.3.2.1-001"]
def associateAfSession (fs : List FlowBinding.Flow) (ruleId afSession : Nat) :
    Option (Nat × Nat) :=
  (fs.find? fun f => f.rules.any (·.id == ruleId)).map fun f => (f.qfi, afSession)

theorem associateAfSession_flow {fs r a x} (h : associateAfSession fs r a = some x) :
    ∃ f ∈ fs, f.qfi = x.1 ∧ x.2 = a ∧ f.rules.any (·.id == r) = true := by
  unfold associateAfSession at h
  cases hf : fs.find? (fun f => f.rules.any (·.id == r)) with
  | none => simp [hf] at h
  | some f =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    subst h
    have hfr := List.find?_some hf
    exact ⟨f, List.mem_of_find?_eq_some hf, rfl, rfl, hfr⟩

/-- The PCF performs session binding with the PDU session parameters: a session it binds
matches all parameters the AF gave. -/
@[req "REQ-23503-6.1.3.2.2-001"]
theorem session_binding_sound {tsc p ss s} (h : Binding.bindSession tsc p ss = some s) :
    s ∈ ss ∧ Binding.paramsMatch tsc p s = true := by
  have he := Binding.bindSession_sound h
  exact ⟨he.1, by simpa [Binding.eligible] using (by
    have := he.2
    simp only [Binding.eligible, Bool.and_eq_true] at this
    exact this.2)⟩

/-- Once the session is found the PCF determines which PCC rules are affected: new ones to
install and existing ones to modify or remove. -/
@[req "REQ-23503-6.1.3.2.2-002"]
def affected (installed needed : List (Nat × String)) : List Binding.RuleChange :=
  Binding.affectedRules installed needed

/-- Ethernet PDU sessions are bound only when the policy control request trigger allows
it. -/
@[req "REQ-23503-6.1.3.2.2-003"]
theorem ethernet_binding_needs_trigger (s : Binding.PduSession) (i : Binding.AfInterface)
    (h : s.pduType = .ethernet) (hn : s.ethernetBindingAllowed = false) :
    Binding.bindingApplies i s = false := by
  simp [Binding.bindingApplies, h, hn]

/-! ## PCC rule authorization (6.1.3.2.3) -/

/-- The kind of service a PCC rule authorization is about. -/
inductive ServiceKind where
  | ordinary | emergency | userPlaneProvisioning
  deriving DecidableEq, Repr

/-- The inputs of an authorization. -/
structure Authorization where
  kind : ServiceKind
  selectedAfOrWithoutAf : Bool := true
  fiveGcRestrictionOk : Bool := true
  subscription : Option Bool := none
  emergencyLocalPolicy : Bool := true
  onboardingSnpn : Bool := false
  deriving DecidableEq, Repr

/-- Authorization of a dynamic PCC rule: 5GC restrictions and subscription information apply,
except that emergency services and remote provisioning in an onboarding SNPN need no
subscription; an emergency rule follows the local policy for emergency service. -/
@[req "REQ-23503-6.1.3.2.3-001" "REQ-23503-6.1.3.2.3-002" "REQ-23503-6.1.3.2.3-003"
  "REQ-23503-6.1.3.2.3-004"]
def authorize (a : Authorization) : Bool :=
  a.selectedAfOrWithoutAf && a.fiveGcRestrictionOk &&
    match a.kind with
    | .ordinary => a.subscription == some true
    | .emergency => a.emergencyLocalPolicy
    | .userPlaneProvisioning => a.onboardingSnpn || a.subscription == some true

/-- An emergency authorization does not depend on the subscription. -/
theorem emergency_without_subscription (a : Authorization) (s : Option Bool)
    (h : a.kind = .emergency) : authorize { a with subscription := s } = authorize a := by
  simp [authorize, h]

/-- Provisioning of SNPN credentials needs a subscription outside an onboarding SNPN, and
none inside it. The policies of clause 6.1.3.25 then apply. -/
@[req "REQ-23503-6.1.3.2.3-005" "REQ-23503-6.1.3.2.3-006"]
theorem provisioning_subscription (a : Authorization) (h : a.kind = .userPlaneProvisioning)
    (hs : a.selectedAfOrWithoutAf = true) (hr : a.fiveGcRestrictionOk = true) :
    authorize a = (a.onboardingSnpn || a.subscription == some true) := by
  simp [authorize, h, hs, hr]

/-! ## QoS flow binding (6.1.3.2.4) -/

open FlowBinding (Flow Rule bind remove removeFlow rebind changeParams needsReevaluation
  Change Params addFirst defaultQfi)

theorem addFirst_isSome (p : Flow → Bool) (r : Rule) :
    ∀ fs : List Flow, (∃ f ∈ fs, p f = true) → (addFirst p r fs).isSome = true := by
  intro fs
  induction fs with
  | nil => simp
  | cons g gs ih =>
    intro h
    unfold addFirst
    split
    · rfl
    · rename_i hg
      obtain ⟨f, hf, hp⟩ := h
      rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd hp hg
      · simpa using ih ⟨f, hf, hp⟩

theorem addFirst_length (p : Flow → Bool) (r : Rule) :
    ∀ (fs gs : List Flow), addFirst p r fs = some gs → gs.length = fs.length := by
  intro fs
  induction fs with
  | nil => simp [addFirst]
  | cons g l ih =>
    intro gs h
    unfold addFirst at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨l', hl, rfl⟩ := h
      simp [ih l' hl]

/-- When a QoS flow with identical binding parameters exists and can take the rule, the SMF
binds the rule to it: no new QoS flow is created. -/
@[req "REQ-23503-6.1.3.2.4-001" "REQ-23503-6.1.3.2.4-002"]
theorem bind_reuses_identical_flow (fs : List Flow) (r : Rule)
    (hseg : r.segregation = false) (hdef : r.defQosFlow ≠ some true)
    (f : Flow) (hf : f ∈ fs) (hacc : f.accepts r = true) (hq : f.qfi ≠ defaultQfi) :
    (bind false fs r).length = fs.length := by
  have hd : FlowBinding.toDefault fs r = false := by
    unfold FlowBinding.toDefault
    have : (r.defQosFlow == some true) = false := by simpa using hdef
    simp [this]
  have hex : ∃ g ∈ fs, (g.qfi != defaultQfi && g.accepts r) = true :=
    ⟨f, hf, by simp [hq, hacc]⟩
  have hs := addFirst_isSome _ r fs hex
  obtain ⟨gs, hgs⟩ := Option.isSome_iff_exists.1 hs
  simp [FlowBinding.bind, hd, hseg, hgs, addFirst_length _ r fs gs hgs]

/-- The QoS flow with the default QoS rule is recognised because its rules have the
Authorized default 5QI/ARP, or carry the indication to bind to it. -/
@[req "REQ-23503-6.1.3.2.4-003" "REQ-23503-6.1.3.2.4-004" "REQ-23503-6.1.3.2.4-005"]
theorem default_flow_identified (d : FlowBinding.DefaultQos) (r : Rule)
    (h : FlowBinding.allowedOnDefault d r = true) :
    (d.gbrType = true ∧ r.defQosFlow = some true) ∨
      (d.gbrType = false ∧ r.params.fiveQi = d.fiveQi ∧ r.params.arp = d.arp) := by
  unfold FlowBinding.allowedOnDefault at h
  split at h
  · rename_i hg
    exact .inl ⟨hg, by simpa using h⟩
  · rename_i hg
    simp only [Bool.not_eq_true] at hg
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact .inr ⟨hg, h.1.1, h.1.2⟩

/-- With the indication to bind to the default flow the rule goes there whatever its binding
parameters, as long as the indication remains. -/
@[req "REQ-23503-6.1.3.2.4-006"]
theorem bind_default_ignores_params (fs : List Flow) (r : Rule) (p : Params) (b : Bool)
    (h : FlowBinding.toDefault fs r = true) :
    bind b fs r = (addFirst (fun f => f.qfi == defaultQfi && f.rules.all (r.compatible ·))
      r fs).getD fs ∧ FlowBinding.toDefault fs { r with params := p } = true := by
  refine ⟨by simp [FlowBinding.bind, h], ?_⟩
  unfold FlowBinding.toDefault at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, by simpa [Rule.exclusive] using h.1.2⟩,
    by
      have : (fun f : Flow => f.qfi == defaultQfi && f.rules.all (r.compatible ·)) =
          (fun f => f.qfi == defaultQfi &&
            f.rules.all ({ r with params := p }.compatible ·)) := rfl
      simpa [this] using h.2⟩

/-- When the indication is removed the rule is bound again by the general mechanism, which
may create a new binding. -/
@[req "REQ-23503-6.1.3.2.4-007"]
theorem unbind_default_rebinds (fs : List Flow) (r : Rule) (h : r.defQosFlow ≠ some true) :
    FlowBinding.toDefault fs r = false := by
  have : (r.defQosFlow == some true) = false := by simpa using h
  simp [FlowBinding.toDefault, this]

/-- A change of binding parameters re-evaluates the binding. -/
@[req "REQ-23503-6.1.3.2.4-008"]
theorem params_change_reevaluates (c : Change) (h : c.old.params ≠ c.new.params) :
    needsReevaluation c = true := by
  simp [needsReevaluation, h]

/-- The re-evaluation may move the rule to another flow: an example where a rule leaves its
dedicated flow for a new one. -/
@[req "REQ-23503-6.1.3.2.4-009"]
theorem reevaluation_may_move :
    let r : Rule := { id := 7, params := { fiveQi := 1, arp := 1 } }
    let fs := bind false [{ qfi := defaultQfi, params := { fiveQi := 9, arp := 8 }, rules := [] }] r
    let r' : Rule := { r with params := { fiveQi := 2, arp := 1 } }
    (rebind fs r').map (·.params.fiveQi) = [9, 2] := by
  decide

/-- The same change for all rules of a flow modifies the flow instead of re-evaluating. -/
@[req "REQ-23503-6.1.3.2.4-010"]
theorem same_change_modifies_flow (fs : List Flow) (qfi : Nat) (cs : List Change) (p : Params)
    (f : Flow) (hf : fs.find? (·.qfi == qfi) = some f)
    (h : f.rules.all (fun r => cs.any fun c => c.old.id == r.id && c.new.params == p) = true) :
    changeParams fs qfi cs p =
      fs.map (fun g => if g.qfi == qfi then FlowBinding.modifyFlow g p else g) := by
  unfold changeParams
  simp only [hf, Option.any_some, h, ite_true]

/-- Removing a rule removes its association with every QoS flow. -/
@[req "REQ-23503-6.1.3.2.4-011"]
theorem remove_drops_rule (fs : List Flow) (i : Nat) :
    ∀ f ∈ remove fs i, ∀ r ∈ f.rules, r.id ≠ i := by
  intro f hf r hr
  unfold remove at hf
  simp only [List.mem_filter, List.mem_map] at hf
  obtain ⟨⟨g, _, rfl⟩, _⟩ := hf
  simpa using (List.mem_filter.1 hr).2

/-- A QoS flow whose last rule is removed is deleted. The default flow is kept. -/
@[req "REQ-23503-6.1.3.2.4-012"]
theorem remove_deletes_empty (fs : List Flow) (i : Nat) :
    ∀ f ∈ remove fs i, f.rules = [] → f.qfi = defaultQfi := by
  intro f hf he
  unfold remove at hf
  have := (List.mem_filter.1 hf).2
  simpa [he] using this

/-- When a flow is removed the rules bound to it are removed and reported to the PCF. -/
@[req "REQ-23503-6.1.3.2.4-013"]
theorem removed_flow_rules_reported (fs : List Flow) (qfi : Nat) :
    ∀ f ∈ fs, f.qfi = qfi → ∀ r ∈ f.rules, r.id ∈ (removeFlow fs qfi).2 := by
  intro f hf hq r hr
  simp only [removeFlow, List.mem_flatMap, List.mem_filter, List.mem_map]
  exact ⟨f, ⟨hf, by simpa using hq⟩, r, hr, rfl⟩

/-- A change of the TSC Assistance Container or of the PDU Set Control Information alone does
not re-evaluate the binding: neither is a binding parameter. -/
@[req "REQ-23503-6.1.3.2.4-015" "REQ-23503-6.1.3.2.4-017"]
theorem container_changes_keep_binding (r : Rule) (t u : Bool) :
    needsReevaluation ⟨r, { r with tscai := t, pduSetControl := u }⟩ = false := by
  simp [needsReevaluation]

/-- Rules with and without ECN marking for L4S do not share a QoS flow. This is one of the
conditions the QoS flow binding ensures. -/
@[req "REQ-23503-6.1.3.2.4-014" "REQ-23503-6.1.3.2.4-016"]
theorem l4s_not_shared (a b : Rule) (h : a.l4s ≠ b.l4s) : a.compatible b = false := by
  simp [Rule.compatible, h]

end FiveGLean.TS23503.Binding
