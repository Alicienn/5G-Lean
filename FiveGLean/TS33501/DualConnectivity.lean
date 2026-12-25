/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.KeyUpdates
import FiveGLean.Crypto.KdfEps

/-!
# TS 33.501 clause 6.10: security for dual connectivity

The master node (MN) derives K_SN for each secondary node (SN) from its K_gNB and
a 16-bit SN Counter that only increases, so no K_SN is derived twice. Selective
conditional PSCell change hands out lists of counter values in advance.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## The SN Counter (clause 6.10.3.1) -/

/-- The MN's counter: the next unused value. -/
structure SnCounter where
  next : Nat := 0
  deriving DecidableEq, Repr

/-- The counter of a new K_NG-RAN. -/
def SnCounter.fresh : SnCounter := {}

/-- Take the next value, `none` when the 16 bits are exhausted. -/
def SnCounter.take (c : SnCounter) : Option (Nat × SnCounter) :=
  if c.next < 2 ^ 16 then some (c.next, { next := c.next + 1 }) else none

/-- Each value taken is the next one, and the counter moves up by one. -/
theorem SnCounter.take_spec {c c' : SnCounter} {v : Nat} (h : c.take = some (v, c')) :
    v = c.next ∧ c'.next = c.next + 1 ∧ v < 2 ^ 16 := by
  unfold SnCounter.take at h
  split at h
  · cases h
    exact ⟨rfl, rfl, by assumption⟩
  · cases h

/-- After the first K_SN of a new K_NG-RAN the counter is 1, and each further K_SN moves it up
by one. -/
@[req "REQ-33501-6.10.3.1-003"]
theorem SnCounter.one_after_first_then_up :
    SnCounter.fresh.take = some (0, { next := 1 }) ∧
      ∀ (c c' : SnCounter) (v : Nat), c.take = some (v, c') → c'.next = c.next + 1 :=
  ⟨rfl, fun _ _ _ h => (SnCounter.take_spec h).2.1⟩

/-- The value taken is below every later one, whatever was offloaded or released in
between. -/
@[req "REQ-33501-6.10.3.1-004"]
theorem SnCounter.take_increases {c c' c'' : SnCounter} {a b : Nat}
    (h : c.take = some (a, c')) (h' : c'.take = some (b, c'')) : a < b := by
  have x := take_spec h
  have y := take_spec h'
  omega

/-- `k` consecutive values. -/
def SnCounter.takeMany (c : SnCounter) (k : Nat) : Option (List Nat × SnCounter) :=
  if c.next + k ≤ 2 ^ 16 then
    some ((List.range k).map (c.next + ·), { next := c.next + k })
  else none

/-- The list handed out to a candidate SN contains distinct values. -/
theorem SnCounter.takeMany_nodup {c c' : SnCounter} {k : Nat} {l : List Nat}
    (h : c.takeMany k = some (l, c')) : l.Nodup := by
  unfold SnCounter.takeMany at h
  split at h <;> simp at h
  obtain ⟨rfl, _⟩ := h
  exact List.Pairwise.map _ (fun a b h => by omega) List.nodup_range

/-- The MN prepares SCPAC: a sequence of `k` SN Counter values for every candidate SN, taken
one after the other; `none` when the counter is exhausted. -/
def SnCounter.assignScpac (c : SnCounter) (k : Nat) :
    List Nat → Option (List (Nat × List Nat) × SnCounter)
  | [] => some ([], c)
  | sn :: rest =>
    (c.takeMany k).bind fun x =>
      (SnCounter.assignScpac x.2 k rest).map fun y => ((sn, x.1) :: y.1, y.2)

/-- As long as the counter has room, every candidate SN is assigned its own sequence of `k`
distinct values. -/
@[req "REQ-33501-6.10.2.4.2-001"]
theorem SnCounter.scpac_sequence_per_candidate (c : SnCounter) (k : Nat) (sns : List Nat)
    (h : c.next + sns.length * k ≤ 2 ^ 16) :
    ∃ a c', c.assignScpac k sns = some (a, c') ∧ a.map (·.1) = sns ∧
      ∀ p ∈ a, p.2.length = k ∧ p.2.Nodup := by
  induction sns generalizing c with
  | nil => exact ⟨[], c, rfl, rfl, by simp⟩
  | cons sn rest ih =>
    rw [List.length_cons, Nat.succ_mul] at h
    have hk : c.next + k ≤ 2 ^ 16 := by omega
    have ht : c.takeMany k =
        some ((List.range k).map (c.next + ·), { next := c.next + k }) := by
      unfold SnCounter.takeMany
      exact ite_eq_left hk
    have hrest : c.next + k + rest.length * k ≤ 2 ^ 16 := by omega
    obtain ⟨a, c', ha, hm, hp⟩ := ih { next := c.next + k } hrest
    refine ⟨(sn, (List.range k).map (c.next + ·)) :: a, c', ?_, by simp [hm], ?_⟩
    · simp [SnCounter.assignScpac, ht, ha]
    · intro p hpm
      rcases List.mem_cons.mp hpm with rfl | hpm
      · exact ⟨by simp, SnCounter.takeMany_nodup ht⟩
      · exact hp p hpm

/-- Values from successive allocations never overlap. -/
theorem SnCounter.takeMany_disjoint {c c' c'' : SnCounter} {k j : Nat} {l m : List Nat}
    (h : c.takeMany k = some (l, c')) (h' : c'.takeMany j = some (m, c'')) :
    ∀ x ∈ l, x ∉ m := by
  unfold SnCounter.takeMany at h h'
  split at h <;> simp at h
  split at h' <;> simp at h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, _⟩ := h'
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  rintro ⟨b, _, e⟩
  omega

/-- A value for ordinary dual connectivity lies above every value already handed out for
selective activation. -/
theorem SnCounter.take_after_many {c c' c'' : SnCounter} {k v : Nat} {l : List Nat}
    (h : c.takeMany k = some (l, c')) (h' : c'.take = some (v, c'')) : ∀ x ∈ l, x < v := by
  unfold SnCounter.takeMany at h
  split at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  have hv := (take_spec h').1
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  simp only [] at hv
  omega

/-- Selective activation and ordinary dual connectivity draw on the one SN Counter: a sequence
taken for selective activation, a value taken for dual connectivity after it and a sequence
taken later share no value, and no sequence repeats one. -/
@[req "REQ-33501-6.10.2.4.2-002"]
theorem SnCounter.one_counter_no_value_twice {c c1 c2 c3 : SnCounter} {k j v : Nat}
    {scpac later : List Nat} (h : c.takeMany k = some (scpac, c1))
    (hdc : c1.take = some (v, c2)) (hl : c2.takeMany j = some (later, c3)) :
    scpac.Nodup ∧ later.Nodup ∧ v ∉ scpac ∧ v ∉ later ∧ ∀ x ∈ scpac, x ∉ later := by
  have below := SnCounter.take_after_many h hdc
  refine ⟨SnCounter.takeMany_nodup h, SnCounter.takeMany_nodup hl,
    fun m => Nat.lt_irrefl v (below v m), ?_, ?_⟩
  all_goals
    have x := SnCounter.take_spec hdc
    unfold SnCounter.takeMany at h hl
    split at h <;> simp at h
    split at hl <;> simp at hl
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, _⟩ := hl
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro a _
    simp only [] at x
    omega
  · intro y hy
    simp only [List.mem_map, List.mem_range] at hy ⊢
    obtain ⟨a, ha, rfl⟩ := hy
    rintro ⟨b, _, e⟩
    simp only [] at x
    omega

/-- The MN keeps the counter above the largest value it assigned to a sequence of selective
activation: the next value for dual connectivity, and every value of a further sequence, is
larger. -/
@[req "REQ-33501-6.10.2.4.2-008"]
theorem SnCounter.increments_past_assigned {c c1 c2 c3 : SnCounter} {k j v : Nat}
    {assigned further : List Nat} (h : c.takeMany k = some (assigned, c1))
    (hdc : c1.take = some (v, c2)) (hf : c1.takeMany j = some (further, c3)) :
    (∀ x ∈ assigned, x < c1.next) ∧ (∀ x ∈ assigned, x < v) ∧
      ∀ x ∈ assigned, ∀ y ∈ further, x < y := by
  have below : ∀ x ∈ assigned, x < c1.next := by
    intro x hx
    have := SnCounter.take_after_many h hdc x hx
    have := (SnCounter.take_spec hdc).1
    omega
  refine ⟨below, SnCounter.take_after_many h hdc, fun x hx y hy => ?_⟩
  have := below x hx
  unfold SnCounter.takeMany at hf
  split at hf <;> simp at hf
  obtain ⟨rfl, _⟩ := hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
  omega

/-! ## Keys (clauses 6.10.3.2 and 6.10.3.3) -/

/-- K_SN from K_gNB and the counter (Annex A.16). -/
@[req "REQ-33501-6.10.3.2-001" "REQ-33501-6.10.2.2.2-004" "REQ-33501-6.10.2.4.2-005"]
def deriveKsn (kgnbKey : Octets) (counter : Nat) : Octets := ksn kgnbKey (natBE 2 counter)

/-- The KDF of K_SN takes the key of the master node (K_gNB, or K_eNB for an ng-eNB) and as
P0 the SN Counter as a non-negative integer on two octets (L0 = `00 02`). -/
@[req "REQ-33501-A.16-003" "REQ-33501-A.16-004"]
theorem deriveKsn_input (masterKey : Octets) (counter : Nat) :
    deriveKsn masterKey counter =
        FiveGLean.Crypto.Kdf.kdf masterKey [FiveGLean.Crypto.Kdf.fcKsn] [natBE 2 counter] ∧
      (natBE 2 counter).length = 2 :=
  ⟨rfl, by simp [natBE]⟩

/-- The K_NG-RAN of the MN's AS security context and the SN Counter maintained with it. -/
structure MnKeys where
  kng : Octets
  counter : SnCounter := SnCounter.fresh
  deriving DecidableEq, Repr

/-- The context of a newly established K_NG-RAN. -/
def MnKeys.established (kng : Octets) : MnKeys := { kng }

/-- The SN Counter that the MN keeps with its AS keys only gives 16-bit values. -/
@[req "REQ-33501-6.10.3.1-001"]
theorem MnKeys.counter_is_16_bit (m : MnKeys) (v : Nat) (c : SnCounter)
    (h : m.counter.take = some (v, c)) : v < 2 ^ 16 :=
  (SnCounter.take_spec h).2.2

@[req "REQ-33501-6.10.3.1-002"]
theorem MnKeys.established_counter (kng : Octets) : (established kng).counter.next = 0 :=
  rfl

/-- The next counter value; when the 16 bits are used up the MN first refreshes
K_NG-RAN and takes the value from the new context. -/
def MnKeys.allocate (m : MnKeys) (refreshed : Octets) : Nat × MnKeys :=
  match m.counter.take with
  | some (v, c) => (v, { m with counter := c })
  | none => (0, { kng := refreshed, counter := ⟨1⟩ })

@[req "REQ-33501-6.10.3.1-005"]
theorem MnKeys.allocate_refreshes_before_wrap (m : MnKeys) (refreshed : Octets)
    (h : 2 ^ 16 ≤ m.counter.next) :
    (m.allocate refreshed).1 = 0 ∧ (m.allocate refreshed).2.kng = refreshed := by
  have : ¬ m.counter.next < 65536 := by omega
  simp [allocate, SnCounter.take, this]

/-- The kind of secondary node. -/
inductive SnNode where
  | gnb
  | ngEnb
  deriving DecidableEq, Repr

/-- The RRC and UP keys below K_SN. -/
structure SnKeys where
  rrcEnc : Octets
  rrcInt : Octets
  upEnc : Octets
  upInt : Octets
  deriving DecidableEq, Repr

/-- RRC and UP keys from K_SN: Annex A.8 for a gNB, TS 33.401 A.7 for an ng-eNB. -/
@[req "REQ-33501-6.10.3.2-002"]
def snKeys (node : SnNode) (k : Octets) (enc int : UInt8) : SnKeys :=
  match node with
  | .gnb =>
    ⟨algKey k .rrcEnc enc 128, algKey k .rrcInt int 128, algKey k .upEnc enc 128,
      algKey k .upInt int 128⟩
  | .ngEnb =>
    ⟨FiveGLean.Crypto.KdfEps.epsAlgKey k .rrcEnc enc 128,
      FiveGLean.Crypto.KdfEps.epsAlgKey k .rrcInt int 128,
      FiveGLean.Crypto.KdfEps.epsAlgKey k .upEnc enc 128,
      FiveGLean.Crypto.KdfEps.epsAlgKey k .upInt int 128⟩

/-- The input key of K_SN is K_gNB when the master node is a gNB and K_eNB when it is an
ng-eNB. -/
@[req "REQ-33501-A.16-005"]
def mnDeriveKsn (master : SnNode) (kgnbKey kenbKey : Octets) (counter : Nat) : Octets :=
  deriveKsn (match master with | .gnb => kgnbKey | .ngEnb => kenbKey) counter

/-! ## The request to the SN and its answer (clauses 6.10.2.1 and 6.10.3.3) -/

/-- The SN Addition or Modification Request: the fresh K_SN, the UE security capabilities,
the UP security policy of the SMF, the MN's activation decision in case of a split PDU
session, and the DRBs to terminate at the SN. -/
structure SnRequest where
  ksn : Octets
  snCounter : Nat
  caps : UeSecurityCapabilities
  upPolicy : UpPolicy
  upDecision : Option UpActivation := none
  drbs : List Nat := []
  deriving Repr

/-- The MN derives K_SN with a fresh counter value and sends it to the SN. It does so
whenever it decides to update K_SN, by the SN Modification procedure. -/
@[req "REQ-33501-6.10.2.2.2-002"]
def mnSnRequest (m : MnKeys) (refreshed : Octets) (caps : UeSecurityCapabilities)
    (p : UpPolicy) (decision : Option UpActivation) (drbs : List Nat) : SnRequest × MnKeys :=
  let (v, m') := m.allocate refreshed
  ({ ksn := deriveKsn m'.kng v, snCounter := v, caps, upPolicy := p, upDecision := decision
     drbs }, m')

/-- The request carries the K_SN of the counter value that the MN just consumed, the UE
capabilities, the UP security policy and, when the MN made one, its activation decision. -/
@[req "REQ-33501-6.10.2.1-001" "REQ-33501-6.10.2.1-002" "REQ-33501-6.10.2.1-006"
  "REQ-33501-6.10.2.1-007"]
theorem mnSnRequest_content (m : MnKeys) (r : Octets) (caps : UeSecurityCapabilities)
    (p : UpPolicy) (d : Option UpActivation) (drbs : List Nat) :
    let out := mnSnRequest m r caps p d drbs
    out.1.ksn = deriveKsn out.2.kng out.1.snCounter ∧ out.1.snCounter = (m.allocate r).1 ∧
      out.2 = (m.allocate r).2 ∧ out.1.caps = caps ∧ out.1.upPolicy = p ∧ out.1.upDecision = d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same request contents, for selective activation and for the capabilities. -/
@[req "REQ-33501-6.10.2.4.4-001" "REQ-33501-6.10.2.4.4-002" "REQ-33501-6.10.3.3-002"]
theorem mnSnRequest_security_info (m : MnKeys) (r : Octets) (caps : UeSecurityCapabilities)
    (p : UpPolicy) (d : Option UpActivation) (drbs : List Nat) :
    (mnSnRequest m r caps p d drbs).1.caps = caps ∧
      (mnSnRequest m r caps p d drbs).1.upPolicy = p ∧
      (mnSnRequest m r caps p d drbs).1.upDecision = d :=
  ⟨rfl, rfl, rfl⟩

/-- Candidate SNs get different counter values, hence different inputs to K_SN. -/
theorem candidate_requests_differ (m : MnKeys) (r r' : Octets) (caps : UeSecurityCapabilities)
    (p : UpPolicy) (d : Option UpActivation) (drbs : List Nat)
    (h : m.counter.next + 1 < 2 ^ 16) :
    (mnSnRequest m r caps p d drbs).1.snCounter ≠
      (mnSnRequest (mnSnRequest m r caps p d drbs).2 r' caps p d drbs).1.snCounter := by
  have h1 : m.counter.next < 65536 := by omega
  have h2 : m.counter.next + 1 < 65536 := by omega
  simp [mnSnRequest, MnKeys.allocate, SnCounter.take, h1, h2]

/-- The MN derives a K_SN for each candidate SN and addresses each request to that SN. -/
def mnCandidateRequests (m : MnKeys) (caps : UeSecurityCapabilities) (p : UpPolicy)
    (d : Option UpActivation) (drbs : List Nat) :
    List (String × Octets) → List (String × SnRequest)
  | [] => []
  | (sn, refreshed) :: rest =>
    let out := mnSnRequest m refreshed caps p d drbs
    (sn, out.1) :: mnCandidateRequests out.2 caps p d drbs rest

/-- Two candidate SNs each get their own K_SN, derived with different SN Counter values, and
each is delivered to its SN. -/
@[req "REQ-33501-6.10.2.1-003" "REQ-33501-6.10.2.1-008"]
theorem each_candidate_sn_gets_own_ksn (m : MnKeys) (sn1 sn2 : String) (r1 r2 : Octets)
    (caps : UeSecurityCapabilities) (p : UpPolicy) (d : Option UpActivation) (drbs : List Nat)
    (h : m.counter.next + 1 < 2 ^ 16) :
    ∃ q1 q2 : SnRequest,
      mnCandidateRequests m caps p d drbs [(sn1, r1), (sn2, r2)] = [(sn1, q1), (sn2, q2)] ∧
        q1.ksn = deriveKsn m.kng q1.snCounter ∧ q2.ksn = deriveKsn m.kng q2.snCounter ∧
        q1.snCounter ≠ q2.snCounter := by
  have h1 : m.counter.next < 65536 := by omega
  have h2 : m.counter.next + 1 < 65536 := by omega
  refine ⟨_, _, rfl, ?_, ?_, candidate_requests_differ m r1 r2 caps p d drbs h⟩ <;>
    simp [mnSnRequest, MnKeys.allocate, SnCounter.take, h1, h2]

/-! ## UP protection in MR-DC (clause 6.10.4) -/

/-- The MR-DC variants. -/
inductive MrDc where
  | ngenDc
  | neDc
  | nrDc
  deriving DecidableEq, Repr

/-- Whether the MN may offload DRBs of a PDU session, given the integrity of the DRBs of
that session at the MN. Only NE-DC with a UE that does not support integrity protection
with ng-eNB restricts it. -/
def mayOffload (v : MrDc) (ueSupportsNgEnbUpIp : Bool) (mnIntegrity : List Bool) : Bool :=
  !(v == .neDc && !ueSupportsNgEnbUpIp && mnIntegrity.any id)

@[req "REQ-33501-6.10.4-010"]
theorem neDc_offload_all_off (mnIntegrity : List Bool) (h : ∀ b ∈ mnIntegrity, b = false) :
    mayOffload .neDc false mnIntegrity = true := by
  have : true ∉ mnIntegrity := fun m => by simpa using h _ m
  simpa [mayOffload] using this

/-- The activation a node decides for a session that terminates at the SN. The MN's
decision, when sent, is followed; otherwise the node applies the UP security policy, and
without support for integrity with ng-eNB an NGEN-DC or NE-DC SN keeps integrity off.
`none` when required integrity cannot be given. -/
def snActivation (v : MrDc) (ueSupportsNgEnbUpIp : Bool) (policy : UpPolicy)
    (mnDecision : Option UpActivation) (prefer : Bool) : Option UpActivation :=
  match mnDecision with
  | some d => some d
  | none => do
    let i ←
      if ueSupportsNgEnbUpIp || v == .nrDc then activate policy.integrity true prefer
      else if policy.integrity = .required then none else some false
    let c ← activate policy.confidentiality true prefer
    pure ⟨i, c⟩

@[req "REQ-33501-6.10.4-004"]
theorem sn_follows_mn_decision (v : MrDc) (s : Bool) (p : UpPolicy) (d : UpActivation)
    (prefer : Bool) : snActivation v s p (some d) prefer = some d :=
  rfl

/-- A UE that supports integrity protection with ng-eNB gets the policy's decision in every
variant. -/
theorem supported_integrity_by_policy (v : MrDc) (p : UpPolicy) (prefer : Bool)
    (a : UpActivation) (h : snActivation v true p none prefer = some a) :
    activate p.integrity true prefer = some a.integrity := by
  cases hi : p.integrity <;> cases hc : p.confidentiality <;>
    simp [snActivation, hi, hc, activate] at h ⊢ <;> simp [← h]

/-- Ciphering follows the UP security policy. -/
theorem ciphering_by_policy (v : MrDc) (s : Bool) (p : UpPolicy) (prefer : Bool)
    (a : UpActivation) (h : snActivation v s p none prefer = some a) :
    activate p.confidentiality true prefer = some a.confidentiality := by
  cases v <;> cases s <;> cases hi : p.integrity <;> cases hc : p.confidentiality <;>
    simp [snActivation, hi, hc, activate] at h ⊢ <;> simp [← h]

/-- The SN Addition or Modification Request Acknowledge: the algorithms the SN selected and
the activation of each DRB it terminates. -/
structure SnAck where
  algs : ChosenAlgs
  indications : List (Nat × UpActivation)
  deriving Repr

/-- The SN selects its algorithms from the capabilities in the request, decides the
activation once for all the DRBs of the session and sends both to the MN in the
acknowledge. -/
@[req "REQ-33501-6.10.2.1-011" "REQ-33501-6.10.4-015" "REQ-33501-6.10.2.4.4-003"]
def snHandleRequest (cfg : NodeConfig) (v : MrDc) (ueSupportsNgEnbUpIp prefer : Bool)
    (r : SnRequest) : Option SnAck := do
  let algs ← nodeChooseAs cfg r.caps
  let a ← snActivation v ueSupportsNgEnbUpIp r.upPolicy r.upDecision prefer
  pure { algs, indications := r.drbs.map (·, a) }

/-- The algorithms in the acknowledge are the SN's highest priority choice among those the
UE supports. -/
theorem snAck_algorithms (cfg : NodeConfig) (v : MrDc) (s prefer : Bool) (r : SnRequest)
    (ack : SnAck) (h : snHandleRequest cfg v s prefer r = some ack) :
    nodeChooseAs cfg r.caps = some ack.algs := by
  obtain ⟨algs, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ha

/-- Each algorithm in the acknowledge is the first of the SN's locally configured list that is
also among the received UE security capabilities. -/
@[req "REQ-33501-6.10.3.3-003"]
theorem snAck_highest_priority_algorithms (cfg : NodeConfig) (v : MrDc) (s prefer : Bool)
    (r : SnRequest) (ack : SnAck) (h : snHandleRequest cfg v s prefer r = some ack) :
    (cfg.lists false).ciphering.find? (r.caps.ciphering.contains ·) = some ack.algs.ciphering ∧
      (cfg.lists false).integrity.find? (r.caps.integrity.contains ·) =
        some ack.algs.integrity := by
  have a := snAck_algorithms cfg v s prefer r ack h
  unfold nodeChooseAs chooseAlgs at a
  obtain ⟨e, he, a⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨i, hi, a⟩ := Option.bind_eq_some_iff.mp a
  rw [← Option.some.inj a]
  exact ⟨he, hi⟩

/-- When the SN can choose algorithms and can satisfy the UP security policy, it answers, and
the activation that it decides from the policy applies to every DRB of the session. -/
@[req "REQ-33501-6.10.2.1-010"]
theorem sn_activates_up_policy (cfg : NodeConfig) (v : MrDc) (s prefer : Bool) (r : SnRequest)
    (algs : ChosenAlgs) (a : UpActivation) (chosen : nodeChooseAs cfg r.caps = some algs)
    (decided : snActivation v s r.upPolicy r.upDecision prefer = some a) :
    snHandleRequest cfg v s prefer r = some { algs, indications := r.drbs.map (·, a) } := by
  simp [snHandleRequest, chosen, decided]

/-- The SN applies the UP security policy and reports the activation of every DRB. -/
theorem snAck_indications (cfg : NodeConfig) (v : MrDc) (s prefer : Bool) (r : SnRequest)
    (ack : SnAck) (h : snHandleRequest cfg v s prefer r = some ack) :
    ∃ a, snActivation v s r.upPolicy r.upDecision prefer = some a ∧
      ack.indications = r.drbs.map (·, a) := by
  obtain ⟨algs, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨a, ha, rfl⟩

/-- With a UE that supports integrity protection with ng-eNB, every DRB of the session at
the SN gets the integrity decision of the UP security policy, so all are on or all off. -/
theorem all_drbs_integrity_by_policy (cfg : NodeConfig) (v : MrDc) (prefer : Bool)
    (r : SnRequest) (ack : SnAck) (hd : r.upDecision = none)
    (h : snHandleRequest cfg v true prefer r = some ack) :
    ∀ x ∈ ack.indications, activate r.upPolicy.integrity true prefer = some x.2.integrity := by
  obtain ⟨a, ha, hi⟩ := snAck_indications _ _ _ _ _ _ h
  rw [hd] at ha
  intro x hx
  rw [hi] at hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact supported_integrity_by_policy v r.upPolicy prefer a ha

/-- Every DRB of the session at the SN gets the ciphering decision of the UP security policy,
so all are on or all off. -/
theorem all_drbs_ciphering_by_policy (cfg : NodeConfig) (v : MrDc) (s prefer : Bool)
    (r : SnRequest) (ack : SnAck) (hd : r.upDecision = none)
    (h : snHandleRequest cfg v s prefer r = some ack) :
    ∀ x ∈ ack.indications,
      activate r.upPolicy.confidentiality true prefer = some x.2.confidentiality := by
  obtain ⟨a, ha, hi⟩ := snAck_indications _ _ _ _ _ _ h
  rw [hd] at ha
  intro x hx
  rw [hi] at hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact ciphering_by_policy v s r.upPolicy prefer a ha

/-- The activation that the MN decides for the DRBs of a PDU session that terminates at it:
its own decision by the UP security policy, one for the whole session. -/
def mnIndications (v : MrDc) (ueSupportsNgEnbUpIp prefer : Bool) (policy : UpPolicy)
    (drbs : List Nat) : Option (List (Nat × UpActivation)) :=
  (snActivation v ueSupportsNgEnbUpIp policy none prefer).map fun a => drbs.map (·, a)

/-- The MN's decision for a PDU session: reject it, or set it up with these activations. -/
inductive MnSessionDecision where
  | rejectPduSession
  | setUp (indications : List (Nat × UpActivation))

/-- The MN rejects the PDU session when required integrity protection cannot be given. -/
def mnDecideSession (v : MrDc) (ueSupportsNgEnbUpIp prefer : Bool) (policy : UpPolicy)
    (drbs : List Nat) : MnSessionDecision :=
  match mnIndications v ueSupportsNgEnbUpIp prefer policy drbs with
  | some l => .setUp l
  | none => .rejectPduSession

/-- NGEN-DC, integrity "required", a UE without integrity protection with ng-eNB: the MN
rejects the PDU session. -/
@[req "REQ-33501-6.10.4-005"]
theorem ngenDc_mn_rejects_required (prefer : Bool) (policy : UpPolicy)
    (required : policy.integrity = .required) (drbs : List Nat) :
    mnDecideSession .ngenDc (ueSupportsNgEnbUpIp := false) prefer policy drbs =
      .rejectPduSession := by
  have : (MrDc.ngenDc == MrDc.nrDc) = false := rfl
  simp [mnDecideSession, mnIndications, snActivation, required, this]

/-- NGEN-DC, integrity "preferred", a UE without integrity protection with ng-eNB: the MN
deactivates UP integrity protection of every DRB. -/
@[req "REQ-33501-6.10.4-007"]
theorem ngenDc_mn_deactivates_preferred (prefer : Bool) (policy : UpPolicy)
    (preferred : policy.integrity = .preferred) (drbs : List Nat)
    (mn : List (Nat × UpActivation))
    (h : mnIndications .ngenDc (ueSupportsNgEnbUpIp := false) prefer policy drbs = some mn) :
    ∀ x ∈ mn, x.2.integrity = false := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  have : (MrDc.ngenDc == MrDc.nrDc) = false := rfl
  cases hc : policy.confidentiality <;>
    simp [snActivation, preferred, hc, activate, this] at ha <;> simp [← ha]

/-- In the same case the SN deactivates UP integrity protection of a PDU session that
terminates at it. -/
@[req "REQ-33501-6.10.4-008"]
theorem ngenDc_sn_deactivates_preferred (cfg : NodeConfig) (prefer : Bool) (r : SnRequest)
    (preferred : r.upPolicy.integrity = .preferred) (noMnDecision : r.upDecision = none)
    (ack : SnAck)
    (h : snHandleRequest cfg .ngenDc (ueSupportsNgEnbUpIp := false) prefer r = some ack) :
    ∀ x ∈ ack.indications, x.2.integrity = false := by
  obtain ⟨a, ha, hi⟩ := snAck_indications _ _ _ _ _ _ h
  rw [noMnDecision] at ha
  intro x hx
  rw [hi] at hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  have : (MrDc.ngenDc == MrDc.nrDc) = false := rfl
  cases hc : r.upPolicy.confidentiality <;>
    simp [snActivation, preferred, hc, activate, this] at ha <;> simp [← ha]

/-- The DRBs, among those it wanted to offload, that the MN offloads to the SN. -/
def mnOffload (v : MrDc) (ueSupportsNgEnbUpIp : Bool) (mnDrbs : List (Nat × UpActivation))
    (wanted : List Nat) : List Nat :=
  if mayOffload v ueSupportsNgEnbUpIp (mnDrbs.map (·.2.integrity)) then wanted else []

/-- NE-DC, a UE without integrity protection with ng-eNB: once the MN has activated integrity
protection on any DRB of the PDU session, it offloads no DRB of that session to the SN. -/
@[req "REQ-33501-6.10.4-006" "REQ-33501-6.10.4-009"]
theorem neDc_mn_offloads_nothing_with_integrity (mnDrbs : List (Nat × UpActivation))
    (activated : ∃ x ∈ mnDrbs, x.2.integrity = true) (wanted : List Nat) :
    mnOffload .neDc (ueSupportsNgEnbUpIp := false) mnDrbs wanted = [] := by
  obtain ⟨x, hx, hi⟩ := activated
  have : (mnDrbs.map (·.2.integrity)).any id = true :=
    List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨x, hx, hi⟩, rfl⟩
  simp [mnOffload, mayOffload, this]

/-- In every MR-DC scenario, with the policy "not needed", the MN and the SN each leave UP
integrity protection off. -/
@[req "REQ-33501-6.10.4-012"]
theorem notNeeded_mn_and_sn_deactivate (cfg : NodeConfig) (v : MrDc) (s prefer : Bool)
    (mnPolicy : UpPolicy) (notNeededAtMn : mnPolicy.integrity = .notNeeded) (mnDrbs : List Nat)
    (mn : List (Nat × UpActivation))
    (hm : mnIndications v s prefer mnPolicy mnDrbs = some mn) (r : SnRequest)
    (notNeededAtSn : r.upPolicy.integrity = .notNeeded)
    (decision : r.upDecision = none ∨ r.upDecision = mn.head?.map (·.2))
    (ack : SnAck) (h : snHandleRequest cfg v s prefer r = some ack) :
    (∀ x ∈ mn, x.2.integrity = false) ∧ ∀ x ∈ ack.indications, x.2.integrity = false := by
  have off : ∀ (p : UpPolicy) (a : UpActivation), p.integrity = .notNeeded →
      snActivation v s p none prefer = some a → a.integrity = false := by
    intro p a hp ha
    cases v <;> cases s <;> cases hc : p.confidentiality <;>
      simp [snActivation, hp, hc, activate] at ha <;> simp [← ha]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hm
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact off _ _ notNeededAtMn ha
  · obtain ⟨a, ha, hi⟩ := snAck_indications _ _ _ _ _ _ h
    have : a.integrity = false := by
      cases hd : r.upDecision with
      | none =>
        rw [hd] at ha
        exact off _ _ notNeededAtSn ha
      | some d =>
        rw [hd] at ha decision
        have head : mn.head?.map (·.2) = some d := by
          rcases decision with h' | h'
          · cases h'
          · exact h'.symm
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp head
        have : a = x.2 := by simpa [snActivation] using ha.symm
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hm
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_head? hx)
        rw [this]
        exact off _ _ notNeededAtMn he
    intro x hx
    rw [hi] at hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact this

/-- With a UE that supports integrity protection with ng-eNB, in every MR-DC scenario the MN
and the SN each decide integrity protection by the UP security policy of the PDU sessions that
terminate at them, the same for every DRB of a session. -/
@[req "REQ-33501-6.10.4-013"]
theorem mn_and_sn_integrity_by_policy (cfg : NodeConfig) (v : MrDc) (prefer : Bool)
    (mnPolicy : UpPolicy) (mnDrbs : List Nat) (mn : List (Nat × UpActivation))
    (hm : mnIndications v true prefer mnPolicy mnDrbs = some mn) (r : SnRequest) (ack : SnAck)
    (hd : r.upDecision = none) (h : snHandleRequest cfg v true prefer r = some ack) :
    (∀ x ∈ mn, activate mnPolicy.integrity true prefer = some x.2.integrity) ∧
      ∀ x ∈ ack.indications, activate r.upPolicy.integrity true prefer = some x.2.integrity := by
  refine ⟨?_, all_drbs_integrity_by_policy cfg v prefer r ack hd h⟩
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hm
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact supported_integrity_by_policy v mnPolicy prefer a ha

/-- In every MR-DC scenario the MN and the SN each decide ciphering by the UP security policy
of the PDU sessions that terminate at them, the same for every DRB of a session. -/
@[req "REQ-33501-6.10.4-014"]
theorem mn_and_sn_ciphering_by_policy (cfg : NodeConfig) (v : MrDc) (s prefer : Bool)
    (mnPolicy : UpPolicy) (mnDrbs : List Nat) (mn : List (Nat × UpActivation))
    (hm : mnIndications v s prefer mnPolicy mnDrbs = some mn) (r : SnRequest) (ack : SnAck)
    (hd : r.upDecision = none) (h : snHandleRequest cfg v s prefer r = some ack) :
    (∀ x ∈ mn, activate mnPolicy.confidentiality true prefer = some x.2.confidentiality) ∧
      ∀ x ∈ ack.indications,
        activate r.upPolicy.confidentiality true prefer = some x.2.confidentiality := by
  refine ⟨?_, all_drbs_ciphering_by_policy cfg v s prefer r ack hd h⟩
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hm
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact ciphering_by_policy v s mnPolicy prefer a ha

/-- NE-DC, a UE without integrity protection with ng-eNB, and every DRB of the session at
the MN with integrity off: the SN indicates integrity off, whether the MN sent its activation
with the request or not. -/
@[req "REQ-33501-6.10.4-011"]
theorem neDc_sn_integrity_off (cfg : NodeConfig) (prefer : Bool)
    (mnDrbs : List (Nat × UpActivation)) (off : ∀ x ∈ mnDrbs, x.2.integrity = false)
    (r : SnRequest)
    (decision : r.upDecision = none ∨ r.upDecision = mnDrbs.head?.map (·.2)) (ack : SnAck)
    (h : snHandleRequest cfg .neDc (ueSupportsNgEnbUpIp := false) prefer r = some ack) :
    ∀ x ∈ ack.indications, x.2.integrity = false := by
  obtain ⟨a, ha, hi⟩ := snAck_indications _ _ _ _ _ _ h
  have : a.integrity = false := by
    cases hd : r.upDecision with
    | none =>
      rw [hd] at ha
      cases hi : r.upPolicy.integrity <;> cases hc : r.upPolicy.confidentiality <;>
        simp [snActivation, hi, hc, activate] at ha <;> simp [← ha]
    | some d =>
      rw [hd] at ha decision
      have head : mnDrbs.head?.map (·.2) = some d := by
        rcases decision with h' | h'
        · cases h'
        · exact h'.symm
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp head
      have : a = x.2 := by simpa [snActivation] using ha.symm
      rw [this]
      exact off x (List.mem_of_head? hx)
  intro x hx
  rw [hi] at hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact this

/-- For a split PDU session the MN sends the SN, with the DRBs it offloads, the activation
of the DRBs of that session that terminate at the MN. -/
@[req "REQ-33501-6.10.4-003"]
def mnSplitRequest (m : MnKeys) (refreshed : Octets) (caps : UeSecurityCapabilities)
    (p : UpPolicy) (mnDrbs : List (Nat × UpActivation)) (offloaded : List Nat) :
    SnRequest × MnKeys :=
  mnSnRequest m refreshed caps p (mnDrbs.head?.map (·.2)) offloaded

/-- The DRBs of a split PDU session that terminate at the MN and those that terminate at the
SN all have the same activation. -/
@[req "REQ-33501-6.10.4-002"]
theorem split_session_uniform (m : MnKeys) (refreshed : Octets) (cfg : NodeConfig) (v : MrDc)
    (s prefer : Bool) (caps : UeSecurityCapabilities) (p mnPolicy : UpPolicy)
    (mnIds offloaded : List Nat) (split : mnIds ≠ []) (mn : List (Nat × UpActivation))
    (hm : mnIndications v s prefer mnPolicy mnIds = some mn) (ack : SnAck)
    (h : snHandleRequest cfg v s prefer
      (mnSplitRequest m refreshed caps p mn offloaded).1 = some ack) :
    ∀ x ∈ mn ++ ack.indications, ∀ y ∈ mn ++ ack.indications, x.2 = y.2 := by
  obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨a, ha, hi⟩ := snAck_indications _ _ _ _ _ _ h
  have : a = d := by
    cases mnIds with
    | nil => exact absurd rfl split
    | cons _ _ => simpa [mnSplitRequest, mnSnRequest, snActivation] using ha.symm
  have all : ∀ x ∈ mnIds.map (·, d) ++ ack.indications, x.2 = d := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
    · rw [hi] at hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact this
  intro x hx y hy
  rw [all x hx, all y hy]

/-! ## The reconfiguration of the UE -/

/-- The RRC Connection Reconfiguration of the MN: the SN Counter when the UE needs a new
K_SN, the algorithms of the SN and the activation indications. -/
structure MrDcReconfiguration where
  snCounter : Option Nat
  algs : ChosenAlgs
  indications : List (Nat × UpActivation)
  integrityProtected : Bool
  deriving Repr

/-- The MN forwards what the SN chose, in an integrity protected message. -/
def mnReconfiguration (counter : Option Nat) (ack : SnAck) : MrDcReconfiguration :=
  { snCounter := counter, algs := ack.algs, indications := ack.indications
    integrityProtected := true }

@[req "REQ-33501-6.10.3.3-004" "REQ-33501-6.10.4-016"]
theorem mnReconfiguration_content (counter : Option Nat) (ack : SnAck) :
    (mnReconfiguration counter ack).algs = ack.algs ∧
      (mnReconfiguration counter ack).indications = ack.indications ∧
      (mnReconfiguration counter ack).snCounter = counter ∧
      (mnReconfiguration counter ack).integrityProtected = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The steps of the MN before the UE can be reconfigured. -/
inductive MnStep where
  | asSecurityModeCommand
  | reconfiguration
  deriving DecidableEq, Repr

def mnSteps (rrcSecurityActive : Bool) : List MnStep :=
  if rrcSecurityActive then [.reconfiguration]
  else [.asSecurityModeCommand, .reconfiguration]

/-- If the MN has not activated RRC security, it performs the AS security mode command
procedure before it sends the reconfiguration. -/
@[req "REQ-33501-6.10.4-017"]
theorem as_smc_first_without_rrc_security (rrcSecurityActive : Bool)
    (notActivated : rrcSecurityActive = false) :
    mnSteps rrcSecurityActive = [.asSecurityModeCommand, .reconfiguration] := by
  subst notActivated
  rfl

/-- What the UE holds for the SN. -/
structure UeSn where
  ksn : Option Octets := none
  keys : Option SnKeys := none
  indications : List (Nat × UpActivation) := []
  deriving Repr

/-- The UE takes a reconfiguration with a good MAC. With an SN Counter it computes a new
K_SN; it derives the RRC and UP keys with the indicated algorithms and activates the
protection as indicated. -/
def ueApplyReconfiguration (node : SnNode) (kgnbKey : Octets) (s : UeSn) (macOk : Bool)
    (r : MrDcReconfiguration) : UeSn :=
  if macOk && r.integrityProtected then
    let k := (r.snCounter.map (deriveKsn kgnbKey)).or s.ksn
    { ksn := k
      keys := k.map (snKeys node · (UInt8.ofNat r.algs.ciphering.val)
        (UInt8.ofNat r.algs.integrity.val))
      indications := r.indications }
  else s

/-- An included SN Counter makes the UE compute K_SN, the keys below it with the indicated
algorithms, and activate the protection as indicated. -/
@[req "REQ-33501-6.10.2.1-013" "REQ-33501-6.10.3.3-005"]
theorem ue_computes_on_counter (node : SnNode) (k : Octets) (s : UeSn) (v : Nat) (ack : SnAck) :
    let u := ueApplyReconfiguration node k s true (mnReconfiguration (some v) ack)
    u.ksn = some (deriveKsn k v) ∧
      u.keys = some (snKeys node (deriveKsn k v) (UInt8.ofNat ack.algs.ciphering.val)
        (UInt8.ofNat ack.algs.integrity.val)) ∧
      u.indications = ack.indications :=
  ⟨rfl, rfl, rfl⟩

/-- What the UE has activated with the SN: the RRC protection of the SCG SRB with the RRC keys
it computed, and the UP protection of each DRB. -/
structure UeSnProtection where
  srbRrcKeys : Option (Octets × Octets)
  drbUpProtection : List (Nat × UpActivation)

/-- The protection the UE activates from its state after the reconfiguration. -/
def ueActivatedSnProtection (u : UeSn) : UeSnProtection :=
  { srbRrcKeys := u.keys.map fun k => (k.rrcEnc, k.rrcInt)
    drbUpProtection := u.indications }

/-- The UE computes the RRC and UP keys and activates the RRC protection of the SRB and the UP
protection of the DRBs as indicated. -/
@[req "REQ-33501-6.10.2.1-014"]
theorem ue_activates_rrc_and_up (node : SnNode) (k : Octets) (s : UeSn) (v : Nat)
    (ack : SnAck) :
    let u := ueApplyReconfiguration node k s true (mnReconfiguration (some v) ack)
    let keys := snKeys node (deriveKsn k v) (UInt8.ofNat ack.algs.ciphering.val)
      (UInt8.ofNat ack.algs.integrity.val)
    u.keys = some keys ∧
      (ueActivatedSnProtection u).srbRrcKeys = some (keys.rrcEnc, keys.rrcInt) ∧
      (ueActivatedSnProtection u).drbUpProtection = ack.indications :=
  ⟨rfl, rfl, rfl⟩

/-- The reconfiguration that follows an SN request with a new K_SN names the counter value
used for it. -/
def mnReconfigurationFor (r : SnRequest) (ack : SnAck) : MrDcReconfiguration :=
  mnReconfiguration (some r.snCounter) ack

/-- The reconfiguration as the MN sends it to the UE: it carries the SN Counter value from
which the K_SN of the request was derived, and a message authentication code computed with
the K_RRCint of the MN. -/
@[req "REQ-33501-6.10.2.2.2-003"]
def mnSendReconfiguration (mac : Octets → MrDcReconfiguration → BitVec 32) (kRrcInt : Octets)
    (r : SnRequest) (ack : SnAck) : MrDcReconfiguration × BitVec 32 :=
  let message := mnReconfigurationFor r ack
  (message, mac kRrcInt message)

/-- The MN includes the SN Counter of the K_SN that it sent to the SN, and the UE computes
the same K_SN from it. -/
@[req "REQ-33501-6.10.2.1-012"]
theorem counter_included_and_ue_computes_ksn (node : SnNode) (m : MnKeys) (r : Octets)
    (caps : UeSecurityCapabilities) (p : UpPolicy) (d : Option UpActivation) (drbs : List Nat)
    (u : UeSn) (ack : SnAck) :
    let out := mnSnRequest m r caps p d drbs
    (mnReconfigurationFor out.1 ack).snCounter = some out.1.snCounter ∧
      (ueApplyReconfiguration node out.2.kng u true (mnReconfigurationFor out.1 ack)).ksn =
        some out.1.ksn :=
  ⟨rfl, rfl⟩

theorem ue_ignores_bad_mac (node : SnNode) (k : Octets) (s : UeSn) (r : MrDcReconfiguration) :
    ueApplyReconfiguration node k s false r = s :=
  rfl

/-- What the SN holds for the UE. -/
structure SnContext where
  ksn : Option Octets
  keys : Option SnKeys
  usedBearerIds : List Nat
  bearers : List Nat := []
  deriving Repr

/-- The SN and the UE derive the RRC and UP keys from a fresh K_SN, and they are equal. -/
def snStartUsing (node : SnNode) (s : SnContext) (k : Octets) (algs : ChosenAlgs) : SnContext :=
  { s with
    ksn := some k
    keys := some (snKeys node k (UInt8.ofNat algs.ciphering.val)
      (UInt8.ofNat algs.integrity.val))
    usedBearerIds := s.bearers }

@[req "REQ-33501-6.10.2.2.1-003"]
theorem ue_sn_keys_from_fresh_ksn (node : SnNode) (kgnbKey : Octets) (s : SnContext) (u : UeSn)
    (v : Nat) (ack : SnAck) :
    let keys := some (snKeys node (deriveKsn kgnbKey v) (UInt8.ofNat ack.algs.ciphering.val)
      (UInt8.ofNat ack.algs.integrity.val))
    (snStartUsing node s (deriveKsn kgnbKey v) ack.algs).keys = keys ∧
      (ueApplyReconfiguration node kgnbKey u true (mnReconfiguration (some v) ack)).keys =
        keys :=
  ⟨rfl, rfl⟩

/-- The SN may delete K_SN once all keys below it are derived; all of them are derived at
once. -/
def activateSnKeys (node : SnNode) (s : SnContext) (enc int : UInt8) (dropKsn : Bool) :
    SnContext :=
  { s with keys := s.ksn.map (snKeys node · enc int), ksn := if dropKsn then none else s.ksn }

/-- Once all the keys below it are derived, the SN and the UE may delete K_SN. -/
@[req "REQ-33501-6.10.3.2-003"]
def deleteKsnOnceDerived (keys : Option SnKeys) (ksn : Option Octets) (delete : Bool) :
    Option Octets :=
  if delete && keys.isSome then none else ksn

/-! ## Bearer identities and renewal of K_SN (clauses 6.10.2.1 and 6.10.2.2) -/

/-- The lowest radio bearer identity not used since the last change of K_SN. -/
def allocateBearer (maxId : Nat) (used : List Nat) : Option Nat :=
  ((List.range maxId).map (· + 1)).find? fun i => !used.contains i

theorem allocated_bearer_unused (m : Nat) (u : List Nat) (i : Nat)
    (h : allocateBearer m u = some i) : i ∉ u := by
  simpa [allocateBearer] using List.find?_some h

/-- How the MN adds a bearer: under the current K_SN, or by an SN Modification with a new
counter value and K_SN when the identities are exhausted. -/
inductive BearerAddition where
  | sameKsn (id : Nat)
  | modification (snCounter : Nat) (ksnKey : Octets)
  deriving DecidableEq, Repr

def mnAddBearer (maxId : Nat) (used : List Nat) (m : MnKeys) (refreshed : Octets) :
    BearerAddition × MnKeys :=
  match allocateBearer maxId used with
  | some i => (.sameKsn i, m)
  | none =>
    let (v, m') := m.allocate refreshed
    (.modification v (deriveKsn m'.kng v), m')

@[req "REQ-33501-6.10.2.1-005"]
theorem exhausted_identities_renew_ksn (maxId : Nat) (used : List Nat) (m : MnKeys)
    (r : Octets) (h : allocateBearer maxId used = none) :
    (mnAddBearer maxId used m r).1 =
      .modification (m.allocate r).1 (deriveKsn (m.allocate r).2.kng (m.allocate r).1) := by
  simp [mnAddBearer, h]

/-- An identity that the MN assigns under the current K_SN has not been used since the last
K_SN change. -/
@[req "REQ-33501-6.10.2.1-004"]
theorem assigned_bearer_unused_since_ksn_change (maxId : Nat)
    (usedSinceLastKsnChange : List Nat) (m : MnKeys) (refreshed : Octets) (i : Nat)
    (h : (mnAddBearer maxId usedSinceLastKsnChange m refreshed).1 = .sameKsn i) :
    i ∉ usedSinceLastKsnChange := by
  unfold mnAddBearer at h
  split at h
  · rename_i j hj
    cases h
    exact allocated_bearer_unused maxId usedSinceLastKsnChange _ hj
  · simp at h

/-- The SN Modification Required message with its K_SN update indication. -/
structure SnModificationRequired where
  ksnUpdate : Bool
  deriving DecidableEq, Repr

/-- The SN asks for a new K_SN when the uplink or downlink PDCP COUNT of an SCG DRB or SRB
reaches the threshold before the wrap. -/
def snOnCounts (counts : List (Nat × Nat)) (threshold : Nat) : Option SnModificationRequired :=
  if counts.any fun c => decide (threshold ≤ c.1) || decide (threshold ≤ c.2) then
    some ⟨true⟩
  else none

theorem sn_requests_update_before_wrap (counts : List (Nat × Nat)) (t : Nat) (c : Nat × Nat)
    (hc : c ∈ counts) (h : t ≤ c.1 ∨ t ≤ c.2) : snOnCounts counts t = some ⟨true⟩ := by
  unfold snOnCounts
  rw [ite_eq_left]
  exact List.any_eq_true.mpr ⟨c, hc, by simpa using h⟩

/-- When the uplink or downlink PDCP COUNT of an SCG DRB or SRB is about to wrap around, the
SN requests the MN to update K_SN. -/
@[req "REQ-33501-6.10.2.2.1-001" "REQ-33501-6.10.2.2.3-001" "REQ-33501-6.10.2.2.3-002"]
theorem sn_asks_ksn_update_before_wrap (counts : List (Nat × Nat)) (aboutToWrap : Nat)
    (ulDl : Nat × Nat) (ofScgBearer : ulDl ∈ counts)
    (h : aboutToWrap ≤ ulDl.1 ∨ aboutToWrap ≤ ulDl.2) :
    snOnCounts counts aboutToWrap =
      some ({ ksnUpdate := true } : SnModificationRequired) :=
  sn_requests_update_before_wrap counts aboutToWrap ulDl ofScgBearer h

/-- The MN answers the indication with an SN Modification Request carrying a fresh K_SN. -/
def mnOnModificationRequired (m : MnKeys) (refreshed : Octets) (caps : UeSecurityCapabilities)
    (p : UpPolicy) (d : Option UpActivation) (drbs : List Nat) (msg : SnModificationRequired) :
    Option (SnRequest × MnKeys) :=
  if msg.ksnUpdate then some (mnSnRequest m refreshed caps p d drbs) else none

theorem mn_answers_with_fresh_ksn (m : MnKeys) (r : Octets) (caps : UeSecurityCapabilities)
    (p : UpPolicy) (d : Option UpActivation) (drbs : List Nat) :
    mnOnModificationRequired m r caps p d drbs ⟨true⟩ = some (mnSnRequest m r caps p d drbs) :=
  rfl

/-- On the K_SN key update indication the MN consumes a new SN Counter value, derives a fresh
K_SN with it and sends that K_SN to the SN in the SN Modification Request. -/
@[req "REQ-33501-6.10.2.2.3-003"]
theorem mn_sends_fresh_ksn_on_indication (m : MnKeys) (r : Octets)
    (caps : UeSecurityCapabilities) (p : UpPolicy) (d : Option UpActivation) (drbs : List Nat)
    (h : m.counter.next < 2 ^ 16) :
    ∃ request m', mnOnModificationRequired m r caps p d drbs
          ({ ksnUpdate := true } : SnModificationRequired) = some (request, m') ∧
      request.snCounter = m.counter.next ∧ request.ksn = deriveKsn m.kng request.snCounter ∧
      m'.counter.next = m.counter.next + 1 := by
  have h1 : m.counter.next < 65536 := by omega
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩ <;> simp [SnCounter.take, h1]

/-- The MN re-keys its AS key: for an active SN it derives a K_SN from the new key and sends
it by the SN Modification procedure. It may do the same at any other time with
`mnSnRequest`. -/
def mnOnRekey (newKng : Octets) (caps : UeSecurityCapabilities) (p : UpPolicy)
    (d : Option UpActivation) (drbs : List Nat) : SnRequest × MnKeys :=
  mnSnRequest (MnKeys.established newKng) newKng caps p d drbs

@[req "REQ-33501-6.10.2.2.1-002"]
theorem rekey_renews_ksn (k : Octets) (caps : UeSecurityCapabilities) (p : UpPolicy)
    (d : Option UpActivation) (drbs : List Nat) :
    (mnOnRekey k caps p d drbs).1.ksn = deriveKsn k 0 ∧
      (mnOnRekey k caps p d drbs).1.snCounter = 0 :=
  ⟨rfl, rfl⟩

/-! ## Release (clauses 6.10.2.3, 6.10.5 and 6.10.7) -/

/-- The SN releases its bearers and deletes K_SN and the keys below it. -/
def releaseSn (s : SnContext) : SnContext := { s with ksn := none, keys := none, bearers := [] }

/-- The events that concern the SN's keys. -/
inductive SnEvent where
  | bearerReleased (id : Nat)
  | snChanged
  | masterHandover
  | masterReestablishment
  deriving DecidableEq, Repr

def SnContext.onEvent (s : SnContext) : SnEvent → SnContext
  | .bearerReleased id =>
    let left := s.bearers.filter (· != id)
    if left.isEmpty then releaseSn s else { s with bearers := left }
  | _ => releaseSn s

/-- The same events at the UE: it deletes K_SN and the keys below it when the last bearer at
the SN is released, when the SN changes and at a handover or re-establishment of the MN. -/
def UeSn.onEvent (u : UeSn) : SnEvent → UeSn
  | .bearerReleased id =>
    let left := u.indications.filter (·.1 != id)
    if left.isEmpty then {} else { u with indications := left }
  | _ => {}

/-- Releasing the last bearer, or moving the bearers to another SN, makes the SN and the UE
delete K_SN and the SN RRC and UP keys. -/
@[req "REQ-33501-6.10.2.3-001" "REQ-33501-6.10.2.3-002"]
theorem sn_keys_deleted (s : SnContext) (u : UeSn) (id : Nat) (a : UpActivation)
    (h : s.bearers = [id]) (hu : u.indications = [(id, a)]) :
    (s.onEvent (.bearerReleased id)).ksn = none ∧ (s.onEvent (.bearerReleased id)).keys = none ∧
      (s.onEvent .snChanged).ksn = none ∧ (s.onEvent .snChanged).keys = none ∧
      (u.onEvent (.bearerReleased id)).ksn = none ∧
      (u.onEvent (.bearerReleased id)).keys = none ∧ (u.onEvent .snChanged).ksn = none ∧
      (u.onEvent .snChanged).keys = none := by
  simp [SnContext.onEvent, UeSn.onEvent, h, hu, releaseSn]

@[req "REQ-33501-6.10.5-001"]
theorem handover_releases_sn (s : SnContext) (u : UeSn) :
    (s.onEvent .masterHandover).bearers = [] ∧ (s.onEvent .masterHandover).keys = none ∧
      (u.onEvent .masterHandover).indications = [] ∧ (u.onEvent .masterHandover).keys = none :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-33501-6.10.7-001"]
theorem reestablishment_releases_sn (s : SnContext) :
    (s.onEvent .masterReestablishment).bearers = [] :=
  rfl

/-! ## Selective conditional PSCell change (clause 6.10.2.4) -/

/-- Counter values configured for a candidate SN that the UE has not used. -/
structure ScpacList where
  unused : List Nat
  deriving DecidableEq, Repr

/-- The UE takes the first unused value; it is never offered again. -/
@[req "REQ-33501-6.10.2.4.3-001"]
def ScpacList.select (l : ScpacList) : Option (Nat × ScpacList) :=
  match l.unused with
  | [] => none
  | v :: rest => some (v, ⟨rest⟩)

theorem ScpacList.select_not_again (l l' : ScpacList) (v : Nat) (hn : l.unused.Nodup)
    (h : l.select = some (v, l')) : v ∉ l'.unused := by
  unfold ScpacList.select at h
  split at h
  · simp at h
  · rename_i x rest e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [e] at hn
    exact (List.nodup_cons.mp hn).1

/-- The UE replaces the stored sequences, one per candidate SN, by those the MN sends. -/
def ueStoreSequences (_old : List (Nat × ScpacList)) (received : List (Nat × List Nat)) :
    List (Nat × ScpacList) :=
  received.map fun (sn, values) => (sn, ⟨values⟩)

@[req "REQ-33501-6.10.2.4.2-004" "REQ-33501-6.10.2.4.2-009"]
theorem ue_stores_new_sequences (old : List (Nat × ScpacList))
    (received : List (Nat × List Nat)) (sn : Nat) (values : List Nat)
    (h : (sn, values) ∈ received) :
    (sn, ⟨values⟩) ∈ ueStoreSequences old received ∧
      ueStoreSequences old received = ueStoreSequences [] received :=
  ⟨List.mem_map.mpr ⟨(sn, values), h, rfl⟩, rfl⟩

/-- The pairs of counter value and K_SN that the MN sends to a candidate SN, which replace
those it held. -/
def configureCandidate (kgnbKey : Octets) (values : List Nat) (_old : List (Nat × Octets)) :
    List (Nat × Octets) := values.map fun v => (v, deriveKsn kgnbKey v)

/-- What the MN sends for selective activation: each candidate SN's sequence of counter
values goes to the UE, and the same values with their K_SN go to that SN. -/
structure ScpacProvision where
  toUe : List (Nat × List Nat)
  toSns : List (Nat × List (Nat × Octets))
  deriving Repr

@[req "REQ-33501-6.10.2.4.2-003"]
def mnProvideSequences (kgnbKey : Octets) (sequences : List (Nat × List Nat)) :
    ScpacProvision :=
  { toUe := sequences
    toSns := sequences.map fun (sn, values) => (sn, configureCandidate kgnbKey values []) }

/-- The SN Addition Request of selective activation: the candidate SN it goes to, and each SN
Counter value of that SN's sequence together with the K_SN derived with it. -/
structure ScpacSnAdditionRequest where
  sn : Nat
  counterAndKsn : List (Nat × Octets)
  deriving Repr

/-- The MN sends each candidate SN, in the SN Addition Request, its K_SN keys together with the
corresponding SN Counter values. -/
@[req "REQ-33501-6.10.2.4.2-006"]
def mnScpacAdditionRequests (kgnbKey : Octets) (sequences : List (Nat × List Nat)) :
    List ScpacSnAdditionRequest :=
  sequences.map fun (sn, values) =>
    { sn, counterAndKsn := values.map fun v => (v, deriveKsn kgnbKey v) }

/-- A candidate SN deletes the pairs it held and stores those of the SN Addition Request it
received: each K_SN together with its SN Counter value. -/
@[req "REQ-33501-6.10.2.4.2-007" "REQ-33501-6.10.2.4.2-010"]
def snStoreKsn (_old : List (Nat × Octets)) (received : ScpacSnAdditionRequest) :
    List (Nat × Octets) := received.counterAndKsn

/-- The RRC Reconfiguration Complete of the UE names the counter value it used. -/
structure ScpacComplete where
  snCounter : Nat
  deriving DecidableEq, Repr

/-- The SN Reconfiguration Complete of the MN. -/
structure SnReconfigurationComplete where
  snCounter : Nat
  deriving DecidableEq, Repr

def mnRelayComplete (m : ScpacComplete) : SnReconfigurationComplete := ⟨m.snCounter⟩

@[req "REQ-33501-6.10.2.4.3-004" "REQ-33501-6.10.2.4.4-006"]
theorem mn_relays_counter (m : ScpacComplete) : (mnRelayComplete m).snCounter = m.snCounter :=
  rfl

/-- The UE accesses a candidate SN: it takes the first unused counter value, derives K_SN
and the keys below it, and reports the value to the MN. -/
def ueAccessTarget (node : SnNode) (kgnbKey : Octets) (l : ScpacList) (enc int : UInt8) :
    Option (ScpacComplete × SnKeys × ScpacList) :=
  l.select.map fun (v, l') => (⟨v⟩, snKeys node (deriveKsn kgnbKey v) enc int, l')

@[req "REQ-33501-6.10.2.4.3-002" "REQ-33501-6.10.2.4.4-004"]
theorem ue_access_uses_first_value (node : SnNode) (k : Octets) (v : Nat) (rest : List Nat)
    (e i : UInt8) :
    ueAccessTarget node k ⟨v :: rest⟩ e i =
      some (⟨v⟩, snKeys node (deriveKsn k v) e i, ⟨rest⟩) :=
  rfl

/-- The RRC Reconfiguration Complete of the UE names the SN Counter value that the UE used to
derive K_SN. -/
@[req "REQ-33501-6.10.2.4.3-003"]
theorem reconfiguration_complete_names_used_counter (node : SnNode) (k : Octets) (v : Nat)
    (rest : List Nat) (e i : UInt8) :
    (ueAccessTarget node k { unused := v :: rest } e i).map (·.1) =
      some ({ snCounter := v } : ScpacComplete) :=
  rfl

/-- The SN compares the counter value the UE reports with that of the K_SN it used, and
deletes the pair only when they match. -/
@[req "REQ-33501-6.10.2.4.3-007" "REQ-33501-6.10.2.4.4-009"]
def snCheckCounter (stored : List (Nat × Octets)) (reported : SnReconfigurationComplete) :
    Option (Octets × List (Nat × Octets)) :=
  match stored with
  | (v, k) :: rest => if v = reported.snCounter then some (k, rest) else none
  | [] => none

@[req "REQ-33501-6.10.2.4.4-010"]
theorem sn_deletes_only_matching (s : List (Nat × Octets)) (m : SnReconfigurationComplete)
    (k : Octets) (rest : List (Nat × Octets)) (h : snCheckCounter s m = some (k, rest)) :
    s = (m.snCounter, k) :: rest := by
  unfold snCheckCounter at h
  split at h
  · split at h
    · rename_i e
      cases h
      rw [e]
    · cases h
  · cases h

/-- An SN that protects already at the Random Access request takes the first unused K_SN it
stored and derives the UP keys. -/
@[req "REQ-33501-6.10.2.4.4-008"]
def snOnRandomAccess (node : SnNode) (stored : List (Nat × Octets)) (enc int : UInt8) :
    Option (Octets × Octets) :=
  stored.head?.map fun x => ((snKeys node x.2 enc int).upEnc, (snKeys node x.2 enc int).upInt)

/-- The UE and the SN derive the UP keys from the K_SN of the first value of the list. -/
@[req "REQ-33501-6.10.2.4.3-006"]
theorem up_keys_from_ksn (node : SnNode) (k : Octets) (v : Nat) (rest : List Nat)
    (old : List (Nat × Octets)) (e i : UInt8) :
    let keys := snKeys node (deriveKsn k v) e i
    snOnRandomAccess node (configureCandidate k (v :: rest) old) e i =
        some (keys.upEnc, keys.upInt) ∧
      (ueAccessTarget node k ⟨v :: rest⟩ e i).map (fun x => (x.2.1.upEnc, x.2.1.upInt)) =
        some (keys.upEnc, keys.upInt) :=
  ⟨rfl, rfl⟩

/-- The UE executes a candidate configuration: it applies the reconfiguration it stored for
that SN with the first unused counter value. -/
def ueExecuteCandidate (node : SnNode) (kgnbKey : Octets) (stored : MrDcReconfiguration)
    (l : ScpacList) (u : UeSn) : Option (ScpacComplete × UeSn × ScpacList) :=
  l.select.map fun (v, l') =>
    (⟨v⟩, ueApplyReconfiguration node kgnbKey u true { stored with snCounter := some v }, l')

/-- On executing a candidate configuration the UE computes the UP keys and activates the
protection of the DRBs as indicated for them. -/
@[req "REQ-33501-6.10.2.4.4-005"]
theorem scpac_ue_activates_as_indicated (node : SnNode) (k : Octets) (counter : Option Nat)
    (ack : SnAck) (v : Nat) (rest : List Nat) (u : UeSn) :
    ∃ u', ueExecuteCandidate node k (mnReconfiguration counter ack) ⟨v :: rest⟩ u =
        some (⟨v⟩, u', ⟨rest⟩) ∧
      u'.keys = some (snKeys node (deriveKsn k v) (UInt8.ofNat ack.algs.ciphering.val)
        (UInt8.ofNat ack.algs.integrity.val)) ∧
      u'.indications = ack.indications :=
  ⟨_, rfl, rfl, rfl⟩

/-- Without the SN Reconfiguration Complete the SN terminates the connection. -/
def snOnSupervisionExpiry (received : Option SnReconfigurationComplete) (s : SnContext) :
    SnContext :=
  if received.isNone then releaseSn s else s

/-- If the SN does not receive the SN Reconfiguration Complete message, it terminates the
connection with the UE: no bearer and no key is left. -/
@[req "REQ-33501-6.10.2.4.4-011"]
theorem missing_reconfiguration_complete_terminates (s : SnContext)
    (reconfigurationComplete : Option SnReconfigurationComplete)
    (notReceived : reconfigurationComplete = none) :
    (snOnSupervisionExpiry reconfigurationComplete s).bearers = [] ∧
      (snOnSupervisionExpiry reconfigurationComplete s).keys = none := by
  subst notReceived
  exact ⟨rfl, rfl⟩

/-- What the SN receives after the reconfiguration. -/
inductive SnUeEvent where
  | reconfigurationComplete
  | randomAccessRequest
  deriving DecidableEq, Repr

/-- Whether the SN protects the traffic with the UE after these events: on SN Reconfiguration
Complete it may activate, and on the Random Access request it activates if it has not. -/
@[req "REQ-33501-6.10.2.1-015" "REQ-33501-6.10.2.1-016" "REQ-33501-6.10.2.4.4-007"]
def snProtectionAfter (activatesOnComplete : Bool) : List SnUeEvent → Bool
  | [] => false
  | .reconfigurationComplete :: rest =>
    activatesOnComplete || snProtectionAfter activatesOnComplete rest
  | .randomAccessRequest :: _ => true

/-- A single counter value for an ordinary conditional PSCell change: above every value
handed out under this K_gNB, and passed over by every later list. The MN may
configure it beside pre-configured lists, which it leaves unchanged. -/
@[req "REQ-33501-6.10.2.4.4-012"]
def MnKeys.single (m : MnKeys) (v : Nat) : Option MnKeys :=
  if m.counter.next ≤ v ∧ v < 2 ^ 16 then some { m with counter := ⟨v + 1⟩ } else none

/-- The single value is at or above the counter, so above every value handed out before,
and no list taken at any later state of the counter contains it. -/
@[req "REQ-33501-6.10.2.4.4-013"]
theorem single_value_unique (m m' : MnKeys) (v k : Nat) (later c : SnCounter) (l : List Nat)
    (h : m.single v = some m') (hl : m'.counter.next ≤ later.next)
    (h' : later.takeMany k = some (l, c)) : m.counter.next ≤ v ∧ v ∉ l := by
  unfold MnKeys.single at h
  split at h
  · rename_i hv
    cases h
    refine ⟨hv.1, fun hm => ?_⟩
    unfold SnCounter.takeMany at h'
    split at h' <;> simp at h'
    obtain ⟨rfl, _⟩ := h'
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    simp only at hl
    omega
  · cases h

/-- The UE executes at most one of the candidate configurations, chosen by its
measurements. -/
@[req "REQ-33501-6.10.2.4.1-002"]
def ueSelectsCandidate {α : Type} (candidates : List α) (better : α → Bool) : Option α :=
  candidates.find? better

end FiveGLean.TS33501
