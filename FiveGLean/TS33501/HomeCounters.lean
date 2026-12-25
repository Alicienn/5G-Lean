/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Privacy
import FiveGLean.TS33501.HomeControl
import FiveGLean.TS24501.IE.Mm2C

/-!
# TS 33.501 clauses 6.13 to 6.15: counter check, Steering of Roaming and UE
parameters update

CounterSoR and CounterUPU are 16-bit counters tied to K_AUSF, with the same
rules: the AUSF starts at 1, the UE at 0, the UE accepts only a greater value,
and the AUSF suspends the service before the counter wraps. The theorems show
that a protected message is accepted at most once.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## PDCP COUNT check (clause 6.13) -/

/-- The most significant parts of the PDCP COUNT values, one per radio bearer
(bearer identity, value). -/
abbrev BearerCounts := List (Nat × Nat)

/-- The UE compares the values of the Counter Check message with those of its own radio
bearers and answers with its value for every bearer where they differ. A bearer the
request does not list counts as different. -/
@[req "REQ-33501-6.13-001"]
def ueCounterCheckResponse (request mine : BearerCounts) : BearerCounts :=
  mine.filter fun b => List.lookup b.1 request != some b.2

/-- What the gNB does with the answer: nothing when it carries no value, else it may
release the connection or report the difference for traffic analysis. -/
inductive CounterCheckOutcome where
  | ends
  | mayReleaseOrReport
  deriving DecidableEq, Repr

@[req "REQ-33501-6.13-002"]
def gnbOnCounterCheckResponse (response : BearerCounts) : CounterCheckOutcome :=
  if response.isEmpty then .ends else .mayReleaseOrReport

/-- No difference, no value in the answer, and the procedure ends. -/
theorem counter_check_agree_ends (request mine : BearerCounts)
    (h : ∀ b ∈ mine, List.lookup b.1 request = some b.2) :
    gnbOnCounterCheckResponse (ueCounterCheckResponse request mine) = .ends := by
  have : ueCounterCheckResponse request mine = [] := by
    unfold ueCounterCheckResponse
    rw [List.filter_eq_nil_iff]
    intro b hb
    simp [h b hb]
  simp [gnbOnCounterCheckResponse, this]

/-- A bearer whose value differs from the request is reported, so inserted packets that
moved its COUNT are noticed. -/
theorem counter_check_difference_reported (request mine : BearerCounts) (b : Nat × Nat)
    (hb : b ∈ mine) (h : List.lookup b.1 request ≠ some b.2) :
    b ∈ ueCounterCheckResponse request mine ∧
      gnbOnCounterCheckResponse (ueCounterCheckResponse request mine) = .mayReleaseOrReport := by
  have hm : b ∈ ueCounterCheckResponse request mine := by
    unfold ueCounterCheckResponse
    exact List.mem_filter.mpr ⟨hb, by simpa using h⟩
  refine ⟨hm, ?_⟩
  unfold gnbOnCounterCheckResponse
  cases hr : ueCounterCheckResponse request mine with
  | nil => rw [hr] at hm; cases hm
  | cons _ _ => rfl

/-! ## Counter check for DRBs at a secondary node (clause 6.10.6) -/

/-- The request of the SN to the MN: the expected PDCP COUNT values of the DRBs offloaded to
it, with their radio bearer identities. -/
structure SnCounterCheckRequest where
  expected : BearerCounts
  deriving DecidableEq, Repr

/-- The SN asks the MN for a counter check: the request names each DRB offloaded to it with
the PDCP COUNT value it expects. -/
@[req "REQ-33501-6.10.6-002"]
def snCounterCheckRequest (offloaded : BearerCounts) : SnCounterCheckRequest :=
  { expected := offloaded }

/-- The Counter Check message of the MN covers its own bearers and those of the SN. -/
def mnCounterCheckMessage (mnExpected : BearerCounts) (r : SnCounterCheckRequest) :
    BearerCounts :=
  mnExpected ++ r.expected

@[req "REQ-33501-6.10.6-001"]
theorem sn_bearers_checked (mn : BearerCounts) (r : SnCounterCheckRequest) (b : Nat × Nat)
    (hb : b ∈ r.expected) : b ∈ mnCounterCheckMessage mn r :=
  List.mem_append_right _ hb

/-- When a value of the response differs, at the MN or at the SN, the MN may release the
connection or report the difference. -/
@[req "REQ-33501-6.10.6-003"]
theorem mn_may_release_or_report (mn : BearerCounts) (r : SnCounterCheckRequest)
    (mine : BearerCounts) (b : Nat × Nat) (hb : b ∈ mine)
    (h : List.lookup b.1 (mnCounterCheckMessage mn r) ≠ some b.2) :
    gnbOnCounterCheckResponse (ueCounterCheckResponse (mnCounterCheckMessage mn r) mine) =
      .mayReleaseOrReport :=
  (counter_check_difference_reported _ mine b hb h).2

/-! ## The two counters -/

/-- The AUSF side: the counter for the next MAC, `none` once suspended. -/
structure AusfCounter where
  next : Option Nat
  deriving DecidableEq, Repr

/-- A new K_AUSF sets the counter to 1 and resumes the service. -/
def AusfCounter.onNewKausf : AusfCounter := ⟨some 1⟩

/-- Compute a MAC: use the current value and increment; after `0xFFFF` the
service is suspended rather than wrapping to 0. -/
def AusfCounter.use (c : AusfCounter) : Option (Nat × AusfCounter) :=
  match c.next with
  | some v => some (v, ⟨if v < 0xFFFF then some (v + 1) else none⟩)
  | none => none

def ausfSorUse (c : AusfCounter) : Option (Nat × AusfCounter) := c.use

/-- Each computation of a SoR-MAC-I_AUSF below the last value moves the counter of the AUSF
up by one. -/
@[req "REQ-33501-6.14.2.3-007"]
theorem ausf_increments_sor_counter (c c' : AusfCounter) (used : Nat)
    (h : ausfSorUse c = some (used, c')) (below : used < 0xFFFF) :
    c.next = some used ∧ c'.next = some (used + 1) := by
  unfold ausfSorUse AusfCounter.use at h
  cases hn : c.next with
  | none => simp [hn] at h
  | some v =>
    simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ite_eq_left below⟩

def ausfUpuUse (c : AusfCounter) : Option (Nat × AusfCounter) := c.use

/-- Each computation of a UPU-MAC-I_AUSF below the last value moves the counter of the AUSF
up by one. -/
@[req "REQ-33501-6.15.2.2-007"]
theorem ausf_increments_upu_counter (c c' : AusfCounter) (used : Nat)
    (h : ausfUpuUse c = some (used, c')) (below : used < 0xFFFF) :
    c.next = some used ∧ c'.next = some (used + 1) :=
  ausf_increments_sor_counter c c' used h below

/-- The counter values used are never 0 and always increase. -/
theorem AusfCounter.use_increases (c c' c'' : AusfCounter) (a b : Nat) (h0 : c.next ≠ some 0)
    (h : c.use = some (a, c')) (h' : c'.use = some (b, c'')) : 0 < a ∧ a < b := by
  unfold AusfCounter.use at h h'
  cases hn : c.next with
  | none => simp [hn] at h
  | some v =>
    simp [hn] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hv : v < 0xFFFF
    · simp [hv] at h'
      obtain ⟨rfl, _⟩ := h'
      refine ⟨?_, by omega⟩
      rcases Nat.eq_zero_or_pos v with rfl | p
      · exact absurd hn h0
      · exact p
    · simp [hv] at h'

/-- At the last value the service is suspended. -/
theorem AusfCounter.suspends_at_end : (AusfCounter.use ⟨some 0xFFFF⟩).map (·.2.next) = some none := by
  decide

theorem AusfCounter.new_kausf_resets : AusfCounter.onNewKausf.next = some 1 := rfl

/-- The first computation uses 1 and leaves 2 for the next; each further computation moves
the counter up by one. -/
@[req "REQ-33501-6.14.2.3-014" "REQ-33501-6.15.2.2-014"]
theorem AusfCounter.first_use :
    AusfCounter.onNewKausf.use = some (1, ⟨some 2⟩) ∧
      ∀ (c c' : AusfCounter) (v w : Nat), c.use = some (v, c') → c'.next = some w →
        w = v + 1 := by
  refine ⟨by decide, fun c c' v w h hw => ?_⟩
  unfold AusfCounter.use at h
  split at h
  · cases h
    simp only at hw
    split at hw
    · exact (Option.some.inj hw).symm
    · cases hw
  · cases h

/-- The values the AUSF issues in `n` consecutive uses (fewer once it has suspended). -/
def AusfCounter.issued : Nat → AusfCounter → List Nat
  | 0, _ => []
  | n + 1, c =>
    match c.use with
    | some (v, c') => v :: c'.issued n
    | none => []

/-- A suspended counter issues nothing. -/
theorem AusfCounter.issued_none (n : Nat) : AusfCounter.issued n ⟨none⟩ = [] := by
  cases n <;> simp [AusfCounter.issued, AusfCounter.use]

/-- Every value issued from a counter at `w` is at least `w`. -/
theorem AusfCounter.issued_ge (n : Nat) : ∀ (c : AusfCounter) (w : Nat), c.next = some w →
    ∀ x ∈ c.issued n, w ≤ x := by
  induction n with
  | zero => intro c w _ x hx; simp [AusfCounter.issued] at hx
  | succ n ih =>
    intro c w hw x hx
    simp only [AusfCounter.issued, AusfCounter.use, hw] at hx
    by_cases hv : w < 0xFFFF
    · simp only [hv, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.le_refl _
      · have := ih ⟨some (w + 1)⟩ (w + 1) rfl x hx
        omega
    · simp only [hv, ↓reduceIte, AusfCounter.issued_none, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      omega

/-- The AUSF never issues the same counter twice for one K_AUSF and never one above
`0xFFFF`: the values form a strictly increasing list, so no value wraps back to an earlier
one. -/
theorem AusfCounter.issued_pairwise (n : Nat) : ∀ (c : AusfCounter),
    (c.issued n).Pairwise (· < ·) := by
  induction n with
  | zero => intro c; simp [AusfCounter.issued]
  | succ n ih =>
    intro c
    cases hn : c.next with
    | none => simp [AusfCounter.issued, AusfCounter.use, hn]
    | some w =>
      simp only [AusfCounter.issued, AusfCounter.use, hn]
      by_cases hv : w < 0xFFFF
      · simp only [hv, ↓reduceIte, List.pairwise_cons]
        refine ⟨?_, ih _⟩
        intro x hx
        have := AusfCounter.issued_ge n ⟨some (w + 1)⟩ (w + 1) rfl x hx
        omega
      · simp [hv, AusfCounter.issued_none]

/-- Every value issued is a 16-bit counter. -/
theorem AusfCounter.issued_le (n : Nat) : ∀ (c : AusfCounter), (∀ w, c.next = some w → w ≤ 0xFFFF) →
    ∀ x ∈ c.issued n, x ≤ 0xFFFF := by
  induction n with
  | zero => intro c _ x hx; simp [AusfCounter.issued] at hx
  | succ n ih =>
    intro c hc x hx
    cases hn : c.next with
    | none => simp [AusfCounter.issued, AusfCounter.use, hn] at hx
    | some w =>
      have hw := hc w hn
      simp only [AusfCounter.issued, AusfCounter.use, hn] at hx
      by_cases hv : w < 0xFFFF
      · simp only [hv, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hw
        · exact ih ⟨some (w + 1)⟩ (by intro w' h; simp at h; omega) x hx
      · simp only [hv, ↓reduceIte, AusfCounter.issued_none, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        omega

/-- The UE side. -/
structure UeCounter where
  stored : Nat := 0
  deriving DecidableEq, Repr

/-- The UE accepts a message only with a greater 16-bit counter and a valid MAC, and
only then stores the value. -/
def UeCounter.accept (u : UeCounter) (counter : Nat) (macOk : Bool) : Option UeCounter :=
  if u.stored < counter ∧ counter ≤ 0xFFFF ∧ macOk = true then some ⟨counter⟩ else none

/-- A new K_AUSF sets the UE counter to 0. -/
def UeCounter.onNewKausf : UeCounter := {}

/-- What the UE holds with a stored K_AUSF. -/
structure UeKausfCounters where
  kausf : Octets
  sor : UeCounter := .onNewKausf
  upu : UeCounter := .onNewKausf
  deriving DecidableEq, Repr

/-- Storing a newly derived K_AUSF initialises both counters. -/
@[req "REQ-33501-6.14.2.3-002" "REQ-33501-6.15.2.2-002"]
def ueOnStoreKausf (kausf : Octets) : UeKausfCounters :=
  { kausf, sor := { stored := 0 }, upu := { stored := 0 } }

def ueSorAccept (u : UeCounter) (counter : Nat) (macOk : Bool) : Option UeCounter :=
  u.accept counter macOk

/-- The UE takes a received CounterSoR only if it is greater than the stored one and the
SoR-MAC-I_AUSF verified, and then stores it. -/
@[req "REQ-33501-6.14.2.3-003" "REQ-33501-6.14.2.3-009" "REQ-33501-6.14.2.3-010"]
theorem ue_stores_greater_verified_counter (u u' : UeCounter) (counter : Nat) (macOk : Bool)
    (h : ueSorAccept u counter macOk = some u') :
    u.stored < counter ∧ macOk = true ∧ u'.stored = counter := by
  unfold ueSorAccept UeCounter.accept at h
  split at h
  · rename_i c
    cases h
    exact ⟨c.1, c.2.2, rfl⟩
  · cases h

def ueUpuAccept (u : UeCounter) (counter : Nat) (macOk : Bool) : Option UeCounter :=
  u.accept counter macOk

/-- The UE takes a received CounterUPU only if it is greater than the stored one and the
UPU-MAC-I_AUSF verified, and then stores it. -/
@[req "REQ-33501-6.15.2.2-003" "REQ-33501-6.15.2.2-009" "REQ-33501-6.15.2.2-010"]
theorem ue_stores_greater_verified_upu_counter (u u' : UeCounter) (counter : Nat)
    (macOk : Bool) (h : ueUpuAccept u counter macOk = some u') :
    u.stored < counter ∧ macOk = true ∧ u'.stored = counter :=
  ue_stores_greater_verified_counter u u' counter macOk h

/-- A protected message is accepted at most once. -/
theorem UeCounter.no_replay (u u' : UeCounter) (c : Nat) (m m' : Bool)
    (h : u.accept c m = some u') : u'.accept c m' = none := by
  unfold UeCounter.accept at h ⊢
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp
  · simp at h

/-- A failed MAC check leaves the stored counter unchanged. -/
theorem UeCounter.bad_mac (u : UeCounter) (c : Nat) : u.accept c false = none := by
  simp [UeCounter.accept]

/-- An accepted message raises the stored counter. -/
theorem UeCounter.accept_increases (u u' : UeCounter) (c : Nat) (m : Bool)
    (h : u.accept c m = some u') : u.stored < u'.stored := by
  unfold UeCounter.accept at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rename_i hh
    exact hh.1
  · simp at h

/-- The value 0 is never used to compute a MAC: the AUSF never issues it, and the counter
that the UE stores, and uses for its own MAC, is one it accepted, which is above 0. -/
@[req "REQ-33501-6.14.2.3-015" "REQ-33501-6.15.2.2-015"]
theorem AusfCounter.zero_never_used (n : Nat) (u u' : UeCounter) (c : Nat) (macOk : Bool) :
    0 ∉ AusfCounter.onNewKausf.issued n ∧ (u.accept c macOk = some u' → 0 < u'.stored) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := AusfCounter.issued_ge n AusfCounter.onNewKausf 1 rfl 0 h
    omega
  · have := UeCounter.accept_increases u u' c macOk h
    omega

/-- The UE processes a list of messages with valid MACs in order. -/
def UeCounter.acceptAll (u : UeCounter) : List Nat → Option UeCounter
  | [] => some u
  | c :: cs => (u.accept c true).bind fun u' => u'.acceptAll cs

/-- Without loss, a UE above no issued value accepts them all, in the order issued. -/
theorem UeCounter.acceptAll_sorted : ∀ (l : List Nat) (u : UeCounter), l.Pairwise (· < ·) →
    (∀ x ∈ l, u.stored < x ∧ x ≤ 0xFFFF) → (u.acceptAll l).isSome = true := by
  intro l
  induction l with
  | nil => intro u _ _; simp [UeCounter.acceptAll]
  | cons c cs ih =>
    intro u hp hb
    obtain ⟨hlt, hp'⟩ := List.pairwise_cons.mp hp
    have hc := hb c (List.mem_cons_self ..)
    have ha : u.accept c true = some ⟨c⟩ := by
      simp [UeCounter.accept, hc.1, hc.2]
    simp only [UeCounter.acceptAll, ha, Option.bind_some]
    apply ih _ hp'
    intro x hx
    exact ⟨hlt x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩

/-- Right after a new K_AUSF (UE at 0, AUSF at 1) the UE accepts every protected message the
AUSF issues, and each only once (`UeCounter.no_replay`). -/
theorem counters_in_step (n : Nat) :
    (UeCounter.onNewKausf.acceptAll (AusfCounter.onNewKausf.issued n)).isSome = true := by
  apply UeCounter.acceptAll_sorted _ _ (AusfCounter.issued_pairwise n _)
  intro x hx
  have h1 := AusfCounter.issued_ge n AusfCounter.onNewKausf 1 rfl x hx
  have h2 := AusfCounter.issued_le n AusfCounter.onNewKausf (by intro w hw; simp [AusfCounter.onNewKausf] at hw; omega) x hx
  exact ⟨by simp [UeCounter.onNewKausf]; omega, h2⟩

/-- Both counters are associated with K_AUSF, kept as long as it, sent with the
MAC that used them, and stored by the UE on the USIM when it has the extended 5G
parameters storage, else in non-volatile memory. -/
structure KausfCounters where
  kausf : Octets
  sor : AusfCounter := .onNewKausf
  upu : AusfCounter := .onNewKausf
  deriving DecidableEq, Repr

def ausfOnNewKausf (k : Octets) : KausfCounters := { kausf := k }

/-- Storing a newly derived K_AUSF starts both counters of the AUSF at 1. -/
@[req "REQ-33501-6.14.2.3-013" "REQ-33501-6.15.2.2-013"]
theorem ausf_new_kausf_starts_counters (k : Octets) :
    (ausfOnNewKausf k).kausf = k ∧ (ausfOnNewKausf k).sor.next = some 1 ∧
      (ausfOnNewKausf k).upu.next = some 1 :=
  ⟨rfl, rfl, rfl⟩

/-- A service suspended for lack of counter values gives nothing; with a fresh K_AUSF the
counter is 1 again and the service runs. -/
@[req "REQ-33501-6.14.2.3-017" "REQ-33501-6.15.2.2-017"]
theorem ausf_resumes_on_new_kausf (old : KausfCounters) (k : Octets)
    (hs : old.sor.next = none) (hu : old.upu.next = none) :
    (ausfSorUse old.sor = none ∧ ausfSorUse (ausfOnNewKausf k).sor = some (1, ⟨some 2⟩)) ∧
      (ausfUpuUse old.upu = none ∧ ausfUpuUse (ausfOnNewKausf k).upu = some (1, ⟨some 2⟩)) := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
  · simp [ausfSorUse, AusfCounter.use, hs]
  · simp [ausfUpuUse, AusfCounter.use, hu]

def counterStorage (basic extended : Bool) : Storage := keyStorage (basic && extended)

/-- CounterSoR, and likewise CounterUPU, is stored in the USIM when the USIM supports both 5G
parameters storage and 5G parameters extended storage, and otherwise in the non-volatile memory
of the ME. -/
@[req "REQ-33501-6.14.2.3-004" "REQ-33501-6.14.2.3-005" "REQ-33501-6.15.2.2-004"
  "REQ-33501-6.15.2.2-005"]
theorem counter_stored_in_usim_or_me (parametersStorage extendedStorage : Bool) :
    counterStorage parametersStorage extendedStorage =
      if parametersStorage && extendedStorage then Storage.usim else Storage.nonVolatileMe :=
  rfl

/-- When SoR or UPU is supported, the AUSF keeps the K_AUSF of the latest primary
authentication. -/
def ausfKausfAfterAuthentication (sorSupported upuSupported : Bool) (stored : Option Octets)
    (latest : Octets) : Option Octets :=
  if sorSupported || upuSupported then some latest else stored

@[req "REQ-33501-6.14.1-001" "REQ-33501-6.15.1-001"]
theorem ausf_stores_latest_kausf (sor upu : Bool) (h : sor = true ∨ upu = true)
    (stored : Option Octets) (latest : Octets) :
    ausfKausfAfterAuthentication sor upu stored latest = some latest := by
  rcases h with h | h <;> simp [ausfKausfAfterAuthentication, h]

/-! ## Protecting and checking the information (clauses 6.14.2 and 6.15.2) -/

/-- Protected information from the home network. -/
structure HomeMessage where
  payload : Octets
  counter : Nat
  mac : Octets
  ackRequested : Bool
  deriving DecidableEq, Repr

/-- The AUSF computes the MAC of an SoR or UPU payload with the counter value it takes,
and sends both. -/
def ausfProtect (macOf : Nat → Octets → Octets) (c : AusfCounter) (payload : Octets)
    (ackRequested : Bool) : Option (HomeMessage × AusfCounter) :=
  c.use.map fun (v, c') =>
    ({ payload, counter := v, mac := macOf v payload, ackRequested }, c')

@[req "REQ-33501-6.14.2.3-006" "REQ-33501-6.14.2.3-008" "REQ-33501-6.15.2.2-006"
  "REQ-33501-6.15.2.2-008"]
theorem ausfProtect_counter (f : Nat → Octets → Octets) (c c' : AusfCounter) (p : Octets)
    (ack : Bool) (m : HomeMessage) (h : ausfProtect f c p ack = some (m, c')) :
    c.next = some m.counter ∧ m.mac = f m.counter p := by
  unfold ausfProtect AusfCounter.use at h
  cases hn : c.next with
  | none => simp [hn] at h
  | some v =>
    simp only [hn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨rfl, rfl⟩

/-- The AUSF suspends SoR and UE Parameters Update protection when the counter is about to wrap
around: after the MAC computed with the last value 0xFFFF it protects nothing more. -/
@[req "REQ-33501-6.14.2.3-016" "REQ-33501-6.15.2.2-016"]
theorem ausf_suspends_protection_at_wrap (macOf : Nat → Octets → Octets)
    (c c' : AusfCounter) (payload nextPayload : Octets) (ackRequested : Bool) (m : HomeMessage)
    (lastValue : c.next = some 0xFFFF)
    (h : ausfProtect macOf c payload ackRequested = some (m, c')) :
    ausfProtect macOf c' nextPayload ackRequested = none := by
  unfold ausfProtect AusfCounter.use at h ⊢
  simp only [lastValue, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  rfl

/-- The UE verifies the MAC computed as the AUSF does (`macOf`, Annex A.17 or
A.19) and the counter; when an acknowledgement was requested it answers with
MAC-I_UE (`ackOf`, Annex A.18 or A.20) using the stored counter. -/
@[req "REQ-33501-6.14.2.1-010" "REQ-33501-6.14.2.3-011" "REQ-33501-6.14.2.2-007"]
def ueOnSor (macOf ackOf : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage) :
    UeCounter × Option Octets :=
  match u.accept m.counter (macOf m.counter m.payload == m.mac) with
  | some u' => (u', if m.ackRequested then some (ackOf u'.stored m.payload) else none)
  | none => (u, none)

def ueOnUpu (macOf ackOf : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage) :
    UeCounter × Option Octets := ueOnSor macOf ackOf u m

/-- The UE computes the UPU-MAC-I_AUSF over the received counter and data as the AUSF does and
compares it with the received one; the UPU-MAC-I_UE of a requested acknowledgement is derived
with the CounterUPU received from the UDM. -/
@[req "REQ-33501-6.15.2.1-014" "REQ-33501-6.15.2.2-011"]
theorem ue_verifies_upu_and_acks_with_received_counter (macOf ackOf : Nat → Octets → Octets)
    (u : UeCounter) (m : HomeMessage) :
    ueOnUpu macOf ackOf u m =
      if u.stored < m.counter ∧ m.counter ≤ 0xFFFF ∧
          (macOf m.counter m.payload == m.mac) = true then
        ({ stored := m.counter },
          if m.ackRequested then some (ackOf m.counter m.payload) else none)
      else (u, none) := by
  unfold ueOnUpu ueOnSor UeCounter.accept
  by_cases h : u.stored < m.counter ∧ m.counter ≤ 0xFFFF ∧
      (macOf m.counter m.payload == m.mac) = true
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

/-- Checking a message never lowers the counter that the UE stores. -/
theorem ue_counter_not_lowered (macOf ackOf : Nat → Octets → Octets) (u : UeCounter)
    (m : HomeMessage) : u.stored ≤ (ueOnSor macOf ackOf u m).1.stored := by
  unfold ueOnSor
  split
  · rename_i u' h
    exact Nat.le_of_lt (UeCounter.accept_increases u u' _ _ h)
  · exact Nat.le_refl _

/-- No acknowledgement without a successful verification. -/
theorem no_ack_without_accept (f g : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage)
    (h : (f m.counter m.payload == m.mac) = false) : ueOnSor f g u m = (u, none) := by
  simp [ueOnSor, h, UeCounter.bad_mac]

/-! ## The counters stay with their K_AUSF (clauses 6.14.2.3 and 6.15.2.2) -/

/-- The AUSF protects a payload with the SoR or the UPU counter of a K_AUSF and keeps the
advanced counter with that key. -/
def KausfCounters.protect (upu : Bool) (macOf : Nat → Octets → Octets) (k : KausfCounters)
    (payload : Octets) (ackRequested : Bool) : Option (HomeMessage × KausfCounters) :=
  (ausfProtect macOf (if upu then k.upu else k.sor) payload ackRequested).map fun (m, c) =>
    (m, if upu then { k with upu := c } else { k with sor := c })

/-- The UE checks a protected payload against the SoR or the UPU counter that it keeps with
its K_AUSF. -/
def UeKausfCounters.receive (upu : Bool) (macOf ackOf : Nat → Octets → Octets)
    (s : UeKausfCounters) (m : HomeMessage) : UeKausfCounters :=
  let c := (ueOnSor macOf ackOf (if upu then s.upu else s.sor) m).1
  if upu then { s with upu := c } else { s with sor := c }

/-- Both sides hold CounterSoR with K_AUSF: using it keeps the key, moves the AUSF counter
on from the value used and never lowers the UE counter. -/
@[req "REQ-33501-6.14.2.3-012"]
theorem sor_counter_kept_with_kausf (macOf ackOf : Nat → Octets → Octets)
    (k k' : KausfCounters) (s : UeKausfCounters) (p : Octets) (ack : Bool) (m m' : HomeMessage)
    (h : k.protect false macOf p ack = some (m, k')) :
    (k'.kausf = k.kausf ∧ k.sor.next = some m.counter ∧
        (k'.sor.next = some (m.counter + 1) ∨ k'.sor.next = none)) ∧
      (s.receive false macOf ackOf m').kausf = s.kausf ∧
      s.sor.stored ≤ (s.receive false macOf ackOf m').sor.stored := by
  refine ⟨?_, rfl, ue_counter_not_lowered macOf ackOf s.sor m'⟩
  cases hn : k.sor.next with
  | none => simp [KausfCounters.protect, ausfProtect, AusfCounter.use, hn] at h
  | some v =>
    simp [KausfCounters.protect, ausfProtect, AusfCounter.use, hn] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    by_cases hv : v < 0xFFFF <;> simp [hv]

/-- The AUSF and the UE each hold CounterSoR with K_AUSF, and it is a 16-bit counter: every
value that the AUSF issues for a new K_AUSF, and every value that the UE accepts and stores,
is below 2 ^ 16. -/
@[req "REQ-33501-6.14.2.3-001"]
theorem counter_sor_is_16_bit_with_kausf (k : Octets) :
    (ausfOnNewKausf k).kausf = k ∧ (ueOnStoreKausf k).kausf = k ∧
      (∀ n, ∀ x ∈ (ausfOnNewKausf k).sor.issued n, x < 2 ^ 16) ∧
      ∀ (u u' : UeCounter) (counter : Nat) (macOk : Bool),
        ueSorAccept u counter macOk = some u' → u'.stored < 2 ^ 16 := by
  refine ⟨rfl, rfl, fun n x hx => ?_, fun u u' c m h => ?_⟩
  · have := AusfCounter.issued_le n (ausfOnNewKausf k).sor (by
      intro w hw
      simp [ausfOnNewKausf, AusfCounter.onNewKausf] at hw
      omega) x hx
    omega
  · unfold ueSorAccept UeCounter.accept at h
    split at h
    · cases h
      show c < 2 ^ 16
      omega
    · cases h

/-- The same for CounterUPU. -/
@[req "REQ-33501-6.15.2.2-012"]
theorem upu_counter_kept_with_kausf (macOf ackOf : Nat → Octets → Octets)
    (k k' : KausfCounters) (s : UeKausfCounters) (p : Octets) (ack : Bool) (m m' : HomeMessage)
    (h : k.protect true macOf p ack = some (m, k')) :
    (k'.kausf = k.kausf ∧ k.upu.next = some m.counter ∧
        (k'.upu.next = some (m.counter + 1) ∨ k'.upu.next = none)) ∧
      (s.receive true macOf ackOf m').kausf = s.kausf ∧
      s.upu.stored ≤ (s.receive true macOf ackOf m').upu.stored := by
  refine ⟨?_, rfl, ue_counter_not_lowered macOf ackOf s.upu m'⟩
  cases hn : k.upu.next with
  | none => simp [KausfCounters.protect, ausfProtect, AusfCounter.use, hn] at h
  | some v =>
    simp [KausfCounters.protect, ausfProtect, AusfCounter.use, hn] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    by_cases hv : v < 0xFFFF <;> simp [hv]

/-- The AUSF and the UE each hold CounterUPU with K_AUSF, and it is a 16-bit counter: every
value that the AUSF issues for a new K_AUSF, and every value that the UE accepts and stores,
is below 2 ^ 16. -/
@[req "REQ-33501-6.15.2.2-001"]
theorem counter_upu_is_16_bit_with_kausf (k : Octets) :
    (ausfOnNewKausf k).kausf = k ∧ (ueOnStoreKausf k).kausf = k ∧
      (∀ n, ∀ x ∈ (ausfOnNewKausf k).upu.issued n, x < 2 ^ 16) ∧
      ∀ (u u' : UeCounter) (counter : Nat) (macOk : Bool),
        ueUpuAccept u counter macOk = some u' → u'.stored < 2 ^ 16 := by
  refine ⟨rfl, rfl, fun n x hx => ?_, fun u u' c m h => ?_⟩
  · have := AusfCounter.issued_le n (ausfOnNewKausf k).upu (by
      intro w hw
      simp [ausfOnNewKausf, AusfCounter.onNewKausf] at hw
      omega) x hx
    omega
  · unfold ueUpuAccept UeCounter.accept at h
    split at h
    · cases h
      show c < 2 ^ 16
      omega
    · cases h

/-- The UDM stores the expected XMAC-I_UE only when it asks for an
acknowledgement, and compares it with what comes back. -/
@[req "REQ-33501-6.14.2.1-014" "REQ-33501-6.14.2.2-012" "REQ-33501-6.15.2.1-022"]
def udmCheckAck (expected : Option Octets) (received : Octets) : Bool :=
  expected == some received

@[req "REQ-33501-6.15.2.1-010"]
def udmStoreExpected (ackRequested : Bool) (xmac : Octets) : Option Octets :=
  if ackRequested then some xmac else none

/-- The UDM asks the AUSF that reported the latest successful authentication, which holds
the latest K_AUSF. -/
def udmSelectAusf (status : UdmAuthStatus) : Option Nat := status.ausf

@[req "REQ-33501-6.14.2.1-003" "REQ-33501-6.14.2.2-002" "REQ-33501-6.15.2.1-007"]
theorem udm_selects_latest_ausf (clearOld : Bool) (ausf : Nat) (c : ResultConfirmation)
    (s : UdmAuthStatus) (h : c.success = true) :
    udmSelectAusf (udmConfirm clearOld ausf c s).status = some ausf := by
  simp [udmSelectAusf, udmConfirm, h]

/-- A UDM that supports home triggered authentication may refresh a counter nearing its end
by a new authentication; `threshold` is its local policy. -/
@[req "REQ-33501-6.14.2.1-015" "REQ-33501-6.15.2.1-024"]
def udmShouldReauthenticate (homeTriggeredSupported : Bool) (threshold counter : Nat) : Bool :=
  homeTriggeredSupported && decide (threshold ≤ counter)

/-- The individual information elements of a UE parameters update. -/
structure UpuElements where
  data : Octets
  macIAusf : Octets
  counter : Nat
  deriving DecidableEq, Repr

/-- The Nudm_SDM_Notification: a transparent container that the UDM sends ready, or the
individual information elements. -/
inductive SdmNotification where
  | container (raw : Octets)
  | elements (ies : UpuElements)
  deriving DecidableEq, Repr

/-- The DL NAS Transport message to the served UE, with the transparent container. -/
structure DlNasTransport where
  transparentContainer : Octets
  deriving DecidableEq, Repr

/-- On the notification the AMF sends a DL NAS Transport with the received container, or with
the one it constructs from the individual information elements. -/
@[req "REQ-33501-6.15.2.1-011" "REQ-33501-6.15.2.1-012"
  "REQ-33501-6.15.2.1-013"]
def amfOnSdmNotification (construct : UpuElements → Octets) : SdmNotification → DlNasTransport
  | .container raw => { transparentContainer := raw }
  | .elements ies => { transparentContainer := construct ies }

/-- The transparent container with the MAC-I_UE received from the UE. -/
structure AckContainer where
  raw : Octets
  mac : Octets
  deriving DecidableEq, Repr

/-- What the AMF puts in the Nudm_SDM_Info request. -/
inductive SdmInfo where
  | container (raw : Octets)
  | mac (value : Octets)
  deriving DecidableEq, Repr

/-- The AMF sends the container on when it supports it, else the MAC-I_UE taken from it. -/
def amfSdmInfo (supportsContainer : Bool) (received : Option AckContainer) : Option SdmInfo :=
  received.map fun c => if supportsContainer then .container c.raw else .mac c.mac

/-- If the AMF supports the SoR transparent container, it puts the received container in the
Nudm_SDM_Info request, otherwise the MAC-I_UE of that container. -/
@[req "REQ-33501-6.14.2.1-013" "REQ-33501-6.14.2.2-010" "REQ-33501-6.14.2.2-011"]
theorem amf_forwards_ack_by_support (amfSupportsContainer : Bool) (received : AckContainer) :
    amfSdmInfo amfSupportsContainer (some received) =
      if amfSupportsContainer then some (.container received.raw)
      else some (.mac received.mac) := by
  cases amfSupportsContainer <;> rfl

/-- For a UE parameters update the AMF sends the transparent container that it received to
the UDM in the Nudm_SDM_Info request. -/
@[req "REQ-33501-6.15.2.1-021"]
def amfUpuSdmInfo (received : Option AckContainer) : Option SdmInfo :=
  received.map fun c => .container c.raw

/-- UE parameters for the USIM travel in a secured packet the ME forwards; the
others the ME stores itself. -/
structure UpuData where
  securedForUsim : Option Octets
  forMe : Option Octets
  header : Option Octets
  deriving DecidableEq, Repr

/-- What the ME does with verified UPU Data: the secured packet goes to the USIM, the other
parameters are stored by the ME, and a protected header replaces the clear one when the UE
supports UPU header protection. -/
structure UpuActions where
  toUsim : Option Octets
  meStores : Option Octets
  header : Option Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.15.2.1-015" "REQ-33501-6.15.2.1-016"]
def meApplyUpu (macOf : Nat → Octets → Octets) (decode : Octets → UpuData) (u : UeCounter)
    (m : HomeMessage) (supportsHeaderProtection : Bool) (clearHeader : Octets) : UpuActions :=
  if (u.accept m.counter (macOf m.counter m.payload == m.mac)).isSome then
    let d := decode m.payload
    { toUsim := d.securedForUsim, meStores := d.forMe
      header := some (if supportsHeaderProtection then d.header.getD clearHeader
        else clearHeader) }
  else { toUsim := none, meStores := none, header := none }

/-- A UE that supports UPU header protection uses the protected header information of verified
UPU Data as the UPU header. -/
@[req "REQ-33501-6.15.2.1-017"]
theorem protected_upu_header_used (macOf : Nat → Octets → Octets) (decode : Octets → UpuData)
    (u u' : UeCounter) (m : HomeMessage) (supportsHeaderProtection : Bool)
    (ok : u.accept m.counter (macOf m.counter m.payload == m.mac) = some u')
    (supports : supportsHeaderProtection = true)
    (clearHeader protectedHeader : Octets)
    (contains : (decode m.payload).header = some protectedHeader) :
    (meApplyUpu macOf decode u m supportsHeaderProtection clearHeader).header =
      some protectedHeader := by
  subst supports
  simp [meApplyUpu, ok, contains]

/-- What a UDM that supports UPU header protection does with the UPU header. -/
structure UpuHeaderDecision where
  includeHeaderInUpuData : Bool
  requireAcknowledgement : Bool
  deriving DecidableEq, Repr

/-- The header is protected only when the UE's support is known; when unknown an
acknowledgement is required. -/
@[req "REQ-33501-6.15.2.1-005"]
def udmHeaderProtection (ueSupport : Option Bool) : UpuHeaderDecision :=
  match ueSupport with
  | some true => { includeHeaderInUpuData := true, requireAcknowledgement := false }
  | some false => { includeHeaderInUpuData := false, requireAcknowledgement := false }
  | none => { includeHeaderInUpuData := false, requireAcknowledgement := true }

/-- A UDM that supports UPU header protection and earlier received the UE capability saying that
it is supported chooses whether to put the UPU header information in the UPU Data. -/
@[req "REQ-33501-6.15.2.1-004"]
def udmIncludesUpuHeader (udmSupports : Bool) (ueCapabilityReceived : Option Bool)
    (udmChooses : Bool) : Bool :=
  udmSupports && ueCapabilityReceived == some true && udmChooses

/-- A UE that supports UPU header protection says so in its acknowledgement. -/
def ueAckCapability (supportsHeaderProtection : Bool) : Option Bool :=
  if supportsHeaderProtection then some true else none

/-- The acknowledgement of UE Parameters Update Data: MAC-I_UE and, from a UE that supports
UPU header protection, that capability. -/
structure UpuAcknowledgement where
  macIUe : Octets
  headerProtectionCapability : Option Bool
  deriving DecidableEq, Repr

def ueUpuAcknowledgement (supportsHeaderProtection : Bool) (macIUe : Octets) :
    UpuAcknowledgement :=
  { macIUe, headerProtectionCapability := ueAckCapability supportsHeaderProtection }

/-- The acknowledgement of a UE that supports UPU header protection reports that capability as
supported. -/
@[req "REQ-33501-6.15.2.1-020"]
theorem acknowledgement_reports_header_protection (macIUe : Octets) :
    (ueUpuAcknowledgement true macIUe).headerProtectionCapability = some true :=
  rfl

/-- The UDM keeps the capability it learns for later updates. -/
def udmStoreCapability (stored fromAck : Option Bool) : Option Bool := fromAck.or stored

@[req "REQ-33501-6.15.2.1-023"]
theorem header_capability_learned (stored : Option Bool) (mac : Octets) :
    let learned := udmStoreCapability stored
      (ueUpuAcknowledgement true mac).headerProtectionCapability
    learned = some true ∧ (udmHeaderProtection learned).includeHeaderInUpuData = true :=
  ⟨rfl, rfl⟩

/-- Data for the USIM is protected by a secured packet inside the UPU Data, sent
once the UE is authenticated and registered. -/
@[req "REQ-33501-6.15.2.1-001" "REQ-33501-6.15.2.1-002" "REQ-33501-6.15.2.1-003"]
def udmPrepareUpu (registered : Bool) (secure : Octets → Octets) (usimData meData : Option Octets) :
    Option UpuData :=
  if registered then some { securedForUsim := usimData.map secure, forMe := meData, header := none }
  else none

/-! ## Steering of Roaming message flow (clauses 6.14.2.1 and 6.14.2.2) -/

/-- What the UDM hands to the AMF: a ready transparent container when the AMF
supports it, else the individual elements. -/
inductive SorDelivery where
  | container (bytes : Octets)
  | individual (ackRequested : Bool) (listOrPacket : Option Octets) (mac : Octets) (counter : Nat)
  deriving DecidableEq, Repr

/-- What the AUSF returns: the MAC, the counter, and the expected XMAC-I_UE when the
request carried the ACK Indication. -/
structure ProtectionResponse where
  mac : Octets
  counter : Nat
  xmac : Option Octets
  deriving DecidableEq, Repr

/-- The UDM invokes the AUSF with the ACK Indication and the list or packet, keeps the
expected XMAC-I_UE when it asked for an acknowledgement, and delivers either form. -/
@[req "REQ-33501-6.14.2.2-001" "REQ-33501-6.14.2.2-004"
  "REQ-33501-6.14.2.2-005" "REQ-33501-6.14.2.1-005"]
def udmDeliverSor (amfSupportsContainer ackRequested : Bool) (listOrPacket : Option Octets)
    (protect : Bool → Option Octets → ProtectionResponse) (encode : SorDelivery → Octets) :
    SorDelivery × Option Octets :=
  let r := protect ackRequested listOrPacket
  let d := SorDelivery.individual ackRequested listOrPacket r.mac r.counter
  (if amfSupportsContainer then .container (encode d) else d,
    r.xmac.bind (udmStoreExpected ackRequested))

/-- The MAC and counter that the UDM delivers are those of the AUSF. -/
@[req "REQ-33501-6.14.2.1-002"]
theorem udm_gets_mac_from_ausf (ackRequested : Bool) (l : Option Octets)
    (protect : Bool → Option Octets → ProtectionResponse) (encode : SorDelivery → Octets) :
    (udmDeliverSor false ackRequested l protect encode).1 =
      .individual ackRequested l (protect ackRequested l).mac (protect ackRequested l).counter :=
  rfl

/-- With the ACK Indication set, the UDM asks for the XMAC-I_UE and stores it. -/
theorem udm_requests_and_stores_xmac (supports : Bool) (l : Option Octets)
    (protect : Bool → Option Octets → ProtectionResponse) (encode : SorDelivery → Octets)
    (x : Octets) (h : (protect true l).xmac = some x) :
    (udmDeliverSor supports true l protect encode).2 = some x := by
  simp [udmDeliverSor, h, udmStoreExpected]

/-- When the HPLMN wants the UE to acknowledge, the UDM sets the ACK Indication of its
Nausf_SoRProtection invocation, and the expected XMAC-I_UE that the AUSF returns for such an
invocation is what the UDM stores. -/
@[req "REQ-33501-6.14.2.1-004" "REQ-33501-6.14.2.1-006" "REQ-33501-6.14.2.2-003"]
theorem udm_sets_ack_indication_and_stores_xmac (amfSupportsContainer hplmnWantsAck : Bool)
    (wanted : hplmnWantsAck = true) (listOrPacket : Option Octets)
    (ausfProtect : (ackIndication : Bool) → Option Octets → ProtectionResponse)
    (encode : SorDelivery → Octets) (expectedXmacIUe : Octets)
    (answered : (ausfProtect (ackIndication := hplmnWantsAck) listOrPacket).xmac =
      some expectedXmacIUe) :
    let (_, temporarilyStored) := udmDeliverSor amfSupportsContainer
      (ackRequested := hplmnWantsAck) listOrPacket ausfProtect encode
    temporarilyStored = some expectedXmacIUe := by
  subst wanted
  simp [udmDeliverSor, answered, udmStoreExpected]

/-- The AMF sends the container on unchanged, or builds it from the elements,
including the MAC and counter, and carries it to the UE. -/
def amfSorToUe (encode : SorDelivery → Octets) : SorDelivery → Octets
  | .container b => b
  | d => encode d

/-- From the individual elements of the UDM, the AMF constructs the SOR header with the ACK
Indication and the list or secured packet, with the MAC and the counter, and puts it in the
SoR transparent container that it sends to the UE. -/
@[req "REQ-33501-6.14.2.1-008"]
theorem amf_constructs_sor_container (constructHeader : SorDelivery → Octets)
    (ackRequested : Bool) (listOrPacket : Option Octets) (mac : Octets) (counter : Nat) :
    amfSorToUe constructHeader (.individual ackRequested listOrPacket mac counter) =
      constructHeader (.individual ackRequested listOrPacket mac counter) :=
  rfl

/-- What the AMF sends in the DL NAS Transport for what it received from the UDM: the ready
SoR transparent container, or one that it constructs from the ACK Indication, the Steering
List, the SoR-MAC-I_AUSF and CounterSoR. -/
@[req "REQ-33501-6.14.2.2-006"]
def amfDlNasSor
    (constructContainer : (ackIndication : Bool) → (steeringList : Option Octets) →
      (sorMacIAusf : Octets) → (counterSor : Nat) → Octets) :
    SorDelivery → DlNasTransport
  | .container received => { transparentContainer := received }
  | .individual ackIndication steeringList sorMacIAusf counterSor =>
    { transparentContainer :=
        constructContainer ackIndication steeringList sorMacIAusf counterSor }

/-- The Registration Accept message with the SoR transparent container. -/
structure RegistrationAcceptSor where
  sorTransparentContainer : Octets
  deriving DecidableEq, Repr

/-- At registration the AMF puts in the Registration Accept the container that it received
from the UDM, or the one that it constructs from the elements, MAC and counter included. -/
def amfSorRegistrationAccept (encode : SorDelivery → Octets) (d : SorDelivery) :
    RegistrationAcceptSor :=
  { sorTransparentContainer := amfSorToUe encode d }

/-- A transparent container received from the UDM is what the Registration Accept carries. -/
@[req "REQ-33501-6.14.2.1-007"]
theorem received_sor_container_sent (encode : SorDelivery → Octets) (received : Octets) :
    (amfSorRegistrationAccept encode (.container received)).sorTransparentContainer =
      received :=
  rfl

/-- The Registration Accept that the VPLMN AMF builds from the individual elements: the SOR
transparent container of TS 24.501 clause 9.11.3.51 with the SoR-MAC-I AUSF and the CounterSoR
received from the UDM. -/
@[req "REQ-33501-6.14.2.1-009"]
def amfRegistrationAcceptFromSorElements (ackRequested : Bool) (sorMacIausf : Octets)
    (counterSor : Fin 65536) (body : FiveGLean.TS24501.IE.Mm2.SorBody) : RegistrationAcceptSor :=
  { sorTransparentContainer :=
      (FiveGLean.TS24501.IE.Mm2.SorContainer.steering ackRequested sorMacIausf counterSor
        body).encode }

/-- The UDM may leave Steering of Roaming out when the UE is configured not to
expect it and the list in the UE needs no change. -/
@[req "REQ-33501-6.14.2.1-001"]
def udmMayOmitSor (ueExpects listChanged : Bool) : Bool := !ueExpects && !listChanged

/-- After verifying the MAC and counter (`ueOnSor`), the UE answers over the
UL NAS Transport with MAC-I_UE in the transparent container. -/
def ueSorUplink (macOf ackOf : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage) :
    Option Octets := (ueOnSor macOf ackOf u m).2

/-- The NAS message with which the UE acknowledges, carrying the MAC-I_UE in the SOR or UPU
transparent container. -/
inductive UeAckMessage where
  | registrationComplete (containerMac : Octets)
  | ulNasTransport (containerMac : Octets)
  deriving DecidableEq, Repr

/-- At registration the verified and requested acknowledgement goes in the Registration
Complete. -/
def ueAckAtRegistration (macOf ackOf : Nat → Octets → Octets) (u : UeCounter)
    (m : HomeMessage) : Option UeAckMessage :=
  (ueOnSor macOf ackOf u m).2.map .registrationComplete

/-- When the UDM requested an acknowledgement and the UE verified the container, the UE
generates the SoR-MAC-I_UE (Annex A.18, `ackOf`) and sends it in the Registration
Complete. -/
@[req "REQ-33501-6.14.2.1-011" "REQ-33501-6.14.2.1-012"]
theorem ue_registration_complete_carries_mac_iue (macOf ackOf : Nat → Octets → Octets)
    (u u' : UeCounter) (m : HomeMessage) (ackRequested : m.ackRequested = true)
    (verified : u.accept m.counter (macOf m.counter m.payload == m.mac) = some u') :
    ueAckAtRegistration macOf ackOf u m =
      some (.registrationComplete (ackOf u'.stored m.payload)) := by
  simp [ueAckAtRegistration, ueOnSor, verified, ackRequested]

/-- After the registration the acknowledgement goes in a UL NAS Transport. -/
def ueAckOverNasTransport (macOf ackOf : Nat → Octets → Octets) (u : UeCounter)
    (m : HomeMessage) : Option UeAckMessage :=
  (ueOnSor macOf ackOf u m).2.map .ulNasTransport

/-- After the registration, when the UDM requested an acknowledgement and the UE verified the
steering information, the UE generates the SoR-MAC-I_UE (Annex A.18, `ackOf`) and sends it in
a UL NAS Transport. -/
@[req "REQ-33501-6.14.2.2-008" "REQ-33501-6.14.2.2-009"]
theorem ue_ul_nas_transport_carries_mac_iue (macOf ackOf : Nat → Octets → Octets)
    (u u' : UeCounter) (m : HomeMessage) (ackRequested : m.ackRequested = true)
    (verified : u.accept m.counter (macOf m.counter m.payload == m.mac) = some u') :
    ueAckOverNasTransport macOf ackOf u m =
      some (.ulNasTransport (ackOf u'.stored m.payload)) := by
  simp [ueAckOverNasTransport, ueOnSor, verified, ackRequested]

/-- The UL NAS Transport with which the UE acknowledges UE Parameters Update Data, with its
transparent container. -/
structure UpuUlNasTransport where
  container : UpuAcknowledgement
  deriving DecidableEq, Repr

/-- After the UE verified an update for which the UDM asked an acknowledgement, it sends a UL
NAS Transport with the UPU-MAC-I_UE of Annex A.20, computed from K_AUSF and the two octets of
Counter_UPU, in the transparent container. -/
def ueUpuUplink (supportsHeaderProtection : Bool) (kausf : Octets)
    (macOf : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage) :
    Option UpuUlNasTransport :=
  (ueOnUpu macOf (fun counter _ => FiveGLean.Crypto.Kdf.upuMacIUe kausf
      [UInt8.ofNat (counter / 256), UInt8.ofNat (counter % 256)]) u m).2.map
    fun mac => ⟨ueUpuAcknowledgement supportsHeaderProtection mac⟩

/-- When the UDM asked for an acknowledgement and the UE has verified the UPU-MAC-I_AUSF and
accepted the CounterUPU, the UE sends a UL NAS Transport whose transparent container holds the
UPU-MAC-I_UE of Annex A.20 over K_AUSF and that counter. -/
@[req "REQ-33501-6.15.2.1-018" "REQ-33501-6.15.2.1-019"]
theorem verified_update_is_acknowledged (supportsHeaderProtection : Bool) (kausf : Octets)
    (macOf : Nat → Octets → Octets) (u : UeCounter) (m : HomeMessage)
    (asked : m.ackRequested = true) (verified : macOf m.counter m.payload = m.mac)
    (fresh : u.stored < m.counter) (bound : m.counter ≤ 0xFFFF) :
    ∃ uplink, ueUpuUplink supportsHeaderProtection kausf macOf u m = some uplink ∧
      uplink.container.macIUe = FiveGLean.Crypto.Kdf.upuMacIUe kausf
        [UInt8.ofNat (m.counter / 256), UInt8.ofNat (m.counter % 256)] := by
  have accepted : u.accept m.counter (macOf m.counter m.payload == m.mac) =
      some ⟨m.counter⟩ := by
    simp [UeCounter.accept, verified, fresh, bound]
  refine ⟨⟨ueUpuAcknowledgement supportsHeaderProtection
    (FiveGLean.Crypto.Kdf.upuMacIUe kausf
      [UInt8.ofNat (m.counter / 256), UInt8.ofNat (m.counter % 256)])⟩, ?_, rfl⟩
  simp [ueUpuUplink, ueOnUpu, ueOnSor, accepted, asked]

/-- The UPU procedure uses the same two delivery forms. -/
def udmDeliverUpu (amfSupportsContainer ackRequested : Bool) (upuData : Option Octets)
    (protect : Bool → Option Octets → ProtectionResponse) (encode : SorDelivery → Octets) :
    SorDelivery × Option Octets :=
  udmDeliverSor amfSupportsContainer ackRequested upuData protect encode

/-- The UDM delivers a UPU transparent container if the AMF supports it, else the UE
Parameters Update Data, UPU-MAC-I_AUSF and CounterUPU as individual elements. -/
@[req "REQ-33501-6.15.2.1-009"]
theorem udm_delivers_upu_container_or_elements (amfSupportsContainer ackRequested : Bool)
    (upuData : Option Octets) (protect : Bool → Option Octets → ProtectionResponse)
    (encode : SorDelivery → Octets) :
    (udmDeliverUpu amfSupportsContainer ackRequested upuData protect encode).1 =
      if amfSupportsContainer then
        .container (encode (.individual ackRequested upuData
          (protect ackRequested upuData).mac (protect ackRequested upuData).counter))
      else .individual ackRequested upuData (protect ackRequested upuData).mac
        (protect ackRequested upuData).counter :=
  rfl

/-- The UDM includes the UPU Data in the Nausf_UPUProtection invocation and gets the
UPU-MAC-I_AUSF and CounterUPU, which it delivers. -/
@[req "REQ-33501-6.15.2.1-006"]
theorem udm_upu_gets_mac_and_counter_from_ausf (ackRequested : Bool) (upuData : Option Octets)
    (ausfProtectUpu : Bool → Option Octets → ProtectionResponse)
    (encode : SorDelivery → Octets) :
    (udmDeliverUpu (amfSupportsContainer := false) ackRequested upuData ausfProtectUpu
        encode).1 =
      .individual ackRequested upuData (ausfProtectUpu ackRequested upuData).mac
        (ausfProtectUpu ackRequested upuData).counter :=
  rfl

/-- When the UDM decided on an acknowledgement of UE Parameters Update Data, it sets the ACK
Indication towards the AUSF and so gets and stores UPU-XMAC-I_UE. -/
@[req "REQ-33501-6.15.2.1-008"]
theorem udm_requests_upu_xmac (supports : Bool) (data : Option Octets)
    (protect : Bool → Option Octets → ProtectionResponse) (encode : SorDelivery → Octets)
    (x : Octets) (h : (protect true data).xmac = some x) :
    (udmDeliverUpu supports true data protect encode).2 = some x :=
  udm_requests_and_stores_xmac supports data protect encode x h

end FiveGLean.TS33501
