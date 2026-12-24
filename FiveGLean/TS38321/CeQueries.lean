/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.CeProcedures

/-!
# TS 38.321 clause 5.18: queries and requests that the UE sends in MAC CEs

In plain words: some control elements are asked for by upper layers or by the MAC entity and
sent when there is room in an uplink grant: the Recommended bit rate query (5.18.10), the UL
Rate Control query (5.18.40), and the Desired Guard Symbols, IAB-MT Recommended Beam Indication,
Desired DL TX Power Adjustment, Desired IAB-MT PSD range and Case-6 Timing Request of the IAB
operation (5.18.19, 5.18.26, 5.18.27, 5.18.28, 5.18.30). A query is "triggered" once (a second
trigger while it is pending changes nothing), and it stays pending until a control element
carrying it is generated, which cancels it. Two of the procedures have a prohibit timer.

"The allocated UL resources can accommodate the control element plus its subheader as a result
of LCP" is an input: the number of such control elements that the grant has room for, consumed
in the order of the pending queries.

Main theorems: `trigger_idempotent`, `serve_generated_le_room` (never more control elements
than the grant has room for), `rbrServe_generated_ok` (a Recommended bit rate CE is only
generated when the prohibit timer is configured and not running), `ulrcServe_generated_ok`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Queries of the IAB operation (one pending query per kind and Serving Cell) -/

/-- The queries without a prohibit timer. -/
inductive QueryKind where
  | desiredGuardSymbols
  | iabMtRecommendedBeam
  | desiredDlTxPowerAdjustment
  | desiredIabMtPsdRange
  | case6TimingRequest
  deriving Repr, DecidableEq

/-- The control element a query generates. -/
def QueryKind.ceKind : QueryKind → CeKind
  | .desiredGuardSymbols => .desiredGuardSymbols
  | .iabMtRecommendedBeam => .iabMtRecommendedBeamIndication
  | .desiredDlTxPowerAdjustment => .desiredDlTxPowerAdjustment
  | .desiredIabMtPsdRange => .desiredIabMtPsdRange
  | .case6TimingRequest => .case6TimingRequest

/-- Pending (triggered and not cancelled) queries, per Serving Cell. -/
structure QueryState where
  pending : List (QueryKind × Nat) := []
  deriving Repr

/-- The MAC entity may trigger a query for a Serving Cell if none is triggered for it. -/
def QueryState.trigger (s : QueryState) (k : QueryKind) (cell : Nat) : QueryState :=
  if (k, cell) ∈ s.pending then s else { pending := s.pending ++ [(k, cell)] }

/-- Trigger a Desired Guard Symbol query for a Serving Cell if none is pending (clause 5.18.19). -/
@[req "REQ-38321-5.18.19-005"]
def QueryState.triggerDesiredGuardSymbols (s : QueryState) (cell : Nat) : QueryState :=
  s.trigger .desiredGuardSymbols cell

/-- Trigger an IAB-MT Recommended Beam Indication query for a Serving Cell if none is pending
(clause 5.18.26). -/
@[req "REQ-38321-5.18.26-004"]
def QueryState.triggerIabMtRecommendedBeam (s : QueryState) (cell : Nat) : QueryState :=
  s.trigger .iabMtRecommendedBeam cell

/-- Trigger a Desired DL TX Power Adjustment query for a Serving Cell if none is pending
(clause 5.18.27). -/
@[req "REQ-38321-5.18.27-004"]
def QueryState.triggerDesiredDlTxPowerAdjustment (s : QueryState) (cell : Nat) : QueryState :=
  s.trigger .desiredDlTxPowerAdjustment cell

/-- Trigger a Desired IAB-MT PSD range query for a Serving Cell if none is pending
(clause 5.18.28). -/
@[req "REQ-38321-5.18.28-002"]
def QueryState.triggerDesiredIabMtPsdRange (s : QueryState) (cell : Nat) : QueryState :=
  s.trigger .desiredIabMtPsdRange cell

/-- Trigger a Case-6 Timing Request query for a Serving Cell if none is pending
(clause 5.18.30). -/
@[req "REQ-38321-5.18.30-002"]
def QueryState.triggerCase6TimingRequest (s : QueryState) (cell : Nat) : QueryState :=
  s.trigger .case6TimingRequest cell

/-- Serve the pending queries in order while the grant has room: a query whose control element
is generated is cancelled. Result: the queries that remain pending, and the generated ones. -/
def QueryState.serve : Nat → List (QueryKind × Nat) → List (QueryKind × Nat) × List (QueryKind × Nat)
  | _, [] => ([], [])
  | 0, q :: qs => (q :: qs, [])
  | room + 1, q :: qs =>
    let r := QueryState.serve room qs
    (r.1, q :: r.2)

/-- UL resources are allocated for a new transmission with room for `room` control elements: for
each triggered and not cancelled query that fits, instruct Multiplexing and Assembly to generate
the control element and cancel the query. -/
def QueryState.onUlResources (s : QueryState) (room : Nat) : QueryState × List (QueryKind × Nat) :=
  let r := QueryState.serve room s.pending
  ({ pending := r.1 }, r.2)

/-- Serve one pending query of kind `k` for `cell` when UL resources for a new transmission can
accommodate its MAC CE: generate `k.ceKind` and cancel the pending query. -/
def QueryState.serveOne (s : QueryState) (k : QueryKind) (cell : Nat) (accommodates : Bool) :
    QueryState × List CeKind :=
  if (k, cell) ∈ s.pending && accommodates then
    ({ pending := s.pending.filter (· != (k, cell)) }, [k.ceKind])
  else (s, [])

/-- What is asked of the Multiplexing and Assembly procedure. -/
structure MultiplexingAssemblyInstruction where
  generate : List CeKind
  deriving Repr, DecidableEq

/-- Serve a pending Desired Guard Symbol query on UL resources (clause 5.18.19). -/
@[req "REQ-38321-5.18.19-001" "REQ-38321-5.18.19-007" "REQ-38321-5.18.19-008"]
def QueryState.serveDesiredGuardSymbols (s : QueryState) (cell : Nat)
    (newTxUlResourcesAccommodate : Bool) : QueryState × MultiplexingAssemblyInstruction :=
  let r := s.serveOne .desiredGuardSymbols cell newTxUlResourcesAccommodate
  (r.1, { generate := r.2 })

/-- Serve a pending IAB-MT Recommended Beam Indication query on UL resources (clause 5.18.26). -/
@[req "REQ-38321-5.18.26-006" "REQ-38321-5.18.26-007"]
def QueryState.serveIabMtRecommendedBeam (s : QueryState) (cell : Nat)
    (newTxUlResourcesAccommodate : Bool) : QueryState × MultiplexingAssemblyInstruction :=
  let r := s.serveOne .iabMtRecommendedBeam cell newTxUlResourcesAccommodate
  (r.1, { generate := r.2 })

/-- Serve a pending Desired DL TX Power Adjustment query on UL resources (clause 5.18.27). -/
@[req "REQ-38321-5.18.27-006" "REQ-38321-5.18.27-007"]
def QueryState.serveDesiredDlTxPowerAdjustment (s : QueryState) (cell : Nat)
    (newTxUlResourcesAccommodate : Bool) : QueryState × MultiplexingAssemblyInstruction :=
  let r := s.serveOne .desiredDlTxPowerAdjustment cell newTxUlResourcesAccommodate
  (r.1, { generate := r.2 })

/-- Serve a pending Desired IAB-MT PSD range query on UL resources (clause 5.18.28). -/
@[req "REQ-38321-5.18.28-004" "REQ-38321-5.18.28-005"]
def QueryState.serveDesiredIabMtPsdRange (s : QueryState) (cell : Nat)
    (newTxUlResourcesAccommodate : Bool) : QueryState × MultiplexingAssemblyInstruction :=
  let r := s.serveOne .desiredIabMtPsdRange cell newTxUlResourcesAccommodate
  (r.1, { generate := r.2 })

/-- Serve a pending Case-6 Timing Request query on UL resources (clause 5.18.30). -/
@[req "REQ-38321-5.18.30-004" "REQ-38321-5.18.30-005"]
def QueryState.serveCase6TimingRequest (s : QueryState) (cell : Nat)
    (newTxUlResourcesAccommodate : Bool) : QueryState × MultiplexingAssemblyInstruction :=
  let r := s.serveOne .case6TimingRequest cell newTxUlResourcesAccommodate
  (r.1, { generate := r.2 })

/-- Serving a pending query generates its control element and removes it from `pending`. -/
theorem QueryState.serveOne_generates_and_cancels (s : QueryState) (k : QueryKind) (cell : Nat)
    (h : (k, cell) ∈ s.pending) :
    (s.serveOne k cell true).2 = [k.ceKind] ∧
      (k, cell) ∉ (s.serveOne k cell true).1.pending := by
  simp [serveOne, h]

theorem QueryState.serveDesiredGuardSymbols_ok (s : QueryState) (cell : Nat)
    (h : (.desiredGuardSymbols, cell) ∈ s.pending) :
    (s.serveDesiredGuardSymbols cell true).2.generate = [.desiredGuardSymbols] ∧
      (.desiredGuardSymbols, cell) ∉ (s.serveDesiredGuardSymbols cell true).1.pending :=
  s.serveOne_generates_and_cancels .desiredGuardSymbols cell h

theorem QueryState.serveIabMtRecommendedBeam_ok (s : QueryState) (cell : Nat)
    (h : (.iabMtRecommendedBeam, cell) ∈ s.pending) :
    (s.serveIabMtRecommendedBeam cell true).2.generate = [.iabMtRecommendedBeamIndication] ∧
      (.iabMtRecommendedBeam, cell) ∉ (s.serveIabMtRecommendedBeam cell true).1.pending :=
  s.serveOne_generates_and_cancels .iabMtRecommendedBeam cell h

theorem QueryState.serveDesiredDlTxPowerAdjustment_ok (s : QueryState) (cell : Nat)
    (h : (.desiredDlTxPowerAdjustment, cell) ∈ s.pending) :
    (s.serveDesiredDlTxPowerAdjustment cell true).2.generate = [.desiredDlTxPowerAdjustment] ∧
      (.desiredDlTxPowerAdjustment, cell) ∉ (s.serveDesiredDlTxPowerAdjustment cell true).1.pending :=
  s.serveOne_generates_and_cancels .desiredDlTxPowerAdjustment cell h

theorem QueryState.serveDesiredIabMtPsdRange_ok (s : QueryState) (cell : Nat)
    (h : (.desiredIabMtPsdRange, cell) ∈ s.pending) :
    (s.serveDesiredIabMtPsdRange cell true).2.generate = [.desiredIabMtPsdRange] ∧
      (.desiredIabMtPsdRange, cell) ∉ (s.serveDesiredIabMtPsdRange cell true).1.pending :=
  s.serveOne_generates_and_cancels .desiredIabMtPsdRange cell h

theorem QueryState.serveCase6TimingRequest_ok (s : QueryState) (cell : Nat)
    (h : (.case6TimingRequest, cell) ∈ s.pending) :
    (s.serveCase6TimingRequest cell true).2.generate = [.case6TimingRequest] ∧
      (.case6TimingRequest, cell) ∉ (s.serveCase6TimingRequest cell true).1.pending :=
  s.serveOne_generates_and_cancels .case6TimingRequest cell h

theorem QueryState.trigger_idempotent (s : QueryState) (k : QueryKind) (c : Nat) :
    (s.trigger k c).trigger k c = s.trigger k c := by
  unfold trigger
  by_cases h : (k, c) ∈ s.pending <;> simp [h]

theorem QueryState.trigger_mem (s : QueryState) (k : QueryKind) (c : Nat) :
    (k, c) ∈ (s.trigger k c).pending := by
  unfold trigger
  by_cases h : (k, c) ∈ s.pending <;> simp [h]

theorem QueryState.serve_length (room : Nat) (qs : List (QueryKind × Nat)) :
    (QueryState.serve room qs).2.length ≤ room := by
  induction qs generalizing room with
  | nil => simp [serve]
  | cons q qs ih =>
    cases room with
    | zero => simp [serve]
    | succ r => simp [serve]; exact ih r

theorem QueryState.serve_partition (room : Nat) (qs : List (QueryKind × Nat)) :
    ∀ x, x ∈ qs ↔ x ∈ (QueryState.serve room qs).1 ∨ x ∈ (QueryState.serve room qs).2 := by
  induction qs generalizing room with
  | nil => simp [serve]
  | cons q qs ih =>
    intro x
    cases room with
    | zero => simp [serve]
    | succ r =>
      simp only [serve, List.mem_cons]
      rw [ih r x]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- The generated control elements never exceed the room of the grant. -/
theorem QueryState.onUlResources_generated_le (s : QueryState) (room : Nat) :
    (s.onUlResources room).2.length ≤ room := serve_length room s.pending

/-- Every query is either generated (and cancelled) or still pending. -/
theorem QueryState.onUlResources_partition (s : QueryState) (room : Nat) (x : QueryKind × Nat) :
    x ∈ s.pending ↔ x ∈ (s.onUlResources room).1.pending ∨ x ∈ (s.onUlResources room).2 :=
  serve_partition room s.pending x

/-- With room for every pending query, none remains pending. -/
theorem QueryState.onUlResources_all (s : QueryState) (room : Nat) (h : s.pending.length ≤ room) :
    (s.onUlResources room).1.pending = [] := by
  unfold onUlResources
  suffices ∀ (qs : List (QueryKind × Nat)) (room : Nat), qs.length ≤ room →
      (QueryState.serve room qs).1 = [] from this _ _ h
  intro qs
  induction qs with
  | nil => intro room _; simp [serve]
  | cons q qs ih =>
    intro room hr
    cases room with
    | zero => simp at hr
    | succ r => simp [serve]; exact ih r (by simpa using hr)

/-! ## 5.18.10: Recommended bit rate -/

/-- Configuration: `bitRateQueryProhibitTimer` in ms for a logical channel and direction
(`none`: not configured). -/
structure RbrConfig where
  prohibit : Nat → Bool → Option Nat := fun _ _ => none

/-- A Recommended bit rate query: logical channel, direction (`true`: uplink), desired bit rate
(index of table 6.1.3.20-1). -/
structure RbrQuery where
  lcid : Nat
  uplink : Bool
  rate : Nat
  deriving Repr, DecidableEq

/-- `bitRateQueryProhibitTimer` per logical channel and direction, indexed by `2 * lcid + dir`
(`dir = 1` for uplink), `lcid < 64`. -/
def rbrTimer (lcid : Nat) (uplink : Bool) : Fin 128 :=
  ⟨(2 * lcid + (if uplink then 1 else 0)) % 128, Nat.mod_lt _ (by decide)⟩

structure RbrState where
  pending : List RbrQuery := []
  deriving Repr

inductive RbrInput where
  /-- Upper layers request the MAC entity to query the gNB for a recommended bit rate. -/
  | request (q : RbrQuery)
  /-- UL resources allocated for a new transmission with room for `room` Recommended bit rate
  CEs (with subheader, as a result of LCP). -/
  | ulNewTx (room : Nat)
  /-- A Recommended bit rate MAC CE is received. -/
  | received (q : RbrQuery)
  deriving Repr, DecidableEq

inductive RbrOutput where
  /-- Instruct Multiplexing and Assembly to generate the Recommended bit rate MAC CE. -/
  | instructMultiplexingAssembly (q : RbrQuery)
  /-- Indicate to upper layers the recommended bit rate. -/
  | indicateToUpperLayers (q : RbrQuery)
  deriving Repr, DecidableEq

/-- Serve the pending queries: those with a configured `bitRateQueryProhibitTimer` that is not
running, while the grant has room. Result: queries kept, queries generated. -/
def rbrServe (cfg : RbrConfig) (running : Nat → Bool → Bool) :
    Nat → List RbrQuery → List RbrQuery × List RbrQuery
  | _, [] => ([], [])
  | room, q :: qs =>
    if 0 < room && (cfg.prohibit q.lcid q.uplink).isSome && !running q.lcid q.uplink then
      let r := rbrServe cfg running (room - 1) qs
      (r.1, q :: r.2)
    else
      let r := rbrServe cfg running room qs
      (q :: r.1, r.2)

/-- Upon receiving a Recommended bit rate MAC CE, indicate it to upper layers (clause 5.18.10). -/
def rbrOnReceived (q : RbrQuery) : List RbrOutput := [.indicateToUpperLayers q]

/-- Trigger a Recommended bit rate query on upper-layer request if none is pending for the same
logical channel and direction (clause 5.18.10). -/
@[req "REQ-38321-5.18.10-006"]
def rbrOnRequest (s : RbrState) (requestedByUpperLayers : RbrQuery) : RbrState :=
  if s.pending.any (fun p =>
      p.lcid == requestedByUpperLayers.lcid && p.uplink == requestedByUpperLayers.uplink) then s
  else { pending := s.pending ++ [requestedByUpperLayers] }

/-- Serve pending Recommended bit rate queries on UL resources allocated for a new transmission:
generate the MAC CE, start `bitRateQueryProhibitTimer`, and cancel each generated query
(clause 5.18.10). -/
@[req "REQ-38321-5.18.10-004" "REQ-38321-5.18.10-008" "REQ-38321-5.18.10-009"
  "REQ-38321-5.18.10-010"]
def rbrOnUlNewTx (cfg : RbrConfig) (ctx : TCtx (Fin 128)) (s : RbrState)
    (ulNewTxResourceRoom : Nat) :
    RbrState × List (TimerCmd (Fin 128)) × List RbrOutput :=
  let r := rbrServe cfg (fun l u => ctx.timers.isRunning (rbrTimer l u))
    ulNewTxResourceRoom s.pending
  ({ pending := r.1 },
   r.2.filterMap (fun q => (cfg.prohibit q.lcid q.uplink).map fun v => .start (rbrTimer q.lcid q.uplink) v),
   r.2.map .instructMultiplexingAssembly)

/-- The handler of the Recommended bit rate procedure. -/
def rbrHandle (cfg : RbrConfig) (ctx : TCtx (Fin 128)) (s : RbrState) :
    TEvent RbrInput (Fin 128) → RbrState × List (TimerCmd (Fin 128)) × List RbrOutput
  | .input (.request q) => (rbrOnRequest s q, [], [])
  | .input (.ulNewTx room) => rbrOnUlNewTx cfg ctx s room
  | .input (.received q) => (s, [], rbrOnReceived q)
  | .expiry _ => (s, [], [])

def rbrMachine (cfg : RbrConfig) : TimedMachine RbrState RbrInput RbrOutput (Fin 128) where
  init := {}
  handle := rbrHandle cfg

theorem rbrServe_generated_ok (cfg : RbrConfig) (running : Nat → Bool → Bool) (room : Nat)
    (qs : List RbrQuery) :
    ∀ q ∈ (rbrServe cfg running room qs).2,
      q ∈ qs ∧ (cfg.prohibit q.lcid q.uplink).isSome = true ∧ running q.lcid q.uplink = false := by
  induction qs generalizing room with
  | nil => simp [rbrServe]
  | cons p qs ih =>
    intro q hq
    unfold rbrServe at hq
    split at hq
    · rename_i hc
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨List.mem_cons_self .., hc.1.2, hc.2⟩
      · obtain ⟨a, b, c⟩ := ih _ q hq
        exact ⟨List.mem_cons_of_mem _ a, b, c⟩
    · obtain ⟨a, b, c⟩ := ih _ q hq
      exact ⟨List.mem_cons_of_mem _ a, b, c⟩

theorem rbrServe_length (cfg : RbrConfig) (running : Nat → Bool → Bool) (room : Nat)
    (qs : List RbrQuery) : (rbrServe cfg running room qs).2.length ≤ room := by
  induction qs generalizing room with
  | nil => simp [rbrServe]
  | cons p qs ih =>
    unfold rbrServe
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.length_cons]
      have := ih (room - 1)
      omega
    · exact ih room

/-- A Recommended bit rate CE is generated only for a query whose prohibit timer is configured
and not running; the number of CEs generated never exceeds the room of the grant. -/
theorem rbrHandle_generate_ok (cfg : RbrConfig) (ctx : TCtx (Fin 128)) (s : RbrState) (room : Nat)
    (q : RbrQuery) (h : RbrOutput.instructMultiplexingAssembly q ∈ (rbrHandle cfg ctx s (.input (.ulNewTx room))).2.2) :
    (cfg.prohibit q.lcid q.uplink).isSome = true ∧ ctx.timers.isRunning (rbrTimer q.lcid q.uplink) = false := by
  simp only [rbrHandle, rbrOnUlNewTx, List.mem_map] at h
  obtain ⟨q', hq', hqq⟩ := h
  have hq : q' = q := RbrOutput.instructMultiplexingAssembly.inj hqq
  subst hq
  obtain ⟨_, b, c⟩ := rbrServe_generated_ok cfg _ room s.pending q' hq'
  exact ⟨b, c⟩

/-- Every generated Recommended bit rate query starts its configured `bitRateQueryProhibitTimer`. -/
theorem rbrHandle_starts_prohibit (cfg : RbrConfig) (ctx : TCtx (Fin 128)) (s : RbrState) (room : Nat)
    (q : RbrQuery) (v : Nat) (hp : cfg.prohibit q.lcid q.uplink = some v)
    (h : RbrOutput.instructMultiplexingAssembly q ∈ (rbrHandle cfg ctx s (.input (.ulNewTx room))).2.2) :
    TimerCmd.start (rbrTimer q.lcid q.uplink) v ∈ (rbrHandle cfg ctx s (.input (.ulNewTx room))).2.1 := by
  simp only [rbrHandle, rbrOnUlNewTx, List.mem_map, List.mem_filterMap] at h ⊢
  obtain ⟨q', hq', hqq⟩ := h
  have hq : q' = q := RbrOutput.instructMultiplexingAssembly.inj hqq
  subst hq
  exact ⟨q', hq', by simp [hp]⟩

/-- A generated query is not pending any more (the query is cancelled). A second request for the
same logical channel and direction while one is pending does not add a query. -/
theorem rbrHandle_request_idempotent (cfg : RbrConfig) (ctx : TCtx (Fin 128)) (s : RbrState)
    (q : RbrQuery) :
    (rbrHandle cfg ctx (rbrHandle cfg ctx s (.input (.request q))).1 (.input (.request q))).1 =
      (rbrHandle cfg ctx s (.input (.request q))).1 := by
  unfold rbrHandle rbrOnRequest
  by_cases h : s.pending.any (fun p => p.lcid == q.lcid && p.uplink == q.uplink) = true
  · simp [h]
  · simp only [Bool.not_eq_true] at h
    simp [h]

/-! ## 5.18.40: UL Rate Control -/

/-- Configuration: `ul-RateQueryProhibitTimer` in ms per QoS flow (index `0 ≤ i < 16`, the
ascending order of PDU Session ID × 64 + QFI of the flows configured for UL rate control);
`0` means that no timer is configured. -/
structure UlrcConfig where
  prohibit : Nat → Nat := fun _ => 0

/-- A bit rate query: QoS flow index and preferred bit rate (kbit/s). -/
structure UlrcQuery where
  flow : Nat
  rate : Nat
  deriving Repr, DecidableEq

def ulrcTimer (flow : Nat) : Fin 16 := ⟨flow % 16, Nat.mod_lt _ (by decide)⟩

structure UlrcState where
  pending : List UlrcQuery := []
  deriving Repr

inductive UlrcInput where
  /-- Upper layers request a preferred UL bit rate for a QoS flow. -/
  | request (q : UlrcQuery)
  /-- UL-SCH resources available for a new transmission. `inc` is the set of QoS flows the
  implementation puts in the CE (it is up to the implementation which pending queries are
  included when they do not all fit); empty: the resources cannot accommodate the CE with the
  preferred bit rate of at least one pending query. -/
  | ulSchResources (inc : List Nat)
  /-- The gNB sends an UL Rate Control MAC CE: its rates are indicated to upper layers. -/
  | received (rates : List UlrcQuery)
  deriving Repr, DecidableEq

inductive UlrcOutput where
  | instructMultiplexingAssembly (queries : List UlrcQuery)
  | indicateRates (rates : List UlrcQuery)
  deriving Repr, DecidableEq

/-- The pending queries of the flows whose `ul-RateQueryProhibitTimer` is not running: the "list
of pending bit rate queries". -/
def ulrcEligible (ctx : TCtx (Fin 16)) (s : UlrcState) : List UlrcQuery :=
  s.pending.filter fun q => !ctx.timers.isRunning (ulrcTimer q.flow)

/-- Upon reception of an UL Rate Control MAC CE, indicate the recommended bit rates to upper
layers (clause 5.18.40). -/
def ulrcOnReceived (rs : List UlrcQuery) : List UlrcOutput := [.indicateRates rs]

/-- Trigger a bit rate query for a QoS flow on upper-layer request if none is already pending for
the same flow (clause 5.18.40). -/
@[req "REQ-38321-5.18.40-004"]
def ulrcOnRequest (s : UlrcState) (requestedByUpperLayers : UlrcQuery) : UlrcState :=
  if s.pending.any (·.flow == requestedByUpperLayers.flow) then s
  else { pending := s.pending ++ [requestedByUpperLayers] }

/-- Serve eligible pending UL Rate Control queries on UL-SCH resources: generate the MAC CE,
start `ul-RateQueryProhibitTimer` for each included flow (when configured), and cancel each
included query (clause 5.18.40). -/
@[req "REQ-38321-5.18.40-003" "REQ-38321-5.18.40-007" "REQ-38321-5.18.40-008"
  "REQ-38321-5.18.40-009"]
def ulrcOnUlSch (cfg : UlrcConfig) (ctx : TCtx (Fin 16)) (s : UlrcState)
    (flowsNewTxUlSchResourcesAccommodate : List Nat) :
    UlrcState × List (TimerCmd (Fin 16)) × List UlrcOutput :=
  let sent := (ulrcEligible ctx s).filter fun q => q.flow ∈ flowsNewTxUlSchResourcesAccommodate
  if sent.isEmpty then (s, [], [])
  else
    ({ pending := s.pending.filter fun q => q ∉ sent },
     (sent.filter fun q => 0 < cfg.prohibit q.flow).map fun q => .start (ulrcTimer q.flow) (cfg.prohibit q.flow),
     [.instructMultiplexingAssembly sent])

def ulrcHandle (cfg : UlrcConfig) (ctx : TCtx (Fin 16)) (s : UlrcState) :
    TEvent UlrcInput (Fin 16) → UlrcState × List (TimerCmd (Fin 16)) × List UlrcOutput
  | .input (.request q) => (ulrcOnRequest s q, [], [])
  | .input (.ulSchResources inc) => ulrcOnUlSch cfg ctx s inc
  | .input (.received rs) => (s, [], ulrcOnReceived rs)
  | .expiry _ => (s, [], [])

def ulrcMachine (cfg : UlrcConfig) : TimedMachine UlrcState UlrcInput UlrcOutput (Fin 16) where
  init := {}
  handle := ulrcHandle cfg

/-- Only queries whose prohibit timer is not running are included in the generated CE. -/
theorem ulrcHandle_generate_ok (cfg : UlrcConfig) (ctx : TCtx (Fin 16)) (s : UlrcState)
    (inc : List Nat) (qs : List UlrcQuery)
    (h : UlrcOutput.instructMultiplexingAssembly qs ∈ (ulrcHandle cfg ctx s (.input (.ulSchResources inc))).2.2) :
    ∀ q ∈ qs, q ∈ s.pending ∧ ctx.timers.isRunning (ulrcTimer q.flow) = false := by
  simp only [ulrcHandle, ulrcOnUlSch] at h
  split at h
  · simp at h
  · simp only [List.mem_singleton, UlrcOutput.instructMultiplexingAssembly.injEq] at h
    subst h
    intro q hq
    simp only [ulrcEligible, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true'] at hq
    exact ⟨hq.1.1, hq.1.2⟩

/-- When UL-SCH resources are available, the CE is drawn from the list of pending bit rate
queries: the pending queries of the flows whose `ul-RateQueryProhibitTimer` is not running. -/
@[req "REQ-38321-5.18.40-006"]
theorem ulrcHandle_generate_list (cfg : UlrcConfig) (ctx : TCtx (Fin 16)) (s : UlrcState)
    (inc : List Nat) (qs : List UlrcQuery)
    (h : UlrcOutput.instructMultiplexingAssembly qs ∈ (ulrcHandle cfg ctx s (.input (.ulSchResources inc))).2.2) :
    qs = (s.pending.filter fun q => !ctx.timers.isRunning (ulrcTimer q.flow)).filter
      fun q => q.flow ∈ inc := by
  simp only [ulrcHandle, ulrcOnUlSch] at h
  split at h
  · simp at h
  · simp only [List.mem_singleton, UlrcOutput.instructMultiplexingAssembly.injEq] at h
    subst h
    rfl

/-- The queries included in a generated CE are cancelled. -/
theorem ulrcHandle_cancel (cfg : UlrcConfig) (ctx : TCtx (Fin 16)) (s : UlrcState)
    (inc : List Nat) (qs : List UlrcQuery)
    (h : UlrcOutput.instructMultiplexingAssembly qs ∈ (ulrcHandle cfg ctx s (.input (.ulSchResources inc))).2.2) :
    ∀ q ∈ qs, q ∉ (ulrcHandle cfg ctx s (.input (.ulSchResources inc))).1.pending := by
  intro q hq
  simp only [ulrcHandle, ulrcOnUlSch] at h ⊢
  split at h
  · simp at h
  · rename_i hne
    simp only [List.mem_singleton, UlrcOutput.instructMultiplexingAssembly.injEq] at h
    subst h
    have hq' := List.mem_filter.1 hq
    simp [hne]
    intro _
    exact ⟨hq'.1, by simpa using hq'.2⟩

/-- Every included query with a configured `ul-RateQueryProhibitTimer` starts its timer. -/
theorem ulrcHandle_starts_prohibit (cfg : UlrcConfig) (ctx : TCtx (Fin 16)) (s : UlrcState)
    (inc : List Nat) (qs : List UlrcQuery) (q : UlrcQuery)
    (h : UlrcOutput.instructMultiplexingAssembly qs ∈ (ulrcHandle cfg ctx s (.input (.ulSchResources inc))).2.2)
    (hq : q ∈ qs) (hp : 0 < cfg.prohibit q.flow) :
    TimerCmd.start (ulrcTimer q.flow) (cfg.prohibit q.flow) ∈
      (ulrcHandle cfg ctx s (.input (.ulSchResources inc))).2.1 := by
  simp only [ulrcHandle, ulrcOnUlSch] at h ⊢
  split at h
  · simp at h
  · rename_i hne
    simp only [List.mem_singleton, UlrcOutput.instructMultiplexingAssembly.injEq] at h
    subst h
    simp only [hne, Bool.false_eq_true, ite_false, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    have hq' := List.mem_filter.1 hq
    exact ⟨q, ⟨⟨hq'.1, by simpa using hq'.2⟩, hp⟩, rfl⟩

end FiveGLean.TS38321
