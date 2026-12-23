/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Transport

/-!
# TS 38.305 clauses 6.2, 7.1, 7.2 and 7.11: the LPP, NRPPa and SLPP transactions

One transaction machine for the three protocols (parallel transactions, responses, additional
responses, unsolicited messages, abort), the request and response rule for location
information and assistance data, and the positioning of an NB-IoT UE that measures only in
RRC_IDLE.

Main properties: `finish_keeps_others` (ending a transaction leaves the others outstanding),
`response_only_pending` (a response is accepted only for an outstanding transaction),
`serve_partition` (every requested item is provided or assumed unsupported) and
`idle_measures_in_idle`.
-/

namespace FiveGLean.TS38305.Transactions

open FiveGLean.Spec

/-! ## Procedures and endpoints -/

/-- The single operation a procedure performs. -/
inductive Operation where
  | capabilities
  | assistanceData
  | locationInformation
  | errorHandling
  | abort
  deriving DecidableEq, Repr

/-- The protocols that carry transactions. -/
inductive Protocol where
  | lpp
  | nrppa
  | slpp
  deriving DecidableEq, Repr

/-- The two ends of a transaction: a target (UE, SET, access node, or SL endpoint) and a
server (LMF, SLP, or SL endpoint). -/
inductive End where
  | target
  | server
  deriving DecidableEq, Repr

/-- Who may initiate: either side for LPP and SLPP; only the server for NRPPa. -/
@[req "REQ-38305-7.1.1-002"]
def mayInitiate : Protocol → End → Bool
  | .nrppa, e => e = .server
  | _, _ => true

/-- An NRPPa transaction is never initiated by the access node. -/
theorem nrppa_server_only (e : End) (h : mayInitiate .nrppa e = true) : e = .server := by
  simpa [mayInitiate] using h

/-- Whether a NRPPa procedure concerns one UE or the node and its TRPs. -/
inductive Association where
  | ueAssociated
  | nonUeAssociated
  deriving DecidableEq, Repr

/-! ## The transaction table -/

/-- An outstanding transaction. -/
structure Txn where
  id : Nat
  operation : Operation
  initiator : End
  /-- The objective: each procedure has a single one. -/
  periodic : Bool := false
  deriving DecidableEq, Repr

/-- The outstanding transactions between two endpoints. A transaction is identified by its
initiator and number. -/
structure Table where
  pending : List Txn := []
  deriving Repr

/-- Whether a transaction is outstanding. -/
def Table.isPending (t : Table) (initiator : End) (id : Nat) : Bool :=
  t.pending.any (fun x => x.initiator == initiator && x.id == id)

/-- Start a transaction: allowed by the protocol and not reusing an outstanding identifier.
No order between procedures is required: whatever was done before, a new one may start. -/
@[req "REQ-38305-7.1.1-001" "REQ-38305-7.1.2.4-001" "REQ-38305-7.1.2.5-001"]
def Table.start (t : Table) (p : Protocol) (x : Txn) : Option Table :=
  if mayInitiate p x.initiator && !t.isPending x.initiator x.id then
    some { pending := x :: t.pending }
  else none

/-- NRPPa between the same LMF and node also supports parallel transactions. -/
@[req "REQ-38305-7.2.1-001"]
theorem parallel_start (t t' : Table) (p : Protocol) (x y : Txn)
    (h : t.start p x = some t') (hy : t.isPending y.initiator y.id = true) :
    t'.isPending y.initiator y.id = true := by
  simp only [Table.start] at h
  split at h
  · cases h
    simp only [Table.isPending, List.any_cons, Bool.or_eq_true] at hy ⊢
    exact Or.inr hy
  · simp at h

/-- End a transaction. -/
def Table.finish (t : Table) (initiator : End) (id : Nat) : Table :=
  { pending := t.pending.filter (fun x => !(x.initiator == initiator && x.id == id)) }

/-- Ending one transaction leaves every other one outstanding. -/
theorem finish_keeps_others (t : Table) (i j : End) (a b : Nat) (h : (i, a) ≠ (j, b))
    (hb : t.isPending j b = true) : (t.finish i a).isPending j b = true := by
  simp only [Table.isPending, Table.finish, List.any_eq_true, List.mem_filter] at hb ⊢
  obtain ⟨x, hx, hm⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  refine ⟨x, ⟨hx, ?_⟩, by simp [hm]⟩
  by_cases h1 : x.initiator = i
  · by_cases h2 : x.id = a
    · exact absurd (by rw [← h1, ← h2, hm.1, hm.2]) h
    · simp [h2]
  · simp [h1]

/-- What a protocol message does in the table. -/
inductive Message where
  /-- A response, possibly with more to come. -/
  | response (initiator : End) (id : Nat) (more : Bool)
  /-- An additional response after the first (periodic or on change). -/
  | additional (initiator : End) (id : Nat) (last : Bool)
  /-- A message that needs no request. -/
  | unsolicited (operation : Operation)
  | abort (initiator : End) (id : Nat)
  deriving DecidableEq, Repr

/-- Receive a message: a response or an additional response needs an outstanding transaction;
a transaction ends with its last response or an abort; an unsolicited message changes
nothing. -/
def Table.receive (t : Table) : Message → Option Table
  | .response i n more =>
    if t.isPending i n then some (if more then t else t.finish i n) else none
  | .additional i n last =>
    if t.isPending i n then some (if last then t.finish i n else t) else none
  | .unsolicited _ => some t
  | .abort i n => if t.isPending i n then some (t.finish i n) else none

/-- A response is accepted only for an outstanding transaction. -/
theorem response_only_pending (t t' : Table) (i : End) (n : Nat) (m : Bool)
    (h : t.receive (.response i n m) = some t') : t.isPending i n = true := by
  simp only [Table.receive] at h
  split at h
  · assumption
  · simp at h

/-- A request and response pair or one or more unsolicited messages: both are accepted, the
latter without a transaction. -/
@[req "REQ-38305-6.2.1-003" "REQ-38305-6.2.5-002"]
theorem unsolicited_accepted (t : Table) (o : Operation) :
    t.receive (.unsolicited o) = some t := rfl

/-- Several LPP or SLPP procedures may be in progress at the same time. -/
@[req "REQ-38305-6.2.1-002" "REQ-38305-6.2.5-001"]
theorem two_in_progress (p : Protocol) (o1 o2 : Operation) :
    ∃ t t' : Table, ({} : Table).start p ⟨0, o1, .server, false⟩ = some t ∧
      t.start p ⟨1, o2, .server, false⟩ = some t' ∧ t'.pending.length = 2 := by
  refine ⟨⟨[⟨0, o1, .server, false⟩]⟩,
    ⟨[⟨1, o2, .server, false⟩, ⟨0, o1, .server, false⟩]⟩, ?_, ?_, rfl⟩
  · cases p <;> rfl
  · cases p <;> rfl

/-- LPP runs over the control plane or the user plane of the 5GS. -/
@[req "REQ-38305-6.2.1-001"]
inductive LppTransport where
  | controlPlane
  | userPlane
  deriving DecidableEq, Repr

/-- The radio protocol that carries LPP (and SLPP): RRC of NR or LTE, which also carries the
existing measurement reports that positioning may use. -/
@[req "REQ-38305-6.2.2-001" "REQ-38305-6.2.3-001"]
inductive RrcTransport where
  | nr (measurementReports : List String)
  | lte (measurementReports : List String)
  deriving DecidableEq, Repr

/-- A UE may take part in several SLPP sessions at once, each with its own identifier. -/
@[req "REQ-38305-6.2.5-003"]
def openSession (sessions : List Nat) (id : Nat) : List Nat :=
  if id ∈ sessions then sessions else id :: sessions

/-- Opening a session keeps the others. -/
theorem openSession_keeps (l : List Nat) (a b : Nat) (h : b ∈ l) : b ∈ openSession l a := by
  unfold openSession
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

/-! ## Request and response content (7.2.2.1, 7.11.2) -/

/-- The information asked for: a list of items, possibly about one UE. -/
@[req "REQ-38305-7.2.2.1-001"]
structure InfoRequest (α : Type) where
  items : List α
  ueId : Option Nat := none
  /-- The request asks for additional messages too. -/
  additionalAllowed : Bool := false

/-- What a server provides: the requested items it has. -/
def serve {α : Type} [BEq α] (available : List α) (req : InfoRequest α) : List α :=
  req.items.filter (fun i => available.contains i)

/-- The transferred information matches the requested one: nothing else is sent in the first
response. -/
@[req "REQ-38305-7.2.2.1-002" "REQ-38305-7.11.2.3-002" "REQ-38305-7.11.2.2-004"]
theorem serve_matches_request {α : Type} [BEq α] [LawfulBEq α] (a : List α) (r : InfoRequest α)
    (x : α) (h : x ∈ serve a r) : x ∈ r.items ∧ x ∈ a := by
  simp only [serve, List.mem_filter, List.contains_iff_mem] at h
  exact h

/-- Additional information goes in additional messages, only if the request allowed it. -/
@[req "REQ-38305-7.2.2.1-003" "REQ-38305-7.11.2.3-003" "REQ-38305-7.11.2.2-005"]
def additionalMessages {α : Type} (req : InfoRequest α) (extra : List (List α)) :
    List (List α) :=
  if req.additionalAllowed then extra else []

/-- What the requester must treat as not supported or currently unavailable: the requested
items that the answer does not contain. -/
def assumedUnsupported {α : Type} [BEq α] (req : InfoRequest α) (answer : List α) : List α :=
  req.items.filter (fun i => !answer.contains i)

/-- Every requested item is either provided or assumed unsupported, never both. -/
theorem serve_partition {α : Type} [BEq α] [LawfulBEq α] (a : List α) (r : InfoRequest α)
    (x : α) (h : x ∈ r.items) :
    (x ∈ serve a r ∨ x ∈ assumedUnsupported r (serve a r)) ∧
      ¬(x ∈ serve a r ∧ x ∈ assumedUnsupported r (serve a r)) := by
  have key : x ∈ assumedUnsupported r (serve a r) ↔ x ∉ serve a r := by
    simp [assumedUnsupported, h]
  by_cases hs : x ∈ serve a r <;> simp [key, hs]

/-! ## SLPP capability exchange (7.11.2.1) -/

/-- Capabilities, for one method or common to several. -/
@[req "REQ-38305-7.11.2.1-003"]
structure Capability where
  method : Option String
  features : List String
  deriving DecidableEq, Repr

/-- An exchange of capabilities is started by a request or sent unsolicited. -/
@[req "REQ-38305-7.11.2.1-001" "REQ-38305-7.11.2.1-002"]
inductive CapabilityExchange where
  | requested (asked : List String) (answer : List Capability)
  | unsolicited (info : List Capability)
  deriving DecidableEq, Repr

/-- The capabilities carried by an exchange. -/
def CapabilityExchange.capabilities : CapabilityExchange → List Capability
  | .requested _ a => a
  | .unsolicited i => i

/-- SL assistance data: SL-PRS information or position calculation information, transferred by
request or unsolicited, and the request may name what is wanted. -/
@[req "REQ-38305-7.11.2.2-001" "REQ-38305-7.11.2.2-002" "REQ-38305-7.11.2.2-003"]
inductive SlAssistance where
  | slPrs (sequenceId : Nat)
  | positionCalculation (anchorLocation : Int × Int)
  deriving DecidableEq, Repr

/-- A request for SL location information may name the type of information and the QoS. -/
@[req "REQ-38305-7.11.2.3-001"]
structure SlLocationRequest where
  types : List String
  accuracyMetres : Option Nat := none
  responseTimeSec : Option Nat := none
  deriving DecidableEq, Repr

/-- SLPP permits parallel transactions too. -/
@[req "REQ-38305-7.11.1-001"]
theorem slpp_parallel : ∃ t t' : Table,
    ({} : Table).start .slpp ⟨0, .capabilities, .target, false⟩ = some t ∧
      t.start .slpp ⟨0, .assistanceData, .server, false⟩ = some t' := by
  refine ⟨⟨[⟨0, .capabilities, .target, false⟩]⟩,
    ⟨[⟨0, .assistanceData, .server, false⟩, ⟨0, .capabilities, .target, false⟩]⟩, ?_, ?_⟩ <;> rfl

/-! ## NRPPa additional responses (7.2.1) -/

/-- The procedures whose transaction may stay open for additional responses. -/
inductive NrppaProcedure where
  | otdoaInformation
  | trpInformation
  | prsConfiguration
  | measurementPreconfiguration
  | positioningInformation
  | measurement
  | ecidMeasurement
  deriving DecidableEq, Repr

/-- Only Positioning Information Exchange, Measurement and E-CID Measurement Initiation may
send additional responses (periodically or on change). -/
@[req "REQ-38305-7.2.1-002" "REQ-38305-7.2.1-003"]
def NrppaProcedure.allowsAdditional : NrppaProcedure → Bool
  | .positioningInformation | .measurement | .ecidMeasurement => true
  | _ => false

/-- The messages of one NRPPa transaction: a request and response, then, only for the
procedures allowing it, further single messages from the node. -/
@[req "REQ-38305-7.2.1-004"]
def nrppaTrace (p : NrppaProcedure) (reports : Nat) : List Message :=
  let more := p.allowsAdditional && decide (0 < reports)
  .response .server 0 more ::
    (if more then (List.range reports).map (fun k => .additional .server 0 (k + 1 = reports))
     else [])

/-- A procedure that terminates with its response has a single message from the node. -/
theorem terminated_single (p : NrppaProcedure) (n : Nat) (h : p.allowsAdditional = false) :
    (nrppaTrace p n).length = 1 := by
  simp [nrppaTrace, h]

/-- The LMF may identify the target UE positioning session from the correlation identifier it
put on the request. -/
@[req "REQ-38305-7.2.1-005"]
def sessionOfCorrelation (sessions : List (Nat × Nat)) (corr : Nat) : Option Nat :=
  sessions.lookup corr

/-- The correlation identifier of a request finds its own session again. -/
theorem session_found (s : List (Nat × Nat)) (c sid : Nat) :
    sessionOfCorrelation ((c, sid) :: s) c = some sid := by
  simp [sessionOfCorrelation]

/-! ## Splitting a content into several messages -/

/-- Cut a list into pieces of at most `k + 1` elements. -/
def chunk {α : Type} (k : Nat) (l : List α) : List (List α) :=
  if _h : l = [] then [] else l.take (k + 1) :: chunk k (l.drop (k + 1))
termination_by l.length
decreasing_by
  have : 0 < l.length := List.length_pos_iff.2 _h
  simp only [List.length_drop]
  omega

/-- The pieces put back together give the content. -/
theorem chunk_flatten {α : Type} (k : Nat) (l : List α) : (chunk k l).flatten = l := by
  fun_induction chunk k l with
  | case1 => simp
  | case2 l h ih => simp only [List.flatten_cons, ih, List.take_append_drop]

/-- No piece is larger than `k + 1`. -/
theorem chunk_size {α : Type} (k : Nat) (l : List α) (c : List α) (h : c ∈ chunk k l) :
    c.length ≤ k + 1 := by
  fun_induction chunk k l with
  | case1 => simp at h
  | case2 l hl ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact List.length_take_le _ _
    · exact ih h

/-! ## UE measurements in RRC_IDLE for NB-IoT (7.1.3) -/

/-- The UE's RRC and location state. -/
inductive NbPhase where
  /-- Connected, waiting for requests. -/
  | connected
  /-- A location request was received and acknowledged; no measurement yet. -/
  | pending
  /-- Released or suspended to RRC_IDLE; measuring. -/
  | idle
  /-- Connected again to report. -/
  | reporting
  | done
  deriving DecidableEq, Repr

/-- The events of the flow of Figure 7.1.3-1. -/
inductive NbEvent where
  | requestLocation (ackWanted : Bool)
  | released
  | measure (value : Int)
  | reconnect
  | send
  deriving DecidableEq, Repr

/-- What the UE emits. -/
inductive NbOutput where
  | acknowledgement
  | measurement (value : Int)
  | locationInformation (values : List Int)
  deriving DecidableEq, Repr

/-- The UE state: the phase and the values measured. -/
structure NbUe where
  phase : NbPhase := .connected
  measured : List Int := []
  deriving DecidableEq, Repr

/-- The step function: on a request the UE only acknowledges; it measures after entering
RRC_IDLE; it reconnects before sending. -/
def nbStep (s : NbUe) : NbEvent → NbUe × List NbOutput
  | .requestLocation ack =>
    if s.phase = .connected then
      ({ s with phase := .pending }, if ack then [.acknowledgement] else [])
    else (s, [])
  | .released => if s.phase = .pending then ({ s with phase := .idle }, []) else (s, [])
  | .measure v =>
    if s.phase = .idle then ({ s with measured := s.measured ++ [v] }, [.measurement v])
    else (s, [])
  | .reconnect => if s.phase = .idle then ({ s with phase := .reporting }, []) else (s, [])
  | .send =>
    if s.phase = .reporting then
      ({ s with phase := .done }, [.locationInformation s.measured])
    else (s, [])

/-- A measurement is taken only in RRC_IDLE: the UE does not measure while it still has other
activities in progress. -/
@[req "REQ-38305-7.1.3-001" "REQ-38305-7.1.3-006"]
theorem idle_measures_in_idle (s : NbUe) (e : NbEvent) (v : Int)
    (h : NbOutput.measurement v ∈ (nbStep s e).2) : s.phase = .idle := by
  cases e <;> simp only [nbStep] at h <;> (split at h <;> rename_i hp <;> simp at h)
  · assumption

/-- Location information is sent only after the connection is established again. -/
theorem info_after_reconnect (s : NbUe) (e : NbEvent) (l : List Int)
    (h : NbOutput.locationInformation l ∈ (nbStep s e).2) : s.phase = .reporting := by
  cases e <;> simp only [nbStep] at h <;> (split at h <;> rename_i hp <;> simp at h)
  · assumption

/-- The LMF asks for capabilities first when it does not have them. -/
@[req "REQ-38305-7.1.3-002"]
def needsCapabilityQuery (known : Option (List String)) : Bool := known.isNone

/-- The assistance data for the selected method(s), in one or more messages. -/
@[req "REQ-38305-7.1.3-003"]
def assistanceMessages (needed : List String) (perMessage : Nat) : List (List String) :=
  chunk perMessage needed

/-- The messages carry exactly the assistance data needed, in order. -/
theorem assistance_complete (needed : List String) (k : Nat) :
    (assistanceMessages needed k).flatten = needed :=
  chunk_flatten k needed

/-- The response time asked: longer when the UE said it must measure in RRC_IDLE. -/
@[req "REQ-38305-7.1.3-004"]
def responseTime (normal extension : Nat) (needsIdle : Bool) : Nat :=
  if needsIdle then normal + extension else normal

/-- The idle case never gets a shorter time. -/
theorem idle_time_not_shorter (n e : Nat) : responseTime n e false ≤ responseTime n e true := by
  simp [responseTime]

/-- The inter-frequency cells the UE measures: those of the serving cell system information it
decides to use. -/
@[req "REQ-38305-7.1.3-005"]
def interFrequencyCells (sysInfo : List Nat) (decide : Nat → Bool) : List Nat :=
  sysInfo.filter decide

end FiveGLean.TS38305.Transactions
