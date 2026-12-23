/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.10.2: SidelinkUEInformation

When the UE sends the message, separately for each thing it can announce, and
what the message contains. What the UE said last time is part of the input, and
the memory of it is followed over successive initiations.
-/

namespace FiveGLean.TS36331.Procs.SidelinkUeInfo

/-! ## Triggering (clause 5.10.2.2) -/

/-- A change after which the UE may report its interest. -/
inductive Event
  | connectionEstablished
  | interestChanged
  /-- The new PCell, with whether it broadcasts SIB18, SIB19 or SIB21 with
  `sl-V2X-ConfigCommon`. -/
  | pcellChanged (broadcastsSidelink : Bool)
  deriving Repr, DecidableEq

@[req "REQ-36331-5.10.2.2-001"]
def mayReportInterest (capable connected : Bool) : Event → Bool
  | .connectionEstablished => capable && connected
  | .interestChanged => capable && connected
  | .pcellChanged b => capable && connected && b

/-- What else the procedure can be initiated for. -/
inductive Request
  | resources
  | discoveryGaps
  | interFreqSystemInfo
  deriving Repr, DecidableEq

@[req "REQ-36331-5.10.2.2-002"]
def mayRequest (capable canReportInterFreq : Bool) : Request → Bool
  | .resources => capable
  | .discoveryGaps => capable
  | .interFreqSystemInfo => canReportInterFreq

/-- The system information blocks the UE must hold a valid version of. -/
@[req "REQ-36331-5.10.2.2-004" "REQ-36331-5.10.2.2-015" "REQ-36331-5.10.2.2-025"]
def requiredSibs (sib18 sib19 sib21 sib26 : Bool) : List Nat :=
  (if sib18 then [18] else []) ++ (if sib19 then [19] else []) ++
    (if sib21 then (if sib26 then [21, 26] else [21]) else [])

/-- What happens for one announcement. -/
inductive Decision
  /-- Send the message with the information. -/
  | indicate
  /-- Send it to say the need has ended. -/
  | release
  | nothing
  deriving Repr, DecidableEq

/-- The pattern of all the conditions of clause 5.10.2.2: while the UE wants
something, it sends when a fresh PCell or connection requires it or when the
content differs from what it last sent; once it no longer wants it, it says so
if it had sent it. -/
def decide' {α : Type} [BEq α] (wanted fresh : Bool) (last : Option α) (now : α) : Decision :=
  if wanted then
    if fresh || !(last == some now) then .indicate else .nothing
  else if last.isSome then .release else .nothing

/-- What is remembered of the connection and of the PCells crossed since the last
transmission. -/
structure Since where
  /-- No message since entering RRC_CONNECTED. -/
  neverSent : Bool
  noSib18 : Bool
  noSib19 : Bool
  noSib21 : Bool
  /-- The current PCell broadcasts SIB18, SIB19, and SIB21 with
  `sl-V2X-ConfigCommon`. -/
  sib18 : Bool
  sib19 : Bool
  sib21 : Bool

/-- Nothing about a kind of sidelink is sent unless the PCell broadcasts its
system information block. -/
def gated (broadcast : Bool) (d : Decision) : Decision :=
  if broadcast then d else .nothing

/-- Sidelink communication reception. -/
@[req "REQ-36331-5.10.2.2-005" "REQ-36331-5.10.2.2-006"]
def commRx (wanted : Bool) (s : Since) (last : Option Nat) (freq : Nat) : Decision :=
  gated s.sib18 (decide' wanted (s.neverSent || s.noSib18) last freq)

/-- Non relay one-to-many transmission. -/
@[req "REQ-36331-5.10.2.2-007" "REQ-36331-5.10.2.2-008"]
def commTx (wanted : Bool) (s : Since) (last : Option (List Nat)) (dest : List Nat) : Decision :=
  gated s.sib18 (decide' wanted (s.neverSent || s.noSib18) last dest)

/-- Relay related one-to-many transmission: only a relay UE indicates. -/
@[req "REQ-36331-5.10.2.2-009" "REQ-36331-5.10.2.2-010"]
def commTxRelay (wanted actingAsRelay noDiscConfigRelay : Bool) (s : Since)
    (last : Option (List Nat)) (dest : List Nat) : Decision :=
  gated s.sib18 <|
    match decide' wanted (s.neverSent || s.noSib18 || s.noSib19 || noDiscConfigRelay) last dest with
    | .indicate => if actingAsRelay then .indicate else .nothing
    | d => d

/-- One-to-one transmission: only where the PCell allows requests. -/
@[req "REQ-36331-5.10.2.2-011" "REQ-36331-5.10.2.2-012"]
def commTxUc (wanted ucReqAllowed hadNoUcReqAllowed : Bool) (s : Since)
    (last : Option (List Nat)) (dest : List Nat) : Decision :=
  gated s.sib18 <|
    match decide' wanted (s.neverSent || s.noSib18 || hadNoUcReqAllowed) last dest with
    | .indicate => if ucReqAllowed then .indicate else .nothing
    | d => d

/-- Relay related one-to-one transmission: a relay UE, or a remote UE with a
selected relay, a PCell with `discConfigRelay` and the threshold met. -/
@[req "REQ-36331-5.10.2.2-013" "REQ-36331-5.10.2.2-014"]
def commTxRelayUc (wanted actingAsRelay remoteOk noDiscConfigRelay : Bool) (s : Since)
    (last : Option (List Nat)) (dest : List Nat) : Decision :=
  gated s.sib18 <|
    match decide' wanted (s.neverSent || s.noSib18 || s.noSib19 || noDiscConfigRelay) last dest with
    | .indicate => if actingAsRelay || remoteOk then .indicate else .nothing
    | d => d

/-- Discovery reception: the message only says that there is an interest. -/
@[req "REQ-36331-5.10.2.2-016" "REQ-36331-5.10.2.2-017"]
def discRx (wanted : Bool) (s : Since) (sent : Bool) : Decision :=
  gated s.sib19 (decide' wanted (s.neverSent || s.noSib19) (if sent then some () else none) ())

/-- Non-PS discovery announcement resources. `newPcellLacks` says that a PCell
crossed since lacked `discTxResourcesInterFreq` or one of the frequencies. -/
@[req "REQ-36331-5.10.2.2-018" "REQ-36331-5.10.2.2-019"]
def discTx (wanted newPcellLacks : Bool) (s : Since) (last : Option Nat) (now : Nat) :
    Decision :=
  gated s.sib19 (decide' wanted (s.neverSent || s.noSib19 || newPcellLacks) last now)

/-- PS discovery announcement resources: indicated by non relay announcers, by a
relay UE meeting the relay threshold and by a remote UE meeting the remote one. -/
@[req "REQ-36331-5.10.2.2-020" "REQ-36331-5.10.2.2-021"]
def discTxPs (wanted nonRelay relayOk remoteOk newPcellLacks : Bool) (s : Since)
    (last : Option Nat) (now : Nat) : Decision :=
  gated s.sib19 <|
    match decide' wanted (s.neverSent || s.noSib19 || newPcellLacks) last now with
    | .indicate => if nonRelay || relayOk || remoteOk then .indicate else .nothing
    | d => d

/-- Discovery gaps: asked only where dedicated configuration or SIB19 allows. -/
@[req "REQ-36331-5.10.2.2-022" "REQ-36331-5.10.2.2-023"]
def gaps (wanted : Bool) (dedicatedAllowed : Option Bool) (commonAllowed lostCommon : Bool)
    (s : Since) (last : Option Nat) (now : Nat) : Decision :=
  gated s.sib19 <|
    match decide' wanted (s.neverSent || s.noSib19 || lostCommon) last now with
    | .indicate =>
      if dedicatedAllowed == some true || (dedicatedAllowed == none && commonAllowed) then .indicate
      else .nothing
    | d => d

/-- The report of inter-frequency system information, sent while T370 runs; the
timer then stops. Returns whether to send and whether T370 still runs. -/
@[req "REQ-36331-5.10.2.2-024"]
def reportSystemInfo (sib19 acquired t370Running lowerLayersConfigured : Bool) : Bool × Bool :=
  if sib19 && acquired && t370Running && lowerLayersConfigured then (true, false)
  else (false, t370Running)

/-- V2X reception interest. -/
@[req "REQ-36331-5.10.2.2-026" "REQ-36331-5.10.2.2-027"]
def v2xRx (wanted : Bool) (s : Since) (last : Option (List Nat)) (freqs : List Nat) : Decision :=
  gated s.sib21 (decide' wanted (s.neverSent || s.noSib21) last freqs)

/-- V2X transmission resources. -/
@[req "REQ-36331-5.10.2.2-028" "REQ-36331-5.10.2.2-029"]
def v2xTx (wanted : Bool) (s : Since) (last : Option (List Nat)) (req : List Nat) : Decision :=
  gated s.sib21 (decide' wanted (s.neverSent || s.noSib21) last req)

/-- Nothing is released that was never announced, and nothing is repeated to the
same PCell. -/
theorem quiet_when_up_to_date {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    decide' true false (some x) x = .nothing ∧ decide' false false (none : Option α) x = .nothing := by
  simp [decide']

/-! ## One announcement over time -/

/-- What the UE remembers having said once a decision is carried out. -/
def remember {α : Type} (last : Option α) (now : α) : Decision → Option α
  | .indicate => some now
  | .release => none
  | .nothing => last

/-- The situation of one announcement at one initiation of the procedure. -/
structure Round (α : Type) where
  wanted : Bool
  fresh : Bool
  now : α

/-- The decisions over successive initiations, the memory being carried along. -/
def decisions {α : Type} [BEq α] (last : Option α) : List (Round α) → List Decision
  | [] => []
  | r :: rs =>
    let d := decide' r.wanted r.fresh last r.now
    d :: decisions (remember last r.now d) rs

/-- A release is only sent for something the UE had indicated: in a history that
starts with nothing said, every release comes after an indication. -/
theorem release_after_indication {α : Type} [BEq α] (l : List (Round α)) (last : Option α)
    (pre post : List Decision) (h : decisions last l = pre ++ .release :: post) :
    .indicate ∈ pre ∨ last.isSome = true := by
  induction l generalizing last pre with
  | nil => simp [decisions] at h
  | cons r rs ih =>
    cases pre with
    | nil =>
      simp only [decisions, List.nil_append, List.cons.injEq] at h
      right
      have hd := h.1
      unfold decide' at hd
      split at hd
      · split at hd <;> cases hd
      · split at hd
        · assumption
        · cases hd
    | cons d pre =>
      simp only [decisions, List.cons_append, List.cons.injEq] at h
      obtain ⟨hd, ht⟩ := h
      rcases ih _ _ ht with hi | hs
      · exact Or.inl (List.mem_cons_of_mem _ hi)
      · rw [hd] at hs
        cases d with
        | indicate => exact Or.inl List.mem_cons_self
        | release => simp [remember] at hs
        | nothing => exact Or.inr (by simpa [remember] using hs)

/-- Once said to the same PCell, the same content is not sent again. -/
theorem not_repeated {α : Type} [BEq α] [LawfulBEq α] (last : Option α) (f : Bool) (x : α) :
    decide' true false (remember last x (decide' true f last x)) x = .nothing := by
  cases f <;> by_cases h : last = some x <;> simp [decide', remember, h]

/-- A need that ended is announced once. -/
theorem released_once {α : Type} [BEq α] (last : Option α) (f g : Bool) (x y : α) :
    decide' false g (remember last x (decide' false f last x)) y = .nothing := by
  cases last <;> simp [decide', remember]

/-! ## Contents (clause 5.10.2.3) -/

/-- What the upper layers and the configuration ask for. -/
structure Needs where
  sib18 : Bool
  sib19 : Bool
  sib21V2x : Bool
  /-- Configured by upper layers to receive sidelink communication. -/
  commRx : Bool
  commFreq : Nat
  oneToMany : Option (List Nat)
  oneToOne : Option (List Nat)
  ucReqAllowed : Bool
  discConfigRelay : Bool
  actingAsRelay : Bool
  /-- A selected relay UE and the remote UE threshold conditions met. -/
  remoteOk : Bool
  relayOneToOne : Option (List Nat)
  relayOneToMany : Option (List Nat)
  discRx : Bool
  /-- Messages needed for PS announcements and the frequency. -/
  discTxPs : Option (Nat × Nat)
  /-- The frequency qualifies and the UE announces outside a relay on a PCell
  with `discConfigPS`, or as a relay or remote UE on one with `discConfigRelay`
  meeting the threshold. -/
  psAllowed : Bool
  primary : Nat
  v2xRx : Option (List Nat)
  v2xTx : List (Nat × List Nat)
  p2x : Bool
  /-- Synchronisation reference type in use on a frequency. -/
  syncType : Nat → Nat

/-- A dedicated resource request for sidelink communication. -/
structure CommReq where
  carrierFreq : Nat
  destinations : List Nat
  deriving Repr, DecidableEq

/-- One entry of `v2x-CommTxResourceReq`. -/
structure V2xReq where
  carrierFreq : Nat
  typeTxSync : Nat
  destinations : List Nat
  deriving Repr, DecidableEq

structure Message where
  commRxInterestedFreq : Option Nat := none
  commTx : Option CommReq := none
  commTxUc : Option CommReq := none
  commTxRelayUc : Option (List Nat) := none
  commTxRelay : Option (List Nat) := none
  ueTypeRelay : Option Bool := none
  discRxInterest : Bool := false
  discTxPs : Option (Nat × Option Nat) := none
  v2xRxFreqs : Option (List Nat) := none
  p2x : Bool := false
  v2xTx : List V2xReq := []
  deriving Repr, DecidableEq

/-- The message sent for an interest or resource request: everything that
applies, whatever triggered the procedure. -/
@[req "REQ-36331-5.10.2.3-001"]
def contents (n : Needs) : Message :=
  let relayUc := if n.sib18 && n.sib19 && n.discConfigRelay && (n.actingAsRelay || n.remoteOk)
    then n.relayOneToOne else none
  let relayOneToMany := if n.sib18 && n.sib19 && n.discConfigRelay && n.actingAsRelay
    then n.relayOneToMany else none
  { commRxInterestedFreq := if n.sib18 && n.commRx then some n.commFreq else none
    commTx := if n.sib18 then n.oneToMany.map (⟨n.commFreq, ·⟩) else none
    commTxUc := if n.sib18 && n.ucReqAllowed then n.oneToOne.map (⟨n.commFreq, ·⟩) else none
    commTxRelayUc := relayUc
    commTxRelay := relayOneToMany
    ueTypeRelay := if relayOneToMany.isSome then some true
      else if relayUc.isSome then some n.actingAsRelay else none
    discRxInterest := n.sib19 && n.discRx
    discTxPs := if n.sib19 && n.psAllowed then n.discTxPs.map fun (count, f) =>
      (count, if f == n.primary then none else some f) else none
    v2xRxFreqs := if n.sib21V2x then n.v2xRx else none
    p2x := n.sib21V2x && n.p2x
    v2xTx := if n.sib21V2x then n.v2xTx.map fun (f, d) => ⟨f, n.syncType f, d⟩ else [] }

@[req "REQ-36331-5.10.2.3-002"]
theorem reception_frequency (n : Needs) (h : n.sib18 = true) (hr : n.commRx = true) :
    (contents n).commRxInterestedFreq = some n.commFreq := by
  simp [contents, h, hr]

@[req "REQ-36331-5.10.2.3-003" "REQ-36331-5.10.2.3-004"]
theorem one_to_many (n : Needs) (d : List Nat) (h : n.sib18 = true)
    (hd : n.oneToMany = some d) : (contents n).commTx = some ⟨n.commFreq, d⟩ := by
  simp [contents, h, hd]

@[req "REQ-36331-5.10.2.3-005" "REQ-36331-5.10.2.3-006"]
theorem one_to_one (n : Needs) (d : List Nat) (h : n.sib18 = true) (ha : n.ucReqAllowed = true)
    (hd : n.oneToOne = some d) : (contents n).commTxUc = some ⟨n.commFreq, d⟩ := by
  simp [contents, h, ha, hd]

@[req "REQ-36331-5.10.2.3-007" "REQ-36331-5.10.2.3-008"]
theorem relay_one_to_one (n : Needs) (d : List Nat) (h18 : n.sib18 = true)
    (h19 : n.sib19 = true) (hc : n.discConfigRelay = true)
    (hr : (n.actingAsRelay || n.remoteOk) = true) (hd : n.relayOneToOne = some d) :
    (contents n).commTxRelayUc = some d ∧
      (contents n).ueTypeRelay = some n.actingAsRelay := by
  cases ha : n.actingAsRelay <;> cases hm : n.relayOneToMany <;>
    simp_all [contents]

@[req "REQ-36331-5.10.2.3-009" "REQ-36331-5.10.2.3-010"]
theorem relay_one_to_many (n : Needs) (d : List Nat) (h18 : n.sib18 = true)
    (h19 : n.sib19 = true) (hc : n.discConfigRelay = true) (ha : n.actingAsRelay = true)
    (hd : n.relayOneToMany = some d) :
    (contents n).commTxRelay = some d ∧ (contents n).ueTypeRelay = some true := by
  simp [contents, h18, h19, hc, ha, hd]

@[req "REQ-36331-5.10.2.3-011"]
theorem discovery_interest (n : Needs) (h : n.sib19 = true) (hr : n.discRx = true) :
    (contents n).discRxInterest = true := by
  simp [contents, h, hr]

@[req "REQ-36331-5.10.2.3-012"]
theorem discovery_ps_resources (n : Needs) (count f : Nat) (h : n.sib19 = true)
    (ha : n.psAllowed = true) (hd : n.discTxPs = some (count, f)) :
    (contents n).discTxPs = some (count, if f == n.primary then none else some f) := by
  simp [contents, h, ha, hd]

@[req "REQ-36331-5.10.2.3-013" "REQ-36331-5.10.2.3-014"]
theorem v2x_interest (n : Needs) (h : n.sib21V2x = true) :
    (contents n).v2xRxFreqs = n.v2xRx ∧ (contents n).p2x = n.p2x := by
  simp [contents, h]

@[req "REQ-36331-5.10.2.3-015" "REQ-36331-5.10.2.3-016" "REQ-36331-5.10.2.3-017"]
theorem v2x_requests (n : Needs) (h : n.sib21V2x = true) :
    (contents n).v2xTx = n.v2xTx.map fun (f, d) => ⟨f, n.syncType f, d⟩ := by
  simp [contents, h]

/-- A gap request, where the dedicated or common configuration allows one: a
gap pattern per primary or listed frequency that needs one. -/
@[req "REQ-36331-5.10.2.3-018" "REQ-36331-5.10.2.3-019"]
def gapRequest (dedicatedAllowed : Option Bool) (commonAllowed : Bool) (primary : Nat)
    (interFreqList : List Nat) (needs : List (Nat × Nat)) : List (Option Nat × Nat) :=
  if dedicatedAllowed == some true || (dedicatedAllowed == none && commonAllowed) then
    (needs.filter fun (f, _) => f == primary || interFreqList.contains f).map fun (f, pattern) =>
      (if f == primary then none else some f, pattern)
  else []

/-- The report of system information of other carriers. -/
@[req "REQ-36331-5.10.2.3-020"]
def systemInfoReport (primary : Nat) (acquired : List (Nat × Nat)) : List (Nat × Nat) :=
  acquired.filter fun (carrier, _) => carrier != primary

/-- How the message leaves the UE. -/
inductive Route
  /-- In the NR message `ULInformationTransferIRAT` on SRB1. -/
  | nrSrb1
  | lowerLayers
  deriving Repr, DecidableEq

@[req "REQ-36331-5.10.2.3-021" "REQ-36331-5.10.2.3-022" "REQ-36331-5.10.2.3-023"]
def route (nrPcell : Bool) : Route := if nrPcell then .nrSrb1 else .lowerLayers

end FiveGLean.TS36331.Procs.SidelinkUeInfo
