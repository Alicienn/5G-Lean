/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38415.Dl
import FiveGLean.TS38415.Ul
import FiveGLean.TS38415.Set
import FiveGLean.Core.LTS

/-!
# TS 38.415 clauses 5.4 and 6.4: elementary procedures

Each procedure is a one-way transfer of a frame (figures 5.4.1.1-1, 5.4.2.1-1,
6.4.1.1-1). The sender side is a `Machine` whose input is the frame to send and whose
output is the bytes handed to the transport network layer. The receiver side is a
`Machine` whose input is the bytes received and whose outputs are the *uses* the
specification requires the receiver to make of each field ("use the received QFI to
determine the QoS flow", "perform delay measurement", ...). The algorithms the
specification delegates to other specifications (reflective QoS in TS 37.324, duplicate
elimination, delay calculation and ECN marking in TS 23.501, PDCP count derivation in
TS 38.300) are outside this model: the machine emits the action together with the field
values it is to be applied to.

Unsuccessful operation: the clauses 5.4.1.2, 5.4.2.2 and 6.4.1.2 are "Void". The
specification does not say what a receiver does with an invalid frame, so the receivers
take a policy `onInvalid` as a parameter (for example drop silently, or report) and never
change their accepted-frame counter on such input.
-/

namespace FiveGLean.TS38415

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Counters of a receiver (observation variables). -/
structure RxState where
  /-- Frames decoded and processed. -/
  accepted : Nat := 0
  /-- Frames rejected by the decoder. -/
  invalid : Nat := 0
  deriving Repr, DecidableEq

/-! ## Transfer of DL PDU Session Information (clause 5.4.1) -/

/-- Paths a DL PDU SESSION INFORMATION frame may take (clause 5.4.1.1): from the UPF to
the NG-RAN node, and, in the case of uplink and downlink data forwarding only, also from
the NG-RAN node to the UPF, from the UPF to the NG-RAN node and between NG-RAN nodes. -/
inductive DlPath where
  | upfToRan
  | ranToUpf
  | ranToRan
  deriving Repr, DecidableEq

/-- Whether the procedure may be used on `p`; `forwarding` tells whether uplink and
downlink data forwarding is in progress. -/
@[req "REQ-38415-5.4.1.1-001" "REQ-38415-5.4.1.1-002"]
def DlPath.allowed (forwarding : Bool) : DlPath → Bool
  | .upfToRan => true
  | .ranToUpf => forwarding
  | .ranToRan => forwarding

/-- Configuration of the NG-RAN node, per QoS flow identifier (QFI). -/
structure RanCfg where
  /-- RQA (Reflective QoS Attribute) configured for the QoS flow (TS 38.413). -/
  rqa : Nat → Bool
  /-- QoS monitoring configured for the QoS flow. -/
  qosMonitoring : Nat → Bool
  /-- The QoS flow is eligible for redundant transport bearer (TS 38.413). -/
  redundant : Nat → Bool

/-- What the NG-RAN node does with a received DL PDU SESSION INFORMATION frame. -/
inductive DlAction where
  /-- Determine the QoS flow and QoS profile of the packet from the QFI. -/
  | qosFlow (qfi : Nat)
  /-- Take the RQI into account (TS 37.324); only when RQA is configured. -/
  | reflectiveQos (qfi : Nat) (rqi : Bool)
  /-- Paging policy differentiation from the PPI (TS 23.501). -/
  | pagingPolicy (qfi ppi : Nat)
  /-- Delay measurement and QoS monitoring with the DL Sending Time Stamp. -/
  | qosMonitor (qfi timeStamp : Nat)
  /-- Duplicate elimination with the DL QFI Sequence Number. -/
  | eliminateDuplicates (qfi sn : Nat)
  /-- PDCP count determination from the DL MBS QFI Sequence Number (TS 38.300). -/
  | pdcpCount (qfi sn : Nat)
  /-- The frame is propagated to a peer NG-RAN node. -/
  | propagate (frame : Bytes)
  /-- Decoder rejection reported by the invalid-frame policy. -/
  | rejected (why : DecodeError)
  deriving Repr, DecidableEq

/-- The actions required by a successfully decoded DL frame. -/
@[req "REQ-38415-5.4.1.1-003" "REQ-38415-5.4.1.1-004" "REQ-38415-5.4.1.1-005"
  "REQ-38415-5.4.1.1-007" "REQ-38415-5.4.1.1-009" "REQ-38415-5.4.1.1-011"
  "REQ-38415-5.4.1.1-013" "REQ-38415-5.5.3.4-001" "REQ-38415-5.5.3.8-001"]
def dlActions (cfg : RanCfg) (x : DlInfo) : List DlAction :=
  [.qosFlow x.qfi] ++
  (if cfg.rqa x.qfi then [.reflectiveQos x.qfi x.rqi] else []) ++
  (match x.paging with | some p => [.pagingPolicy x.qfi p.ppi] | none => []) ++
  (match x.qmp with
    | some ts => if cfg.qosMonitoring x.qfi then [.qosMonitor x.qfi ts] else []
    | none => []) ++
  (match x.snp with
    | some sn => if cfg.redundant x.qfi then [.eliminateDuplicates x.qfi sn] else []
    | none => []) ++
  (match x.msnp with | some sn => [.pdcpCount x.qfi sn] | none => [])

/-- Receiver of DL PDU SESSION INFORMATION frames (NG-RAN node). The input is the received
frame and whether it has to be propagated to a peer NG-RAN node ("when needed": a choice
of the node, hence part of the input). -/
@[req "REQ-38415-5.4.1.1-014" "REQ-38415-5.5.1-002"]
def dlReceiver (cfg : RanCfg) (onInvalid : DecodeError → List DlAction) :
    Machine RxState (Bytes × Bool) DlAction where
  init := {}
  step s i :=
    match DlInfo.decodeFrame i.1 with
    | .ok (x, _) =>
      ({ s with accepted := s.accepted + 1 },
        dlActions cfg x ++ (if i.2 then [.propagate i.1] else []))
    | .error e => ({ s with invalid := s.invalid + 1 }, onInvalid e)

/-- Sender of DL PDU SESSION INFORMATION frames (UPF, or NG-RAN node during data
forwarding): the frame of every packet to transfer. -/
@[req "REQ-38415-5.4.1.1-002" "REQ-38415-5.4.1.1-004" "REQ-38415-5.4.1.1-006"
  "REQ-38415-5.4.1.1-008" "REQ-38415-5.4.1.1-010" "REQ-38415-5.4.1.1-012"]
def dlSender : Machine Unit DlInfo Bytes where
  init := ()
  step s x := (s, [x.encode])

/-- Successful operation: the receiver processes the frame the sender produced. -/
@[req "REQ-38415-5.4.1.1-003" "REQ-38415-5.4.1.1-014"]
theorem dl_success (cfg : RanCfg) (inv : DecodeError → List DlAction) (s : RxState) (x : DlInfo)
    (hx : x.wf) (p : Bool) :
    ((dlReceiver cfg inv).step s (x.encode, p)).2 =
      dlActions cfg x ++ (if p then [.propagate x.encode] else []) ∧
    ((dlReceiver cfg inv).step s (x.encode, p)).1 = { s with accepted := s.accepted + 1 } := by
  have h : DlInfo.decodeFrame x.encode = .ok (x, padding x.body.length) := by
    have := DlInfo.decodeFrame_encodeExt x hx []
    simpa [DlInfo.encode] using this
  simp [dlReceiver, h]

/-- Unsuccessful operation: a frame that cannot be decoded leaves the accepted counter
unchanged and gets the reaction of the invalid-frame policy. -/
theorem dl_invalid (cfg : RanCfg) (inv : DecodeError → List DlAction) (s : RxState)
    (bs : Bytes) (p : Bool) (e : DecodeError) (h : DlInfo.decodeFrame bs = .error e) :
    (dlReceiver cfg inv).step s (bs, p) = ({ s with invalid := s.invalid + 1 }, inv e) := by
  simp [dlReceiver, h]

/-- The RQI is ignored when RQA is not configured for the QoS flow (clause 5.5.3.4). -/
@[req "REQ-38415-5.5.3.4-001" "REQ-38415-5.4.1.1-005"]
theorem dl_rqi_ignored (cfg : RanCfg) (x : DlInfo) (h : cfg.rqa x.qfi = false) :
    ∀ r, DlAction.reflectiveQos x.qfi r ∉ dlActions cfg x := by
  intro r hm
  rcases x with ⟨rqi, qfi, qmp, snp, msnp, paging⟩
  cases qmp <;> cases snp <;> cases msnp <;> cases paging <;> simp_all [dlActions]

/-- The RQI is taken into account when RQA is configured. -/
@[req "REQ-38415-5.4.1.1-005"]
theorem dl_rqi_used (cfg : RanCfg) (x : DlInfo) (h : cfg.rqa x.qfi = true) :
    DlAction.reflectiveQos x.qfi x.rqi ∈ dlActions cfg x := by
  simp [dlActions, h]

/-- The QMP is ignored when QoS monitoring is not configured (clause 5.5.3.8). -/
@[req "REQ-38415-5.5.3.8-001" "REQ-38415-5.4.1.1-009"]
theorem dl_qmp_ignored (cfg : RanCfg) (x : DlInfo) (h : cfg.qosMonitoring x.qfi = false) :
    ∀ t, DlAction.qosMonitor x.qfi t ∉ dlActions cfg x := by
  intro t hm
  rcases x with ⟨rqi, qfi, qmp, snp, msnp, paging⟩
  cases qmp <;> cases snp <;> cases msnp <;> cases paging <;> simp_all [dlActions]

/-- QoS monitoring is performed with the DL Sending Time Stamp when configured. -/
@[req "REQ-38415-5.4.1.1-009"]
theorem dl_qmp_used (cfg : RanCfg) (x : DlInfo) (t : Nat) (h : cfg.qosMonitoring x.qfi = true)
    (ht : x.qmp = some t) : DlAction.qosMonitor x.qfi t ∈ dlActions cfg x := by
  rcases x with ⟨rqi, qfi, qmp, snp, msnp, paging⟩
  cases snp <;> cases msnp <;> cases paging <;> simp_all [dlActions]

/-- The QFI always determines the QoS flow. -/
@[req "REQ-38415-5.4.1.1-003"]
theorem dl_qosFlow (cfg : RanCfg) (x : DlInfo) : DlAction.qosFlow x.qfi ∈ dlActions cfg x := by
  simp [dlActions]

/-- The PPI, when present, determines the paging policy differentiation. -/
@[req "REQ-38415-5.4.1.1-007"]
theorem dl_ppi_used (cfg : RanCfg) (x : DlInfo) (p : DlPaging) (h : x.paging = some p) :
    DlAction.pagingPolicy x.qfi p.ppi ∈ dlActions cfg x := by
  simp [dlActions, h]

/-- The sequence number is used for duplicate elimination exactly when the QoS flow is
eligible for redundant transport bearer. -/
@[req "REQ-38415-5.4.1.1-011"]
theorem dl_sn_used (cfg : RanCfg) (x : DlInfo) (sn : Nat) (h : x.snp = some sn) :
    DlAction.eliminateDuplicates x.qfi sn ∈ dlActions cfg x ↔ cfg.redundant x.qfi = true := by
  rcases x with ⟨rqi, qfi, qmp, snp, msnp, paging⟩
  cases qmp <;> cases msnp <;> cases paging <;> cases hr : cfg.redundant qfi <;> simp_all [dlActions]

/-- The MBS sequence number is used to determine the PDCP count. -/
@[req "REQ-38415-5.4.1.1-013"]
theorem dl_mbs_used (cfg : RanCfg) (x : DlInfo) (sn : Nat) (h : x.msnp = some sn) :
    DlAction.pdcpCount x.qfi sn ∈ dlActions cfg x := by
  simp [dlActions, h]

/-- When needed, the frame is propagated unchanged to a peer NG-RAN node. -/
@[req "REQ-38415-5.4.1.1-014"]
theorem dl_propagates (cfg : RanCfg) (inv : DecodeError → List DlAction) (s : RxState)
    (bs : Bytes) (x : DlInfo) (ext : Bytes) (h : DlInfo.decodeFrame bs = .ok (x, ext)) :
    DlAction.propagate bs ∈ ((dlReceiver cfg inv).step s (bs, true)).2 := by
  simp [dlReceiver, h]

/-! ## Transfer of UL PDU Session Information (clause 5.4.2) -/

/-- Configuration of the UPF. -/
structure UpfCfg where
  /-- The UPF supports using the received information (clauses 5.4.2.1, 5.5.3.10-16). -/
  supported : Bool
  /-- The QoS flow is eligible for redundant transport bearer. -/
  redundant : Nat → Bool

/-- Delay-related fields handed to the delay calculation of TS 23.501. -/
structure DelayInfo where
  /-- The three time stamps. -/
  stamps : Option UlQmp
  /-- DL Delay Result. -/
  dlDelay : Option Nat
  /-- UL Delay Result. -/
  ulDelay : Option Nat
  /-- N3/N9 Delay Result. -/
  n3n9 : Option Nat
  /-- Whether the UL Delay Result includes the D1 UL PDCP Packet Average Delay; ignored
  (`none`) when the UL Delay Ind. is 0 (clause 5.5.3.22). -/
  d1 : Option Bool
  deriving Repr, DecidableEq

/-- What the UPF does with a received UL PDU SESSION INFORMATION frame. -/
inductive UlAction where
  /-- Calculate UL, DL or RTT delay (and N3/N9 delay). -/
  | calculateDelay (qfi : Nat) (info : DelayInfo)
  /-- Duplicate elimination with the UL QFI Sequence Number. -/
  | eliminateDuplicates (qfi sn : Nat)
  /-- ECN marking at UPF or information exposure, from the congestion information
  (percentage with two decimals, clauses 5.5.3.25-26). -/
  | congestion (qfi : Nat) (ul dl : Option Nat)
  /-- Available bitrate exposure (kbps). -/
  | availableBitrate (qfi : Nat) (ul dl : Option Nat)
  /-- Decoder rejection reported by the invalid-frame policy. -/
  | rejected (why : DecodeError)
  deriving Repr, DecidableEq

/-- The D1 indication is ignored unless the UL Delay Ind. is set (clause 5.5.3.22). -/
@[req "REQ-38415-5.5.3.22-001"]
def UlInfo.effectiveD1 (x : UlInfo) : Option Bool :=
  match x.ulDelay, x.newIe with
  | some _, some n => n.d1
  | _, _ => none

/-- The delay information of a frame. -/
def UlInfo.delayInfo (x : UlInfo) : DelayInfo :=
  ⟨x.qmp, x.dlDelay, x.ulDelay, x.n3n9, x.effectiveD1⟩

/-- Whether a frame carries any delay information. -/
def DelayInfo.present (d : DelayInfo) : Bool :=
  d.stamps.isSome || d.dlDelay.isSome || d.ulDelay.isSome || d.n3n9.isSome

/-- The actions required by a successfully decoded UL frame. -/
@[req "REQ-38415-5.4.2.1-004" "REQ-38415-5.4.2.1-006" "REQ-38415-5.4.2.1-008"
  "REQ-38415-5.4.2.1-010" "REQ-38415-5.5.3.10-001" "REQ-38415-5.5.3.11-001"
  "REQ-38415-5.5.3.12-001" "REQ-38415-5.5.3.14-001" "REQ-38415-5.5.3.16-001"
  "REQ-38415-5.5.3.22-001"]
def ulActions (cfg : UpfCfg) (x : UlInfo) : List UlAction :=
  (if cfg.supported && x.delayInfo.present then [.calculateDelay x.qfi x.delayInfo] else []) ++
  (match x.ulSn with
    | some sn => if cfg.redundant x.qfi then [.eliminateDuplicates x.qfi sn] else []
    | none => []) ++
  (match x.newIe with
    | some n =>
      (if cfg.supported && (n.ulCong.isSome || n.dlCong.isSome)
        then [.congestion x.qfi n.ulCong n.dlCong] else []) ++
      (if cfg.supported && (n.ulAbr.isSome || n.dlAbr.isSome)
        then [.availableBitrate x.qfi n.ulAbr n.dlAbr] else [])
    | none => [])

/-- Receiver of UL PDU SESSION INFORMATION frames (UPF). -/
@[req "REQ-38415-5.5.1-002"]
def ulReceiver (cfg : UpfCfg) (onInvalid : DecodeError → List UlAction) :
    Machine RxState Bytes UlAction where
  init := {}
  step s bs :=
    match UlInfo.decodeFrame bs with
    | .ok (x, _) => ({ s with accepted := s.accepted + 1 }, ulActions cfg x)
    | .error e => ({ s with invalid := s.invalid + 1 }, onInvalid e)

/-- What the NG-RAN node (or I-UPF) has been asked to report for a QoS flow. -/
structure UlRequest where
  /-- QoS monitoring requested for the QFI. -/
  qosMonitoring : Bool
  /-- QoS monitoring with N3/N9 delay reporting requested (I-UPF). -/
  n3n9Reporting : Bool
  /-- ECN marking or Congestion Information Reporting Status active. -/
  congestionActive : Bool
  /-- Monitoring Request on Available Bitrate requested. -/
  bitrateRequested : Bool
  /-- Reading of REQ-38415-5.4.2.1-009 (AMB-6504). `true` (default): the Available Bitrate
  fields are sent only when the Monitoring Request on Available Bitrate was requested (the
  `may` is conditional on the request, so the sender does not send them otherwise). `false`:
  the text only grants the option under the request and does not forbid the fields otherwise, so
  the sender is not restricted. -/
  bitrateOnlyWhenRequested : Bool := true

/-- A frame only carries the optional information that was requested. -/
@[req "REQ-38415-5.4.2.1-002" "REQ-38415-5.4.2.1-003" "REQ-38415-5.4.2.1-009"]
def UlInfo.permitted (r : UlRequest) (x : UlInfo) : Prop :=
  (r.qosMonitoring = false → x.qmp = none ∧ x.dlDelay = none ∧ x.ulDelay = none) ∧
  (r.n3n9Reporting = false → x.n3n9 = none) ∧
  (r.congestionActive = false → ∀ n, x.newIe = some n → n.ulCong = none ∧ n.dlCong = none) ∧
  (r.bitrateRequested = false → r.bitrateOnlyWhenRequested = true →
    ∀ n, x.newIe = some n → n.ulAbr = none ∧ n.dlAbr = none)

/-- The congestion information that `should` be included when ECN marking or congestion
reporting is active (clause 5.4.2.1; a `should`, hence not part of `permitted`). -/
@[req "REQ-38415-5.4.2.1-007"]
def UlInfo.congestionIncluded (x : UlInfo) : Prop :=
  ∃ n, x.newIe = some n ∧ (n.ulCong.isSome = true ∨ n.dlCong.isSome = true)

/-- Removes what was not requested. -/
def UlInfo.restrict (r : UlRequest) (x : UlInfo) : UlInfo :=
  { x with
    qmp := if r.qosMonitoring then x.qmp else none
    dlDelay := if r.qosMonitoring then x.dlDelay else none
    ulDelay := if r.qosMonitoring then x.ulDelay else none
    n3n9 := if r.n3n9Reporting then x.n3n9 else none
    newIe := x.newIe.map fun n =>
      { n with
        ulCong := if r.congestionActive then n.ulCong else none
        dlCong := if r.congestionActive then n.dlCong else none
        ulAbr := if r.bitrateRequested || !r.bitrateOnlyWhenRequested then n.ulAbr else none
        dlAbr := if r.bitrateRequested || !r.bitrateOnlyWhenRequested then n.dlAbr else none } }

/-- Sender of UL PDU SESSION INFORMATION frames (NG-RAN node): sends each packet's frame
restricted to the requested information. -/
@[req "REQ-38415-5.4.2.1-001" "REQ-38415-5.4.2.1-002" "REQ-38415-5.4.2.1-003"
  "REQ-38415-5.4.2.1-005" "REQ-38415-5.4.2.1-007" "REQ-38415-5.4.2.1-009"]
def ulSender (r : UlRequest) : Machine Unit UlInfo Bytes where
  init := ()
  step s x := (s, [(x.restrict r).encode])

@[req "REQ-38415-5.4.2.1-002" "REQ-38415-5.4.2.1-003" "REQ-38415-5.4.2.1-009"]
theorem restrict_permitted (r : UlRequest) (x : UlInfo) : (x.restrict r).permitted r := by
  unfold UlInfo.permitted UlInfo.restrict
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h; simp [h]
  · intro h n hn
    cases hx : x.newIe with
    | none => simp [hx] at hn
    | some m => simp [hx] at hn; subst hn; simp [h]
  · intro h h' n hn
    cases hx : x.newIe with
    | none => simp [hx] at hn
    | some m => simp [hx] at hn; subst hn; simp [h, h']

theorem wfOpt_ite (k : Nat) (c : Bool) {o : Option Nat} (h : wfOpt k o) :
    wfOpt k (if c then o else none) := by
  cases c
  · trivial
  · exact h

theorem wfCong_ite (c : Bool) {o : Option Nat} (h : wfCong o) :
    wfCong (if c then o else none) := by
  cases c
  · trivial
  · exact h

theorem wfAbr_ite (c : Bool) {o : Option Nat} (h : wfAbr o) :
    wfAbr (if c then o else none) := by
  cases c
  · trivial
  · exact h

/-- Restricting a well-formed frame keeps it well-formed. -/
theorem restrict_wf (r : UlRequest) (x : UlInfo) (hx : x.wf) : (x.restrict r).wf := by
  obtain ⟨hq, hqmp, hd, hu, hs, hn, hnew⟩ := hx
  unfold UlInfo.restrict UlInfo.wf
  simp only []
  refine ⟨hq, ?_, wfOpt_ite 4 _ hd, wfOpt_ite 4 _ hu, hs, wfOpt_ite 4 _ hn, ?_⟩
  · cases r.qosMonitoring <;> simp [hqmp]
  · cases hn' : x.newIe with
    | none => simp
    | some n =>
      rw [hn'] at hnew
      obtain ⟨he, h1, h2, h3, h4⟩ := hnew
      simp only [Option.map_some, UlNewIe.wf]
      exact ⟨he, wfCong_ite _ h1, wfCong_ite _ h2, wfAbr_ite _ h3, wfAbr_ite _ h4⟩

/-- Successful operation of the UL procedure for a well-formed frame. -/
theorem ul_success (cfg : UpfCfg) (inv : DecodeError → List UlAction) (s : RxState) (x : UlInfo)
    (hx : x.wf) :
    (ulReceiver cfg inv).step s x.encode = ({ s with accepted := s.accepted + 1 }, ulActions cfg x) := by
  have h : UlInfo.decodeFrame x.encode = .ok (x, padding x.body.length) := by
    have := UlInfo.decodeFrame_encodeExt x hx []
    simpa [UlInfo.encode] using this
  simp [ulReceiver, h]

/-- Unsuccessful operation: an undecodable frame is not accepted. -/
theorem ul_invalid (cfg : UpfCfg) (inv : DecodeError → List UlAction) (s : RxState)
    (bs : Bytes) (e : DecodeError) (h : UlInfo.decodeFrame bs = .error e) :
    (ulReceiver cfg inv).step s bs = ({ s with invalid := s.invalid + 1 }, inv e) := by
  simp [ulReceiver, h]

/-- Duplicate elimination for redundant transport bearers (clause 5.4.2.1). -/
@[req "REQ-38415-5.4.2.1-006"]
theorem ul_sn_used (cfg : UpfCfg) (x : UlInfo) (sn : Nat) (h : x.ulSn = some sn) :
    UlAction.eliminateDuplicates x.qfi sn ∈ ulActions cfg x ↔ cfg.redundant x.qfi = true := by
  cases hr : cfg.redundant x.qfi <;> cases hnw : x.newIe <;> simp [ulActions, h, hr, hnw]

/-- Nothing is calculated when the UPF does not support the information. -/
@[req "REQ-38415-5.4.2.1-004" "REQ-38415-5.4.2.1-008" "REQ-38415-5.4.2.1-010"]
theorem ul_unsupported (cfg : UpfCfg) (x : UlInfo) (h : cfg.supported = false) :
    ulActions cfg x = (match x.ulSn with
      | some sn => if cfg.redundant x.qfi then [.eliminateDuplicates x.qfi sn] else []
      | none => []) := by
  cases hn : x.newIe <;> simp [ulActions, h, hn]

/-- The D1 indication is ignored when the UL Delay Ind. is 0. -/
@[req "REQ-38415-5.5.3.22-001"]
theorem d1_ignored (x : UlInfo) (h : x.ulDelay = none) : x.effectiveD1 = none := by
  simp [UlInfo.effectiveD1, h]

/-- Percentage with two decimals encoded by the congestion information fields
(clauses 5.5.3.25 and 5.5.3.26): whole percent and hundredths. -/
@[req "REQ-38415-5.5.3.25-001" "REQ-38415-5.5.3.25-002" "REQ-38415-5.5.3.26-001"
  "REQ-38415-5.5.3.26-002"]
def percent (v : Nat) : Nat × Nat := (v / 100, v % 100)

/-! ## Transfer of DL PDU Set Information (clause 6.4.1) -/

/-- What the NG-RAN node does with a DL PDU SET INFORMATION frame. -/
inductive SetAction where
  /-- Determine the QoS flow and QoS profile of the packet from the QFI. -/
  | qosFlow (qfi : Nat)
  /-- The PDU set information of the packet. -/
  | setInfo (x : SetInfo)
  /-- Decoder rejection reported by the invalid-frame policy. -/
  | rejected (why : DecodeError)
  deriving Repr, DecidableEq

/-- Receiver of DL PDU SET INFORMATION frames. -/
@[req "REQ-38415-6.4.1.1-001" "REQ-38415-6.4.1.1-002"]
def setReceiver (onInvalid : DecodeError → List SetAction) :
    Machine RxState Bytes SetAction where
  init := {}
  step s bs :=
    match SetInfo.decodeFrame bs with
    | .ok (x, _) => ({ s with accepted := s.accepted + 1 }, [.qosFlow x.qfi, .setInfo x])
    | .error e => ({ s with invalid := s.invalid + 1 }, onInvalid e)

/-- Successful operation of the PDU Set Information procedure. -/
@[req "REQ-38415-6.4.1.1-001" "REQ-38415-6.4.1.1-002"]
theorem set_success (inv : DecodeError → List SetAction) (s : RxState) (x : SetInfo)
    (hx : x.wf) :
    (setReceiver inv).step s x.encode =
      ({ s with accepted := s.accepted + 1 }, [.qosFlow x.qfi, .setInfo x]) := by
  have h : SetInfo.decodeFrame x.encode = .ok (x, padding x.body.length) := by
    have := SetInfo.decodeFrame_encodeExt x hx []
    simpa [SetInfo.encode] using this
  simp [setReceiver, h]

end FiveGLean.TS38415
