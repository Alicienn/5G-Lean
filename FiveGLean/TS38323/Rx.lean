/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Security
import FiveGLean.Core.Timer

/-!
# TS 38.323 clauses 5.1, 5.2.2, 5.4.1, 5.16.2: the receiving PDCP entity

In plain words: the receiver gets PDUs from RLC, possibly out of order and
possibly twice. From the short SN in the header it rebuilds the full COUNT
(it assumes the packet is within half the SN space of the first packet it is
still waiting for, RX_DELIV), decrypts and checks it, drops duplicates and
old packets, stores the rest, and hands packets to the upper layer in COUNT
order. When a gap does not fill in time (timer t-Reordering), it gives up on
the missing packets and delivers what it has.

The entity is a `TimedMachine` (docs/LTS.md) with one timer, `t-Reordering`
(clause 7.3). A value of `none` for `t-Reordering` is "infinity": the timer is
then considered running but never expires. Whether t-Reordering is running is
kept in the protocol state (`reordRunning`); the timer commands keep the
framework's clock in step with it.

Header decompression (ROHC, EHC, UDC) is outside the scope of TS 38.323
(5.7.1: "The implementation of the functionality of the ROHC framework ... is
not covered in this specification"): it is a parameter `HeaderCompression`.

Main theorems:

- `rcvdCount_eq`: the receiver's COUNT estimate equals the transmitter's COUNT
  whenever that COUNT lies within Window_Size of RX_DELIV.
- `run_delivers_in_order`: over any sequence of received PDUs (data or
  control, valid or not), t-Reordering reconfigurations and clock ticks, the
  COUNTs delivered to upper layers are strictly increasing (in order, no
  duplicate), when out-of-order delivery is not configured.
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## COUNT of a received PDU -/

/-- RCVD_HFN (5.2.2.1). `none` when it would be negative. -/
@[req "REQ-38323-5.2.2.1-001" "REQ-38323-5.2.2.1-002" "REQ-38323-5.2.2.1-003"
  "REQ-38323-5.2.2.1-004"]
def rcvdHfn (n : SnLength) (rxDeliv rcvdSn : Nat) : Option Nat :=
  let w := windowSize n
  let s := snOf n rxDeliv
  let h := hfnOf n rxDeliv
  if rcvdSn + w < s then some (h + 1)
  else if s + w ≤ rcvdSn then (if h = 0 then none else some (h - 1))
  else some h

/-- RCVD_COUNT of a received Data PDU, `[RCVD_HFN, RCVD_SN]` (5.2.2.1).
`none` when the HFN would be negative (`HFN(RX_DELIV) - 1` with
`HFN(RX_DELIV) = 0`) or when the COUNT would not fit in 32 bits (COUNT does
not wrap around, 6.3.5): such a PDU is necessarily outside the window and is
discarded (see AMB-7302). -/
@[req "REQ-38323-5.2.2.1-001" "REQ-38323-5.2.2.1-005"]
def rcvdCount (n : SnLength) (rxDeliv rcvdSn : Nat) : Option Nat :=
  match rcvdHfn n rxDeliv rcvdSn with
  | some hfn => if mkCount n hfn rcvdSn < countBound then some (mkCount n hfn rcvdSn) else none
  | none => none

theorem rcvdHfn_eq (n : SnLength) (rxDeliv count : Nat)
    (hlo : rxDeliv ≤ count + windowSize n) (hhi : count < rxDeliv + windowSize n) :
    rcvdHfn n rxDeliv (snOf n count) = some (hfnOf n count) := by
  unfold rcvdHfn
  by_cases h1 : snOf n count + windowSize n < snOf n rxDeliv
  · simp only [h1, ↓reduceIte, Option.some.injEq]
    cases n <;> simp only [windowSize, snOf, hfnOf, SnLength.modulus, SnLength.bits,
      Nat.reducePow, Nat.reduceSub] at * <;> omega
  · by_cases h2 : snOf n rxDeliv + windowSize n ≤ snOf n count
    · by_cases h3 : hfnOf n rxDeliv = 0
      · exfalso
        cases n <;> simp only [windowSize, snOf, hfnOf, SnLength.modulus, SnLength.bits,
          Nat.reducePow, Nat.reduceSub] at * <;> omega
      · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq]
        cases n <;> simp only [windowSize, snOf, hfnOf, SnLength.modulus, SnLength.bits,
          Nat.reducePow, Nat.reduceSub] at * <;> omega
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq]
      cases n <;> simp only [windowSize, snOf, hfnOf, SnLength.modulus, SnLength.bits,
        Nat.reducePow, Nat.reduceSub] at * <;> omega

/-- The receiver recovers the transmitter's COUNT from its SN whenever the
COUNT lies in `[RX_DELIV - Window_Size, RX_DELIV + Window_Size)`. -/
theorem rcvdCount_eq (n : SnLength) (rxDeliv count : Nat) (hc : count < countBound)
    (hlo : rxDeliv ≤ count + windowSize n) (hhi : count < rxDeliv + windowSize n) :
    rcvdCount n rxDeliv (snOf n count) = some count := by
  simp only [rcvdCount, rcvdHfn_eq n rxDeliv count hlo hhi, mkCount_hfn_sn, hc, ↓reduceIte]

/-! ## Header compression (abstract) -/

/-- The header compression protocols (ROHC 5.7, EHC 5.12, UDC 5.14) seen
from PDCP: a compressor applied to SDUs before integrity protection and
ciphering, a decompressor applied after deciphering and integrity
verification. Their internal state is outside TS 38.323. -/
structure HeaderCompression where
  compress : Bytes → Bytes := id
  decompress : Bytes → Bytes := id

instance : Repr HeaderCompression := ⟨fun _ _ => "<header compression protocol>"⟩
instance : Inhabited HeaderCompression := ⟨{}⟩

/-! ## State, inputs, outputs -/

/-- A PDCP SDU stored in the reception buffer. `delivered` is set when it was
already delivered out of order (`outOfOrderDelivery`). -/
structure RxEntry where
  count : Nat
  sdu : Bytes
  delivered : Bool := false
  /-- Header decompression applies: not for a sidelink SDU whose SDU Type is
  not IP (5.2.4, 6.3.12). -/
  decomp : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- State of a receiving PDCP entity (7.1). -/
@[req "REQ-38323-7.1-003" "REQ-38323-7.1-004"]
structure RxState where
  rxNext : Nat
  rxDeliv : Nat
  rxReord : Nat
  /-- Whether t-Reordering is running (7.3). -/
  reordRunning : Bool := false
  /-- Reception buffer, ascending COUNT. -/
  buf : List RxEntry := []
  /-- COUNTs considered as discarded after a PDCP SN gap report (5.16.2). -/
  disc : List Nat := []
  sec : SecurityConfig := {}
  /-- Upper layers indicate that the PDUs received on this sidelink SRB carry
  the Direct Security Mode Command, which is not ciphered (5.8, AMB-7311). -/
  dsmc : Bool := false
  released : Bool := false
  deriving Repr, Inhabited

/-- The one timer of the receiving entity (7.3). -/
inductive RxTimer where
  | tReordering
  deriving Repr, DecidableEq, Inhabited

instance : Enum RxTimer where
  all := [.tReordering]
  complete t := by cases t; simp
  nodup := by simp

/-- Requests from upper layers that trigger a PDCP status report (5.4.1). -/
inductive StatusTrigger where
  | reestablishment
  | dataRecovery
  | ulDataSwitching
  | dapsRelease (dapsSourceRelease : Bool)
  deriving Repr, DecidableEq

/-- Inputs of the receiving entity. -/
inductive RxInput where
  /-- A PDCP PDU from lower layers. -/
  | pdu (bs : Bytes)
  /-- PDCP entity re-establishment (5.1.2), with the security configuration
  provided by upper layers. PDUs that lower layers deliver because of their
  own re-establishment are given as `pdu` inputs before this one. -/
  | reestablish (sec : SecurityConfig)
  /-- PDCP data recovery requested (status report trigger only, 5.4.1). -/
  | dataRecovery
  /-- Uplink data switching requested (DAPS, 5.4.1). -/
  | ulDataSwitching
  /-- DAPS released (5.1.5, 5.4.1). -/
  | dapsRelease (dapsSourceRelease : Bool)
  /-- PDCP entity suspend (5.1.4). -/
  | suspend
  /-- PDCP entity release (5.1.3). -/
  | release
  /-- The value of t-Reordering is reconfigured (5.2.2.3). -/
  | tReorderingReconfigured
  /-- Security (re)configured by upper layers without re-establishment
  (activation, DAPS configuration 5.1.5). -/
  | setSecurity (sec : SecurityConfig)
  /-- Upper layers indicate whether the next PDUs of this sidelink SRB carry
  the Direct Security Mode Command (not ciphered, 5.8; see AMB-7311). -/
  | directSecurityModeCommand (expected : Bool)
  deriving Repr

/-- Outputs of the receiving entity. -/
inductive RxOutput where
  /-- A PDCP SDU delivered to upper layers, after header decompression. -/
  | deliver (count : Nat) (sdu : Bytes)
  /-- Integrity verification failure indicated to upper layers (5.2.2.1). -/
  | integrityFailure (count : Nat)
  /-- A PDU discarded: invalid (5.10), duplicate or outside the window (5.2.2.1). -/
  | discardPdu
  /-- Interspersed ROHC feedback for the ROHC protocol (5.7.6.2). -/
  | rohcFeedback (fb : Bytes)
  /-- EHC feedback for the EHC protocol (5.12.6.2). -/
  | ehcFeedback (fb : Bytes)
  /-- UDC feedback for the UDC protocol (5.14.5). -/
  | udcFeedback (fe : Bool)
  /-- A PDCP status report received from the peer, for the transmitting
  entity of this bearer (5.4.2). -/
  | statusReportReceived (fmc : Nat) (bitmap : Bytes)
  /-- A compiled PDCP status report, to be submitted first by the transmitting
  entity of this bearer (5.4.1). -/
  | statusReport (c : ControlPdu)
  deriving Repr, DecidableEq

/-- COUNTs of the delivered SDUs in a list of outputs. -/
def deliveredCounts : List RxOutput → List Nat :=
  List.filterMap fun o => match o with
    | .deliver c _ => some c
    | _ => none

theorem deliveredCounts_append (a b : List RxOutput) :
    deliveredCounts (a ++ b) = deliveredCounts a ++ deliveredCounts b := by
  simp [deliveredCounts]

/-! ## Reception buffer operations -/

/-- Insert an entry, keeping the buffer in ascending COUNT order. -/
def insertEntry (e : RxEntry) : List RxEntry → List RxEntry
  | [] => [e]
  | x :: xs => if e.count < x.count then e :: x :: xs else x :: insertEntry e xs

theorem mem_insertEntry {e x : RxEntry} {l : List RxEntry} :
    x ∈ insertEntry e l ↔ x = e ∨ x ∈ l := by
  induction l with
  | nil => simp [insertEntry]
  | cons y ys ih =>
    unfold insertEntry; split
    · simp
    · simp only [List.mem_cons, ih, or_left_comm]

theorem sorted_insertEntry (e : RxEntry) (l : List RxEntry)
    (hl : l.Pairwise (fun a b => a.count < b.count)) (he : ∀ x ∈ l, x.count ≠ e.count) :
    (insertEntry e l).Pairwise (fun a b => a.count < b.count) := by
  induction l with
  | nil => simp [insertEntry]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    unfold insertEntry; split
    · rename_i h
      refine List.Pairwise.cons ?_ (List.Pairwise.cons hl.1 hl.2)
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact Nat.lt_trans h (hl.1 x hx)
    · rename_i h
      have hy := he y (by simp)
      refine List.Pairwise.cons ?_ (ih hl.2 (fun x hx => he x (by simp [hx])))
      intro x hx; rcases mem_insertEntry.mp hx with rfl | hx
      · omega
      · exact hl.1 x hx

/-- The SDUs stored or considered as discarded with consecutive COUNTs from
`c`: returns the stored entries met, in ascending COUNT order, and the first
COUNT that is neither stored nor considered as discarded (5.2.2.1, 5.2.2.2,
5.16.2: "consecutively associated COUNT value(s) include COUNT value(s) of
both the stored PDCP SDU(s) and PDCP SDU(s) which are considered as
discarded"). The walk is bounded by `fuel`; the callers give one more than
the number of stored and discarded COUNTs, which is enough. -/
def consecutive (buf : List RxEntry) (disc : List Nat) : Nat → Nat → List RxEntry × Nat
  | 0, c => ([], c)
  | fuel + 1, c =>
    match buf.find? (fun e => e.count == c) with
    | some e => let r := consecutive buf disc fuel (c + 1); (e :: r.1, r.2)
    | none => if disc.contains c then consecutive buf disc fuel (c + 1) else ([], c)

theorem consecutive_spec (buf : List RxEntry) (disc : List Nat) (fuel c : Nat) :
    let r := consecutive buf disc fuel c
    c ≤ r.2 ∧ (r.1.map RxEntry.count).Pairwise (· < ·) ∧
    (∀ e ∈ r.1, c ≤ e.count ∧ e.count < r.2 ∧ e ∈ buf) ∧
    (∀ x, c ≤ x → x < r.2 → (∃ e ∈ buf, e.count = x) ∨ x ∈ disc) := by
  induction fuel generalizing c with
  | zero => simp only [consecutive]; exact ⟨Nat.le_refl _, by simp, by simp, fun x h1 h2 => by omega⟩
  | succ f ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (c + 1)
    simp only [consecutive]
    split
    · rename_i e he
      have hec : e.count = c := by
        have := List.find?_some he; simpa using this
      have hmem : e ∈ buf := List.mem_of_find?_eq_some he
      refine ⟨by omega, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, h2⟩
        intro x hx
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        have := h3 e' he'; omega
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨by omega, by omega, hmem⟩
        · have := h3 e' he'; exact ⟨by omega, this.2.1, this.2.2⟩
      · intro x hx1 hx2
        by_cases hxc : x = c
        · exact Or.inl ⟨e, hmem, by omega⟩
        · exact h4 x (by omega) hx2
    · split
      · rename_i hc
        refine ⟨by omega, h2, fun e he => ?_, ?_⟩
        · have := h3 e he; exact ⟨by omega, this.2.1, this.2.2⟩
        · intro x hx1 hx2
          by_cases hxc : x = c
          · subst hxc; exact Or.inr (by simpa using hc)
          · exact h4 x (by omega) hx2
      · exact ⟨Nat.le_refl _, by simp, by simp, fun x h1 h2 => by omega⟩

/-- Delivery outputs for a list of stored entries, skipping those already
delivered out of order, after header decompression (5.2.2.1: "after
performing header decompression, if not decompressed before"). -/
@[req "REQ-38323-5.2.2.1-015" "REQ-38323-5.2.2.2-001"]
def deliverOuts (hc : HeaderCompression) (es : List RxEntry) : List RxOutput :=
  (es.filter fun e => !e.delivered).map fun e =>
    .deliver e.count (if e.decomp then hc.decompress e.sdu else e.sdu)

theorem deliveredCounts_deliverOuts (hc : HeaderCompression) (es : List RxEntry) :
    deliveredCounts (deliverOuts hc es) = ((es.filter fun e => !e.delivered).map RxEntry.count) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [deliverOuts, List.filter_cons] at ih ⊢
    split <;> simp_all [deliveredCounts]

/-- Deliver the SDUs with consecutive COUNTs from `c` and move RX_DELIV to the
first COUNT neither delivered nor considered as discarded (5.2.2.1,
5.2.2.2, 5.16.2). Entries and discard marks below the new RX_DELIV are
dropped. -/
@[req "REQ-38323-5.2.2.1-016" "REQ-38323-5.2.2.1-017"]
def advanceFrom (hc : HeaderCompression) (st : RxState) (c : Nat) : RxState × List RxOutput :=
  let r := consecutive st.buf st.disc (st.buf.length + st.disc.length + 1) c
  ({ st with rxDeliv := r.2, buf := st.buf.filter (fun e => r.2 ≤ e.count),
             disc := st.disc.filter (fun d => r.2 ≤ d) }, deliverOuts hc r.1)

/-! ## Timer handling -/

/-- Start t-Reordering with RX_REORD = RX_NEXT (5.2.2.1, 5.2.2.2). With an
infinite value, the timer runs but never expires. -/
def startReord (cfg : PdcpConfig) (st : RxState) : RxState × List (TimerCmd RxTimer) :=
  ({ st with rxReord := st.rxNext, reordRunning := true },
   match cfg.tReordering with
   | some v => [.start .tReordering v]
   | none => [])

/-- Stop and reset t-Reordering. -/
def stopReord (st : RxState) : RxState × List (TimerCmd RxTimer) :=
  ({ st with reordRunning := false }, [.stop .tReordering])

/-- The t-Reordering steps that end 5.2.2.1 and 5.16.2: stop it if RX_DELIV
reached RX_REORD, then start it if it is not running and some SDU is
missing. Only one t-Reordering runs at a time (7.3). -/
@[req "REQ-38323-7.3-005"]
def reorderTail (cfg : PdcpConfig) (st : RxState) : RxState × List (TimerCmd RxTimer) :=
  let r1 := if st.reordRunning && st.rxReord ≤ st.rxDeliv then stopReord st else (st, [])
  if !r1.1.reordRunning && r1.1.rxDeliv < r1.1.rxNext then
    let r2 := startReord cfg r1.1
    (r2.1, r1.2 ++ r2.2)
  else r1

/-- When t-Reordering is already running and RX_DELIV < RX_REORD, it is not started again (7.3). -/
theorem reorderTail_no_double_start (cfg : PdcpConfig) (st : RxState)
    (hrun : st.reordRunning = true) (hlt : st.rxDeliv < st.rxReord) :
    reorderTail cfg st = (st, []) := by
  have hle : ¬ st.rxReord ≤ st.rxDeliv := by omega
  simp [reorderTail, hrun, hle]

/-- Stop and reset t-Reordering once RX_DELIV reaches or passes RX_REORD (5.2.2.1). -/
@[req "REQ-38323-5.2.2.1-018"]
theorem reorderTail_stops_when_caught_up (cfg : PdcpConfig) (st : RxState)
    (hrun : st.reordRunning = true) (hge : st.rxReord ≤ st.rxDeliv)
    (hnolt : ¬ st.rxDeliv < st.rxNext) :
    reorderTail cfg st = ({ st with reordRunning := false }, [.stop .tReordering]) := by
  simp [reorderTail, hrun, hge, hnolt, stopReord]

/-- Start t-Reordering with RX_REORD set to RX_NEXT when it is not running and RX_DELIV < RX_NEXT
(5.2.2.1). -/
@[req "REQ-38323-5.2.2.1-019" "REQ-38323-5.2.2.1-020"]
theorem reorderTail_starts_with_rxNext (cfg : PdcpConfig) (st : RxState) (v : Nat)
    (hrun : st.reordRunning = false) (hlt : st.rxDeliv < st.rxNext)
    (hv : cfg.tReordering = some v) :
    reorderTail cfg st =
      ({ st with rxReord := st.rxNext, reordRunning := true }, [.start .tReordering v]) := by
  simp [reorderTail, hrun, hlt, startReord, hv]

/-! ## Event handlers -/

/-- Reception of a Data PDU (5.2.2.1). `raw` is the received octet string
(its header octets are the integrity-protected header). -/
@[req "REQ-38323-5.2.2.1-006" "REQ-38323-5.2.2.1-007"]
def onData (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression) (st : RxState)
    (raw : Bytes) (p : DataPdu) : RxState × List (TimerCmd RxTimer) × List RxOutput :=
  let f := DataFormat.ofKind cfg.kind cfg.snLength
  match rcvdCount cfg.snLength st.rxDeliv p.sn with
  | none => (st, [], [.discardPdu])
  | some c =>
    let noCipher := cfg.kind.isSrb && cfg.kind.isSidelink && st.dsmc
    match unprotect cfg st.sec dir c (raw.take f.headerLen) p noCipher with
    | none => (st, [], [.integrityFailure c])
    | some sdu =>
      if c < st.rxDeliv || st.buf.any (fun e => e.count == c) then (st, [], [.discardPdu])
      else
        let ooo := cfg.outOfOrderDelivery
        let dc := cfg.kind.isUserPlane && !(cfg.kind.isSidelink && p.sduType != 0)
        let st1 := { st with buf := insertEntry ⟨c, sdu, ooo, dc⟩ st.buf,
                             rxNext := if st.rxNext ≤ c then c + 1 else st.rxNext }
        let o1 : List RxOutput :=
          if ooo then [.deliver c (if dc then hc.decompress sdu else sdu)] else []
        let r2 := if c = st1.rxDeliv then advanceFrom hc st1 st1.rxDeliv else (st1, [])
        let r3 := reorderTail cfg r2.1
        (r3.1, r3.2, o1 ++ r2.2)

/-- An integrity verification failure indicates failure for `RCVD_COUNT`, discards the PDU,
and leaves the receiving state unchanged (5.2.2.1). -/
@[req "REQ-38323-5.2.2.1-008" "REQ-38323-5.2.2.1-009"]
theorem onData_integrity_failure_discards (cfg : PdcpConfig) (dir : Direction)
    (hc : HeaderCompression) (st : RxState) (raw : Bytes) (p : DataPdu) (c : Nat)
    (hcnt : rcvdCount cfg.snLength st.rxDeliv p.sn = some c)
    (hfail : unprotect cfg st.sec dir c (raw.take (DataFormat.ofKind cfg.kind cfg.snLength).headerLen)
      p (cfg.kind.isSrb && cfg.kind.isSidelink && st.dsmc) = none) :
    onData cfg dir hc st raw p = (st, [], [.integrityFailure c]) := by
  simp [onData, hcnt, hfail]

/-- A Data PDU whose COUNT is below RX_DELIV or already stored is discarded without changing
state (5.2.2.1). -/
@[req "REQ-38323-5.2.2.1-010"]
theorem onData_duplicate_or_old_discards (cfg : PdcpConfig) (dir : Direction)
    (hc : HeaderCompression) (st : RxState) (raw : Bytes) (p : DataPdu) (c : Nat) (sdu : Bytes)
    (hcnt : rcvdCount cfg.snLength st.rxDeliv p.sn = some c)
    (hok : unprotect cfg st.sec dir c (raw.take (DataFormat.ofKind cfg.kind cfg.snLength).headerLen)
      p (cfg.kind.isSrb && cfg.kind.isSidelink && st.dsmc) = some sdu)
    (hdup : c < st.rxDeliv ∨ st.buf.any (fun e => e.count == c) = true) :
    onData cfg dir hc st raw p = (st, [], [.discardPdu]) := by
  have hb : (decide (c < st.rxDeliv) || st.buf.any (fun e => e.count == c)) = true := by
    rcases hdup with h | h <;> simp [h]
  simp [onData, hcnt, hok, hb]

/-- A valid non-duplicate Data PDU above RX_DELIV is stored in the reception buffer and
advances RX_NEXT to `c + 1` when `RX_NEXT <= c` (5.2.2.1). -/
@[req "REQ-38323-5.2.2.1-011" "REQ-38323-5.2.2.1-012" "REQ-38323-5.2.2.1-013"]
theorem onData_stores_and_updates_rxNext (cfg : PdcpConfig) (dir : Direction)
    (hc : HeaderCompression) (st : RxState) (raw : Bytes) (p : DataPdu) (c : Nat) (sdu : Bytes)
    (hcnt : rcvdCount cfg.snLength st.rxDeliv p.sn = some c)
    (hok : unprotect cfg st.sec dir c (raw.take (DataFormat.ofKind cfg.kind cfg.snLength).headerLen)
      p (cfg.kind.isSrb && cfg.kind.isSidelink && st.dsmc) = some sdu)
    (hge : st.rxDeliv ≤ c) (hnew : st.buf.any (fun e => e.count == c) = false)
    (hne : c ≠ st.rxDeliv) (hnx : st.rxNext ≤ c) :
    let st' := (onData cfg dir hc st raw p).1
    st'.rxNext = c + 1 ∧
      ∃ e ∈ st'.buf, e.count = c ∧ e.sdu = sdu := by
  have hnotlt : ¬ c < st.rxDeliv := by omega
  have hbuf : ∀ r : RxState,
      (reorderTail cfg r).1.rxNext = r.rxNext ∧ (reorderTail cfg r).1.buf = r.buf := by
    intro r; unfold reorderTail
    split <;> dsimp only <;> split <;> simp [stopReord, startReord]
  have ⟨hrx, hbf⟩ := hbuf { st with
      buf := insertEntry ⟨c, sdu, cfg.outOfOrderDelivery,
        cfg.kind.isUserPlane && !(cfg.kind.isSidelink && p.sduType != 0)⟩ st.buf,
      rxNext := c + 1 }
  refine ⟨?_, ?_⟩
  · simpa [onData, hcnt, hok, hnotlt, hnew, hne, hnx] using hrx
  · refine ⟨⟨c, sdu, cfg.outOfOrderDelivery,
        cfg.kind.isUserPlane && !(cfg.kind.isSidelink && p.sduType != 0)⟩, ?_, rfl, rfl⟩
    simp only [onData, hcnt, hok, hnotlt, hnew, hne, hnx, ↓reduceIte, Bool.or_false,
      decide_false, Bool.false_eq_true]
    rw [hbf]
    exact mem_insertEntry.mpr (Or.inl rfl)

/-- When `outOfOrderDelivery` is configured, a valid non-duplicate Data PDU is delivered
immediately after optional header decompression (5.2.2.1). -/
@[req "REQ-38323-5.2.2.1-014"]
theorem onData_outOfOrder_delivers (cfg : PdcpConfig) (dir : Direction)
    (hc : HeaderCompression) (st : RxState) (raw : Bytes) (p : DataPdu) (c : Nat) (sdu : Bytes)
    (hcnt : rcvdCount cfg.snLength st.rxDeliv p.sn = some c)
    (hok : unprotect cfg st.sec dir c (raw.take (DataFormat.ofKind cfg.kind cfg.snLength).headerLen)
      p (cfg.kind.isSrb && cfg.kind.isSidelink && st.dsmc) = some sdu)
    (hge : st.rxDeliv ≤ c) (hnew : st.buf.any (fun e => e.count == c) = false)
    (hne : c ≠ st.rxDeliv) (hooo : cfg.outOfOrderDelivery = true) :
    (onData cfg dir hc st raw p).2.2 =
      [.deliver c (if cfg.kind.isUserPlane && !(cfg.kind.isSidelink && p.sduType != 0)
                   then hc.decompress sdu else sdu)] := by
  have hnotlt : ¬ c < st.rxDeliv := by omega
  simp [onData, hcnt, hok, hnotlt, hnew, hne, hooo]

/-- On sidelink DRBs, header decompression is applied only when SDU Type is IP (`0`) and
skipped for non-IP SDU types (5.2.4, 6.3.12). -/
@[req "REQ-38323-5.2.4-001" "REQ-38323-5.2.4-002" "REQ-38323-6.3.12-001"]
theorem onData_sidelink_ip_decomp (cfg : PdcpConfig) (dir : Direction)
    (hc : HeaderCompression) (st : RxState) (raw : Bytes) (p : DataPdu) (c : Nat) (sdu : Bytes)
    (hsl : cfg.kind.isSidelink = true) (hup : cfg.kind.isUserPlane = true)
    (hcnt : rcvdCount cfg.snLength st.rxDeliv p.sn = some c)
    (hok : unprotect cfg st.sec dir c (raw.take (DataFormat.ofKind cfg.kind cfg.snLength).headerLen)
      p (cfg.kind.isSrb && cfg.kind.isSidelink && st.dsmc) = some sdu)
    (hge : st.rxDeliv ≤ c) (hnew : st.buf.any (fun e => e.count == c) = false)
    (hne : c ≠ st.rxDeliv) (hooo : cfg.outOfOrderDelivery = true) :
    (onData cfg dir hc st raw p).2.2 =
      [.deliver c (if p.sduType == 0 then hc.decompress sdu else sdu)] := by
  have h := onData_outOfOrder_delivers cfg dir hc st raw p c sdu hcnt hok hge hnew hne hooo
  rw [h, hsl, hup]
  cases hb : p.sduType == 0 <;> simp_all

/-- Expiry of t-Reordering (5.2.2.2). -/
@[req "REQ-38323-5.2.2.2-001" "REQ-38323-5.2.2.2-002"]
def onReorderingExpiry (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState) :
    RxState × List (TimerCmd RxTimer) × List RxOutput :=
  if !st.reordRunning then (st, [], [])
  else
    let below := st.buf.filter fun e => e.count < st.rxReord
    let r := advanceFrom hc st st.rxReord
    let st1 : RxState := { r.1 with reordRunning := false }
    let o := deliverOuts hc below ++ r.2
    if st1.rxDeliv < st1.rxNext then
      let r2 := startReord cfg st1
      (r2.1, r2.2, o)
    else (st1, [], o)

/-- On t-Reordering expiry, after delivering SDUs below RX_REORD, the entity delivers
consecutive stored SDUs starting from RX_REORD and sets RX_DELIV to the first gap (5.2.2.2). -/
@[req "REQ-38323-5.2.2.2-003" "REQ-38323-5.2.2.2-004"]
theorem onReorderingExpiry_advances_from_reord (cfg : PdcpConfig) (hc : HeaderCompression)
    (st : RxState) (hrun : st.reordRunning = true) :
    let r := onReorderingExpiry cfg hc st
    let a := advanceFrom hc st st.rxReord
    r.1.rxDeliv = a.1.rxDeliv ∧
    r.2.2 = deliverOuts hc (st.buf.filter fun e => e.count < st.rxReord) ++ a.2 := by
  simp only [onReorderingExpiry, hrun, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> simp [startReord]

/-- If RX_DELIV remains below RX_NEXT after t-Reordering expiry, RX_REORD is set to RX_NEXT
and t-Reordering is restarted (5.2.2.2). -/
@[req "REQ-38323-5.2.2.2-005" "REQ-38323-5.2.2.2-006"]
theorem onReorderingExpiry_restarts_timer (cfg : PdcpConfig) (hc : HeaderCompression)
    (st : RxState) (v : Nat) (hrun : st.reordRunning = true) (hv : cfg.tReordering = some v)
    (hlt : (advanceFrom hc st st.rxReord).1.rxDeliv < (advanceFrom hc st st.rxReord).1.rxNext) :
    (onReorderingExpiry cfg hc st).1.rxReord = st.rxNext ∧
    (onReorderingExpiry cfg hc st).1.reordRunning = true ∧
    (onReorderingExpiry cfg hc st).2.1 = [.start .tReordering v] := by
  have hnext : (advanceFrom hc st st.rxReord).1.rxNext = st.rxNext := rfl
  simp only [onReorderingExpiry, hrun, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hnext] at hlt ⊢
  simp [hlt, startReord, hv]

/-- The COUNTs considered as discarded by a PDCP SN gap report: FDC and the
COUNTs whose bit is set in the Discard Bitmap (5.16.2, table 6.3.16-1). -/
@[req "REQ-38323-5.16.2-002"]
def gapCounts (fdc : Nat) (bm : Bytes) : List Nat := fdc :: bitmapCounts fdc bm

/-- Reception of a PDCP SN gap report (5.16.2). -/
@[req "REQ-38323-5.16.2-001" "REQ-38323-5.16.2-003"]
def onGapReport (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState) (fdc : Nat)
    (bm : Bytes) : RxState × List (TimerCmd RxTimer) × List RxOutput :=
  let ds := gapCounts fdc bm
  let mx := ds.foldl max fdc
  if st.rxDeliv ≤ mx then
    let st1 := { st with rxNext := if st.rxNext ≤ mx then mx + 1 else st.rxNext,
                         disc := st.disc ++ ds.filter (fun d => st.rxDeliv ≤ d) }
    let r2 := if ds.contains st.rxDeliv then advanceFrom hc st1 st1.rxDeliv else (st1, [])
    let r3 := reorderTail cfg r2.1
    (r3.1, r3.2, r2.2)
  else (st, [], [])

/-- When a gap report includes RX_DELIV, consecutive stored and discarded SDUs from RX_DELIV
are delivered and RX_DELIV advances past them (5.16.2). -/
@[req "REQ-38323-5.16.2-004" "REQ-38323-5.16.2-005"]
theorem onGapReport_advances_rxDeliv (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState)
    (fdc : Nat) (bm : Bytes) (hle : st.rxDeliv ≤ (gapCounts fdc bm).foldl max fdc)
    (hmem : (gapCounts fdc bm).contains st.rxDeliv = true) :
    let ds := gapCounts fdc bm
    let mx := ds.foldl max fdc
    let st1 : RxState := { st with rxNext := if st.rxNext ≤ mx then mx + 1 else st.rxNext,
                                   disc := st.disc ++ ds.filter (fun d => st.rxDeliv ≤ d) }
    let a := advanceFrom hc st1 st1.rxDeliv
    (onGapReport cfg hc st fdc bm).1.rxDeliv = a.1.rxDeliv ∧
    (onGapReport cfg hc st fdc bm).2.2 = a.2 := by
  have hrt : ∀ r : RxState, (reorderTail cfg r).1.rxDeliv = r.rxDeliv := by
    intro r; unfold reorderTail
    split <;> dsimp only <;> split <;> simp [stopReord, startReord]
  simp only [onGapReport, hle, hmem, ↓reduceIte]
  exact ⟨hrt _, trivial⟩

/-- If RX_DELIV reaches RX_REORD after processing a gap report (and catches up to RX_NEXT),
t-Reordering is stopped and reset (5.16.2). -/
@[req "REQ-38323-5.16.2-006"]
theorem onGapReport_reordering_stop (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState)
    (fdc : Nat) (bm : Bytes) (hrun : st.reordRunning = true)
    (hle : st.rxDeliv ≤ (gapCounts fdc bm).foldl max fdc)
    (hmem : (gapCounts fdc bm).contains st.rxDeliv = true)
    (hstop : st.rxReord ≤ (advanceFrom hc
        { st with rxNext := if st.rxNext ≤ (gapCounts fdc bm).foldl max fdc
                            then (gapCounts fdc bm).foldl max fdc + 1 else st.rxNext,
                  disc := st.disc ++ (gapCounts fdc bm).filter (fun d => st.rxDeliv ≤ d) }
        st.rxDeliv).1.rxDeliv)
    (hnolt : ¬ (advanceFrom hc
        { st with rxNext := if st.rxNext ≤ (gapCounts fdc bm).foldl max fdc
                            then (gapCounts fdc bm).foldl max fdc + 1 else st.rxNext,
                  disc := st.disc ++ (gapCounts fdc bm).filter (fun d => st.rxDeliv ≤ d) }
        st.rxDeliv).1.rxDeliv <
      (if st.rxNext ≤ (gapCounts fdc bm).foldl max fdc
       then (gapCounts fdc bm).foldl max fdc + 1 else st.rxNext)) :
    (onGapReport cfg hc st fdc bm).1.reordRunning = false ∧
    (onGapReport cfg hc st fdc bm).2.1 = [.stop .tReordering] := by
  simp only [onGapReport, hle, hmem, ↓reduceIte]
  let st1 : RxState :=
    { st with rxNext := if st.rxNext ≤ (gapCounts fdc bm).foldl max fdc
                        then (gapCounts fdc bm).foldl max fdc + 1 else st.rxNext,
              disc := st.disc ++ (gapCounts fdc bm).filter (fun d => st.rxDeliv ≤ d) }
  have hrr : (advanceFrom hc st1 st.rxDeliv).1.reordRunning = true := hrun
  have hre : (advanceFrom hc st1 st.rxDeliv).1.rxReord = st.rxReord := rfl
  have hnx : (advanceFrom hc st1 st.rxDeliv).1.rxNext = st1.rxNext := rfl
  change (reorderTail cfg (advanceFrom hc st1 st.rxDeliv).1).1.reordRunning = false ∧
         (reorderTail cfg (advanceFrom hc st1 st.rxDeliv).1).2 = [.stop .tReordering]
  unfold reorderTail
  have hstop' : st.rxReord ≤ (advanceFrom hc st1 st.rxDeliv).1.rxDeliv := hstop
  have hnolt' : ¬ (advanceFrom hc st1 st.rxDeliv).1.rxDeliv < st1.rxNext := hnolt
  simp [hrr, hre, hnx, hstop', hnolt', stopReord]

/-- If t-Reordering is not running and RX_DELIV < RX_NEXT after a gap report, RX_REORD is set
to RX_NEXT and t-Reordering is started (5.16.2). -/
@[req "REQ-38323-5.16.2-007" "REQ-38323-5.16.2-008"]
theorem onGapReport_reordering_start (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState)
    (fdc : Nat) (bm : Bytes) (v : Nat) (hrun : st.reordRunning = false)
    (hv : cfg.tReordering = some v)
    (hle : st.rxDeliv ≤ (gapCounts fdc bm).foldl max fdc)
    (hmiss : (gapCounts fdc bm).contains st.rxDeliv = false)
    (hlt : st.rxDeliv < (if st.rxNext ≤ (gapCounts fdc bm).foldl max fdc
                         then (gapCounts fdc bm).foldl max fdc + 1 else st.rxNext)) :
    (onGapReport cfg hc st fdc bm).1.rxReord =
      (if st.rxNext ≤ (gapCounts fdc bm).foldl max fdc
       then (gapCounts fdc bm).foldl max fdc + 1 else st.rxNext) ∧
    (onGapReport cfg hc st fdc bm).1.reordRunning = true ∧
    (onGapReport cfg hc st fdc bm).2.1 = [.start .tReordering v] := by
  have hmiss' : st.rxDeliv ∉ gapCounts fdc bm := by
    simpa [List.contains_eq_mem] using hmiss
  simp only [onGapReport, hle, ↓reduceIte, List.contains_eq_mem, hmiss']
  simp [reorderTail, hrun, hlt, startReord, hv]

/-- Reception of a PDU from lower layers: Data PDUs (5.2.2.1), Control PDUs
(5.4.2, 5.7.6.2, 5.12.6.2, 5.14.5, 5.16.2), invalid PDUs (5.10). -/
def onPdu (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression) (st : RxState)
    (raw : Bytes) : RxState × List (TimerCmd RxTimer) × List RxOutput :=
  let f := DataFormat.ofKind cfg.kind cfg.snLength
  match decodePdu f cfg.macIPresent raw with
  | .error _ => (st, [], [.discardPdu])
  | .ok (.data p) => onData cfg dir hc st raw p
  | .ok (.control c) =>
    if !c.applicable cfg.kind then (st, [], [.discardPdu])
    else match c with
      | .rohcFeedback fb => (st, [], [.rohcFeedback fb])
      | .ehcFeedback fb => (st, [], [.ehcFeedback fb])
      | .udcFeedback fe => (st, [], [.udcFeedback fe])
      | .statusReport fmc bm => (st, [], [.statusReportReceived fmc bm])
      | .snGapReport fdc bm => onGapReport cfg hc st fdc bm

/-- A PDU that fails decoding (invalid or reserved values) is discarded without changing state
(5.10). -/
@[req "REQ-38323-5.10-001" "REQ-38323-5.10-002"]
theorem onPdu_invalid_discards (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression)
    (st : RxState) (raw : Bytes) (err : DecodeError)
    (h : decodePdu (DataFormat.ofKind cfg.kind cfg.snLength) cfg.macIPresent raw = .error err) :
    onPdu cfg dir hc st raw = (st, [], [.discardPdu]) := by
  simp [onPdu, h]

/-- An applicable ROHC feedback Control PDU is delivered to the ROHC protocol without
deciphering or modifying state (5.7.6.2). -/
@[req "REQ-38323-5.7.6.2-001" "REQ-38323-5.7.6.2-002"]
theorem onPdu_rohcFeedback_bypass (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression)
    (st : RxState) (raw fb : Bytes)
    (h : decodePdu (DataFormat.ofKind cfg.kind cfg.snLength) cfg.macIPresent raw =
      .ok (.control (.rohcFeedback fb)))
    (happ : (ControlPdu.rohcFeedback fb).applicable cfg.kind = true) :
    onPdu cfg dir hc st raw = (st, [], [.rohcFeedback fb]) := by
  simp [onPdu, h, happ]

/-- An applicable EHC feedback Control PDU is delivered to the EHC protocol without
deciphering or integrity verification (5.12.6.2). -/
@[req "REQ-38323-5.12.6.2-001" "REQ-38323-5.12.6.2-002"]
theorem onPdu_ehcFeedback_bypass (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression)
    (st : RxState) (raw fb : Bytes)
    (h : decodePdu (DataFormat.ofKind cfg.kind cfg.snLength) cfg.macIPresent raw =
      .ok (.control (.ehcFeedback fb)))
    (happ : (ControlPdu.ehcFeedback fb).applicable cfg.kind = true) :
    onPdu cfg dir hc st raw = (st, [], [.ehcFeedback fb]) := by
  simp [onPdu, h, happ]

/-- An applicable UDC feedback Control PDU is delivered to the UDC protocol without
deciphering or integrity verification (5.14.5). -/
@[req "REQ-38323-5.14.5-001" "REQ-38323-5.14.5-002"]
theorem onPdu_udcFeedback_bypass (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression)
    (st : RxState) (raw : Bytes) (fe : Bool)
    (h : decodePdu (DataFormat.ofKind cfg.kind cfg.snLength) cfg.macIPresent raw =
      .ok (.control (.udcFeedback fe)))
    (happ : (ControlPdu.udcFeedback fe).applicable cfg.kind = true) :
    onPdu cfg dir hc st raw = (st, [], [.udcFeedback fe]) := by
  simp [onPdu, h, happ]

/-- An applicable PDCP status report Control PDU is forwarded to the transmitting entity
without modifying receiving state (5.4.2). -/
@[req "REQ-38323-5.4.2-001"]
theorem onPdu_statusReport_received (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression)
    (st : RxState) (raw bm : Bytes) (fmc : Nat)
    (h : decodePdu (DataFormat.ofKind cfg.kind cfg.snLength) cfg.macIPresent raw =
      .ok (.control (.statusReport fmc bm)))
    (happ : (ControlPdu.statusReport fmc bm).applicable cfg.kind = true) :
    onPdu cfg dir hc st raw = (st, [], [.statusReportReceived fmc bm]) := by
  simp [onPdu, h, happ]

/-! ## Status report (5.4.1) -/

/-- Whether an upper-layer request triggers a PDCP status report (5.4.1). -/
def statusTriggered (cfg : PdcpConfig) (t : StatusTrigger) : Bool :=
  match cfg.kind with
  | .drb true => cfg.statusReportRequired &&
      match t with
      | .reestablishment | .dataRecovery | .ulDataSwitching => true
      | .dapsRelease r => r
  | .drb false => cfg.statusReportRequired && t == .ulDataSwitching
  | .slDrbUnicast true => t == .reestablishment
  | .mrb true => cfg.statusReportRequired && (t == .reestablishment || t == .dataRecovery)
  | _ => false

/-- For AM DRBs with `statusReportRequired`, re-establishment and data recovery trigger a
PDCP status report (5.4.1). -/
@[req "REQ-38323-5.4.1-001" "REQ-38323-5.4.1-002" "REQ-38323-5.4.1-003"]
theorem statusTriggered_amDrb_reestab_recovery (cfg : PdcpConfig) (hk : cfg.kind = .drb true) :
    statusTriggered cfg .reestablishment = cfg.statusReportRequired ∧
    statusTriggered cfg .dataRecovery = cfg.statusReportRequired := by
  simp [statusTriggered, hk]

/-- For AM DRBs with `statusReportRequired`, uplink data switching and DAPS release with
`daps-SourceRelease` trigger a PDCP status report (5.4.1). -/
@[req "REQ-38323-5.4.1-004" "REQ-38323-5.4.1-005"]
theorem statusTriggered_amDrb_daps (cfg : PdcpConfig) (hk : cfg.kind = .drb true) (r : Bool) :
    statusTriggered cfg .ulDataSwitching = cfg.statusReportRequired ∧
    statusTriggered cfg (.dapsRelease r) = (cfg.statusReportRequired && r) := by
  simp [statusTriggered, hk]

/-- For UM DRBs with `statusReportRequired`, only uplink data switching triggers a PDCP status
report (5.4.1). -/
@[req "REQ-38323-5.4.1-006" "REQ-38323-5.4.1-007"]
theorem statusTriggered_umDrb (cfg : PdcpConfig) (hk : cfg.kind = .drb false) (t : StatusTrigger) :
    statusTriggered cfg t = (cfg.statusReportRequired && (t == .ulDataSwitching)) := by
  simp [statusTriggered, hk]

/-- For sidelink AM DRBs, re-establishment triggers a PDCP status report (5.4.1). -/
@[req "REQ-38323-5.4.1-008" "REQ-38323-5.4.1-009"]
theorem statusTriggered_slAmDrb (cfg : PdcpConfig) (hk : cfg.kind = .slDrbUnicast true)
    (t : StatusTrigger) :
    statusTriggered cfg t = (t == .reestablishment) := by
  simp [statusTriggered, hk]

/-- For AM MRBs with `statusReportRequired`, re-establishment and data recovery trigger a PDCP
status report (5.4.1). -/
@[req "REQ-38323-5.4.1-010" "REQ-38323-5.4.1-011" "REQ-38323-5.4.1-012"]
theorem statusTriggered_amMrb (cfg : PdcpConfig) (hk : cfg.kind = .mrb true) (t : StatusTrigger) :
    statusTriggered cfg t =
      (cfg.statusReportRequired && (t == .reestablishment || t == .dataRecovery)) := by
  simp [statusTriggered, hk]

/-- Maximum size of a PDCP Control PDU carrying a status report (5.4.1). -/
def maxStatusPduSize : Nat := 9000

/-- Compiles a PDCP status report (5.4.1): FMC = RX_DELIV; if RX_DELIV <
RX_NEXT, a Bitmap from RX_DELIV + 1 up to the last out-of-sequence SDU stored,
rounded up to whole octets, cut so that the PDU is at most 9000 octets; a bit
is 1 for an SDU that has been received (stored). The optional marking of SDUs
whose decompression failed is not used (see AMB-7305). -/
@[req "REQ-38323-5.4.1-013" "REQ-38323-5.4.1-014"]
def compileStatusReport (st : RxState) : ControlPdu :=
  if st.rxDeliv < st.rxNext then
    let last := st.buf.foldl (fun m e => max m e.count) st.rxDeliv
    let nbits := min (last - st.rxDeliv) (8 * (maxStatusPduSize - 5))
    let bits := (List.range nbits).map fun i =>
      st.buf.any fun e => e.count == st.rxDeliv + i + 1
    .statusReport (st.rxDeliv % 2 ^ 32) (bitsToBytes bits)
  else .statusReport (st.rxDeliv % 2 ^ 32) []

/-- Byte length bound for `bitsToBytes`: `n` bits fit in `(n + 7) / 8` octets. -/
theorem bitsToBytes_len_le : ∀ (bs : List Bool), (bitsToBytes bs).length ≤ (bs.length + 7) / 8
  | [] => by simp [bitsToBytes]
  | b :: bs' => by
    rw [bitsToBytes]
    simp only [List.length_cons]
    have hih := bitsToBytes_len_le ((b :: bs').drop 8)
    simp only [List.length_drop, List.length_cons] at hih
    omega
termination_by bs => bs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The compiled status report encodes FMC = RX_DELIV mod 2^32 and caps its bitmap to
`maxStatusPduSize - 5` octets, with bit `i` set iff COUNT `RX_DELIV + i + 1` is stored (5.4.1). -/
@[req "REQ-38323-5.4.1-015" "REQ-38323-5.4.1-016" "REQ-38323-5.4.1-017"]
theorem compileStatusReport_bitmap_spec (st : RxState) (i : Nat)
    (hlt : st.rxDeliv < st.rxNext)
    (hi : i < min (st.buf.foldl (fun m e => max m e.count) st.rxDeliv - st.rxDeliv)
        (8 * (maxStatusPduSize - 5))) :
    let last := st.buf.foldl (fun m e => max m e.count) st.rxDeliv
    let nbits := min (last - st.rxDeliv) (8 * (maxStatusPduSize - 5))
    let bits := (List.range nbits).map fun j =>
      st.buf.any fun e => e.count == st.rxDeliv + j + 1
    compileStatusReport st = .statusReport (st.rxDeliv % 2 ^ 32) (bitsToBytes bits) ∧
    (bitsToBytes bits).length ≤ maxStatusPduSize - 5 ∧
    bits[i]! = st.buf.any (fun e => e.count == st.rxDeliv + i + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [compileStatusReport, hlt]
  · have hlen := bitsToBytes_len_le ((List.range
        (min (st.buf.foldl (fun m e => max m e.count) st.rxDeliv - st.rxDeliv)
          (8 * (maxStatusPduSize - 5)))).map fun j =>
        st.buf.any fun e => e.count == st.rxDeliv + j + 1)
    simp only [List.length_map, List.length_range] at hlen
    have hmin : min (st.buf.foldl (fun m e => max m e.count) st.rxDeliv - st.rxDeliv)
        (8 * (maxStatusPduSize - 5)) ≤ 8 * (maxStatusPduSize - 5) := Nat.min_le_right _ _
    unfold maxStatusPduSize at hmin hlen ⊢
    omega
  · simp [hi]

/-- Deliver all stored SDUs in ascending COUNT order (5.1.2, 5.1.3, 5.1.4). -/
def deliverAll (hc : HeaderCompression) (st : RxState) : List RxOutput :=
  deliverOuts hc st.buf

/-- PDCP entity re-establishment, receiving side (5.1.2). -/
@[req "REQ-38323-5.1.2-001" "REQ-38323-5.1.2-002" "REQ-38323-5.1.2-013"]
def onReestablish (cfg : PdcpConfig) (init : InitialValues) (hc : HeaderCompression)
    (st : RxState) (sec : SecurityConfig) : RxState × List (TimerCmd RxTimer) × List RxOutput :=
  let k := cfg.kind
  let isUm := match k with
    | .drb false | .mrb false | .slDrbUnicast false => true
    | _ => false
  -- for SRBs, discard all stored PDCP SDUs and PDCP PDUs
  let st0 := if k.isSrb then { st with buf := [] } else st
  -- for SRBs, UM DRBs and UM MRBs, stop and reset t-Reordering
  let r1 := if (k.isSrb || isUm) && st0.reordRunning then stopReord st0 else (st0, [])
  -- for UM DRBs and UM MRBs, deliver all stored PDCP SDUs
  let o1 := if isUm then deliverAll hc r1.1 else []
  let st2 := if isUm then { r1.1 with buf := [], disc := [] } else r1.1
  -- set RX_NEXT and RX_DELIV to the initial value
  let reset := k.isSrb || (match k with | .drb false | .slDrbUnicast false => true | _ => false) ||
    (k.isMrb && cfg.initialRxDelivConfigured)
  let st3 := if reset then { st2 with rxNext := init.rxNext, rxDeliv := init.rxDeliv } else st2
  let st4 := { st3 with sec := sec }
  let o2 := if statusTriggered cfg .reestablishment then [.statusReport (compileStatusReport st4)]
    else []
  (st4, r1.2, o1 ++ o2)

/-- Re-establishment stops and resets t-Reordering for SRBs when it is running (5.1.2). -/
@[req "REQ-38323-5.1.2-015"]
theorem onReestablish_stops_reordering (cfg : PdcpConfig) (init : InitialValues)
    (hc : HeaderCompression) (st : RxState) (sec : SecurityConfig)
    (hsrb : cfg.kind = .srb) (hrun : st.reordRunning = true) :
    (onReestablish cfg init hc st sec).1.reordRunning = false ∧
    (onReestablish cfg init hc st sec).2.1 = [.stop .tReordering] := by
  simp [onReestablish, hsrb, hrun, RbKind.isSrb, RbKind.isMrb, stopReord, statusTriggered]

/-- Re-establishment installs the ciphering and integrity protection configuration provided by
upper layers (5.1.2). -/
@[req "REQ-38323-5.1.2-016" "REQ-38323-5.1.2-017"]
theorem onReestablish_applies_security (cfg : PdcpConfig) (init : InitialValues)
    (hc : HeaderCompression) (st : RxState) (sec : SecurityConfig) :
    (onReestablish cfg init hc st sec).1.sec = sec := rfl

/-- Re-establishment emits a compiled PDCP status report when `statusTriggered` holds (5.4.1). -/
@[req "REQ-38323-5.4.1-018"]
theorem onReestablish_emits_statusReport (cfg : PdcpConfig) (init : InitialValues)
    (hc : HeaderCompression) (st : RxState) (sec : SecurityConfig)
    (hk : cfg.kind = .drb true) (hr : cfg.statusReportRequired = true) :
    (onReestablish cfg init hc st sec).2.2 =
      [.statusReport (compileStatusReport { st with sec := sec })] := by
  simp [onReestablish, hk, hr, RbKind.isSrb, RbKind.isMrb, statusTriggered]

/-- PDCP entity suspend, receiving side (5.1.4). -/
@[req "REQ-38323-5.1.4-004" "REQ-38323-5.1.4-005" "REQ-38323-5.1.4-006" "REQ-38323-5.1.4-007"]
def onSuspend (init : InitialValues) (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState) :
    RxState × List (TimerCmd RxTimer) × List RxOutput :=
  let r1 := if st.reordRunning then stopReord st else (st, [])
  let o := deliverAll hc r1.1
  let st2 := { r1.1 with buf := [], disc := [] }
  let st3 := if cfg.kind.isMrb then st2 else { st2 with rxNext := init.rxNext, rxDeliv := init.rxDeliv }
  (st3, r1.2, o)

/-- Suspend stops t-Reordering, delivers all stored SDUs, and resets RX_NEXT and RX_DELIV for
non-MRB bearers (5.1.4). -/
theorem onSuspend_resets_nonMrb (init : InitialValues) (cfg : PdcpConfig) (hc : HeaderCompression)
    (st : RxState) (hnm : cfg.kind.isMrb = false) :
    let r := onSuspend init cfg hc st
    r.1.reordRunning = false ∧ r.1.rxNext = init.rxNext ∧ r.1.rxDeliv = init.rxDeliv ∧
    r.2.2 = deliverAll hc st := by
  cases hr : st.reordRunning <;> simp [onSuspend, hnm, hr, stopReord, deliverAll]

/-- PDCP entity release, receiving side (5.1.3): deliver stored SDUs of
DRBs and MRBs, then release the entity. -/
@[req "REQ-38323-5.1.3-001" "REQ-38323-5.1.3-003"]
def onRelease (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState) :
    RxState × List (TimerCmd RxTimer) × List RxOutput :=
  let o := match cfg.kind with
    | .drb _ | .mrb _ => deliverAll hc st
    | _ => []
  ({ st with buf := [], disc := [], released := true, reordRunning := false },
   [.stop .tReordering], o)

/-- Release marks the entity released, stops t-Reordering, and clears buffered SDUs (5.1.3). -/
theorem onRelease_marks_released (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState) :
    (onRelease cfg hc st).1.released = true ∧
    (onRelease cfg hc st).1.reordRunning = false ∧
    (onRelease cfg hc st).1.buf = [] := by
  simp [onRelease]

/-- Reconfiguration of the t-Reordering value while it runs (5.2.2.3). -/
@[req "REQ-38323-5.2.2.3-001" "REQ-38323-5.2.2.3-002" "REQ-38323-5.2.2.3-003"]
def onReconfig (cfg : PdcpConfig) (st : RxState) : RxState × List (TimerCmd RxTimer) × List RxOutput :=
  if st.reordRunning then
    let r := startReord cfg { st with reordRunning := false }
    (r.1, .stop .tReordering :: r.2, [])
  else (st, [], [])

/-- Reconfiguring t-Reordering while running updates RX_REORD to RX_NEXT and stops then restarts
the timer (5.2.2.3). -/
theorem onReconfig_updates_and_restarts (cfg : PdcpConfig) (st : RxState) (v : Nat)
    (hrun : st.reordRunning = true) (hv : cfg.tReordering = some v) :
    (onReconfig cfg st).1.rxReord = st.rxNext ∧
    (onReconfig cfg st).2.1 = [.stop .tReordering, .start .tReordering v] := by
  simp [onReconfig, hrun, startReord, hv]

/-- The status report output for an upper-layer request (5.4.1). -/
def statusOut (cfg : PdcpConfig) (st : RxState) (t : StatusTrigger) : List RxOutput :=
  if statusTriggered cfg t then [.statusReport (compileStatusReport st)] else []

/-- The receiving entity's handler. A released entity ignores everything. -/
@[req "REQ-38323-5.1.1-001" "REQ-38323-5.1.1-004" "REQ-38323-7.3-003" "REQ-38323-7.3-004"]
def rxHandle (cfg : PdcpConfig) (init : InitialValues) (dir : Direction) (hc : HeaderCompression)
    (_ctx : TCtx RxTimer) (st : RxState) (e : TEvent RxInput RxTimer) :
    RxState × List (TimerCmd RxTimer) × List RxOutput :=
  if st.released then (st, [], [])
  else match e with
    | .input (.pdu bs) => onPdu cfg dir hc st bs
    | .input (.reestablish sec) => onReestablish cfg init hc st sec
    | .input .dataRecovery => (st, [], statusOut cfg st .dataRecovery)
    | .input .ulDataSwitching => (st, [], statusOut cfg st .ulDataSwitching)
    | .input (.dapsRelease r) => (st, [], statusOut cfg st (.dapsRelease r))
    | .input .suspend => onSuspend init cfg hc st
    | .input .release => onRelease cfg hc st
    | .input .tReorderingReconfigured => onReconfig cfg st
    | .input (.setSecurity sec) => ({ st with sec := sec }, [], [])
    | .input (.directSecurityModeCommand b) => ({ st with dsmc := b }, [], [])
    | .expiry .tReordering => onReorderingExpiry cfg hc st

/-- Initial state of a receiving entity (5.1.1: state variables set to their
initial values). -/
@[req "REQ-38323-5.1.1-002" "REQ-38323-5.1.1-003"]
def rxInit (init : InitialValues) (sec : SecurityConfig) : RxState :=
  { rxNext := init.rxNext, rxDeliv := init.rxDeliv, rxReord := init.rxReord, sec := sec }

/-- `rxInit` initializes RX_NEXT, RX_DELIV, and RX_REORD to the configured initial values (5.1.1). -/
theorem rxInit_sets_vars (init : InitialValues) (sec : SecurityConfig) :
    (rxInit init sec).rxNext = init.rxNext ∧
    (rxInit init sec).rxDeliv = init.rxDeliv ∧
    (rxInit init sec).rxReord = init.rxReord := by
  simp [rxInit]

/-- The receiving PDCP entity as a timed machine. -/
def rxMachine (cfg : PdcpConfig) (init : InitialValues) (dir : Direction) (hc : HeaderCompression)
    (sec : SecurityConfig) : TimedMachine RxState RxInput RxOutput RxTimer where
  init := rxInit init sec
  handle := rxHandle cfg init dir hc

/-! ## In-order delivery -/

/-- Invariant of the receiving entity: the buffer is sorted and lies in
`[RX_DELIV, RX_NEXT)`, so do the COUNTs considered as discarded, and a
running t-Reordering has `RX_DELIV <= RX_REORD <= RX_NEXT`. -/
def RxInv (st : RxState) : Prop :=
  st.buf.Pairwise (fun a b => a.count < b.count) ∧
  (∀ e ∈ st.buf, st.rxDeliv ≤ e.count ∧ e.count < st.rxNext) ∧
  (∀ d ∈ st.disc, st.rxDeliv ≤ d ∧ d < st.rxNext) ∧
  st.rxDeliv ≤ st.rxNext ∧
  (st.reordRunning = true → st.rxDeliv ≤ st.rxReord ∧ st.rxReord ≤ st.rxNext)

/-- Outputs whose delivered COUNTs are strictly increasing and lie in `[a, b)`. -/
def Good (a b : Nat) (os : List RxOutput) : Prop :=
  (deliveredCounts os).Pairwise (· < ·) ∧ ∀ x ∈ deliveredCounts os, a ≤ x ∧ x < b

theorem good_of_nil {a b : Nat} {os : List RxOutput} (h : deliveredCounts os = []) : Good a b os := by
  simp [Good, h]

theorem good_append {a b c : Nat} {o1 o2 : List RxOutput} (h1 : Good a b o1) (h2 : Good b c o2)
    (hab : a ≤ b) (hbc : b ≤ c) : Good a c (o1 ++ o2) := by
  refine ⟨?_, ?_⟩
  · rw [deliveredCounts_append, List.pairwise_append]
    refine ⟨h1.1, h2.1, fun x hx y hy => ?_⟩
    have := h1.2 x hx; have := h2.2 y hy; omega
  · intro x hx
    rw [deliveredCounts_append, List.mem_append] at hx
    rcases hx with hx | hx
    · have := h1.2 x hx; omega
    · have := h2.2 x hx; omega

theorem good_mono {a b a' b' : Nat} {o : List RxOutput} (h : Good a b o) (ha : a' ≤ a) (hb : b ≤ b') :
    Good a' b' o :=
  ⟨h.1, fun x hx => by have := h.2 x hx; omega⟩

theorem good_deliverOuts (hc : HeaderCompression) (es : List RxEntry) (a b : Nat)
    (hs : es.Pairwise (fun x y => x.count < y.count)) (hr : ∀ e ∈ es, a ≤ e.count ∧ e.count < b) :
    Good a b (deliverOuts hc es) := by
  rw [Good, deliveredCounts_deliverOuts]
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_map]; exact hs.sublist (List.filter_sublist)
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hr e (List.mem_filter.mp he).1

theorem pairwise_of_map {es : List RxEntry} (h : (es.map RxEntry.count).Pairwise (· < ·)) :
    es.Pairwise (fun x y => x.count < y.count) := List.pairwise_map.mp h

/-- What `advanceFrom` guarantees. -/
theorem advanceFrom_spec (hc : HeaderCompression) (st : RxState) (c L N : Nat)
    (hs : st.buf.Pairwise (fun a b => a.count < b.count))
    (hb : ∀ e ∈ st.buf, L ≤ e.count ∧ e.count < N) (hd : ∀ d ∈ st.disc, L ≤ d ∧ d < N)
    (hcN : c ≤ N) :
    let r := advanceFrom hc st c
    c ≤ r.1.rxDeliv ∧ r.1.rxDeliv ≤ N ∧ Good c r.1.rxDeliv r.2 ∧
    r.1.buf.Pairwise (fun a b => a.count < b.count) ∧
    (∀ e ∈ r.1.buf, r.1.rxDeliv ≤ e.count ∧ e.count < N) ∧
    (∀ d ∈ r.1.disc, r.1.rxDeliv ≤ d ∧ d < N) ∧
    r.1.rxNext = st.rxNext ∧ r.1.rxReord = st.rxReord ∧ r.1.reordRunning = st.reordRunning := by
  obtain ⟨h1, h2, h3, h4⟩ := consecutive_spec st.buf st.disc (st.buf.length + st.disc.length + 1) c
  simp only [advanceFrom]
  generalize consecutive st.buf st.disc (st.buf.length + st.disc.length + 1) c = r at h1 h2 h3 h4
  have hle : r.2 ≤ N := by
    apply Nat.le_of_not_lt; intro hlt
    rcases h4 N hcN (by omega) with ⟨e, he, hen⟩ | hN
    · have := hb e he; omega
    · have := hd N hN; omega
  refine ⟨h1, hle, ?_, hs.filter _, ?_, ?_, trivial, trivial, trivial⟩
  · apply good_deliverOuts
    · exact pairwise_of_map h2
    · intro e he; have := h3 e he; exact ⟨this.1, this.2.1⟩
  · intro e he
    rw [List.mem_filter] at he
    exact ⟨by simpa using he.2, (hb e he.1).2⟩
  · intro d hdm
    rw [List.mem_filter] at hdm
    exact ⟨by simpa using hdm.2, (hd d hdm.1).2⟩

/-- `reorderTail` only touches the timer and RX_REORD, and restores the
timer part of the invariant. -/
theorem reorderTail_spec (cfg : PdcpConfig) (st : RxState) (hdn : st.rxDeliv ≤ st.rxNext)
    (hr : st.reordRunning = true → st.rxReord ≤ st.rxNext) :
    let r := reorderTail cfg st
    r.1.rxDeliv = st.rxDeliv ∧ r.1.rxNext = st.rxNext ∧ r.1.buf = st.buf ∧ r.1.disc = st.disc ∧
    (r.1.reordRunning = true → r.1.rxDeliv ≤ r.1.rxReord ∧ r.1.rxReord ≤ r.1.rxNext) := by
  unfold reorderTail
  by_cases h1 : st.reordRunning = true ∧ st.rxReord ≤ st.rxDeliv
  · have hif : (st.reordRunning && decide (st.rxReord ≤ st.rxDeliv)) = true := by simp [h1.1, h1.2]
    simp only [hif, ↓reduceIte, stopReord]
    split
    · simp only [startReord]; exact ⟨trivial, trivial, trivial, trivial, fun _ => ⟨hdn, Nat.le_refl _⟩⟩
    · simp
  · have hif : (st.reordRunning && decide (st.rxReord ≤ st.rxDeliv)) = false := by
      cases h : st.reordRunning <;> simp_all
    simp only [hif, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [startReord]; exact ⟨trivial, trivial, trivial, trivial, fun _ => ⟨hdn, Nat.le_refl _⟩⟩
    · refine ⟨rfl, rfl, rfl, rfl, fun hrun => ⟨?_, hr hrun⟩⟩
      have : ¬ st.rxReord ≤ st.rxDeliv := fun h => h1 ⟨by simpa using hrun, h⟩
      dsimp only; omega

/-- The step property of the events covered by the in-order theorem. -/
def StepOk (st : RxState) (r : RxState × List (TimerCmd RxTimer) × List RxOutput) : Prop :=
  RxInv r.1 ∧ st.rxDeliv ≤ r.1.rxDeliv ∧ Good st.rxDeliv r.1.rxDeliv r.2.2

theorem stepOk_same (st : RxState) (hi : RxInv st) (c : List (TimerCmd RxTimer)) (o : List RxOutput)
    (ho : deliveredCounts o = []) : StepOk st (st, c, o) :=
  ⟨hi, Nat.le_refl _, good_of_nil ho⟩

theorem stepOk_same' (st : RxState) (hi : RxInv st) (r : RxState × List (TimerCmd RxTimer) × List RxOutput)
    (h1 : r.1 = st) (h2 : deliveredCounts r.2.2 = []) : StepOk st r := by
  obtain ⟨a, b, c⟩ := r; simp only at h1 h2; subst h1; exact stepOk_same a hi b c h2

theorem foldl_max_ge (l : List Nat) (i : Nat) : i ≤ l.foldl max i ∧ ∀ d ∈ l, d ≤ l.foldl max i := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max i x)
    exact ⟨by omega, by omega, h2⟩

/-- Common tail of `onData` and `onGapReport`: optional advance, then the
t-Reordering steps. -/
theorem tail_ok (cfg : PdcpConfig) (hc : HeaderCompression) (st st1 : RxState) (adv : Bool)
    (hi : RxInv st) (hs : st1.buf.Pairwise (fun a b => a.count < b.count))
    (hb : ∀ e ∈ st1.buf, st.rxDeliv ≤ e.count ∧ e.count < st1.rxNext)
    (hd : ∀ d ∈ st1.disc, st.rxDeliv ≤ d ∧ d < st1.rxNext)
    (hdl : st1.rxDeliv = st.rxDeliv) (hnx : st.rxNext ≤ st1.rxNext)
    (hrr : st1.rxReord = st.rxReord) (hrun : st1.reordRunning = st.reordRunning)
    (o1 : List RxOutput) (ho1 : deliveredCounts o1 = []) :
    let r2 := if adv then advanceFrom hc st1 st1.rxDeliv else (st1, [])
    let r3 := reorderTail cfg r2.1
    StepOk st (r3.1, r3.2, o1 ++ r2.2) := by
  obtain ⟨_, _, _, hdn, hrun0⟩ := hi
  have hdn1 : st1.rxDeliv ≤ st1.rxNext := by omega
  have key : ∀ r2 : RxState × List RxOutput,
      st.rxDeliv ≤ r2.1.rxDeliv → r2.1.rxDeliv ≤ r2.1.rxNext → st1.rxNext = r2.1.rxNext →
      r2.1.buf.Pairwise (fun a b => a.count < b.count) →
      (∀ e ∈ r2.1.buf, r2.1.rxDeliv ≤ e.count ∧ e.count < r2.1.rxNext) →
      (∀ d ∈ r2.1.disc, r2.1.rxDeliv ≤ d ∧ d < r2.1.rxNext) →
      r2.1.rxReord = st.rxReord → r2.1.reordRunning = st.reordRunning →
      Good st.rxDeliv r2.1.rxDeliv r2.2 →
      StepOk st ((reorderTail cfg r2.1).1, (reorderTail cfg r2.1).2, o1 ++ r2.2) := by
    intro r2 hm hdn2 hn2 hs2 hb2 hd2 hrr2 hrun2 hg
    obtain ⟨t1, t2, t3, t4, t5⟩ := reorderTail_spec cfg r2.1 hdn2
      (fun h => by rw [hrun2] at h; have := hrun0 h; omega)
    refine ⟨⟨?_, ?_, ?_, ?_, t5⟩, ?_, ?_⟩
    · rw [t3]; exact hs2
    · rw [t3, t1, t2]; exact hb2
    · rw [t4, t1, t2]; exact hd2
    · rw [t1, t2]; exact hdn2
    · rw [t1]; exact hm
    · rw [t1]
      have : Good st.rxDeliv st.rxDeliv o1 := good_of_nil ho1
      exact good_append this hg (Nat.le_refl _) hm
  cases adv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply key (st1, []) (by simp [hdl]) hdn1 rfl hs
      (fun e he => by have := hb e he; simp only [hdl]; omega)
      (fun d hd' => by have := hd d hd'; simp only [hdl]; omega) hrr hrun (good_of_nil rfl)
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
      advanceFrom_spec hc st1 st1.rxDeliv st.rxDeliv st1.rxNext hs hb hd hdn1
    simp only [↓reduceIte]
    exact key _ (by omega) (by omega) a7.symm a4 (by rw [a7]; exact a5) (by rw [a7]; exact a6)
      (by rw [a8, hrr]) (by rw [a9, hrun]) (good_mono a3 (by omega) (Nat.le_refl _))

theorem onData_ok (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression) (st : RxState)
    (raw : Bytes) (p : DataPdu) (hi : RxInv st) (hooo : cfg.outOfOrderDelivery = false) :
    StepOk st (onData cfg dir hc st raw p) := by
  unfold onData
  try dsimp only
  split
  · exact stepOk_same' st hi _ rfl rfl
  · rename_i c _
    try dsimp only
    split
    · exact stepOk_same' st hi _ rfl rfl
    · rename_i sdu _
      try dsimp only
      split
      · exact stepOk_same' st hi _ rfl rfl
      · rename_i hnot
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq, not_or,
          not_exists, not_and] at hnot
        obtain ⟨hc1, hc2⟩ := hnot
        obtain ⟨i1, i2, i3, i4, i5⟩ := hi
        simp only [hooo, Bool.false_eq_true, ↓reduceIte]
        have := tail_ok cfg hc st
          { st with buf := insertEntry ⟨c, sdu, false,
                      cfg.kind.isUserPlane && !(cfg.kind.isSidelink && p.sduType != 0)⟩ st.buf,
                    rxNext := if st.rxNext ≤ c then c + 1 else st.rxNext }
          (decide (c = st.rxDeliv)) ⟨i1, i2, i3, i4, i5⟩
          (sorted_insertEntry _ _ i1 (fun x hx h => hc2 x hx h))
          (by
            intro e he
            rcases mem_insertEntry.mp he with rfl | he
            · simp only; constructor <;> (try split) <;> (try dsimp only at *) <;> omega
            · have := i2 e he; constructor <;> (try split) <;> (try dsimp only at *) <;> omega)
          (by intro d hd; have := i3 d hd; simp only; constructor <;> (try split) <;> (try dsimp only at *) <;> omega)
          rfl (by simp only; split <;> omega) rfl rfl [] rfl
        simpa using this

theorem onGapReport_ok (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState) (fdc : Nat)
    (bm : Bytes) (hi : RxInv st) : StepOk st (onGapReport cfg hc st fdc bm) := by
  unfold onGapReport
  dsimp only
  split
  · rename_i hle
    obtain ⟨i1, i2, i3, i4, i5⟩ := hi
    obtain ⟨_, hmx⟩ := foldl_max_ge (gapCounts fdc bm) fdc
    have := tail_ok cfg hc st
      { st with rxNext := if st.rxNext ≤ (gapCounts fdc bm).foldl max fdc then
                  (gapCounts fdc bm).foldl max fdc + 1 else st.rxNext,
                disc := st.disc ++ (gapCounts fdc bm).filter (fun d => st.rxDeliv ≤ d) }
      ((gapCounts fdc bm).contains st.rxDeliv) ⟨i1, i2, i3, i4, i5⟩ i1
      (by intro e he; have := i2 e he; simp only; constructor <;> (try split) <;> (try dsimp only at *) <;> omega)
      (by
        intro d hd
        simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hd
        rcases hd with hd | ⟨hd1, hd2⟩
        · have := i3 d hd; simp only; constructor <;> (try split) <;> (try dsimp only at *) <;> omega
        · have := hmx d hd1; simp only; constructor <;> (try split) <;> (try dsimp only at *) <;> omega)
      rfl (by simp only; split <;> omega) rfl rfl [] rfl
    simpa using this
  · exact stepOk_same' st hi _ rfl rfl

theorem onReorderingExpiry_ok (cfg : PdcpConfig) (hc : HeaderCompression) (st : RxState)
    (hi : RxInv st) : StepOk st (onReorderingExpiry cfg hc st) := by
  unfold onReorderingExpiry
  split
  · exact stepOk_same' st hi _ rfl rfl
  · rename_i hrun
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hrun
    obtain ⟨i1, i2, i3, i4, i5⟩ := hi
    obtain ⟨hdr, hrn⟩ := i5 (by simpa using hrun)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
      advanceFrom_spec hc st st.rxReord st.rxDeliv st.rxNext i1 i2 i3 hrn
    have gb : Good st.rxDeliv st.rxReord
        (deliverOuts hc (st.buf.filter fun e => e.count < st.rxReord)) := by
      apply good_deliverOuts
      · exact i1.filter _
      · intro e he
        rw [List.mem_filter] at he
        exact ⟨(i2 e he.1).1, by simpa using he.2⟩
    have g := good_append gb a3 hdr a1
    have inv1 : ∀ run : Bool, RxInv { (advanceFrom hc st st.rxReord).1 with reordRunning := false } := by
      intro _
      refine ⟨a4, ?_, ?_, ?_, fun h => by simp at h⟩
      · intro e he; have := a5 e he; simp only; rw [a7]; exact this
      · intro d hd; have := a6 d hd; simp only; rw [a7]; exact this
      · simp only; rw [a7]; exact a2
    dsimp only
    split
    · rename_i hlt
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨j1, j2, j3, j4, _⟩ := inv1 true
        exact ⟨j1, j2, j3, j4, fun _ => ⟨Nat.le_of_lt hlt, Nat.le_refl _⟩⟩
      · simp only [startReord]; omega
      · simpa [startReord] using g
    · exact ⟨inv1 false, by simp only; omega, by simpa using g⟩

theorem onReconfig_ok (cfg : PdcpConfig) (st : RxState) (hi : RxInv st) :
    StepOk st (onReconfig cfg st) := by
  unfold onReconfig
  split
  · obtain ⟨i1, i2, i3, i4, _⟩ := hi
    exact ⟨⟨i1, i2, i3, i4, fun _ => ⟨i4, Nat.le_refl _⟩⟩, Nat.le_refl _, good_of_nil rfl⟩
  · exact stepOk_same' st hi _ rfl rfl

theorem onPdu_ok (cfg : PdcpConfig) (dir : Direction) (hc : HeaderCompression) (st : RxState)
    (raw : Bytes) (hi : RxInv st) (hooo : cfg.outOfOrderDelivery = false) :
    StepOk st (onPdu cfg dir hc st raw) := by
  unfold onPdu
  try dsimp only
  split
  · exact stepOk_same' st hi _ rfl rfl
  · exact onData_ok cfg dir hc st raw _ hi hooo
  · split
    · exact stepOk_same' st hi _ rfl rfl
    · split
      · exact stepOk_same' st hi _ rfl rfl
      · exact stepOk_same' st hi _ rfl rfl
      · exact stepOk_same' st hi _ rfl rfl
      · exact stepOk_same' st hi _ rfl rfl
      · exact onGapReport_ok cfg hc st _ _ hi

/-- The events covered by the in-order theorem: PDUs from lower layers,
t-Reordering expiries and reconfigurations. -/
def OrderedEvent : TEvent RxInput RxTimer → Prop
  | .input (.pdu _) => True
  | .input .tReorderingReconfigured => True
  | .expiry _ => True
  | _ => False

theorem rxHandle_ok (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hc : HeaderCompression) (ctx : TCtx RxTimer) (st : RxState) (e : TEvent RxInput RxTimer)
    (he : OrderedEvent e) (hi : RxInv st) (hooo : cfg.outOfOrderDelivery = false) :
    StepOk st (rxHandle cfg init dir hc ctx st e) := by
  unfold rxHandle
  split
  · exact stepOk_same' st hi _ rfl rfl
  · match e, he with
    | .input (.pdu bs), _ => exact onPdu_ok cfg dir hc st bs hi hooo
    | .input .tReorderingReconfigured, _ => exact onReconfig_ok cfg st hi
    | .expiry .tReordering, _ => exact onReorderingExpiry_ok cfg hc st hi

/-- The machine inputs covered by the in-order theorem. -/
def OrderedInput : TInput RxInput → Prop
  | .tick => True
  | .input i => OrderedEvent (.input i)

section Lift

variable (cfg : PdcpConfig) (init : InitialValues) (dir : Direction) (hc : HeaderCompression)
  (sec : SecurityConfig)

theorem handleExpiriesAux_ok (hooo : cfg.outOfOrderDelivery = false) (ts : List RxTimer) :
    ∀ (s : TState RxState RxTimer) (cancelled : List RxTimer), RxInv s.st →
    let r := (rxMachine cfg init dir hc sec).handleExpiriesAux s cancelled ts
    RxInv r.1.st ∧ s.st.rxDeliv ≤ r.1.st.rxDeliv ∧ Good s.st.rxDeliv r.1.st.rxDeliv r.2 := by
  induction ts with
  | nil => intro s _ hs; exact ⟨hs, Nat.le_refl _, good_of_nil rfl⟩
  | cons t ts ih =>
    intro s cancelled hs
    simp only [TimedMachine.handleExpiriesAux]
    split
    · exact ih s cancelled hs
    · have h1 := rxHandle_ok cfg init dir hc ⟨s.timers, s.now⟩ s.st (.expiry t) trivial hs hooo
      simp only [TimedMachine.handleEvent, TimedMachine.react]
      obtain ⟨j1, j2, j3⟩ := h1
      obtain ⟨k1, k2, k3⟩ := ih ((rxMachine cfg init dir hc sec).handleEvent s (.expiry t)).1
        (cancelled ++ _) j1
      exact ⟨k1, Nat.le_trans j2 k2, good_append j3 k3 j2 k2⟩

theorem step_ok (ord : ExpiryOrder RxTimer) (hooo : cfg.outOfOrderDelivery = false)
    (s : TState RxState RxTimer) (i : TInput RxInput) (hi : OrderedInput i) (hs : RxInv s.st) :
    let r := ((rxMachine cfg init dir hc sec).toMachine ord).step s i
    RxInv r.1.st ∧ s.st.rxDeliv ≤ r.1.st.rxDeliv ∧ Good s.st.rxDeliv r.1.st.rxDeliv r.2 := by
  cases i with
  | input i =>
    have := rxHandle_ok cfg init dir hc ⟨s.timers, s.now⟩ s.st (.input i) hi hs hooo
    exact this
  | tick =>
    exact handleExpiriesAux_ok cfg init dir hc sec hooo (s.timers.tick ord s.now).2
      { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 } [] hs

/-- **In-order delivery without duplicates.** Over any sequence of PDUs
received from lower layers (in any order, lost, duplicated or corrupted),
t-Reordering reconfigurations and clock ticks, the COUNTs delivered to upper
layers by the receiving PDCP entity are strictly increasing, all at least the
initial RX_DELIV and below the final one, when `outOfOrderDelivery` is not
configured. -/
@[req "REQ-38323-5.2.2.1-015" "REQ-38323-5.2.2.2-001"]
theorem run_delivers_in_order (ord : ExpiryOrder RxTimer) (hooo : cfg.outOfOrderDelivery = false)
    (is : List (TInput RxInput)) (his : ∀ i ∈ is, OrderedInput i) :
    ∀ s : TState RxState RxTimer, RxInv s.st →
    let r := ((rxMachine cfg init dir hc sec).toMachine ord).run s is
    RxInv r.1.st ∧ (deliveredCounts r.2).Pairwise (· < ·) ∧
    ∀ x ∈ deliveredCounts r.2, s.st.rxDeliv ≤ x ∧ x < r.1.st.rxDeliv := by
  suffices h : ∀ s : TState RxState RxTimer, RxInv s.st →
      let r := ((rxMachine cfg init dir hc sec).toMachine ord).run s is
      RxInv r.1.st ∧ s.st.rxDeliv ≤ r.1.st.rxDeliv ∧ Good s.st.rxDeliv r.1.st.rxDeliv r.2 by
    intro s hs; obtain ⟨a, _, c⟩ := h s hs; exact ⟨a, c.1, c.2⟩
  induction is with
  | nil => intro s hs; exact ⟨hs, Nat.le_refl _, good_of_nil rfl⟩
  | cons i is ih =>
    intro s hs
    rw [Machine.run_cons]
    obtain ⟨j1, j2, j3⟩ := step_ok cfg init dir hc sec ord hooo s i (his i (by simp)) hs
    obtain ⟨k1, k2, k3⟩ := ih (fun i hi => his i (by simp [hi])) _ j1
    exact ⟨k1, Nat.le_trans j2 k2, good_append j3 k3 j2 k2⟩

/-- The initial state satisfies the invariant when RX_DELIV <= RX_NEXT. -/
theorem rxInv_init (h : init.rxDeliv ≤ init.rxNext) : RxInv (rxInit init sec) := by
  refine ⟨List.Pairwise.nil, by simp [rxInit], by simp [rxInit], h, by simp [rxInit]⟩

end Lift

end FiveGLean.TS38323
