/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Tx

/-!
# TS 38.323 clauses 5.1.5, 5.7.5, 5.8, 5.9: the receiving side of a DAPS bearer

In plain words: during a DAPS handover the UE is connected to the source and the target
cell at once, and the PDCP entity of the bearer holds two sets of security functions and
two sets of header compression protocols, one per cell. A PDU received from a cell is
deciphered, verified and decompressed with the functions of that cell, while the state
variables (RX_NEXT, RX_DELIV, t-Reordering) stay common and are not reset (5.1.5 NOTE 1).

`DapsRxState` wraps the receiving state `RxState` with the target cell's security
configuration and header compression protocol, both established by the configuration event
(5.1.5); the source cell's header compression protocol is the parameter `hcSource`.
The base handler `rxHandle` is reused for every event, so the in-order delivery theorem
`run_delivers_in_order` is untouched; the wrapper only selects which functions it runs with.
The transmitting side is `TxParams.forCell` and `onUlDataSwitch` in `Tx.lean`.
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- The two cells of a DAPS bearer. -/
inductive Cell where
  | source
  | target
  deriving Repr, DecidableEq, Inhabited

/-- Receiving state of a DAPS bearer: the common PDCP state, the security functions of the
target cell once established (5.1.5), and whether the target cell's functions have become the
only ones (source cell released). -/
structure DapsRxState where
  st : RxState
  target : Option SecurityConfig := none
  /-- The header compression protocol established for the target cell with its configuration
  (5.1.5). -/
  hcTarget : Option HeaderCompression := none
  targetOnly : Bool := false
  deriving Repr, Inhabited

/-- Inputs: any input of the receiving entity, a PDU from a given cell, and the
reconfigurations of 5.1.5. -/
inductive DapsRxInput where
  | base (i : RxInput)
  /-- A PDCP PDU received from the RLC entity of this cell. -/
  | fromCell (c : Cell) (bs : Bytes)
  /-- Upper layers reconfigure the entity to configure DAPS: establish the ciphering and
  integrity protection functions with the given algorithms and keys, and the header
  compression protocol with the configuration provided by upper layers (`hc`) (5.1.5). -/
  | configureDaps (sec : SecurityConfig) (hc : HeaderCompression)
  /-- Upper layers reconfigure the entity to release DAPS; `sourceReleased` tells which cell's
  functions are released (5.1.5). -/
  | releaseDaps (sourceReleased : Bool)
  deriving Repr

/-- Lift the result of the base handler. -/
def DapsRxState.lift (s : DapsRxState) (r : RxState × List (TimerCmd RxTimer) × List RxOutput) :
    DapsRxState × List (TimerCmd RxTimer) × List RxOutput :=
  ({ s with st := r.1 }, r.2.1, r.2.2)

/-- The handler. A PDU from the source cell is processed with the source cell's security
configuration and header compression protocol, a PDU from the target cell with the target
cell's (5.7.5, 5.8, 5.9); the common state variables are shared. Releasing DAPS releases the
functions of the released cell (5.1.5): if the source is released the target's become the
only ones, if the target is released they are dropped. -/
def dapsRxHandle (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hcSource : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState)
    (e : TEvent DapsRxInput RxTimer) :
    DapsRxState × List (TimerCmd RxTimer) × List RxOutput :=
  let hcTarget := s.hcTarget.getD hcSource
  let hcMain := if s.targetOnly then hcTarget else hcSource
  match e with
  | .expiry t => s.lift (rxHandle cfg init dir hcMain ctx s.st (.expiry t))
  | .input (.base i) => s.lift (rxHandle cfg init dir hcMain ctx s.st (.input i))
  | .input (.fromCell .source bs) =>
    if s.targetOnly then (s, [], [.discardPdu])
    else s.lift (rxHandle cfg init dir hcSource ctx s.st (.input (.pdu bs)))
  | .input (.fromCell .target bs) =>
    if s.targetOnly then s.lift (rxHandle cfg init dir hcTarget ctx s.st (.input (.pdu bs)))
    else match s.target with
      | none => (s, [], [.discardPdu])
      | some t =>
        let r := rxHandle cfg init dir hcTarget ctx { s.st with sec := t } (.input (.pdu bs))
        ({ s with st := { r.1 with sec := s.st.sec } }, r.2.1, r.2.2)
  | .input (.configureDaps sec hc) =>
    ({ s with target := some sec, hcTarget := some hc }, [], [])
  | .input (.releaseDaps srcReleased) =>
    let outs := (rxHandle cfg init dir hcMain ctx s.st (.input (.dapsRelease srcReleased))).2.2
    if srcReleased then
      match s.target with
      | some t => ({ s with st := { s.st with sec := t }, target := none, targetOnly := true }, [], outs)
      | none => (s, [], outs)
    else ({ s with target := none, hcTarget := none }, [], outs)

/-- The receiving entity of a DAPS bearer as a timed machine. -/
def dapsRxMachine (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hcSource : HeaderCompression) (sec : SecurityConfig) :
    TimedMachine DapsRxState DapsRxInput RxOutput RxTimer where
  init := { st := rxInit init sec }
  handle := dapsRxHandle cfg init dir hcSource

/-- Before the target cell's functions are established, a PDU from the target cell is
discarded. -/
theorem fromTarget_unconfigured (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hcS : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState)
    (h : s.target = none) (ho : s.targetOnly = false) (bs : Bytes) :
    dapsRxHandle cfg init dir hcS ctx s (.input (.fromCell .target bs)) =
      (s, [], [.discardPdu]) := by
  simp [dapsRxHandle, h, ho]

/-- A PDU from the target cell does not change the common security configuration. -/
theorem fromTarget_keeps_sec (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hcS : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState) (t : SecurityConfig)
    (h : s.target = some t) (ho : s.targetOnly = false) (bs : Bytes) :
    (dapsRxHandle cfg init dir hcS ctx s (.input (.fromCell .target bs))).1.st.sec =
      s.st.sec := by
  simp [dapsRxHandle, h, ho]

/-- The DAPS configuration establishes the header compression protocol of the target cell with
the configuration it carries (5.1.5), on the receiving side ... -/
@[req "REQ-38323-5.1.5-004"]
theorem configureDaps_establishes_hc (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hcS : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState) (sec : SecurityConfig)
    (hc : HeaderCompression) :
    (dapsRxHandle cfg init dir hcS ctx s (.input (.configureDaps sec hc))).1.hcTarget = some hc ∧
    (dapsRxHandle cfg init dir hcS ctx s (.input (.configureDaps sec hc))).1.target = some sec := by
  simp [dapsRxHandle]

/-- DAPS configuration establishes the target cell's ciphering algorithm and key (5.1.5). -/
@[req "REQ-38323-5.1.5-002"]
theorem configureDaps_establishes_ciphering (cfg : PdcpConfig) (init : InitialValues)
    (dir : Direction) (hcS : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState)
    (sec : SecurityConfig) (hc : HeaderCompression) :
    (dapsRxHandle cfg init dir hcS ctx s (.input (.configureDaps sec hc))).1.target.map
      (fun t => (t.cipher, t.cipherKey)) = some (sec.cipher, sec.cipherKey) := by
  simp [dapsRxHandle]

/-- DAPS configuration establishes the target cell's integrity protection algorithm and key
(5.1.5). -/
@[req "REQ-38323-5.1.5-003"]
theorem configureDaps_establishes_integrity (cfg : PdcpConfig) (init : InitialValues)
    (dir : Direction) (hcS : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState)
    (sec : SecurityConfig) (hc : HeaderCompression) :
    (dapsRxHandle cfg init dir hcS ctx s (.input (.configureDaps sec hc))).1.target.map
      (fun t => (t.integrity, t.integrityKey)) = some (sec.integrity, sec.integrityKey) := by
  simp [dapsRxHandle]

/-- Releasing the target cell drops its security functions and header compression protocol
(5.1.5). -/
theorem releaseDaps_target_drops_functions (cfg : PdcpConfig) (init : InitialValues)
    (dir : Direction) (hcS : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState) :
    let s' := (dapsRxHandle cfg init dir hcS ctx s (.input (.releaseDaps false))).1
    s'.target = none ∧ s'.hcTarget = none := by
  simp [dapsRxHandle]

/-- Releasing the source cell promotes the target cell's security configuration and marks the
target cell as the only remaining cell (5.1.5). -/
theorem releaseDaps_source_promotes_target (cfg : PdcpConfig) (init : InitialValues)
    (dir : Direction) (hcS : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState)
    (t : SecurityConfig) (ht : s.target = some t) :
    let s' := (dapsRxHandle cfg init dir hcS ctx s (.input (.releaseDaps true))).1
    s'.st.sec = t ∧ s'.target = none ∧ s'.targetOnly = true := by
  simp [dapsRxHandle, ht]

/-- A PDU received from the source or target cell uses the header decompression protocol
configured for that cell (5.7.5). -/
@[req "REQ-38323-5.7.5-001"]
theorem fromCell_selects_hc (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hcS hcT : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState) (t : SecurityConfig)
    (ht : s.target = some t) (hhc : s.hcTarget = some hcT) (ho : s.targetOnly = false)
    (bs : Bytes) :
    dapsRxHandle cfg init dir hcS ctx s (.input (.fromCell .source bs)) =
      s.lift (rxHandle cfg init dir hcS ctx s.st (.input (.pdu bs))) ∧
    dapsRxHandle cfg init dir hcS ctx s (.input (.fromCell .target bs)) =
      let r := rxHandle cfg init dir hcT ctx { s.st with sec := t } (.input (.pdu bs))
      ({ s with st := { r.1 with sec := s.st.sec } }, r.2.1, r.2.2) := by
  simp [dapsRxHandle, ht, hhc, ho]

/-- A PDU received from the source or target cell uses the ciphering algorithm and key
configured for that cell (5.8). -/
@[req "REQ-38323-5.8-003"]
theorem fromCell_selects_ciphering (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hcS hcT : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState) (t : SecurityConfig)
    (ht : s.target = some t) (hhc : s.hcTarget = some hcT) (ho : s.targetOnly = false)
    (bs : Bytes) :
    (dapsRxHandle cfg init dir hcS ctx s (.input (.fromCell .target bs))).2.2 =
      (rxHandle cfg init dir hcT ctx { s.st with sec := t } (.input (.pdu bs))).2.2 ∧
    (dapsRxHandle cfg init dir hcS ctx s (.input (.fromCell .source bs))).2.2 =
      (rxHandle cfg init dir hcS ctx s.st (.input (.pdu bs))).2.2 := by
  simp [dapsRxHandle, ht, hhc, ho, DapsRxState.lift]

/-- A PDU received from the source or target cell uses the integrity protection algorithm and
key configured for that cell (5.9). -/
@[req "REQ-38323-5.9-003"]
theorem fromCell_selects_integrity (cfg : PdcpConfig) (init : InitialValues) (dir : Direction)
    (hcS hcT : HeaderCompression) (ctx : TCtx RxTimer) (s : DapsRxState) (t : SecurityConfig)
    (ht : s.target = some t) (hhc : s.hcTarget = some hcT) (ho : s.targetOnly = false)
    (bs : Bytes) :
    (dapsRxHandle cfg init dir hcS ctx s (.input (.fromCell .target bs))).2.2 =
      (rxHandle cfg init dir hcT ctx { s.st with sec := t } (.input (.pdu bs))).2.2 ∧
    (dapsRxHandle cfg init dir hcS ctx s (.input (.fromCell .source bs))).1.st.sec =
      (rxHandle cfg init dir hcS ctx s.st (.input (.pdu bs))).1.sec := by
  simp [dapsRxHandle, ht, hhc, ho, DapsRxState.lift]

/-- ... and on the transmitting side, where it is the protocol applied to the SDUs sent to the
target cell (`TxParams.target`). -/
theorem tx_configureDaps_establishes_hc (p : TxParams) (st : TxState) (sec : SecurityConfig)
    (hc : HeaderCompression) (h : st.released = false) :
    (txStep p st (.configureDaps sec hc)).1.secTarget = some sec ∧
    (txStep p st (.configureDaps sec hc)).1.hcTarget = some hc := by
  simp [txStep, h]

end FiveGLean.TS38323
