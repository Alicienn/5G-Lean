/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Udc
import FiveGLean.TS38323.Tx

/-!
# TS 38.323 clauses 5.1.2, 5.14: UDC around the PDCP entities

In plain words: UDC sits between the SDAP header handling and the security functions of the
transmitting entity, and after them on the receiving side. `UdcTxState` wraps the transmitting
state `TxState` with the UDC compressor and a record of each stored SDU before UDC, so that
PDCP re-establishment can either resend the previously compressed SDUs (`drb-ContinueUDC`) or
reset the buffer and compress them again (5.1.2). The inner `txStep` and its proofs
(`run_count_unique`) are reused unchanged: the wrapper only changes the bytes of the SDU
handed to it, never its COUNT.

Order of the operations on an SDU: header compression (the `hc` protocol in force, ROHC or EHC), then
UDC (header after the SDAP header), then integrity protection and ciphering (inside `txStep`).
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- Parameters of a transmitting entity with UDC. `tx.hc` is not used: header compression is
the `hc` field, applied before UDC. `hcReset` is the header compression protocol (ROHC and EHC
together) in its freshly reset state, which replaces `hc` at a re-establishment that resets ROHC
or EHC (5.1.2, AMB-7331). -/
structure UdcTxParams where
  tx : TxParams
  hc : HeaderCompression := {}
  hcReset : HeaderCompression := hc
  udc : UdcConfig
  deflate : Deflate

/-- The parameters handed to the inner entity (no header compression: done before UDC). -/
def UdcTxParams.inner (q : UdcTxParams) : TxParams := { q.tx with hc := {} }

/-- What the entity remembers of a stored SDU: its COUNT, the SDU as received from upper layers
(before any header compression, so that ROHC/EHC can be redone after a reset), and whether UDC
has compressed it before (the packet it was sent in has FU = 1, 5.1.2, AMB-7331). -/
structure UdcRec where
  count : Nat
  raw : Bytes
  udcCompressed : Bool
  deriving Repr, DecidableEq

/-- Whether a PDCP SDU after UDC (SDAP header of `sdapLen` octets, then a UDC packet) carries
compressed data (FU = 1). -/
def udcIsCompressed (sdapLen : Nat) (sdu : Bytes) : Bool :=
  match UdcPacket.decode (sdu.drop sdapLen) with
  | .ok ⟨.compressed _ _, _⟩ => true
  | _ => false

/-- A transmitting entity with UDC: the PDCP state, the header compression protocol in force,
the UDC compressor, and the records of the stored SDUs. -/
structure UdcTxState where
  tx : TxState
  hc : HeaderCompression
  udc : UdcState
  origs : List UdcRec := []

inductive UdcTxInput where
  | pdcp (i : TxInput)
  /-- UDC feedback received from the peer (output `udcFeedback` of the receiving entity,
  5.14.5), with its FE bit. -/
  | feedback (fe : Bool)
  deriving Repr

/-- Replace or add the record of a COUNT. -/
def setUdcRec (os : List UdcRec) (r : UdcRec) : List UdcRec :=
  if os.any (·.count == r.count) then os.map fun o => if o.count == r.count then r else o
  else os ++ [r]

/-- Prepare stored SDUs again after re-establishment of an AM DRB (5.1.2). Each SDU, in
ascending COUNT order: header compression is performed again from the SDU as received from
upper layers with the protocol `hc` in force after the ROHC/EHC reset (5.7.4, 5.12.4); then,
if `drb-ContinueUDC` is configured and the SDU has been compressed by UDC before, the SDU
previously compressed is submitted to integrity protection and ciphering as it was, else it is
compressed by UDC again (5.14.4) from the header compressed SDU. -/
@[req "REQ-38323-5.1.2-009" "REQ-38323-5.1.2-010"]
def udcReprepare (q : UdcTxParams) (hc : HeaderCompression) :
    List UdcRec → UdcState → List TxEntry → UdcState × List TxEntry × List UdcRec
  | os, u, [] => (u, [], os)
  | os, u, e :: es =>
    let oldRec := os.find? (·.count == e.count)
    let raw := (oldRec.map (·.raw)).getD e.sdu.data
    let pre := compressSdu { q.tx with hc := hc } { e.sdu with data := raw }
    if q.tx.cfg.drbContinueUDC && (oldRec.map (·.udcCompressed)).getD false then
      let r := udcReprepare q hc os u es
      (r.1, e :: r.2.1, r.2.2)
    else
      let c := udcCompressSdu q.deflate q.tx.cfg.sdapHeaderLen u pre
      let os' := setUdcRec os
        { count := e.count, raw := raw, udcCompressed := udcIsCompressed q.tx.cfg.sdapHeaderLen c.2 }
      let r := udcReprepare q hc os' c.1 es
      (r.1, { e with sdu := { e.sdu with data := c.2 } } :: r.2.1, r.2.2)

/-- An SDU not (or not to be) kept as compressed is recompressed from the SDU as received from
upper layers: header compression with the protocol in force after the reset first, UDC after it
(the order of 5.1.2). -/
theorem udcReprepare_recompress (q : UdcTxParams) (hc : HeaderCompression) (os : List UdcRec)
    (u : UdcState) (e : TxEntry) (es : List TxEntry) (r : UdcRec)
    (hr : os.find? (·.count == e.count) = some r)
    (hk : (q.tx.cfg.drbContinueUDC && r.udcCompressed) = false) :
    ((udcReprepare q hc os u (e :: es)).2.1.head?.map (·.sdu.data)) =
      some (udcCompressSdu q.deflate q.tx.cfg.sdapHeaderLen u
        (compressSdu { q.tx with hc := hc } { e.sdu with data := r.raw })).2 := by
  simp [udcReprepare, hr, hk]

/-- Keep the records of the SDUs still stored. -/
def UdcTxState.prune (s : UdcTxState) : UdcTxState :=
  { s with origs := s.origs.filter fun o => s.tx.buf.any (·.count == o.count) }

/-- The header compression protocol in force after a re-establishment of a DRB: reset (the
`hcReset` protocol) unless both `drb-ContinueROHC` and `drb-ContinueEHC-UL` are configured
(5.1.2; the one abstract protocol stands for ROHC and EHC together, AMB-7331). -/
def UdcTxParams.hcAfter (q : UdcTxParams) (cur : HeaderCompression) : HeaderCompression :=
  match q.tx.cfg.kind with
  | .drb _ => if q.tx.cfg.drbContinueROHC && q.tx.cfg.drbContinueEHCUL then cur else q.hcReset
  | _ => cur

/-- One step of the transmitting entity with UDC. An SDU is header compressed, UDC compressed
(5.14.2) and handed to the inner entity; if the inner entity does not accept it (COUNT
exhausted, discarded PDU Set) the UDC buffer is left as it was. At re-establishment of a DRB
the header compression protocol is reset (`hcAfter`); for an AM DRB the compression buffer is
reset and prefilled with the dictionary unless `drb-ContinueUDC` (5.1.2) and the stored SDUs
are prepared again (`udcReprepare`: header compression, then UDC). -/
def udcTxStep (q : UdcTxParams) (s : UdcTxState) : UdcTxInput → UdcTxState × List TxOutput
  | .feedback fe => ({ s with udc := s.udc.onFeedback fe }, [])
  | .pdcp (.sdu x) =>
    let pre := compressSdu { q.tx with hc := s.hc } x
    let r := udcCompressSdu q.deflate q.tx.cfg.sdapHeaderLen s.udc pre
    let t := txStep q.inner s.tx (.sdu { x with data := r.2 })
    if t.1.txNext = s.tx.txNext then ({ s with tx := t.1 }, t.2)
    else
      let isC := udcIsCompressed q.tx.cfg.sdapHeaderLen r.2
      let newRec : UdcRec := { count := s.tx.txNext, raw := x.data, udcCompressed := isC }
      (UdcTxState.prune { s with tx := t.1, udc := r.1, origs := setUdcRec s.origs newRec }, t.2)
  | .pdcp (.reestablish sec) =>
    let k := q.tx.cfg.kind
    let hc := q.hcAfter s.hc
    if k.isAm && k.isUserPlane then
      let u0 := if q.tx.cfg.drbContinueUDC then s.udc else UdcState.init q.udc
      let keep := s.tx.buf.takeWhile (·.confirmed)
      let r := udcReprepare q hc s.origs u0 (fromFirstUnconfirmed s.tx.buf)
      let t := txStep q.inner { s.tx with buf := keep ++ r.2.1 } (.reestablish sec)
      (UdcTxState.prune { tx := t.1, hc := hc, udc := r.1, origs := r.2.2 }, t.2)
    else
      let t := txStep q.inner s.tx (.reestablish sec)
      (UdcTxState.prune { s with tx := t.1, hc := hc }, t.2)
  | .pdcp i =>
    let t := txStep q.inner s.tx i
    (UdcTxState.prune { s with tx := t.1 }, t.2)

/-- The transmitting entity with UDC as a machine. -/
def udcTxMachine (q : UdcTxParams) (sec : SecurityConfig) : Machine UdcTxState UdcTxInput TxOutput where
  init := { tx := txInit q.inner sec, hc := q.hc, udc := UdcState.init q.udc }
  step := udcTxStep q

/-- The inner entity sees exactly what it would without UDC, except for the data: COUNT
numbering is unchanged, so the keystream-reuse guarantee of `run_count_unique` holds. -/
theorem udcTxStep_pdcp_tx (q : UdcTxParams) (s : UdcTxState) (i : TxInput)
    (h : ∀ x, i ≠ .sdu x) (h2 : ∀ sec, i ≠ .reestablish sec) :
    (udcTxStep q s (.pdcp i)).1.tx = (txStep q.inner s.tx i).1 ∧
    (udcTxStep q s (.pdcp i)).2 = (txStep q.inner s.tx i).2 := by
  cases i <;> simp_all [udcTxStep, UdcTxState.prune]

/-- Receiving side: decompress the SDUs delivered in order by the receiving entity. A packet
that fails the checksum (or inflate) is not delivered and a checksum error notification is
requested (5.14.3, 5.14.8); the other outputs are passed through. -/
def udcRxOutputs (D : Deflate) (sdapLen : Nat) :
    UdcState → List RxOutput → UdcState × List RxOutput × List ControlPdu
  | u, [] => (u, [], [])
  | u, .deliver c sdu :: os =>
    let d := udcDecompressSdu D sdapLen u sdu
    match d.2 with
    | .sdu b =>
      let r := udcRxOutputs D sdapLen d.1 os
      (r.1, .deliver c b :: r.2.1, r.2.2)
    | .error =>
      let r := udcRxOutputs D sdapLen d.1 os
      (r.1, r.2.1, .udcFeedback true :: r.2.2)
  | u, o :: os =>
    let r := udcRxOutputs D sdapLen u os
    (r.1, o :: r.2.1, r.2.2)

/-- The FE bits of the UDC feedback received (to be given to the transmitting side). -/
def udcFeedbacks (os : List RxOutput) : List Bool :=
  os.filterMap fun o => match o with
    | .udcFeedback fe => some fe
    | _ => none

end FiveGLean.TS38323
