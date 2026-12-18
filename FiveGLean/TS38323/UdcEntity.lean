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

Order of the operations on an SDU: header compression (the `hc` parameter, ROHC or EHC), then
UDC (header after the SDAP header), then integrity protection and ciphering (inside `txStep`).
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- Parameters of a transmitting entity with UDC. `tx.hc` is not used: header compression is
the `hc` field, applied before UDC. -/
structure UdcTxParams where
  tx : TxParams
  hc : HeaderCompression := {}
  udc : UdcConfig
  deflate : Deflate

/-- The parameters handed to the inner entity (no header compression: done before UDC). -/
def UdcTxParams.inner (q : UdcTxParams) : TxParams := { q.tx with hc := {} }

/-- A transmitting entity with UDC: the PDCP state, the UDC compressor, and the stored SDUs as
they were before UDC (COUNT and header-compressed SDU). -/
structure UdcTxState where
  tx : TxState
  udc : UdcState
  origs : List (Nat × Bytes) := []

inductive UdcTxInput where
  | pdcp (i : TxInput)
  /-- UDC feedback received from the peer (output `udcFeedback` of the receiving entity,
  5.14.5), with its FE bit. -/
  | feedback (fe : Bool)
  deriving Repr

/-- Prepare stored SDUs again after re-establishment of an AM DRB (5.1.2): with
`drb-ContinueUDC` an SDU that was compressed before keeps its UDC packet ("submit the PDCP SDU
previously compressed to integrity protection and ciphering"); any other SDU is compressed
again, in ascending COUNT order (5.14.4). -/
@[req "REQ-38323-5.1.2-009" "REQ-38323-5.1.2-010"]
def udcReprepare (q : UdcTxParams) (origs : List (Nat × Bytes)) :
    UdcState → List TxEntry → UdcState × List TxEntry
  | u, [] => (u, [])
  | u, e :: es =>
    if q.tx.cfg.drbContinueUDC && origs.any (·.1 == e.count) then
      let r := udcReprepare q origs u es
      (r.1, e :: r.2)
    else
      let pre := ((origs.find? (·.1 == e.count)).map (·.2)).getD e.sdu.data
      let c := udcCompressSdu q.deflate q.tx.cfg.sdapHeaderLen u pre
      let r := udcReprepare q origs c.1 es
      (r.1, { e with sdu := { e.sdu with data := c.2 } } :: r.2)

/-- Keep the pre-UDC records of the SDUs still stored. -/
def UdcTxState.prune (s : UdcTxState) : UdcTxState :=
  { s with origs := s.origs.filter fun o => s.tx.buf.any (·.count == o.1) }

/-- One step of the transmitting entity with UDC. An SDU is header compressed, UDC compressed
(5.14.2) and handed to the inner entity; if the inner entity does not accept it (COUNT
exhausted, discarded PDU Set) the UDC buffer is left as it was. At re-establishment of an AM
DRB without `drb-ContinueUDC` the compression buffer is reset and prefilled with the dictionary
(5.1.2) before the stored SDUs are prepared again. -/
def udcTxStep (q : UdcTxParams) (s : UdcTxState) : UdcTxInput → UdcTxState × List TxOutput
  | .feedback fe => ({ s with udc := s.udc.onFeedback fe }, [])
  | .pdcp (.sdu x) =>
    let pre := compressSdu { q.tx with hc := q.hc } x
    let r := udcCompressSdu q.deflate q.tx.cfg.sdapHeaderLen s.udc pre
    let t := txStep q.inner s.tx (.sdu { x with data := r.2 })
    if t.1.txNext = s.tx.txNext then ({ s with tx := t.1 }, t.2)
    else (UdcTxState.prune
      { tx := t.1, udc := r.1, origs := s.origs ++ [(s.tx.txNext, pre)] }, t.2)
  | .pdcp (.reestablish sec) =>
    let k := q.tx.cfg.kind
    if k.isAm && k.isUserPlane then
      let u0 := if q.tx.cfg.drbContinueUDC then s.udc else UdcState.init q.udc
      let keep := s.tx.buf.takeWhile (·.confirmed)
      let r := udcReprepare q s.origs u0 (fromFirstUnconfirmed s.tx.buf)
      let t := txStep q.inner { s.tx with buf := keep ++ r.2 } (.reestablish sec)
      (UdcTxState.prune { tx := t.1, udc := r.1, origs := s.origs }, t.2)
    else
      let t := txStep q.inner s.tx (.reestablish sec)
      (UdcTxState.prune { s with tx := t.1 }, t.2)
  | .pdcp i =>
    let t := txStep q.inner s.tx i
    (UdcTxState.prune { s with tx := t.1 }, t.2)

/-- The transmitting entity with UDC as a machine. -/
def udcTxMachine (q : UdcTxParams) (sec : SecurityConfig) : Machine UdcTxState UdcTxInput TxOutput where
  init := { tx := txInit q.inner sec, udc := UdcState.init q.udc }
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
