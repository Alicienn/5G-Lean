/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Udc
import FiveGLean.TS38323.Tx

/-!
# TS 38.323 clauses 5.7, 5.12 and annex A: ROHC and EHC configuration and header layout

In plain words: ROHC (IP header compression) and EHC (Ethernet header compression) are
configured by upper layers per bearer. This module models what TS 38.323 itself says about
them: which bearers may use them, the parameters of a ROHC channel (one channel per direction,
the same values for both) and of EHC, the context identifier (CID) space with the CID reserved
for uncompressed flows, where feedback goes, and where the compressed headers sit in a PDU
(UDC header after the SDAP header, ROHC header after the EHC header). The compression
algorithms are the abstract `HeaderCompression` of `Rx.lean` (AMB-7308).
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- The opposite direction. -/
def Direction.opposite : Direction → Direction
  | .uplink => .downlink
  | .downlink => .uplink

/-! ## Which bearers may use header compression -/

/-- ROHC may be configured for DRBs and MRBs, and for sidelink DRBs (IP SDUs) (5.7.2). -/
def rohcAllowed : RbKind → Bool
  | .drb _ | .mrb _ | .slDrbUnicast _ => true
  | _ => false

/-- EHC may be configured for DRBs and MRBs (5.12.2). -/
def ehcAllowed : RbKind → Bool
  | .drb _ | .mrb _ => true
  | _ => false

/-! ## ROHC channel parameters (5.7.3) -/

/-- Configuration of ROHC given by upper layers: `maxCID` and `profiles` (M parameters),
`uplinkOnlyROHC` versus `rohc`. `reservedCid` is the CID value reserved for uncompressed flows,
an implementation choice (see AMB-7321). -/
structure RohcConfig where
  maxCid : Nat
  profiles : List Nat
  uplinkOnly : Bool := false
  reservedCid : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The reserved CID lies in the CID space `0 .. MAX_CID` (5.7.3: one CID value shall always be
reserved for uncompressed flows; AMB-7332). -/
def RohcConfig.valid (c : RohcConfig) : Bool := decide (c.reservedCid ≤ c.maxCid)

/-- LARGE_CIDS is not configured but inferred: TRUE iff MAX_CID > 15 (5.7.3). -/
def RohcConfig.largeCids (c : RohcConfig) : Bool := decide (15 < c.maxCid)

/-- The parameters of one ROHC channel; FEEDBACK_FOR and MRRU are not used (5.7.3). -/
structure RohcChannel where
  dir : Direction
  maxCid : Nat
  largeCids : Bool
  profiles : List Nat
  reservedCid : Nat
  deriving Repr, DecidableEq

/-- The ROHC channels of a PDCP entity: with `rohc` one channel per direction, with
`uplinkOnlyROHC` the uplink only; one set of parameters per channel, and with `rohc` the same
values for both channels (5.7.3). -/
@[req "REQ-38323-5.7.3-001" "REQ-38323-5.7.3-002"]
def rohcChannels (c : RohcConfig) : List RohcChannel :=
  let mk (d : Direction) : RohcChannel :=
    { dir := d, maxCid := c.maxCid, largeCids := c.largeCids, profiles := c.profiles,
      reservedCid := c.reservedCid }
  if c.uplinkOnly then [mk .uplink] else [mk .downlink, mk .uplink]

/-- With `rohc` configured, both channels of the entity have the same parameter values. -/
theorem rohcChannels_same_params (c : RohcConfig) (h : c.uplinkOnly = false) :
    ∀ a ∈ rohcChannels c, ∀ b ∈ rohcChannels c,
      a.maxCid = b.maxCid ∧ a.largeCids = b.largeCids ∧ a.profiles = b.profiles ∧
      a.reservedCid = b.reservedCid := by
  intro a ha b hb
  simp [rohcChannels, h] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem rohcChannels_uplinkOnly (c : RohcConfig) (h : c.uplinkOnly = true) :
    (rohcChannels c).map (·.dir) = [.uplink] := by
  simp [rohcChannels, h]

/-! ## CID space (5.7.3, 5.12.3) -/

/-- The CID values usable for compressed flows: `0 .. maxCid` without the one reserved for
uncompressed flows (5.7.3 MAX_CID, 5.12.3 MAX_CID_EHC_UL: "One CID value shall always be
reserved for uncompressed flows"; the reserved value is taken inside the range, see
AMB-7321). -/
@[req "REQ-38323-5.7.3-003" "REQ-38323-5.12.3-002"]
def flowCids (maxCid reserved : Nat) : List Nat :=
  (List.range (maxCid + 1)).filter (· != reserved)

/-- Pick a CID for a new compressed flow: the smallest usable one not in use. `none` means that
all CIDs are used and the flow is associated with an existing CID or sent uncompressed (5.7.4
NOTE 1, A.1 NOTE). -/
def assignCid (maxCid reserved : Nat) (used : List Nat) : Option Nat :=
  (flowCids maxCid reserved).find? (· ∉ used)

/-- A CID assigned to a compressed flow is within MAX_CID and is never the reserved one. -/
theorem assignCid_spec (maxCid reserved : Nat) (used : List Nat) (c : Nat)
    (h : assignCid maxCid reserved used = some c) :
    c ≤ maxCid ∧ c ≠ reserved ∧ c ∉ used := by
  unfold assignCid at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [flowCids, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hm
  simp only [decide_eq_true_eq] at hp
  exact ⟨by omega, hm.2, hp⟩

/-- The reserved CID is never available to a compressed flow. -/
theorem reserved_not_in_flowCids (maxCid reserved : Nat) : reserved ∉ flowCids maxCid reserved := by
  simp [flowCids]

/-! ## EHC parameters (5.12.3) -/

/-- Configuration of EHC given by upper layers: `maxCID-EHC-UL`. -/
structure EhcConfig where
  maxCidUl : Nat
  reservedCid : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The reserved CID lies in `0 .. maxCID-EHC-UL` (AMB-7332). -/
def EhcConfig.valid (c : EhcConfig) : Bool := decide (c.reservedCid ≤ c.maxCidUl)

/-- CIDs usable by the EHC compressor in the uplink (5.12.3). -/
@[req "REQ-38323-5.12.3-001"]
def EhcConfig.flowCids (c : EhcConfig) : List Nat := FiveGLean.TS38323.flowCids c.maxCidUl c.reservedCid

/-! ## Feedback (5.7.3 FEEDBACK_FOR) -/

/-- Feedback received on one ROHC channel of the entity refers to the channel in the opposite
direction of the same entity. -/
@[req "REQ-38323-5.7.3-004"]
def rohcFeedbackRef (rxDir : Direction) : Direction := rxDir.opposite

/-- The ROHC feedback of a run of the receiving entity (received on direction `rxDir`), each
with the channel it refers to. -/
def rohcFeedbackTargets (rxDir : Direction) (os : List RxOutput) : List (Direction × Bytes) :=
  os.filterMap fun o => match o with
    | .rohcFeedback fb => some (rohcFeedbackRef rxDir, fb)
    | _ => none

/-! ## Header compression configuration of an entity -/

/-- Which header compression protocols are configured for an entity. -/
structure HcConfig where
  rohc : Option RohcConfig := none
  ehc : Option EhcConfig := none
  udc : Option UdcConfig := none
  deriving Repr, DecidableEq, Inhabited

/-- A configuration is allowed for the bearer kind: ROHC and EHC may be configured for a
bearer that carries user plane data of the right kind, and need not be (5.7.2, 5.12.2); UDC
only for DRBs (5.14.2). Each protocol is configured independently (4.2.2). -/
@[req "REQ-38323-5.7.2-001" "REQ-38323-5.12.2-001"]
def HcConfig.valid (k : RbKind) (c : HcConfig) : Bool :=
  (c.rohc.isNone || rohcAllowed k) && (c.ehc.isNone || ehcAllowed k) &&
  (c.udc.isNone || udcAllowed k) &&
  (c.rohc.all RohcConfig.valid) && (c.ehc.all EhcConfig.valid)

/-- A valid configuration always reserves one CID of the space: the usable CIDs are one fewer
than the CID values, and the reserved one is never among them (5.7.3, 5.12.3). -/
theorem flowCids_reserved (maxCid reserved : Nat) (h : reserved ≤ maxCid) :
    (flowCids maxCid reserved).length = maxCid ∧ reserved ∉ flowCids maxCid reserved := by
  refine ⟨?_, reserved_not_in_flowCids maxCid reserved⟩
  unfold flowCids
  rw [← List.Nodup.erase_eq_filter (List.nodup_range), List.length_erase_of_mem (by simpa using Nat.lt_succ_of_le h)]
  simp

/-- Both choices are possible on a DRB: configuring ROHC (or EHC) is optional. -/
theorem hcValid_optional :
    HcConfig.valid (.drb true) {} = true ∧
    HcConfig.valid (.drb true) { rohc := some { maxCid := 15, profiles := [1] } } = true ∧
    HcConfig.valid (.drb true) { ehc := some { maxCidUl := 3 } } = true ∧
    HcConfig.valid .srb { rohc := some { maxCid := 15, profiles := [1] } } = false := by decide

/-! ## Header layout in a PDU (5.12.7, 5.14.3) -/

/-- The headers a PDCP SDU can carry in front of its payload. -/
structure HeaderStack where
  sdap : Bytes := []
  udc : Bytes := []
  ehc : Bytes := []
  rohc : Bytes := []
  deriving Repr, DecidableEq

/-- Octet layout of the SDU: the SDAP header first, then the UDC header (5.14.3: after the
SDAP header), then the EHC header and the ROHC header (5.12.7: the ROHC header located after
the EHC header), then the payload. -/
@[req "REQ-38323-5.12.7-001"]
def HeaderStack.layout (h : HeaderStack) (payload : Bytes) : Bytes :=
  h.sdap ++ h.udc ++ h.ehc ++ h.rohc ++ payload

theorem layout_rohc_after_ehc (h : HeaderStack) (payload : Bytes) :
    (h.layout payload).drop (h.sdap.length + h.udc.length + h.ehc.length) =
      h.rohc ++ payload := by
  have e : h.layout payload = (h.sdap ++ h.udc ++ h.ehc) ++ (h.rohc ++ payload) := by
    simp [HeaderStack.layout]
  rw [e, List.drop_left' (by simp; omega)]

theorem layout_ehc_at (h : HeaderStack) (payload : Bytes) :
    ((h.layout payload).drop (h.sdap.length + h.udc.length)).take h.ehc.length = h.ehc := by
  have e : h.layout payload = (h.sdap ++ h.udc) ++ (h.ehc ++ (h.rohc ++ payload)) := by
    simp [HeaderStack.layout]
  rw [e, List.drop_left' (by simp), List.take_left' rfl]

/-- A compression chain: EHC then ROHC. Each protocol splits the bytes it receives into its
compressed header and the rest. -/
structure StackedCompressor where
  ehc : Bytes → Bytes × Bytes := fun b => ([], b)
  rohc : Bytes → Bytes × Bytes := fun b => ([], b)

/-- The compressed SDU: the SDAP header untouched (5.7.4, 5.14.4), then the EHC header, then
the ROHC header and the payload (5.12.7). -/
def StackedCompressor.compress (sc : StackedCompressor) (sdapLen : Nat) (sdu : Bytes) : Bytes :=
  let body := sdu.drop sdapLen
  let e := sc.ehc body
  let r := sc.rohc e.2
  ({ sdap := sdu.take sdapLen, ehc := e.1, rohc := r.1 } : HeaderStack).layout r.2

/-- The chain as the abstract compressor of `TxParams` (decompression is not modelled). -/
def StackedCompressor.toHc (sc : StackedCompressor) (sdapLen : Nat) : HeaderCompression :=
  { compress := sc.compress sdapLen }

/-! ## Ethernet header (annex A.1) -/

/-- An 802.1Q TAG: TPID (0x8100, or 0x88A8 for a service tag) and TCI. -/
structure VlanTag where
  tpid : Nat
  tci : Nat
  deriving Repr, DecidableEq

/-- The Ethernet header fields EHC works on (A.1): DESTINATION ADDRESS, SOURCE ADDRESS, any
number of 802.1Q TAGs, LENGTH/TYPE. PREAMBLE, SFD and FCS are not transmitted in the 3GPP system
and PAD is not compressed. -/
structure EthHeader where
  dst : Bytes
  src : Bytes
  tags : List VlanTag := []
  etherType : Nat
  deriving Repr, DecidableEq

def isTpid (n : Nat) : Bool := n == 0x8100 || n == 0x88A8

def EthHeader.encode (h : EthHeader) : Bytes :=
  h.dst ++ h.src ++ h.tags.flatMap (fun t => beEncode 2 t.tpid ++ beEncode 2 t.tci) ++
    beEncode 2 h.etherType

/-- Read the tags and the LENGTH/TYPE field after the two addresses; `fuel` bounds the number
of tags. -/
def parseTags : Nat → Bytes → Option (List VlanTag × Nat × Bytes)
  | 0, _ => none
  | fuel + 1, a :: b :: r =>
    let v := beDecode [a, b]
    if isTpid v then
      match r with
      | c :: d :: r' =>
        (parseTags fuel r').map fun x => (⟨v, beDecode [c, d]⟩ :: x.1, x.2)
      | _ => none
    else some ([], v, r)
  | _, _ => none

/-- EHC compression of an Ethernet frame: the fields of A.1 (addresses, all 802.1Q TAGs, type)
are removed from the packet and the payload (with PAD) is what remains. -/
@[req "REQ-38323-A.1-001"]
def ehcRemoveHeader (frame : Bytes) : Option (EthHeader × Bytes) :=
  if 12 ≤ frame.length then
    (parseTags frame.length (frame.drop 12)).map fun x =>
      ({ dst := frame.take 6, src := (frame.drop 6).take 6, tags := x.1, etherType := x.2.1 }, x.2.2)
  else none

/-- However many 802.1Q TAGs there are, all of them are part of the compressed header: the
number of octets removed is 14 plus 4 per TAG. -/
theorem encode_length (h : EthHeader) (h1 : h.dst.length = 6) (h2 : h.src.length = 6)
    :
    h.encode.length = 14 + 4 * h.tags.length := by
  simp only [EthHeader.encode, List.length_append, h1, h2, length_beEncode]
  have : ∀ (l : List VlanTag), (l.flatMap fun t => beEncode 2 t.tpid ++ beEncode 2 t.tci).length
      = 4 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons t l ih => simp [List.flatMap_cons, length_beEncode, ih]; omega
  rw [this]; omega


end FiveGLean.TS38323
