/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clauses 7.3.7 and 7.3.8: region of interest and delay budget signalling

Byte codecs of the FCI formats and RTP header extensions, with round-trip theorems.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- High byte then low byte. -/
def be16 (v : UInt16) : List UInt8 := [(v >>> 8).toUInt8, v.toUInt8]

def un16 (h l : UInt8) : UInt16 := h.toUInt16 <<< 8 ||| l.toUInt16

theorem un16_be16 (v : UInt16) : un16 (v >>> 8).toUInt8 v.toUInt8 = v := by
  apply UInt16.toBitVec_inj.mp
  have h : ∀ w : BitVec 16,
      (w >>> 8 % 256#16) <<< 8 ||| w % 256#16 = w := by
    intro w
    have hw := w.isLt
    apply BitVec.eq_of_toNat_eq
    have e1 : (w >>> 8 % 256#16).toNat = w.toNat / 256 := by
      simp [Nat.shiftRight_eq_div_pow]; omega
    have e2 : (w % 256#16).toNat = w.toNat % 256 := by simp
    have e3 : ((w >>> 8 % 256#16) <<< 8).toNat = (w.toNat / 256) <<< 8 := by
      rw [BitVec.toNat_shiftLeft, e1, Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_or, e3, e2, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
      Nat.shiftLeft_eq]
    omega
  simpa [un16] using h v.toBitVec

/-! ## ROI feedback messages (PSFB, FMT 9) -/

/-- The RTCP payload type and feedback message type of the ROI messages. -/
@[req "REQ-26114-7.3.7-008" "REQ-26114-7.3.7-009"]
def roiPtFmt : Nat × Nat := (206, 9)

structure Region where
  x : UInt16
  y : UInt16
  width : UInt16
  height : UInt16
  deriving DecidableEq, Repr

/-- A request: exactly one arbitrary region, or one pre-defined ROI identifier. -/
inductive RoiRequest where
  | arbitrary (r : Region)
  | predefined (id : UInt8)
  deriving DecidableEq, Repr

/-- The FCI of an ROI request: four 16-bit values, or three octets of ones and `ROI_ID`. -/
@[req "REQ-26114-7.3.7-010" "REQ-26114-7.3.7-011" "REQ-26114-7.3.7-012"
  "REQ-26114-7.3.7-013"]
def encodeRoi : RoiRequest → List UInt8
  | .arbitrary r => be16 r.x ++ be16 r.y ++ be16 r.width ++ be16 r.height
  | .predefined i => [0xff, 0xff, 0xff, i]

/-- The receiver distinguishes the formats by the first 24 bits, all ones for pre-defined
requests, and by the FCI length. -/
@[req "REQ-26114-7.3.7-015" "REQ-26114-7.3.7-017" "REQ-26114-7.3.7-019"
  "REQ-26114-7.3.7-020"]
def decodeRoi : List UInt8 → Option RoiRequest
  | [a, b, c, d] => if a = 0xff ∧ b = 0xff ∧ c = 0xff then some (.predefined d) else none
  | [a, b, c, d, e, f, g, h] =>
    some (.arbitrary ⟨un16 a b, un16 c d, un16 e f, un16 g h⟩)
  | _ => none

/-- Decoding inverts encoding, the high byte of each value first. -/
@[req "REQ-26114-7.3.7-016" "REQ-26114-7.3.7-021" "REQ-26114-7.3.7-022"]
theorem decodeRoi_encodeRoi (q : RoiRequest) : decodeRoi (encodeRoi q) = some q := by
  cases q with
  | arbitrary r => simp [encodeRoi, decodeRoi, be16, un16_be16]
  | predefined i => simp [encodeRoi, decodeRoi]

/-- The ROI identifier comes from the offered `predefined_ROI` attributes. -/
@[req "REQ-26114-7.3.7-018" "REQ-26114-7.3.7-004" "REQ-26114-7.3.7-005"]
def predefinedIdKnown (offered : List UInt8) (i : UInt8) : Bool := offered.contains i

/-- Requests outside the captured picture are ignored; coordinates refer to the original
content, whatever the encoded resolution. -/
@[req "REQ-26114-7.3.7-014" "REQ-26114-7.3.7-003" "REQ-26114-7.3.7-036"]
def acceptRegion (width height : Nat) (r : Region) : Option Region :=
  if r.x.toNat + r.width.toNat ≤ width ∧ r.y.toNat + r.height.toNat ≤ height then some r
  else none

theorem acceptRegion_inside (w h : Nat) (r r' : Region) (ha : acceptRegion w h r = some r') :
    r' = r ∧ r.x.toNat + r.width.toNat ≤ w ∧ r.y.toNat + r.height.toNat ≤ h := by
  unfold acceptRegion at ha
  split at ha
  · next hc => cases ha; exact ⟨rfl, hc⟩
  · cases ha

/-! ## Sent ROI RTP header extensions (one-byte form) -/

/-- The one-byte form header: local identifier and length minus one. -/
def extHeader (id len : UInt8) : UInt8 := id <<< 4 ||| len

/-- The `Sent ROI` element for an arbitrary region (`len=7`) or a pre-defined one (`len=0`),
padded to a 32-bit boundary. -/
@[req "REQ-26114-7.3.7-025" "REQ-26114-7.3.7-026" "REQ-26114-7.3.7-027"
  "REQ-26114-7.3.7-028"]
def encodeSent (id : UInt8) : RoiRequest → List UInt8
  | .arbitrary r =>
    extHeader id 7 :: be16 r.x ++ be16 r.y ++ be16 r.width ++ be16 r.height ++ [0, 0, 0]
  | .predefined i => [extHeader id 0, i, 0, 0]

@[req "REQ-26114-7.3.7-029" "REQ-26114-7.3.7-030" "REQ-26114-7.3.7-031"]
theorem encodeSent_aligned (id : UInt8) (q : RoiRequest) : (encodeSent id q).length % 4 = 0 := by
  cases q <;> simp [encodeSent, be16]

/-- A negotiated `Sent ROI` is signalled by the sender, whatever was requested; it contains the
requested region. -/
@[req "REQ-26114-7.3.7-023" "REQ-26114-7.3.7-024" "REQ-26114-7.3.7-037"]
def sentContains (sent asked : Region) : Bool :=
  decide (sent.x.toNat ≤ asked.x.toNat) && decide (sent.y.toNat ≤ asked.y.toNat) &&
  decide (asked.x.toNat + asked.width.toNat ≤ sent.x.toNat + sent.width.toNat) &&
  decide (asked.y.toNat + asked.height.toNat ≤ sent.y.toNat + sent.height.toNat)

/-! ## Capability negotiation and FECC -/

inductive RoiDirection where
  | sendrecv | sendonly | recvonly
  deriving DecidableEq, Repr

/-- Signals flow only in the directions both sides declared; an asymmetric terminal says so
with `sendonly` or `recvonly`. -/
@[req "REQ-26114-7.3.7-032" "REQ-26114-7.3.7-033" "REQ-26114-7.3.7-034"
  "REQ-26114-7.3.7-035"]
def signalAllowed (sender receiver : RoiDirection) : Bool :=
  sender != .recvonly && receiver != .sendonly

/-- What a supporting client implements and how FECC commands move a fixed camera. -/
inductive FeccCommand where
  | pan (right : Bool) | tilt (up : Bool) | zoom (into : Bool) | focus (near : Bool)
  deriving DecidableEq, Repr

/-- FECC carries PTZF commands over H.224/H.281 in RTP; on a fixed camera pan and tilt become
translations of the 2-D picture. -/
@[req "REQ-26114-7.3.7-001" "REQ-26114-7.3.7-002" "REQ-26114-7.3.7-006"
  "REQ-26114-7.3.7-007"]
def fixedCameraMove (step : Int) : FeccCommand → Int × Int
  | .pan right => (if right then step else -step, 0)
  | .tilt up => (0, if up then -step else step)
  | .zoom _ | .focus _ => (0, 0)

/-! ## Multiple requests -/

/-- The smallest region containing all requests, as a proximity region. -/
@[req "REQ-26114-7.3.7-038" "REQ-26114-7.3.7-039" "REQ-26114-7.3.7-040"
  "REQ-26114-7.3.7-041"]
def proximity : List (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat)
  | [] => none
  | r :: rest =>
    some (rest.foldl (fun (x0, y0, x1, y1) (a, b, c, d) =>
      (min x0 a, min y0 b, max x1 c, max y1 d)) r)

/-- Without a usable proximity region, send the full view (and signal it). -/
@[req "REQ-26114-7.3.7-042"]
def viewFor (full : Region) (derived : Option Region) : Region := derived.getD full

/-! ## Delay budget information (FMT 10) -/

/-- A DBI message: additional delay in ms, its sign (`true` positive) and query flag (`true`
for a request by the media sender). -/
structure Dbi where
  delayMs : UInt16
  positive : Bool
  query : Bool
  deriving DecidableEq, Repr

@[req "REQ-26114-7.3.8-002" "REQ-26114-7.3.8-003" "REQ-26114-7.3.8-004"
  "REQ-26114-7.3.8-001"]
def dbiFmt : Nat := 10

/-- The FCI: delay (high byte first), `s`, `q` and zero padding. -/
@[req "REQ-26114-7.3.8-007" "REQ-26114-7.3.8-008" "REQ-26114-7.3.8-009"
  "REQ-26114-7.3.8-010"]
def encodeDbi (d : Dbi) : List UInt8 :=
  be16 d.delayMs ++
    [(if d.positive then 0x80 else 0) ||| (if d.query then 0x40 else 0), 0]

@[req "REQ-26114-7.3.8-011" "REQ-26114-7.3.8-012" "REQ-26114-7.3.8-016"]
def decodeDbi : List UInt8 → Option Dbi
  | [h, l, f, _] => some ⟨un16 h l, f &&& 0x80 != 0, f &&& 0x40 != 0⟩
  | _ => none

@[req "REQ-26114-7.3.8-017"]
theorem decodeDbi_encodeDbi (d : Dbi) : decodeDbi (encodeDbi d) = some d := by
  obtain ⟨v, s, q⟩ := d
  cases s <;> cases q <;> simp [encodeDbi, decodeDbi, be16, un16_be16]

/-- Who sends a DBI message and why: the media receiver reports available budget (`q=0`), the
media sender asks for budget (`q=1`). -/
@[req "REQ-26114-7.3.8-005" "REQ-26114-7.3.8-014" "REQ-26114-7.3.8-015"
  "REQ-26114-7.3.8-006"]
def queryBit (fromMediaSender : Bool) : Bool := fromMediaSender

/-- A sequence of messages reports budget in increments. -/
@[req "REQ-26114-7.3.8-013"]
def totalBudget (msgs : List Dbi) : Int :=
  msgs.foldl (fun t d => if d.positive then t + d.delayMs.toNat else t - d.delayMs.toNat) 0

/-! ### Rate limiting with T_DBI -/

/-- `T_DBI` is between 1 and 3 s (milliseconds here). -/
@[req "REQ-26114-7.3.8-021"]
def validTdbi (t : Nat) : Bool := 1000 ≤ t && t ≤ 3000

/-- Each side sends at most once every `T_DBI`. -/
@[req "REQ-26114-7.3.8-018" "REQ-26114-7.3.8-020"]
def mayIndicate (tdbi : Nat) (lastMs : Option Nat) (nowMs : Nat) : Bool :=
  lastMs.all fun t => decide (t + tdbi ≤ nowMs)

/-- An indication holds for at least `T_DBI`; after that, silence means it still holds. -/
@[req "REQ-26114-7.3.8-019" "REQ-26114-7.3.8-025" "REQ-26114-7.3.8-027"]
def heldBudget (latest : Option Int) : Int := latest.getD 0

/-- A request arriving within the window does not trigger a new indication; after it, a changed
budget is reported. -/
@[req "REQ-26114-7.3.8-022" "REQ-26114-7.3.8-023" "REQ-26114-7.3.8-024"
  "REQ-26114-7.3.8-026"]
def onDbiRequest (tdbi lastIndicationMs nowMs : Nat) (changed : Bool) : Bool :=
  decide (lastIndicationMs + tdbi ≤ nowMs) && changed

theorem onDbiRequest_window (t l now : Nat) (c : Bool) (h : now < l + t) :
    onDbiRequest t l now c = false := by
  have : ¬ l + t ≤ now := by omega
  simp [onDbiRequest, this]

/-- The RAN prohibit timer may limit what DBI achieves; if both sides' timers are at most 3 s
`T_DBI` is chosen at least as large. -/
@[req "REQ-26114-7.3.8-028" "REQ-26114-7.3.8-029" "REQ-26114-7.3.8-030"
  "REQ-26114-7.3.8-031"]
def tdbiFor (ulProhibitMs dlProhibitMs : Nat) : Nat :=
  if ulProhibitMs ≤ 3000 ∧ dlProhibitMs ≤ 3000 then max 1000 (max ulProhibitMs dlProhibitMs)
  else 3000

theorem tdbiFor_valid (u d : Nat) : validTdbi (tdbiFor u d) = true := by
  unfold validTdbi tdbiFor; split <;> simp <;> omega

/-! ### Gateways and conferences -/

/-- A media gateway toward circuit-switched media may answer DBI requests itself, at lower
end-to-end gains; conferences and MSMTSI use DBI in both directions. -/
@[req "REQ-26114-7.3.8-032" "REQ-26114-7.3.8-033" "REQ-26114-7.3.8-034"
  "REQ-26114-7.3.8-035"]
def gatewayTerminatesDbi (transcodingToCs : Bool) : Bool := transcodingToCs

@[req "REQ-26114-7.3.8-036" "REQ-26114-7.3.8-037" "REQ-26114-7.3.8-038"]
def msmtsiDbiDirections : List (String × String) :=
  [("MSMTSI client", "MSMTSI MRF"), ("MSMTSI MRF", "MSMTSI client")]

end FiveGLean.TS26114
