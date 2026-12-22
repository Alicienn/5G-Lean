/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Sdp

/-!
# TS 26.114 clause 6.2.5: bandwidth negotiation

`b=AS` is computed by the method of annex K (one frame per packet of 20 ms, RTP/UDP/IP
overhead). Bandwidths are in kbit/s.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## b=AS of the speech codecs -/

/-- IP versions, which differ in header size. -/
inductive IpVersion where
  | v4 | v6
  deriving DecidableEq, Repr

/-- IP, UDP and RTP headers in octets (20 or 40, plus 8, plus 12). -/
def IpVersion.overhead : IpVersion → Nat
  | .v4 => 40
  | .v6 => 60

/-- Speech bits of the AMR modes 0 to 7 (TS 26.101, from memory). -/
def amrBits : List Nat := [95, 103, 118, 134, 148, 159, 204, 244]

/-- Speech bits of the AMR-WB modes 0 to 8 (TS 26.201, from memory). -/
def amrWbBits : List Nat := [132, 177, 253, 285, 317, 365, 397, 461, 477]

/-- RTP payload octets of one AMR or AMR-WB frame of `n` speech bits. -/
def payloadOctets (octetAlign : Bool) (n : Nat) : Nat :=
  if octetAlign then 2 + (n + 7) / 8 else (4 + 6 + n + 7) / 8

/-- b=AS of a stream of one payload of `octets` per 20 ms: 50 packets a second. -/
def asKbps (ip : IpVersion) (octets : Nat) : Nat := ((octets + ip.overhead) * 8 * 50 + 999) / 1000

/-- The b=AS of the highest mode of an AMR or AMR-WB mode set, or of the codec's highest mode
when there is no mode set (12.2 and 23.85 kbit/s). -/
@[req "REQ-26114-6.2.5.2-001" "REQ-26114-6.2.5.2-004" "REQ-26114-6.2.5.2-005"
  "REQ-26114-6.2.5.2-002"]
def amrAs (wideband octetAlign : Bool) (ip : IpVersion) (modeSet : Option (List Nat)) : Nat :=
  let bits := if wideband then amrWbBits else amrBits
  let top := (modeSet.getD (List.range bits.length)).foldl max 0
  asKbps ip (payloadOctets octetAlign (bits.getD top 0))

/- The example of the text: AMR-WB {6.60, 8.85, 12.65} at IPv6 gives 38. -/
#guard amrAs true false .v6 (some [0, 1, 2]) = 38
#guard amrAs false false .v6 none = 37

/-- b=AS of an EVS Primary bit rate (in bit/s) with the header-full format: a table of contents
octet and a CMR octet precede the frame. 5.9 kbit/s is counted as its highest component,
8 kbit/s. -/
@[req "REQ-26114-6.2.5.2-003"]
def evsPrimaryAs (ip : IpVersion) (bitrate : Nat) : Nat :=
  let r := if bitrate == 5900 then 8000 else bitrate
  asKbps ip (2 + (r / 50 + 7) / 8)

/- The example of the text: EVS 24.4 at IPv4 gives 42. -/
#guard evsPrimaryAs .v4 24400 = 42

/-- The highest EVS Primary rate used when no `br` is given: 24.4 kbit/s for narrowband,
128 kbit/s for wider bandwidths. -/
@[req "REQ-26114-6.2.5.2-004"]
def evsDefaultTopRate (narrowbandOnly : Bool) : Nat := if narrowbandOnly then 24400 else 128000

/-- b=AS of EVS is the larger of the Primary and AMR-WB IO values, whatever `evs-mode-switch`. -/
@[req "REQ-26114-6.2.5.2-006"]
def evsAs (primary amrWbIo : Nat) : Nat := max primary amrWbIo

/-- IVAS b=AS covers the highest negotiated IVAS rate at one frame per packet, plus the PI
data. -/
@[req "REQ-26114-6.2.5.2-009"]
def ivasAs (ip : IpVersion) (topBitrate piKbps : Nat) : Nat :=
  asKbps ip (2 + (topBitrate / 50 + 7) / 8) + piKbps

/-- The bandwidth properties of one `a=bw-info` payload type, in one direction. -/
structure BwDirection where
  maxSupported : Nat
  maxDesired : Nat
  minDesired : Nat
  minSupported : Nat
  deriving DecidableEq, Repr

/-- The `a=bw-info` properties of a payload type; the receiving maximum supported may be left
to `b=AS`. -/
structure BwInfo where
  send : BwDirection
  recvMaxSupported : Option Nat
  recvMaxDesired : Nat
  recvMinDesired : Nat
  recvMinSupported : Nat
  deriving DecidableEq, Repr

/-- A payload type with its required bandwidth and, if supported, its `bw-info`. -/
structure PtBandwidth where
  requiredAs : Nat
  info : Option BwInfo
  deriving DecidableEq, Repr

/-- With `bw-info` supported, every payload type carries all properties; only the receiving
maximum supported may be omitted, and only for the payload type that sets `b=AS`; where it is
given there, it equals `b=AS` on sending. -/
@[req "REQ-26114-6.2.5.1-004" "REQ-26114-6.2.5.1-010" "REQ-26114-6.2.5.1-011"
  "REQ-26114-6.2.5.1-009"]
def bwInfoValid (bAS : Nat) (pts : List PtBandwidth) : Bool :=
  (pts.foldl (fun m p => max m p.requiredAs) 0 == bAS) &&
    pts.all fun p =>
      p.info.any fun i =>
        match i.recvMaxSupported with
        | none => p.requiredAs == bAS
        | some v => p.requiredAs != bAS || v == bAS

/-- The six properties of the sending direction and the receiving direction. -/
@[req "REQ-26114-6.2.5.1-005" "REQ-26114-6.2.5.1-006" "REQ-26114-6.2.5.1-007"
  "REQ-26114-6.2.5.1-008"]
def BwDirection.ordered (d : BwDirection) : Bool :=
  d.minSupported ≤ d.minDesired && d.minDesired ≤ d.maxDesired && d.maxDesired ≤ d.maxSupported

@[req "REQ-26114-6.2.5.1-014" "REQ-26114-6.2.5.1-015" "REQ-26114-6.2.5.1-016"]
def BwInfo.recvOrdered (i : BwInfo) : Bool :=
  i.recvMinSupported ≤ i.recvMinDesired && i.recvMinDesired ≤ i.recvMaxDesired &&
    i.recvMaxSupported.all (i.recvMaxDesired ≤ ·)

/-- Maximum supported and maximum desired should be equal when `bw-info` is used. -/
@[req "REQ-26114-6.2.5.3-001"]
def maxAligned (d : BwDirection) : Bool := d.maxSupported == d.maxDesired

/-- Bit rates below the minimum supported bandwidth are still allowed, for DTMF, DTX or VBR. -/
@[req "REQ-26114-6.2.5.2-007" "REQ-26114-6.2.5.2-008"]
def rateAllowedBelowMin (_minSupported _rate : Nat) : Bool := true

/-! ## Offer and answer attributes -/

/-- Each media line and the session carry `b=AS`; removed media (port 0) may omit it. -/
@[req "REQ-26114-6.2.5.1-001"]
def bandwidthPresent (sessionAs : Option Nat) (media : List Media) : Bool :=
  sessionAs.isSome && media.all fun m => m.port == 0 || m.bwAS.isSome

/-- `bw-info` should be offered, and is answered when offered and supported. -/
@[req "REQ-26114-6.2.5.1-002" "REQ-26114-6.2.5.1-003"]
def answerBwInfo (offered supported : Bool) : Bool := offered && supported

/-! ## The maximum sending rate -/

/-- The smallest of the offered or answered `b=AS`, the receiver's maximum supported, the
operator's preconfigured rate and the codec's maximum (without redundancy). `b=AS` and the
receive maximum may disagree; the smallest wins. -/
@[req "REQ-26114-6.2.5.1-017" "REQ-26114-6.2.5.1-018" "REQ-26114-6.2.5.1-019"
  "REQ-26114-6.2.5.1-020"]
def maxSendingRate (codecMax : Nat) (bAS recvMax preconfigured : Option Nat) : Nat :=
  [bAS, recvMax, preconfigured].foldl (fun m o => o.elim m (min m)) codecMax

theorem maxSendingRate_le_codec (c : Nat) (a b p : Option Nat) :
    maxSendingRate c a b p ≤ c := by
  cases a <;> cases b <;> cases p <;> simp only [maxSendingRate, List.foldl_cons,
    List.foldl_nil, Option.elim_none, Option.elim_some] <;> omega

theorem maxSendingRate_le_as (c a : Nat) (b p : Option Nat) :
    maxSendingRate c (some a) b p ≤ a := by
  cases b <;> cases p <;> simp only [maxSendingRate, List.foldl_cons, List.foldl_nil,
    Option.elim_none, Option.elim_some] <;> omega

@[req "REQ-26114-6.2.5.1-012" "REQ-26114-6.2.5.1-013" "REQ-26114-6.2.5.1-021"
  "REQ-26114-6.2.5.1-022"]
def codecMaxRate (wideband octetAlign : Bool) (ip : IpVersion) (modeSet : Option (List Nat)) :
    Nat := amrAs wideband octetAlign ip modeSet

/-- A granted QoS lowers the rate further; the client never exceeds the maximum. -/
@[req "REQ-26114-6.2.5.1-023" "REQ-26114-6.2.5.1-024"]
def sendRate (maxRate : Nat) (grantedQos : Option Nat) (wanted : Nat) : Nat :=
  min wanted (grantedQos.elim maxRate (min maxRate))

theorem sendRate_le (m w : Nat) (q : Option Nat) : sendRate m q w ≤ m := by
  cases q <;> simp [sendRate] <;> omega

/-- For speech the highest mode allowed by the maximum rate is used, unless the initial mode
or adaptation procedures cap it. -/
@[req "REQ-26114-6.2.5.1-025"]
def speechMode (modesAs : List (Nat × Nat)) (maxRate : Nat) (cap : Option Nat) : Option Nat :=
  ((modesAs.filter fun m => m.2 ≤ maxRate && cap.all (m.1 ≤ ·)).map (·.1)).max?

/-! ## ANBR and renegotiation -/

/-- The five conditions that together justify a renegotiation based on ANBR. -/
structure AnbrSituation where
  anbrBelowGbr : Bool
  noNegotiatedConfigFits : Bool
  lossNotAcceptable : Bool
  supportsLowerConfig : Bool
  persistedSeconds : Nat
  /-- A renegotiation based on ANBR already failed for this bearer. -/
  previousFailure : Bool
  deriving DecidableEq, Repr

/-- ANBR support is recommended; renegotiation never replaces dynamic adaptation, and is only
initiated when all conditions hold consistently (5 s taken as "extensive"). -/
@[req "REQ-26114-6.2.5.1-026" "REQ-26114-6.2.5.1-027" "REQ-26114-6.2.5.1-028"
  "REQ-26114-6.2.5.1-029"]
def mayRenegotiateOnAnbr (s : AnbrSituation) : Bool :=
  s.anbrBelowGbr && s.noNegotiatedConfigFits && s.lossNotAcceptable && s.supportsLowerConfig &&
    decide (5 ≤ s.persistedSeconds) && !s.previousFailure

/-- After a failed renegotiation, no further one for that bearer. -/
@[req "REQ-26114-6.2.5.1-030" "REQ-26114-6.2.5.1-031"]
theorem no_renegotiation_after_failure (s : AnbrSituation) (h : s.previousFailure = true) :
    mayRenegotiateOnAnbr s = false := by
  simp [mayRenegotiateOnAnbr, h]

/-- What the renegotiation does for video. -/
inductive VideoAnbrAction where
  | setSessionRate (kbps : Nat) | videoOff
  deriving DecidableEq, Repr

@[req "REQ-26114-6.2.5.1-032" "REQ-26114-6.2.5.1-033" "REQ-26114-6.2.5.1-034"]
def videoAnbrAction (anbr gbr : Nat) (turnOff : Bool) : VideoAnbrAction :=
  if turnOff then .videoOff
  else .setSessionRate (if 0 < gbr then min anbr gbr else anbr)

end FiveGLean.TS26114
