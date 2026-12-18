/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmBase

/-!
# TS 24.501 clause 9.11.4.13 (part 1): packet filter components

The packet filter component type identifiers and value fields of table 9.11.4.13.1, including
the (S)RTP multiplexed media identification information component
(figures 9.11.4.13.5 and 9.11.4.13.6). The QoS rules themselves are in `SmD`.
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## (S)RTP multiplexed media identification information entry -/

/-- An entry (figure 9.11.4.13.6). Present fields are, in this order: SSRC (4 octets), payload
type, MID identification-tag (length octet and up to 255 octets), RTP SDES header extension id
for MID, RTCP packet type. -/
structure MuxEntry where
  ssrc : Option Bytes
  payloadType : Option UInt8
  mid : Option Bytes
  sdesId : Option UInt8
  rtcpType : Option UInt8
  deriving Repr, DecidableEq

namespace MuxEntry

/-- Presence indicators in octet 12: SSRCPI bit 1, PTPI bit 2, MITPI bit 3, RSHEMPI bit 4,
RPTPI bit 5 (bits 8 to 6 spare, zero). -/
def flags (e : MuxEntry) : UInt8 :=
  octet (16 * bn e.rtcpType.isSome + 8 * bn e.sdesId.isSome + 4 * bn e.mid.isSome
    + 2 * bn e.payloadType.isSome + bn e.ssrc.isSome)

/-- The contents after the length octet: flags octet and the present fields, each "placed
immediately after the last present preceding field" (NOTE of the figure). -/
def body (e : MuxEntry) : Bytes :=
  e.flags :: (e.ssrc.getD [] ++ e.payloadType.toList ++ (e.mid.map lp8).getD [] ++
    e.sdesId.toList ++ e.rtcpType.toList)

/-- The SSRC field "shall be encoded as 4 octet", the MID identification-tag has at most
255 octets, "at least one of the SSRCPI, PTPI, MITPI, RSHEMPI, and RPTPI shall be set to 1"
(NOTE 4), the payload type is "an integer between 0 (inclusive) and 127 (inclusive)" (the other
values are spare), and an entry for (s)RTCP contains the RTCP packet type field and at least one
of the SSRC field and MID identification-tag field. -/
@[req "REQ-24501-9.11.4.13-065" "REQ-24501-9.11.4.13-068" "REQ-24501-9.11.4.13-069"
  "REQ-24501-9.11.4.13-071"]
def wfBase (e : MuxEntry) : Prop :=
  (∀ a, e.ssrc = some a → a.length = 4) ∧
  (∀ p, e.payloadType = some p → p.toNat ≤ 127) ∧
  (∀ m, e.mid = some m → m.length ≤ 255) ∧
  (e.ssrc.isSome ∨ e.payloadType.isSome ∨ e.mid.isSome ∨ e.sdesId.isSome ∨ e.rtcpType.isSome) ∧
  (e.rtcpType.isSome → e.ssrc.isSome ∨ e.mid.isSome) ∧
  e.body.length < 256

/-- "An (S)RTP multiplexed media identification information entry for (s)RTP shall contain payload
type field, additionally, it may contain: a) SSRC field; b) MID identification-tag field and RTP
SDES header extension id for MID; or c) both a) and b)." An entry without RTCP packet type is an
entry for (s)RTP; one with an RTCP packet type and a payload type is an entry for (s)RTP and
(s)RTCP, which must also contain the SSRC, or the MID identification-tag with its RTP SDES header
extension id for MID, or both ("(s)RTP and (s)RTCP shall contain: a) SSRC field; b) MID
identification-tag field and RTP SDES header extension id for MID field; or c) both"). In both
cases the MID identification-tag and the RTP SDES header extension id are present together. -/
@[req "REQ-24501-9.11.4.13-066" "REQ-24501-9.11.4.13-067"]
def kindOk (e : MuxEntry) : Prop :=
  (e.rtcpType = none → e.payloadType.isSome) ∧
  (e.rtcpType = none ∨ e.payloadType.isSome → (e.mid.isSome ↔ e.sdesId.isSome)) ∧
  (e.rtcpType.isSome → e.payloadType.isSome → e.ssrc.isSome ∨ e.mid.isSome)

def wf (e : MuxEntry) : Prop := e.wfBase ∧ e.kindOk

/-- "If a spare value is received, the UE shall ignore the corresponding (S)RTP multiplexed media
identification information entry": the payload type is spare above 127. -/
@[req "REQ-24501-9.11.4.13-070"]
def isSpare (e : MuxEntry) : Bool :=
  match e.payloadType with
  | some p => 127 < p.toNat
  | Option.none => false

/-- The entries of a received list that are not ignored. -/
@[req "REQ-24501-9.11.4.13-070"]
def ignoreSpare (es : List MuxEntry) : List MuxEntry := es.filter (fun e => !e.isSpare)

/-- The entry with its one-octet length (octet 11). -/
def enc (e : MuxEntry) : Bytes := lp8 e.body

def dec (bs : Bytes) : Option (MuxEntry × Bytes) :=
  match unlp8 bs with
  | none => none
  | some ([], _) => none
  | some (fl :: rest, r) =>
    match optTake (flag fl 0) 4 rest with
    | none => none
    | some (ssrc, rest) =>
    match optByte (flag fl 1) rest with
    | none => none
    | some (pt, rest) =>
    match optLp8 (flag fl 2) rest with
    | none => none
    | some (mid, rest) =>
    match optByte (flag fl 3) rest with
    | none => none
    | some (sdes, rest) =>
    match optByte (flag fl 4) rest with
    | some (rt, []) => some (⟨ssrc, pt, mid, sdes, rt⟩, r)
    | _ => none

theorem flag_flags (e : MuxEntry) :
    flag e.flags 0 = e.ssrc.isSome ∧ flag e.flags 1 = e.payloadType.isSome ∧
    flag e.flags 2 = e.mid.isSome ∧ flag e.flags 3 = e.sdesId.isSome ∧
    flag e.flags 4 = e.rtcpType.isSome := by
  have := bn_le e.ssrc.isSome; have := bn_le e.payloadType.isSome; have := bn_le e.mid.isSome
  have := bn_le e.sdesId.isSome; have := bn_le e.rtcpType.isSome
  simp only [flags, flag_octet_iff]
  omega

theorem dec_enc (e : MuxEntry) (rest : Bytes) (h : e.wf) : dec (enc e ++ rest) = some (e, rest) := by
  obtain ⟨ssrc, pt, mid, sdes, rt⟩ := e
  obtain ⟨⟨h1, _, h3, _, _, h6⟩, _⟩ := h
  obtain ⟨f0, f1, f2, f3, f4⟩ := flag_flags ⟨ssrc, pt, mid, sdes, rt⟩
  dsimp only at h1 h3 f0 f1 f2 f3 f4
  have hb : (body ⟨ssrc, pt, mid, sdes, rt⟩).length < 256 := h6
  simp only [enc, dec]
  rw [unlp8_lp8 _ _ hb]
  simp only [body, f0, f1, f2, f3, f4, List.append_assoc]
  rw [optTake_enc ssrc 4 _ h1]
  simp only []
  rw [optByte_enc pt]
  simp only []
  rw [optLp8_enc mid _ (fun a ha => by have := h3 a ha; omega)]
  simp only []
  rw [optByte_enc sdes]
  simp only []
  rw [show rt.toList = rt.toList ++ [] by simp, optByte_enc rt]

end MuxEntry

/-! ## Packet filter components -/

/-- A packet filter component: type identifier and value field (table 9.11.4.13.1).
Addresses and masks are octet strings of the length of the clause, numeric fields are natural
numbers of the width of the clause (ports and Ethertype 16 bits, SPI 32 bits, flow label
20 bits, VIDs 12 bits). -/
inductive PfComponent where
  | matchAll
  | ipv4Remote (addr mask : Bytes)
  | ipv4Local (addr mask : Bytes)
  | ipv6Remote (addr : Bytes) (prefixLen : UInt8)
  | ipv6Local (addr : Bytes) (prefixLen : UInt8)
  | protocolId (v : UInt8)
  | localPort (p : Nat)
  | localPortRange (lo hi : Nat)
  | remotePort (p : Nat)
  | remotePortRange (lo hi : Nat)
  | spi (v : Nat)
  | tos (v mask : UInt8)
  | flowLabel (v : Nat)
  | dstMac (a : Bytes)
  | srcMac (a : Bytes)
  | cVid (v : Nat)
  | sVid (v : Nat)
  | cPcpDei (pcp : Fin 8) (dei : Bool)
  | sPcpDei (pcp : Fin 8) (dei : Bool)
  | extCPcpDei (pcp : Option (Fin 8)) (dei : Option Bool)
  | extSPcpDei (pcp : Option (Fin 8)) (dei : Option Bool)
  | ethertype (v : Nat)
  | dstMacRange (lo hi : Bytes)
  | srcMacRange (lo hi : Bytes)
  | rtpMux (entries : List MuxEntry)
  deriving Repr, DecidableEq

namespace PfComponent

/-- The packet filter component type identifier (first octet of a component). -/
def typeId : PfComponent → Nat
  | matchAll => 0x01
  | ipv4Remote _ _ => 0x10
  | ipv4Local _ _ => 0x11
  | ipv6Remote _ _ => 0x21
  | ipv6Local _ _ => 0x23
  | protocolId _ => 0x30
  | localPort _ => 0x40
  | localPortRange _ _ => 0x41
  | remotePort _ => 0x50
  | remotePortRange _ _ => 0x51
  | spi _ => 0x60
  | tos _ _ => 0x70
  | flowLabel _ => 0x80
  | dstMac _ => 0x81
  | srcMac _ => 0x82
  | cVid _ => 0x83
  | sVid _ => 0x84
  | cPcpDei _ _ => 0x85
  | sPcpDei _ _ => 0x86
  | ethertype _ => 0x87
  | dstMacRange _ _ => 0x88
  | srcMacRange _ _ => 0x89
  | extCPcpDei _ _ => 0x8A
  | extSPcpDei _ _ => 0x8B
  | rtpMux _ => 0x91

/-- The extended PCP/DEI octet of figures 9.11.4.13.7 and 9.11.4.13.8: bits 8 and 7 zero,
bit 6 PCP indicator, bit 5 DEI indicator, bits 4 to 2 PCP, bit 1 DEI (the fields that are
marked absent are spare and coded as zero). -/
def extOctet (pcp : Option (Fin 8)) (dei : Option Bool) : UInt8 :=
  octet (32 * bn pcp.isSome + 16 * bn dei.isSome + 2 * (pcp.getD 0).val + bn (dei.getD false))

/-- The value field of a component. The sentences of the clause on the value fields: a
four-octet address and a four-octet mask, a sixteen-octet address and a prefix length octet,
one-octet protocol identifier, two-octet ports, ranges as low and high limit with the low limit
first, four-octet SPI, type-of-service and mask, three-octet flow label with bits 8 to 5 of the
first octet spare, six-octet MAC addresses, VIDs in two octets with bits 8 to 5 of the first
octet spare, PCP/DEI octets with bits 8 to 5 spare (bits 8 and 7 zero for the extended types),
two-octet Ethertype, MAC address ranges (low limit first), and no value field for match-all. -/
@[req "REQ-24501-9.11.4.13-030" "REQ-24501-9.11.4.13-031" "REQ-24501-9.11.4.13-032"
  "REQ-24501-9.11.4.13-033" "REQ-24501-9.11.4.13-034" "REQ-24501-9.11.4.13-035"
  "REQ-24501-9.11.4.13-036" "REQ-24501-9.11.4.13-037" "REQ-24501-9.11.4.13-038"
  "REQ-24501-9.11.4.13-039" "REQ-24501-9.11.4.13-040" "REQ-24501-9.11.4.13-041"
  "REQ-24501-9.11.4.13-042" "REQ-24501-9.11.4.13-043" "REQ-24501-9.11.4.13-044"
  "REQ-24501-9.11.4.13-045" "REQ-24501-9.11.4.13-046" "REQ-24501-9.11.4.13-047"
  "REQ-24501-9.11.4.13-048" "REQ-24501-9.11.4.13-049" "REQ-24501-9.11.4.13-050"
  "REQ-24501-9.11.4.13-051" "REQ-24501-9.11.4.13-052" "REQ-24501-9.11.4.13-053"
  "REQ-24501-9.11.4.13-054" "REQ-24501-9.11.4.13-055" "REQ-24501-9.11.4.13-056"
  "REQ-24501-9.11.4.13-057" "REQ-24501-9.11.4.13-058" "REQ-24501-9.11.4.13-059"
  "REQ-24501-9.11.4.13-060" "REQ-24501-9.11.4.13-061" "REQ-24501-9.11.4.13-062"
  "REQ-24501-9.11.4.13-063" "REQ-24501-9.11.4.13-064" "REQ-24501-9.11.4.13-072"
  "REQ-24501-9.11.4.13-073"]
def val : PfComponent → Bytes
  | matchAll => []
  | ipv4Remote a m => a ++ m
  | ipv4Local a m => a ++ m
  | ipv6Remote a l => a ++ [l]
  | ipv6Local a l => a ++ [l]
  | protocolId v => [v]
  | localPort p => beEncode 2 p
  | localPortRange lo hi => beEncode 2 lo ++ beEncode 2 hi
  | remotePort p => beEncode 2 p
  | remotePortRange lo hi => beEncode 2 lo ++ beEncode 2 hi
  | spi v => beEncode 4 v
  | tos v m => [v, m]
  | flowLabel v => beEncode 3 v
  | dstMac a => a
  | srcMac a => a
  | cVid v => beEncode 2 v
  | sVid v => beEncode 2 v
  | cPcpDei pcp dei => [octet (2 * pcp.val + bn dei)]
  | sPcpDei pcp dei => [octet (2 * pcp.val + bn dei)]
  | extCPcpDei pcp dei => [extOctet pcp dei]
  | extSPcpDei pcp dei => [extOctet pcp dei]
  | ethertype v => beEncode 2 v
  | dstMacRange lo hi => lo ++ hi
  | srcMacRange lo hi => lo ++ hi
  | rtpMux es => octet es.length :: encodeItems MuxEntry.enc es

/-- "Each packet filter component shall be encoded as a sequence of a one octet packet filter
component type identifier and a packet filter component value field. [...] The packet filter
component type identifier shall be transmitted first." -/
@[req "REQ-24501-9.11.4.13-019" "REQ-24501-9.11.4.13-020"]
def enc (c : PfComponent) : Bytes := octet c.typeId :: c.val

/-- Field widths and ranges (and the octet count of the (S)RTP multiplexed entries list). -/
def wf : PfComponent → Prop
  | matchAll => True
  | ipv4Remote a m | ipv4Local a m => a.length = 4 ∧ m.length = 4
  | ipv6Remote a _ | ipv6Local a _ => a.length = 16
  | protocolId _ => True
  | localPort p | remotePort p | ethertype p => p < 65536
  | localPortRange lo hi | remotePortRange lo hi => lo < 65536 ∧ hi < 65536
  | spi v => v < 2 ^ 32
  | tos _ _ => True
  | flowLabel v => v < 2 ^ 20
  | dstMac a | srcMac a => a.length = 6
  | cVid v | sVid v => v < 4096
  | cPcpDei _ _ | sPcpDei _ _ | extCPcpDei _ _ | extSPcpDei _ _ => True
  | dstMacRange lo hi | srcMacRange lo hi => lo.length = 6 ∧ hi.length = 6
  | rtpMux es => es.length < 256 ∧ ∀ e ∈ es, e.wf

def extPcp (b : UInt8) : Option (Fin 8) :=
  if flag b 5 then some (fin' b 1 3) else none

def extDei (b : UInt8) : Option Bool :=
  if flag b 4 then some (flag b 0) else none

/-- Decoding of one component followed by other octets. Reserved type identifiers are rejected
and the spare bits of the flow label, VIDs and PCP/DEI octets are ignored. -/
def dec : Bytes → Option (PfComponent × Bytes)
  | [] => none
  | t :: rest =>
    match t.toNat with
    | 0x01 => some (matchAll, rest)
    | 0x10 => do
      let (a, r) ← split? 4 rest
      let (m, r) ← split? 4 r
      some (ipv4Remote a m, r)
    | 0x11 => do
      let (a, r) ← split? 4 rest
      let (m, r) ← split? 4 r
      some (ipv4Local a m, r)
    | 0x21 => do
      let (a, r) ← split? 16 rest
      let (l, r) ← split? 1 r
      some (ipv6Remote a (l.headD 0), r)
    | 0x23 => do
      let (a, r) ← split? 16 rest
      let (l, r) ← split? 1 r
      some (ipv6Local a (l.headD 0), r)
    | 0x30 => do
      let (v, r) ← split? 1 rest
      some (protocolId (v.headD 0), r)
    | 0x40 => do
      let (v, r) ← split? 2 rest
      some (localPort (beDecode v), r)
    | 0x41 => do
      let (lo, r) ← split? 2 rest
      let (hi, r) ← split? 2 r
      some (localPortRange (beDecode lo) (beDecode hi), r)
    | 0x50 => do
      let (v, r) ← split? 2 rest
      some (remotePort (beDecode v), r)
    | 0x51 => do
      let (lo, r) ← split? 2 rest
      let (hi, r) ← split? 2 r
      some (remotePortRange (beDecode lo) (beDecode hi), r)
    | 0x60 => do
      let (v, r) ← split? 4 rest
      some (spi (beDecode v), r)
    | 0x70 => do
      let (v, r) ← split? 1 rest
      let (m, r) ← split? 1 r
      some (tos (v.headD 0) (m.headD 0), r)
    | 0x80 => do
      let (v, r) ← split? 3 rest
      some (flowLabel (beDecode v % 2 ^ 20), r)
    | 0x81 => do
      let (a, r) ← split? 6 rest
      some (dstMac a, r)
    | 0x82 => do
      let (a, r) ← split? 6 rest
      some (srcMac a, r)
    | 0x83 => do
      let (v, r) ← split? 2 rest
      some (cVid (beDecode v % 4096), r)
    | 0x84 => do
      let (v, r) ← split? 2 rest
      some (sVid (beDecode v % 4096), r)
    | 0x85 => do
      let (v, r) ← split? 1 rest
      some (cPcpDei (fin' (v.headD 0) 1 3) (flag (v.headD 0) 0), r)
    | 0x86 => do
      let (v, r) ← split? 1 rest
      some (sPcpDei (fin' (v.headD 0) 1 3) (flag (v.headD 0) 0), r)
    | 0x87 => do
      let (v, r) ← split? 2 rest
      some (ethertype (beDecode v), r)
    | 0x88 => do
      let (lo, r) ← split? 6 rest
      let (hi, r) ← split? 6 r
      some (dstMacRange lo hi, r)
    | 0x89 => do
      let (lo, r) ← split? 6 rest
      let (hi, r) ← split? 6 r
      some (srcMacRange lo hi, r)
    | 0x8A => do
      let (v, r) ← split? 1 rest
      some (extCPcpDei (extPcp (v.headD 0)) (extDei (v.headD 0)), r)
    | 0x8B => do
      let (v, r) ← split? 1 rest
      some (extSPcpDei (extPcp (v.headD 0)) (extDei (v.headD 0)), r)
    | 0x91 =>
      match rest with
      | [] => none
      | n :: r =>
        match decodeN MuxEntry.dec n.toNat r with
        | none => none
        | some (es, r) => some (rtpMux es, r)
    | _ => none

theorem extPcp_extOctet (pcp : Option (Fin 8)) (dei : Option Bool) :
    extPcp (extOctet pcp dei) = pcp := by
  have := bn_le dei.isSome; have := bn_le (dei.getD false); have := bn_le pcp.isSome
  have h5 : flag (extOctet pcp dei) 5 = pcp.isSome := by
    simp only [extOctet, flag_octet_iff]; have := (pcp.getD 0).isLt; omega
  cases pcp with
  | none => simp [extPcp, h5]
  | some p =>
    simp only [extPcp, h5, Option.isSome_some, ite_true]
    congr 1
    apply Fin.ext
    simp only [fin', fld, extOctet, toNat_octet_mod, Option.getD_some]
    have := p.isLt
    have := bn_le dei.isSome; have := bn_le (dei.getD false)
    simp only [Option.isSome_some, bn] at *
    omega

theorem extDei_extOctet (pcp : Option (Fin 8)) (dei : Option Bool) :
    extDei (extOctet pcp dei) = dei := by
  have := bn_le dei.isSome; have := bn_le (dei.getD false); have := bn_le pcp.isSome
  have h4 : flag (extOctet pcp dei) 4 = dei.isSome := by
    simp only [extOctet, flag_octet_iff]; have := (pcp.getD 0).isLt; omega
  cases dei with
  | none => simp [extDei, h4]
  | some d =>
    simp only [extDei, h4, Option.isSome_some, ite_true]
    congr 1
    simp only [extOctet, Option.getD_some]
    rw [flag_octet_iff]
    have := (pcp.getD 0).isLt
    have := bn_le (some d).isSome; have := bn_le d
    omega

theorem split?_one (x : UInt8) (rest : Bytes) : split? 1 (x :: rest) = some ([x], rest) := by
  simpa using split?_append' 1 [x] rest rfl

theorem fin'_pcp (pcp : Fin 8) (dei : Bool) : fin' (octet (2 * pcp.val + bn dei)) 1 3 = pcp := by
  have := bn_le dei; have := pcp.isLt
  apply Fin.ext
  simp only [fin', fld_octet]
  omega

theorem flag_pcp (pcp : Fin 8) (dei : Bool) : flag (octet (2 * pcp.val + bn dei)) 0 = dei := by
  have := bn_le dei; have := pcp.isLt
  rw [flag_octet_iff]
  omega

theorem mux_case (es : List MuxEntry) (rest : Bytes) (h : es.length < 256 ∧ ∀ e ∈ es, e.wf) :
    decodeN MuxEntry.dec (es.length % 256) (encodeItems MuxEntry.enc es ++ rest) = some (es, rest) := by
  rw [Nat.mod_eq_of_lt h.1]
  exact decodeN_encodeItems MuxEntry.enc MuxEntry.dec MuxEntry.wf MuxEntry.dec_enc es rest h.2

theorem dec_enc (c : PfComponent) (rest : Bytes) (h : c.wf) : dec (enc c ++ rest) = some (c, rest) := by
  cases c <;> simp_all [enc, typeId, val, dec, wf, split?_append', toNat_octet_mod,
    beDecode_beEncode, extPcp_extOctet, extDei_extOctet, split?_one, fin'_pcp, flag_pcp,
    mux_case]

end PfComponent

-- (S)RTP entry: payload type required (-066); MID tag and SDES id go together (-067).
example : MuxEntry.kindOk ⟨some [1, 2, 3, 4], some 96, Option.none, Option.none, Option.none⟩ := by
  simp [MuxEntry.kindOk]
example : ¬ MuxEntry.kindOk ⟨some [1, 2, 3, 4], Option.none, Option.none, Option.none, Option.none⟩ := by
  simp [MuxEntry.kindOk]
example : ¬ MuxEntry.kindOk ⟨Option.none, some 96, some [7], Option.none, Option.none⟩ := by
  simp [MuxEntry.kindOk]
-- Entries with a spare payload type (above 127) are ignored (-070).
#guard (MuxEntry.ignoreSpare [⟨some [1, 2, 3, 4], some 200, Option.none, Option.none, Option.none⟩,
  ⟨some [1, 2, 3, 4], some 96, Option.none, Option.none, Option.none⟩]).length = 1

end FiveGLean.TS24501.IE.Sm
