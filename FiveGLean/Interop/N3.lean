/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29281.Gtpu
import FiveGLean.TS38415.Dl
import FiveGLean.TS38415.Ul
import FiveGLean.Interop.Check

/-!
# Replaying the N3 (GTP-U) packets of a capture

The header and the extension header chain are decoded with `TS29281` and the PDU Session
Container with `TS38415`; all are encoded again to the same octets.
-/

namespace FiveGLean.Interop.N3

open FiveGLean.TS29281 FiveGLean.TS38415

/-- A decoded G-PDU or other GTP-U message. -/
structure Packet where
  msgType : Nat
  teid : Nat
  /-- PDU type (0 downlink, 1 uplink) and QFI of the PDU Session Container. -/
  container : Option (Nat × Nat)
  payload : List UInt8

/-- The PDU type and QFI of a PDU Session Container, if it decodes and encodes back. -/
def containerOf (content : List UInt8) : Option (Nat × Nat) :=
  match content with
  | first :: _ =>
    if first.toNat / 16 == 0 then
      match DlInfo.decodeFrame content with
      | .ok (x, rest) => if x.encodeExt rest == content then some (0, x.qfi) else none
      | .error _ => none
    else if first.toNat / 16 == 1 then
      match UlInfo.decodeFrame content with
      | .ok (x, rest) => if x.encodeExt rest == content then some (1, x.qfi) else none
      | .error _ => none
    else none
  | [] => none

/-- Decode one UDP payload of N3. -/
def decode (packet : Nat) (os : List UInt8) : Option Packet × List Check :=
  let fail (what : String) : Option Packet × List Check :=
    (none, [⟨"n3.decode", packet, false, what⟩])
  match decodeGtpuHeaderWithLength os with
  | none => fail "header"
  | some (h, wireLen, rest) =>
    if wireLen != h.optLength + rest.length then fail "length"
    else
      let chain := match h.nextExtHdr with
        | some t => decodeExtChain t rest
        | none => some ([], rest)
      match chain with
      | none => fail "extension headers"
      | some (exts, payload) =>
        let back := h.encodeWithLength wireLen ++ (encodeExtChain exts).2 ++ payload
        let psc := exts.find? (·.extType == GtpuExtType.pduSessionContainer)
        let info := psc.bind fun e => containerOf e.content
        let pscChecks : List Check := match psc with
          | some _ => [⟨"n3.container", packet, info.isSome, "PDU Session Container"⟩]
          | none => []
        (some ⟨h.msgType, h.teid, info, payload⟩,
          [⟨"n3.decode", packet, true, ""⟩, ⟨"n3.reencode", packet, back == os, "octets"⟩]
            ++ pscChecks)

/-- The source and destination addresses of an IPv4 packet. -/
def ipv4Addresses (p : List UInt8) : Option (List UInt8 × List UInt8) :=
  if 20 ≤ p.length && (p.headD 0).toNat / 16 == 4 then
    some ((p.drop 12).take 4, (p.drop 16).take 4)
  else none

end FiveGLean.Interop.N3
