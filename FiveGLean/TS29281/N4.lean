/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29281.Gtpu
import FiveGLean.TS29244.Forwarding

/-!
# GTP-U user plane under PFCP control (TS 29.281 with TS 29.244)

The control plane (PFCP, TS 29.244) gives a UP function the peer TEID of an
outer header creation in the forwarding parameters of a FAR. This module builds
the resulting G-PDU, proves that a peer holding the matching tunnel delivers the
T-PDU unchanged, and extracts from a received Error Indication the remote
F-TEID that the UP function reports to the CP function.
-/

namespace FiveGLean.TS29281

open FiveGLean.Core FiveGLean.Spec

/-- The G-PDU a UP function emits for a FAR with outer header creation. `none`
when the FAR asks for no GTP-U header. -/
def gtpuEncapsulate (far : FiveGLean.TS29244.Forwarding.ForwardingParams) (localIp peerIp : GtpuIpAddr)
    (tpdu : Bytes) (exts : List GtpuExtHeader := []) : Option GtpuTransportPacket :=
  far.outerHeaderTeid.map fun teid =>
    { transport := { srcIp := localIp, dstIp := peerIp, srcPort := gtpuPort, dstPort := gtpuPort }
      pkt := { header := { msgType := GtpuMsgType.gPdu.toByte, teid := teid,
                           nextExtHdr := exts.head?.map (·.extType) }
               exts := exts, payload := tpdu } }

/-- A peer whose tunnel matches the TEID, and that supports every extension
header sent, delivers the T-PDU and the extension headers unchanged. -/
@[req "REQ-29281-4.2.1-001" "REQ-29281-7.1-001"]
theorem gtpuEncapsulate_delivered (far : FiveGLean.TS29244.Forwarding.ForwardingParams)
    (localIp peerIp : GtpuIpAddr) (tpdu : Bytes) (exts : List GtpuExtHeader)
    (teid : Nat) (peer : GtpuEntityState) (tun : GtpuTunnelEndpoint) (g : GtpuTransportPacket)
    (hfar : far.outerHeaderTeid = some teid)
    (hg : gtpuEncapsulate far localIp peerIp tpdu exts = some g)
    (htun : peer.findTunnel teid = some tun) (hopen : tun.ended = false)
    (hsup : ∀ e ∈ exts, peer.supportedExtHeaders.contains e.extType = true)
    (huni : peerIp.isMulticast = false) :
    gtpuStep peer g = (peer, [.deliver teid none tpdu exts]) := by
  have hnone : peer.firstUnknownRequiredExt false exts = none := by
    unfold GtpuEntityState.firstUnknownRequiredExt
    rw [List.findSome?_eq_none_iff]
    intro e he
    simp [List.contains_iff_mem.mp (hsup e he)]
  simp only [gtpuEncapsulate, hfar, Option.map_some, Option.some.injEq] at hg
  subst hg
  simp [gtpuStep, gtpuDispatch, huni, GtpuMsgType.toByte, GtpuMsgType.fromByte?,
    gtpuHandleGPdu, htun, hopen, hnone]

/-- The remote F-TEID (TEID and peer address) named by the IEs of an Error
Indication, which identifies the FAR to report over PFCP. -/
def gtpuErrorIndicationFteid (ies : List GtpuIE) : Option (Nat × GtpuIpAddr) := do
  let teid ← ies.findSome? fun | .teidDataI t => some t | _ => none
  let addr ← ies.findSome? fun | .peerAddress a => some a | _ => none
  pure (teid, addr)

/-- The Error Indication for a G-PDU lets the sender recover exactly the TEID and
peer address it used. -/
@[req "REQ-29281-7.3.1-002" "REQ-29281-7.3.1-003"]
theorem gtpuErrorIndication_fteid (localIp : GtpuIpAddr) (trigger : GtpuTransportPacket)
    (udp : Bool) (seq : Nat) (ht : trigger.pkt.header.teid < 2 ^ 32)
    (ha : trigger.transport.dstIp.wf = true) :
    (decodeGtpuIEs (gtpuBuildErrorIndication localIp trigger udp seq).pkt.payload).bind
        gtpuErrorIndicationFteid =
      some (trigger.pkt.header.teid, trigger.transport.dstIp) := by
  have hw : ∀ ie ∈ [GtpuIE.teidDataI trigger.pkt.header.teid,
      .peerAddress trigger.transport.dstIp], ie.wf := by
    intro ie hie
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hie
    rcases hie with rfl | rfl
    · exact ht
    · exact ha
  simp only [gtpuBuildErrorIndication, decodeGtpuIEs_encode _ hw]
  rfl

end FiveGLean.TS29281
