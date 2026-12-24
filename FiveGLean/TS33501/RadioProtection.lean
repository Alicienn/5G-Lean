/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AsUpSecurity
import FiveGLean.TS38323.Rx

/-!
# TS 33.501 clauses 5.2.3 and 5.3.3: integrity and replay protection over PDCP

What the UE and the gNB do with the PDCP entity of TS 38.323 on a radio bearer whose integrity
protection is on: the sender computes the MAC-I of each PDU, the receiver discards a PDU whose
MAC-I does not verify and a PDU whose COUNT was already received.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS38323

/-- Integrity and replay protection of the PDCP entity that sends in direction `tx` and receives
in direction `rx`: the MAC-I over the header and the data is part of what is sent; an accepted PDU
carries the MAC-I of its header and data; a PDU that fails this check is discarded; a PDU whose
COUNT is old or already stored is discarded. -/
def PdcpProtects (cfg : PdcpConfig) (tx rx : Direction) : Prop :=
  (∀ (sec : SecurityConfig) (count sduType knrp : Nat) (sdu : List UInt8), sec.active = true →
    (protect cfg sec tx count sduType knrp sdu).plaintext =
      sdu.drop cfg.sdapHeaderLen ++ sec.macI tx count
        (encodeDataHeader (DataFormat.ofKind cfg.kind cfg.snLength)
          { sn := snOf cfg.snLength count, sduType := sduType, knrpSessId := knrp, data := [] }
          ++ sdu)) ∧
  (∀ (sec : SecurityConfig) (count : Nat) (header sdu : List UInt8) (p : DataPdu),
    sec.active = true → sec.integrity.isSome = true →
    unprotect cfg sec rx count header p = some sdu →
    sec.macI rx count (header ++ sdu) =
      (if cfg.kind.cipheringApplicable then
          sec.decipher rx count (p.data.drop cfg.sdapHeaderLen ++ p.macI.getD [])
        else p.data.drop cfg.sdapHeaderLen ++ p.macI.getD []).drop
          (p.data.drop cfg.sdapHeaderLen).length) ∧
  (∀ (hc : HeaderCompression) (st : RxState) (raw : List UInt8) (p : DataPdu) (c : Nat),
    rcvdCount cfg.snLength st.rxDeliv p.sn = some c →
    unprotect cfg st.sec rx c
      (raw.take (DataFormat.ofKind cfg.kind cfg.snLength).headerLen) p = none →
    onData cfg rx hc st raw p = (st, [], [.integrityFailure c])) ∧
  (∀ (hc : HeaderCompression) (st : RxState) (raw : List UInt8) (p : DataPdu) (c : Nat)
      (sdu : List UInt8),
    rcvdCount cfg.snLength st.rxDeliv p.sn = some c →
    unprotect cfg st.sec rx c
      (raw.take (DataFormat.ofKind cfg.kind cfg.snLength).headerLen) p = some sdu →
    c < st.rxDeliv ∨ st.buf.any (fun e => e.count == c) = true →
    onData cfg rx hc st raw p = (st, [], [.discardPdu]))

/-- A Uu bearer on which PDCP integrity protection is on has the protections of
`PdcpProtects`. -/
theorem pdcp_protects (cfg : PdcpConfig) (tx rx : Direction) (hon : cfg.integrityOn = true)
    (hp : cfg.macIPresent = true) (hs : cfg.kind.isSidelink = false) :
    PdcpProtects cfg tx rx := by
  refine ⟨fun sec count sduType knrp sdu ha => ?_, fun sec count header sdu p ha hi h => ?_,
    fun hc st raw p c hcnt hf => ?_, fun hc st raw p c sdu hcnt hok hdup => ?_⟩
  · simp [protect, hp, hon, ha]
  · unfold unprotect at h
    by_cases hc : cfg.kind.cipheringApplicable = true
    · simp [hc, hp, hon, ha, hi] at h ⊢
      obtain ⟨hm, rfl⟩ := h
      exact hm
    · simp [hc, hp, hon, ha, hi] at h ⊢
      obtain ⟨hm, rfl⟩ := h
      exact hm
  · exact onData_integrity_failure_discards cfg rx hc st raw p c hcnt (by simpa [hs] using hf)
  · exact onData_duplicate_or_old_discards cfg rx hc st raw p c sdu hcnt
      (by simpa [hs] using hok) hdup

/-- The UE protects the user data of a DRB with integrity protection: it sends uplink and
receives downlink. -/
@[req "REQ-33501-5.2.3-001"]
theorem ue_protects_user_data (cfg : PdcpConfig) (am : Bool) (hk : cfg.kind = .drb am)
    (hi : cfg.integrityProtection = true) : PdcpProtects cfg .uplink .downlink :=
  pdcp_protects cfg _ _ (by simp [PdcpConfig.integrityOn, hk, hi])
    (by simp [PdcpConfig.macIPresent, hk, hi]) (by simp [RbKind.isSidelink, hk])

/-- The gNB protects the user data of a DRB with integrity protection: it sends downlink and
receives uplink. -/
@[req "REQ-33501-5.3.3-001"]
theorem gnb_protects_user_data (cfg : PdcpConfig) (am : Bool) (hk : cfg.kind = .drb am)
    (hi : cfg.integrityProtection = true) : PdcpProtects cfg .downlink .uplink :=
  pdcp_protects cfg _ _ (by simp [PdcpConfig.integrityOn, hk, hi])
    (by simp [PdcpConfig.macIPresent, hk, hi]) (by simp [RbKind.isSidelink, hk])

/-- The gNB protects RRC signalling, carried on the SRBs, on which PDCP integrity protection is
always on. -/
@[req "REQ-33501-5.3.3-003"]
theorem gnb_protects_rrc (cfg : PdcpConfig) (hk : cfg.kind = .srb) :
    PdcpProtects cfg .downlink .uplink :=
  pdcp_protects cfg _ _ (by simp [PdcpConfig.integrityOn, hk])
    (by simp [PdcpConfig.macIPresent, hk]) (by simp [RbKind.isSidelink, hk])

end FiveGLean.TS33501
