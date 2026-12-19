/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm

/-! Executable checks for RM, CM, and registration-area behavior. -/
namespace FiveGLean.TS23501

#guard ueRmStep .deregistered .registrationAccept == .registered
#guard ueRmStep .deregistered .registrationReject == .deregistered
#guard amfRmStep (⟨.registered, true, false, none, 0, 0⟩ : AmfRmState) .implicitDeregister == ⟨.deregistered, false, false, none, 0, 0⟩
#guard ueCmStep .idle .anSignallingEstablished == .connected
#guard amfCmStep .connected .anReleaseComplete == .idle
#guard checkTaiList .threeGpp [⟨1, .threeGpp, false⟩, ⟨2, .threeGpp, true⟩] == [.mixedNbIotRats]
#guard ueCmStepWithMico true .idle .paging == .idle
#guard ueCmStepWithMico false .idle .paging == .idle
#guard allocateArea ⟨none, [], [], [], true, true⟩ .threeGpp [] == .allPlmn
#guard dualRmStep ⟨.registered, .registered⟩ .threeGpp .ueDeregister == ⟨.deregistered, .registered⟩
#guard amfEnterRrcInactive ⟨.connected, none⟩ ⟨.taiList [], []⟩ == ⟨.connectedInactive, some ⟨.taiList [], []⟩⟩

example (a : Access) (areas : List TrackingArea) (h : checkTaiList a areas = []) :
    ∀ t ∈ areas, t.access = a := by
  exact checkTaiList_sound a areas h

example : ∀ e, ueCmStep .idle e = .connected →
    e = .anSignallingEstablished ∨ e = .n2Established ∨ e = .nasTransmit := by
  exact cm_idle_edges

end FiveGLean.TS23501
