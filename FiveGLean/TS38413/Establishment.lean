/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Iface.Common
import FiveGLean.TS38413.Iface.Amf
import FiveGLean.TS38413.Iface.Gnb
import FiveGLean.TS38413.UeContext.Views
import FiveGLean.TS38413.Misc.Theorems

/-!
# Establishment of the UE-associated logical NG-connection (TS 38.413)

The allocation of a new UE NGAP ID from the counter of the node: the AMF for the messages it
sends to a node with which no connection is established (clauses 8.3.6.2 and 8.14.2.2), the
NG-RAN node for the RAN CP Relocation Indication (clause 8.3.8.2). The counters only grow, so
an identifier is never allocated twice.
-/

namespace FiveGLean.TS38413

open FiveGLean.ASN1 FiveGLean.Spec

namespace Iface.Amf

/-- A UE-associated message `ep` (CONNECTION ESTABLISHMENT INDICATION, UE RADIO CAPABILITY
CHECK REQUEST) for the UE with RAN UE NGAP ID `ran`: if the UE-associated logical
NG-connection is not established, the AMF allocates a new AMF UE NGAP ID and includes it. -/
@[req "REQ-38413-8.3.6.2-001"]
def onEstablishConnection (st : AmfState) (ep : EP) (ran : Nat) (ies : List NgIE) : R :=
  if st.phase != .up then (st, [eff (.refused ep)]) else
  match st.conns.find? (·.rem == some ran) with
  | some c => (st, [send (mkMsg ep .initiating
      ([amfIdIE (c.loc.getD st.nextAmf), ranIdIE ran] ++ ies))])
  | none => ({ st with nextAmf := st.nextAmf + 1,
                       conns := st.conns ++ [⟨some st.nextAmf, some ran⟩] },
      [send (mkMsg ep .initiating ([amfIdIE st.nextAmf, ranIdIE ran] ++ ies))])

end Iface.Amf

namespace Iface.Gnb

/-- RAN CP Relocation Indication: the NG-RAN node allocates a new RAN UE NGAP ID and includes
it in the message. -/
@[req "REQ-38413-8.3.8.2-001"]
def onRanCpRelocation (st : GnbState) (stmsi cgi tai ulcp : Val) : R :=
  if st.phase != .up then (st, [eff (.refused .rancpRelocationIndication)]) else
  ({ st with nextRan := st.nextRan + 1, conns := st.conns ++ [⟨some st.nextRan, none⟩],
             ues := upsert st.ues st.nextRan {} },
    [send (UeContext.ranCpRelocation st.nextRan stmsi cgi tai ulcp)])

end Iface.Gnb

namespace Misc

open Iface Iface.Amf

/-- A UE RADIO CAPABILITY CHECK REQUEST for a UE without a UE-associated connection carries a
newly allocated AMF UE NGAP ID, and by receiving it the NG-RAN node establishes the
connection (the identifiers being unused at the NG-RAN node). -/
@[req "REQ-38413-8.14.2.2-001"]
theorem capability_check_establishes (cfg : Cfg) (sg : NodeState) (st : Iface.AmfState)
    (ran : Nat) (hup : st.phase = .up) (hnone : st.conns.find? (·.rem == some ran) = none)
    (hfg : ∀ c ∈ sg.conns, c.loc ≠ some ran ∧ c.rem ≠ some st.nextAmf) :
    ∃ m s, (onEstablishConnection st .ueRadioCapabilityCheck ran []).2 = [.inl m] ∧
      (onEstablishConnection st .ueRadioCapabilityCheck ran []).1.nextAmf = st.nextAmf + 1 ∧
      m.amfUeId = some st.nextAmf ∧ gate cfg .gnb sg m = .ok s ∧
      (⟨some ran, some st.nextAmf⟩ : Conn) ∈ s.conns := by
  have ha : (Iface.mkMsg .ueRadioCapabilityCheck .initiating
      [amfIdIE st.nextAmf, ranIdIE ran]).amfUeId = some st.nextAmf := by
    simp [Iface.mkMsg, NgMsg.lift, NgMsg.find?, amfIdIE, ranIdIE, ie, nat?,
      Iface.idAMFUENGAPID, Iface.idRANUENGAPID]
  have hr : (Iface.mkMsg .ueRadioCapabilityCheck .initiating
      [amfIdIE st.nextAmf, ranIdIE ran]).ranUeId = some ran := by
    simp [Iface.mkMsg, NgMsg.lift, NgMsg.find?, amfIdIE, ranIdIE, ie, nat?,
      Iface.idAMFUENGAPID, Iface.idRANUENGAPID]
  obtain ⟨_, s, hs, hm⟩ := connection_established_both_sides cfg {} sg
    (Iface.mkMsg .ueRadioCapabilityCheck .initiating [amfIdIE st.nextAmf, ranIdIE ran])
    st.nextAmf ran ha hr (show ueAssoc .ueRadioCapabilityCheck = true by decide) rfl rfl (by simp) hfg
  refine ⟨_, s, ?_, ?_, ha, hs, hm⟩
  · simp [onEstablishConnection, hup, hnone, send]
  · simp [onEstablishConnection, hup, hnone]

end Misc

end FiveGLean.TS38413
