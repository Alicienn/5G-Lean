/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Mobility.Views
import FiveGLean.TS38413.UeContext.Gnb

/-!
# The particular ARP value at Initial Context Setup (TS 38.413 clause 8.3.1.2)
-/

namespace FiveGLean.TS38413.UeContext

open FiveGLean.TS38413 FiveGLean.ASN1

/-- One QoS flow of a PDU session requested in an INITIAL CONTEXT SETUP REQUEST has an ARP
priority level that `particular` marks as the particular ARP value (TS 23.501). -/
def setupHasParticularArp (cd : Mobility.Codec) (particular : Nat → Bool) (m : NgMsg) : Bool :=
  (m.at cd ⟨idPDUSessionResourceSetupListCxtReq,
    [.item, .root 3, .dec "PDUSessionResourceSetupRequestTransfer",
     .ie Mobility.idQosFlowSetupRequestList, .item,
     -- QoS Flow Level QoS Parameters, Allocation and Retention Priority, priority level
     .root 1, .root 1, .root 0]⟩).any fun v => v.nat?.any particular

/-- A node whose exemption is the particular ARP value applies no roaming and no access
restriction to the UE when one of the requested QoS flows includes that value. -/
@[req "REQ-38413-8.3.1.2-014"]
theorem particular_arp_lifts_restrictions (cfg : GnbCfg) (cd : Mobility.Codec) (particular : Nat → Bool)
    (s : GnbState) (m : NgMsg) (a r : Nat)
    (h : setupHasParticularArp cd particular m = true) :
    (icsAccept
        { cfg with views := { cfg.views with arpExempt := setupHasParticularArp cd particular } }
        s m a r).1.ctx.map (·.restricted) = some false := by
  simp [icsAccept, h]

end FiveGLean.TS38413.UeContext
