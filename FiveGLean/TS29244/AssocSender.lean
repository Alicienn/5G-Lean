import FiveGLean.Core.Spec
import FiveGLean.TS29244.SessionProc
import FiveGLean.TS29244.Ie.Part1
import FiveGLean.TS29244.AssocDiscard

/-! # TS 29.244 association messages as their sender fills them

The DSCP values of GTP-U path QoS monitoring (7.4.4.1.3) and the PSREI flag of the Association
Setup Response (7.4.4.2). -/

namespace FiveGLean.TS29244.AssocSender

open FiveGLean.Spec

/-- The Transport Level Marking IEs of a GTP-U Path QoS Control Information IE: one per DSCP
value the sender has for the monitoring. -/
def dscpMarkings (available : List (BitVec 6)) : List Ie.Env := available.map Ie.dscpMarking

/-- The IE is present exactly when a DSCP value is available. -/
@[req "REQ-29244-7.4.4.1.3-006"]
theorem dscpMarkings_present (available : List (BitVec 6)) :
    dscpMarkings available = [] ↔ available = [] := by
  simp [dscpMarkings]

/-- Each IE carries an available DSCP value in the six upper bits of the ToS or Traffic Class
octet, with the mask of those bits. -/
@[req "REQ-29244-7.4.4.1.3-007"]
theorem dscpMarkings_value (available : List (BitVec 6)) :
    ∀ e ∈ dscpMarkings available, ∃ d ∈ available,
      e = [some (.bytes [Core.Bytes.octet (d.toNat * 4), 0xFC])] := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact ⟨d, hd, rfl⟩

/-- The UP function sets PSREI in the accepting Association Setup Response exactly when the
request carries retention information, an association with that Node ID already existed and
sessions of it were retained. -/
@[req "REQ-29244-7.4.4.2-013"]
theorem setupResponse_psrei (s : SessionProcState) (ip : EntityAddr) (req : AssocSetupReqMsg)
    (hver : req.protocolVersion = s.supportedVersion) :
    ∃ r, (handleUpAssocSetupReq s ip req none).2 = .setupResponse r ∧
      (r.psrei = true ↔ req.retentionInfo.isSome = true ∧
        (assocLookup s.associations req.nodeId).isSome = true ∧
        s.sessions.any (fun p => p.2.peer == req.nodeId &&
          keptByRetention req.retentionInfo (p.2.remoteFseid.map (·.entityIp))) = true) := by
  cases he : assocLookup s.associations req.nodeId <;>
    cases hr : req.retentionInfo <;>
    simp [handleUpAssocSetupReq, hver, he, hr, filterSessionsForRetention, keptByRetention]

/-! ## UE IP Address Usage Information (clause 7.4.4.3.1) -/

/-- The occupancy of one UE IP address pool, or of a network instance without pools. -/
structure UeIpPool where
  networkInstance : AssocMsg.NetworkInstance
  poolId : Option String
  used : Nat
  capacity : Nat

/-- The UE IP Address Usage Information a UP function reports for a pool: it identifies the
network instance and the pool whose occupancy it gives. -/
@[req "REQ-29244-7.4.4.3.1-010"]
def ueIpUsageOf (seq : SeqNum) (validityTimer : Nat) (pool : UeIpPool) :
    AssocMsg.UeIpUsageInfo :=
  { seqNum := some seq
    usageMetric := some (pool.used * 100 / pool.capacity)
    validityTimer := some validityTimer
    numUeIpAddresses := some pool.capacity
    networkInstance := some pool.networkInstance
    poolId := pool.poolId }

/-! ## Receiving an Association Update Response (clause 7.4.4.4) -/

/-- What the CP function keeps from an Association Update Response that passes its checks:
the Operator Configurable UPF Capabilities it carries replace those stored before. -/
@[req "REQ-29244-7.4.4.4-010"]
def keepUpdateResponse (ctx : AssocMsg.SenderContext) (stored : AssocMsg.AssocStoredInfo)
    (received : AssocMsg.AssocUpdateResponse) : AssocMsg.AssocStoredInfo :=
  match AssocMsg.recvAssocUpdateResponse ctx received with
  | (resp, .ok) =>
    { stored with
      opConfigCaps := AssocMsg.applyUpdateRespOpConfigCaps stored.opConfigCaps resp.opConfigCaps }
  | (_, .err _) => stored

end FiveGLean.TS29244.AssocSender
