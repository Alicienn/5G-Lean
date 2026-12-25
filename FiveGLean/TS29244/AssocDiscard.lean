import FiveGLean.TS29244.AssocMsg

/-!
# Unexpected IEs in PFCP association messages (TS 29.244 clauses 7.4.4 and 7.6.9)

A receiver discards an unexpected IE and processes the rest of the message. The request receivers
of `AssocMsg` do so before they check a request. This module does the same for the two responses
and proves that none of the four association messages is refused because of an unexpected IE.
-/

namespace FiveGLean.TS29244.AssocMsg

open FiveGLean.TS29244

/-- The Association Setup Response without the IEs its sender was not expected to include. -/
def discardUnexpectedSetupResp (ctx : SenderContext) (resp : AssocSetupResponse) :
    AssocSetupResponse :=
  let advertisesSet := match resp.cpFeatures with
    | some f => f.sset || f.mpas
    | none => false
  { resp with
    altSmfAddrs := if advertisesSet then resp.altSmfAddrs else []
    flags := if ctx.role == .up then resp.flags else none
    clockDrift := if ctx.role == .cp then resp.clockDrift.map discardTimeDomainIes else []
    ueIpPools := if ctx.role == .up && ctx.ueIpPoolsConfigured then resp.ueIpPools else []
    gtpuPathQos := if ctx.role == .cp then resp.gtpuPathQos.map discardGtpuThresholds else []
    n6DelayCtrl := if ctx.role == .cp then resp.n6DelayCtrl.map discardN6Unexpected else []
    opConfigCaps := if ctx.role == .up && ctx.supportsOpConfigCaps then resp.opConfigCaps else []
    packetInspection := if ctx.role == .up then resp.packetInspection else none }

/-- The Association Update Response without the IEs its sender was not expected to include. -/
def discardUnexpectedUpdateResp (ctx : SenderContext) (resp : AssocUpdateResponse) :
    AssocUpdateResponse :=
  { resp with
    upFeatures := if ctx.role == .up then resp.upFeatures else none
    cpFeatures := if ctx.role == .cp then resp.cpFeatures else none
    ueIpUsage :=
      if ctx.role == .up && ctx.bothSupportUeIpUsage then
        resp.ueIpUsage.map (discardUeIpUsageIes ctx)
      else []
    packetInspection := if ctx.role == .up then resp.packetInspection else none }

/-- Receive an Association Setup Response: the message that is kept and the result of its check. -/
def recvAssocSetupResponse (ctx : SenderContext) (received : AssocSetupResponse) :
    AssocSetupResponse × CheckResult :=
  let resp := discardUnexpectedSetupResp ctx received
  (resp, checkAssocSetupResp ctx resp)

/-- Receive an Association Update Response: the message that is kept and the result of its
check. -/
def recvAssocUpdateResponse (ctx : SenderContext) (received : AssocUpdateResponse) :
    AssocUpdateResponse × CheckResult :=
  let resp := discardUnexpectedUpdateResp ctx received
  (resp, checkAssocUpdateResp ctx resp)

/-! ## No refusal for an unexpected IE -/

/-- The check result does not report an unexpected IE. -/
def CheckResult.NoUnexpectedIe (r : CheckResult) : Prop := ∀ t, r ≠ .err (.unexpectedIe t)

namespace CheckResult.NoUnexpectedIe

theorem ok : CheckResult.NoUnexpectedIe .ok := nofun

theorem missingMandatory (t : Nat) : CheckResult.NoUnexpectedIe (.err (.missingMandatory t)) :=
  nofun

theorem missingConditional (t : Nat) :
    CheckResult.NoUnexpectedIe (.err (.missingConditional t)) := nofun

theorem invalidValue (t : Nat) : CheckResult.NoUnexpectedIe (.err (.invalidValue t)) := nofun

theorem invalidLength (t : Nat) : CheckResult.NoUnexpectedIe (.err (.invalidLength t)) := nofun

theorem seq {a b : CheckResult} (ha : a.NoUnexpectedIe) (hb : b.NoUnexpectedIe) :
    (seqCheck a b).NoUnexpectedIe := by
  cases a with
  | ok => exact hb
  | err e => exact ha

theorem all {α : Type} {f : α → CheckResult} {l : List α}
    (h : ∀ x ∈ l, (f x).NoUnexpectedIe) : (checkAll f l).NoUnexpectedIe := by
  induction l with
  | nil => exact ok
  | cons x xs ih =>
    exact seq (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem presence (t : Nat) (p : Presence) (s c i : Bool) :
    (presenceToCheck t p s c i).NoUnexpectedIe := by
  unfold presenceToCheck
  split
  · exact ok
  · exact missingMandatory _
  · exact missingConditional _

end CheckResult.NoUnexpectedIe

open CheckResult (NoUnexpectedIe)
open CheckResult.NoUnexpectedIe

/-- Closes a goal about a check that reports no unexpected IE in any of its branches. -/
local macro "no_unexpected" : tactic =>
  `(tactic| (repeat' (first
    | exact ok
    | exact missingMandatory _
    | exact missingConditional _
    | exact invalidValue _
    | exact invalidLength _
    | exact presence _ _ _ _ _
    | split
    | with_reducible refine seq ?_ ?_)))

theorem checkUeIpPoolInfo_noUnexpectedIe (info : UeIpPoolInfo) :
    (checkUeIpPoolInfo info).NoUnexpectedIe := by
  unfold checkUeIpPoolInfo checkUeIpPoolIdentities checkUeIpPoolNetworkInstance
    checkUeIpPoolSnssais
  no_unexpected

theorem checkClockDriftControlInfo_discard (info : ClockDriftControlInfo) :
    (checkClockDriftControlInfo (discardTimeDomainIes info)).NoUnexpectedIe := by
  have hnot : (!(discardTimeDomainIes info).timeDomainNumbers.isEmpty &&
      (discardTimeDomainIes info).configuredTimeDomain.isSome) = false := by
    unfold discardTimeDomainIes
    split
    · rfl
    · next h => simpa using h
  have hnot' : ((discardTimeDomainIes info).configuredTimeDomain.isSome &&
      !(discardTimeDomainIes info).timeDomainNumbers.isEmpty) = false := by
    rw [Bool.and_comm]; exact hnot
  unfold checkClockDriftControlInfo checkClockDriftMandatory checkClockDriftTimeDomainNumber
    checkClockDriftConfiguredDomain checkClockDriftTimeOffset checkClockDriftRateRatio
  rw [hnot, hnot']
  simp only [Bool.false_eq_true, ↓reduceIte]
  no_unexpected

theorem checkGtpuPathQosControlInfo_discard (info : GtpuPathQosControlInfo) :
    (checkGtpuPathQosControlInfo (discardGtpuThresholds info)).NoUnexpectedIe := by
  unfold checkGtpuPathQosControlInfo
  rw [checkGtpuThresholds_discard]
  unfold checkGtpuPeerAndInterface checkGtpuReportTrigger checkGtpuDscps
    checkGtpuMeasurementPeriod
  no_unexpected

theorem checkProtocolSpecificConfig_discard (p : ProtocolSpecificConfigParams) :
    (checkProtocolSpecificConfig
      (discardOwampTwampIes (discardStampIes p))).NoUnexpectedIe := by
  obtain ⟨protocol, port, securityMode, key, reflector, owampMode, pairs⟩ := p
  unfold checkProtocolSpecificConfig
  refine seq ?_ (seq ?_ (seq ?_ (seq ?_ (seq ?_ (seq ?_ ?_)))))
  all_goals
    rcases protocol with _ | protocol <;> try cases protocol
    all_goals
      dsimp only [discardStampIes, discardOwampTwampIes]
      simp only [checkProtoConfigMandatory,
        checkProtoConfigPort, checkProtoConfigStampSecurity, checkProtoConfigStampHmacKey,
        checkProtoConfigStampReflector, checkProtoConfigOwampSecurity,
        checkProtoConfigOwampKeyPairs, List.isEmpty_nil, ↓reduceIte] <;>
      no_unexpected

theorem checkN6DelayMeasControlInfo_discard (info : N6DelayMeasControlInfo) :
    (checkN6DelayMeasControlInfo (discardN6Unexpected info)).NoUnexpectedIe := by
  have hparams : (checkN6ProtoParamsField (discardN6Unexpected info)).NoUnexpectedIe := by
    have h : (discardN6Unexpected info).protocolParams =
        info.protocolParams.map (fun p => discardOwampTwampIes (discardStampIes p)) := by
      unfold discardN6Unexpected discardN6Thresholds
      cases info.reportingType with
      | none => rfl
      | some t => cases t <;> rfl
    unfold checkN6ProtoParamsField
    rw [h]
    cases info.protocolParams with
    | none => exact ok
    | some p => exact checkProtocolSpecificConfig_discard p
  have hthr : (checkN6EventThresholds (discardN6Unexpected info)).NoUnexpectedIe := by
    unfold checkN6EventThresholds discardN6Unexpected discardN6Thresholds
    rcases h : info.reportingType with _ | t
    · simp only [h]
      no_unexpected
    · cases t <;> simp only [h] <;> exact ok
  unfold checkN6DelayMeasControlInfo
  refine seq ?_ (seq ?_ (seq ?_ (seq ?_ (seq hparams (seq ?_ (seq ?_ hthr))))))
  all_goals
    try unfold checkN6CtrlId
    try unfold checkN6EndpointAddrs
    try unfold checkN6NetworkInstance
    try unfold checkN6MeasProtocols
    try unfold checkN6ReportingType
    try unfold checkN6MeasPeriod
    no_unexpected

theorem checkUeIpUsageInfo_discard (ctx : SenderContext) (u : UeIpUsageInfo) :
    (checkUeIpUsageInfo ctx (discardUeIpUsageIes ctx u)).NoUnexpectedIe := by
  have hpool : (checkUeIpUsagePoolId ctx (discardUeIpUsageIes ctx u)).NoUnexpectedIe := by
    unfold checkUeIpUsagePoolId discardUeIpUsageIes
    cases h : ctx.ueIpPoolsConfigured <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ok
    · no_unexpected
      all_goals simp_all
  have hslice : (checkUeIpUsageSnssai ctx (discardUeIpUsageIes ctx u)).NoUnexpectedIe := by
    unfold checkUeIpUsageSnssai discardUeIpUsageIes
    cases h : ctx.perSliceUpResourceMgmt <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ok
    · no_unexpected
      all_goals simp_all
  unfold checkUeIpUsageInfo
  refine seq ?_ (seq ?_ (seq ?_ (seq ?_ (seq ?_ (seq hpool hslice)))))
  all_goals
    try unfold checkUeIpUsageSeqNum
    try unfold checkUeIpUsageMetric
    try unfold checkUeIpUsageValidityTimer
    try unfold checkUeIpUsageNumAddresses
    try unfold checkUeIpUsageNetworkInstance
    no_unexpected

/-- Every IE of a list, mapped by a discard step, passes its check without an unexpected IE. -/
private theorem all_map {α : Type} {f : α → CheckResult} {g : α → α} (l : List α)
    (h : ∀ x, (f (g x)).NoUnexpectedIe) : (checkAll f (l.map g)).NoUnexpectedIe := by
  refine all fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  exact h x

/-- An Association Setup Request is never refused because of an unexpected IE. -/
theorem checkAssocSetupReq_discard (ctx : SenderContext) (req : AssocSetupRequest) :
    (checkAssocSetupReq ctx (discardUnexpectedSetupReq ctx req)).NoUnexpectedIe := by
  unfold checkAssocSetupReq
  refine seq ?nodeId (seq ?recovery (seq ?up (seq ?cp (seq ?alt (seq ?smfSet (seq ?retention
    (seq ?pools (seq ?gtpu (seq ?drift (seq ?upfId (seq ?flags (seq ?n6 (seq ?n6p
    (seq ?caps ?inspection))))))))))))))
  case nodeId => unfold checkSetupReqNodeId; no_unexpected
  case recovery => unfold checkSetupReqRecoveryTs; no_unexpected
  case up => unfold checkSetupReqUpFeatures; no_unexpected
  case cp => unfold checkSetupReqCpFeatures; no_unexpected
  case smfSet => unfold checkSetupReqSmfSetId; no_unexpected
  case retention => unfold checkSetupReqSessionRetention; no_unexpected
  case upfId => unfold checkSetupReqUpfInstanceId; no_unexpected
  case n6p => unfold checkSetupReqN6Protocols; no_unexpected
  case alt =>
    unfold checkSetupReqAltSmfAddrs discardUnexpectedSetupReq
    rcases h : req.cpFeatures with _ | f
    · exact ok
    · cases hs : (f.sset || f.mpas) <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
      · exact ok
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; no_unexpected
  case pools =>
    unfold checkSetupReqUeIpPools discardUnexpectedSetupReq
    cases ctx.role <;> cases ctx.ueIpPoolsConfigured <;> simp [ok]
    · split
      · exact ok
      · exact all fun x _ => checkUeIpPoolInfo_noUnexpectedIe x
  case gtpu =>
    unfold checkSetupReqGtpuPathQos discardUnexpectedSetupReq
    cases ctx.role <;> simp [ok]
    split
    · exact ok
    · exact all_map _ fun x => checkGtpuPathQosControlInfo_discard x
  case drift =>
    unfold checkSetupReqClockDrift discardUnexpectedSetupReq
    cases ctx.role <;> simp [ok]
    split
    · exact ok
    · exact all_map _ fun x => checkClockDriftControlInfo_discard x
  case flags =>
    unfold checkSetupReqFlags discardUnexpectedSetupReq
    rcases h : req.flags with _ | ⟨⟨u⟩⟩
    · exact ok
    · cases u <;> cases ctx.role <;>
        simp [Option.filter, PfcpAsReqFlags.anySet, ok, invalidValue]
  case n6 =>
    unfold checkSetupReqN6DelayCtrl discardUnexpectedSetupReq
    cases ctx.role <;> simp [ok]
    split
    · exact ok
    · exact all_map _ fun x => checkN6DelayMeasControlInfo_discard x
  case caps =>
    unfold checkSetupReqOpConfigCaps discardUnexpectedSetupReq
    cases ctx.role <;> cases ctx.supportsOpConfigCaps <;> simp [ok]
  case inspection =>
    unfold checkSetupReqPacketInspection discardUnexpectedSetupReq
    cases ctx.role <;> simp [ok]
    split
    · exact ok
    · exact ok

/-- An Association Update Request is never refused because of an unexpected IE. -/
theorem checkAssocUpdateReq_discard (ctx : SenderContext) (req : AssocUpdateRequest) :
    (checkAssocUpdateReq ctx (discardUnexpectedUpdateReq ctx req)).NoUnexpectedIe := by
  unfold checkAssocUpdateReq
  refine seq ?nodeId (seq ?up (seq ?cp (seq ?release (seq ?graceful (seq ?flags (seq ?alt
    (seq ?smfSet (seq ?drift (seq ?pools (seq ?gtpu (seq ?usage (seq ?n6 (seq ?n6p
    (seq ?caps ?inspection))))))))))))))
  case nodeId => unfold checkUpdateReqNodeId; no_unexpected
  case release => unfold checkUpdateReqReleaseFlag; no_unexpected
  case graceful => unfold checkUpdateReqGracefulRelease; no_unexpected
  case n6p => unfold checkUpdateReqN6Protocols; no_unexpected
  case caps => unfold checkUpdateReqOpConfigCaps; no_unexpected
  case up =>
    unfold checkUpdateReqUpFeatures discardUnexpectedUpdateReq
    cases ctx.role <;> simp [ok]
    split <;> exact ok
  case cp =>
    unfold checkUpdateReqCpFeatures discardUnexpectedUpdateReq
    cases ctx.role <;> simp [ok]
    split <;> exact ok
  case flags =>
    unfold checkUpdateReqFlags discardUnexpectedUpdateReq
    rcases req.flags with _ | ⟨⟨parps⟩⟩
    · exact ok
    · cases parps <;> cases ctx.bothSupportEpfar <;>
        simp [Option.filter, PfcpAuReqFlags.anySet, ok, invalidValue]
  case alt =>
    unfold checkUpdateReqAltSmfAddrs discardUnexpectedUpdateReq
    rcases req.cpFeatures with _ | f
    · cases ctx.role <;> simp [ok]
    · cases ctx.role <;> cases hs : (f.sset || f.mpas) <;>
        simp [hs, ok] <;> no_unexpected
  case smfSet =>
    unfold checkUpdateReqSmfSetId discardUnexpectedUpdateReq
    rcases req.cpFeatures with _ | f
    · simp [ok]
    · cases ctx.role <;> cases hm : f.mpas <;> cases ctx.smfSetIdChanged <;>
        simp [hm, ok] <;> no_unexpected
  case drift =>
    unfold checkUpdateReqClockDrift discardUnexpectedUpdateReq
    refine seq (presence _ _ _ _ _) ?_
    rcases req.clockDriftUpdate with _ | (_ | items)
    · exact ok
    · exact ok
    · exact all_map _ fun x => checkClockDriftControlInfo_discard x
  case pools =>
    unfold checkUpdateReqUeIpPools discardUnexpectedUpdateReq
    cases ctx.role <;> cases ctx.ueIpPoolsConfigured <;> simp [ok]
    split
    · exact ok
    · exact all fun x _ => checkUeIpPoolInfo_noUnexpectedIe x
  case gtpu =>
    unfold checkUpdateReqGtpuPathQos discardUnexpectedUpdateReq
    refine seq (presence _ _ _ _ _) ?_
    rcases req.gtpuPathQosUpdate with _ | (_ | items)
    · exact ok
    · exact ok
    · exact all_map _ fun x => checkGtpuPathQosControlInfo_discard x
  case usage =>
    unfold checkUpdateReqUeIpUsage discardUnexpectedUpdateReq
    cases ctx.role <;> cases ctx.bothSupportUeIpUsage <;> simp [ok]
    split
    · exact ok
    · exact all_map _ fun x => checkUeIpUsageInfo_discard ctx x
  case n6 =>
    unfold checkUpdateReqN6DelayCtrl discardUnexpectedUpdateReq
    refine seq (presence _ _ _ _ _) ?_
    rcases req.n6DelayUpdate with _ | (_ | items)
    · exact ok
    · exact ok
    · exact all_map _ fun x => checkN6DelayMeasControlInfo_discard x
  case inspection =>
    unfold checkUpdateReqPacketInspection discardUnexpectedUpdateReq
    cases ctx.role <;> simp [ok]
    split <;> exact ok

/-- An Association Setup Response is never found invalid because of an unexpected IE. -/
theorem recvAssocSetupResponse_noUnexpectedIe (ctx : SenderContext)
    (received : AssocSetupResponse) :
    (recvAssocSetupResponse ctx received).2.NoUnexpectedIe := by
  unfold recvAssocSetupResponse checkAssocSetupResp
  refine seq ?nodeId (seq ?cause (seq ?recovery (seq ?up (seq ?cp (seq ?alt (seq ?smfSet
    (seq ?flags (seq ?drift (seq ?pools (seq ?gtpu (seq ?upfId (seq ?n6 (seq ?n6p
    (seq ?caps ?inspection))))))))))))))
  case nodeId => unfold checkSetupRespNodeId; no_unexpected
  case cause => unfold checkSetupRespCause; no_unexpected
  case recovery => unfold checkSetupRespRecoveryTs; no_unexpected
  case up => unfold checkSetupRespUpFeatures; no_unexpected
  case cp => unfold checkSetupRespCpFeatures; no_unexpected
  case smfSet => unfold checkSetupRespSmfSetId; no_unexpected
  case upfId => unfold checkSetupRespUpfInstanceId; no_unexpected
  case n6p => unfold checkSetupRespN6Protocols; no_unexpected
  case alt =>
    unfold checkSetupRespAltSmfAddrs discardUnexpectedSetupResp
    rcases received.cpFeatures with _ | f
    · exact ok
    · cases hs : (f.sset || f.mpas) <;> simp [hs, ok] <;> no_unexpected
  case flags =>
    unfold checkSetupRespFlags discardUnexpectedSetupResp
    cases ctx.role <;> simp [ok] <;> no_unexpected
  case pools =>
    unfold checkSetupRespUeIpPools discardUnexpectedSetupResp
    cases ctx.role <;> cases ctx.ueIpPoolsConfigured <;> simp [ok]
    split
    · exact ok
    · exact all fun x _ => checkUeIpPoolInfo_noUnexpectedIe x
  case gtpu =>
    unfold checkSetupRespGtpuPathQos discardUnexpectedSetupResp
    cases ctx.role <;> simp [ok]
    split
    · exact ok
    · exact all_map _ fun x => checkGtpuPathQosControlInfo_discard x
  case drift =>
    unfold checkSetupRespClockDrift discardUnexpectedSetupResp
    cases ctx.role <;> simp [ok]
    split
    · exact ok
    · exact all_map _ fun x => checkClockDriftControlInfo_discard x
  case n6 =>
    unfold checkSetupRespN6DelayCtrl discardUnexpectedSetupResp
    cases ctx.role <;> simp [ok]
    split
    · exact ok
    · exact all_map _ fun x => checkN6DelayMeasControlInfo_discard x
  case caps =>
    unfold checkSetupRespOpConfigCaps discardUnexpectedSetupResp
    cases ctx.role <;> cases ctx.supportsOpConfigCaps <;> simp [ok]
  case inspection =>
    unfold checkSetupRespPacketInspection discardUnexpectedSetupResp
    cases ctx.role <;> simp [ok]
    split <;> exact ok

/-- An Association Update Response is never found invalid because of an unexpected IE. -/
theorem recvAssocUpdateResponse_noUnexpectedIe (ctx : SenderContext)
    (received : AssocUpdateResponse) :
    (recvAssocUpdateResponse ctx received).2.NoUnexpectedIe := by
  unfold recvAssocUpdateResponse checkAssocUpdateResp
  refine seq ?nodeId (seq ?cause (seq ?up (seq ?cp (seq ?usage (seq ?n6p
    (seq ?caps ?inspection))))))
  case nodeId => unfold checkUpdateRespNodeId; no_unexpected
  case cause => unfold checkUpdateRespCause; no_unexpected
  case n6p => unfold checkUpdateRespN6Protocols; no_unexpected
  case caps => unfold checkUpdateRespOpConfigCaps; no_unexpected
  case up =>
    unfold checkUpdateRespUpFeatures discardUnexpectedUpdateResp
    cases ctx.role <;> simp [ok]
    split <;> exact ok
  case cp =>
    unfold checkUpdateRespCpFeatures discardUnexpectedUpdateResp
    cases ctx.role <;> simp [ok]
    split <;> exact ok
  case usage =>
    unfold checkUpdateRespUeIpUsage discardUnexpectedUpdateResp
    cases ctx.role <;> cases ctx.bothSupportUeIpUsage <;> simp [ok]
    split
    · exact ok
    · exact all_map _ fun x => checkUeIpUsageInfo_discard ctx x
  case inspection =>
    unfold checkUpdateRespPacketInspection discardUnexpectedUpdateResp
    cases ctx.role <;> simp [ok]
    split <;> exact ok

end FiveGLean.TS29244.AssocMsg
