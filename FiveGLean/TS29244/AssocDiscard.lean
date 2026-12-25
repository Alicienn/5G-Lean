import FiveGLean.TS29244.AssocMsg

/-!
# Discarded IEs in PFCP association messages (TS 29.244 clauses 7.4.4, 7.6.8 and 7.6.9)

A receiver discards an unexpected IE, and an optional IE with an invalid value, and processes the
rest of the message. The request receivers of `AssocMsg` do so before they check a request. This
module does the same for the two responses. It proves that none of the four association messages
is refused because of an unexpected IE, and that an invalid value refuses one only when it belongs
to a mandatory or conditional IE.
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

/-- The Association Setup Response without its invalid optional IEs. -/
def discardInvalidSetupResp (ctx : SenderContext) (resp : AssocSetupResponse) :
    AssocSetupResponse :=
  let mpas := match resp.cpFeatures with
    | some f => f.mpas
    | none => false
  let un6dm := match resp.upFeatures with
    | some f => f.un6dm
    | none => false
  { resp with
    altSmfAddrs := resp.altSmfAddrs.filter (·.valid)
    smfSetId :=
      discardUnlessRequired (ctx.hasSufficientInfo && (ctx.role == .cp && mpas)) (!·.isEmpty)
        resp.smfSetId
    flags := resp.flags.filter (·.anySet)
    ueIpPools := discardInvalidPools resp.ueIpPools
    upfInstanceId :=
      discardUnlessRequired
        (ctx.hasSufficientInfo && (ctx.role == .up && ctx.is5gUp && ctx.upfInstanceIdAvailable))
        (!·.isEmpty) resp.upfInstanceId
    n6DelayCtrl := resp.n6DelayCtrl.map discardInvalidN6
    n6DelayProtocols :=
      discardUnlessRequired (ctx.hasSufficientInfo && (ctx.role == .up && un6dm && ctx.enforceShould))
        (!·.isEmpty) resp.n6DelayProtocols }

/-- The Association Update Response without its invalid optional IEs. -/
def discardInvalidUpdateResp (ctx : SenderContext) (resp : AssocUpdateResponse) :
    AssocUpdateResponse :=
  { resp with
    ueIpUsage := discardInvalidUsages ctx resp.ueIpUsage
    n6DelayProtocols := resp.n6DelayProtocols.filter (!·.isEmpty) }

/-- Receive an Association Setup Response: the message that is kept and the result of its check. -/
def recvAssocSetupResponse (ctx : SenderContext) (received : AssocSetupResponse) :
    AssocSetupResponse × CheckResult :=
  let resp := discardUnexpectedSetupResp ctx (discardInvalidSetupResp ctx received)
  (resp, checkAssocSetupResp ctx resp)

/-- Receive an Association Update Response: the message that is kept and the result of its
check. -/
def recvAssocUpdateResponse (ctx : SenderContext) (received : AssocUpdateResponse) :
    AssocUpdateResponse × CheckResult :=
  let resp := discardUnexpectedUpdateResp ctx (discardInvalidUpdateResp ctx received)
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
    · cases ctx.role <;> simp [ok] <;> no_unexpected
    · cases ctx.role <;> cases hs : (f.sset || f.mpas) <;>
        simp [hs, ok] <;> no_unexpected
  case smfSet =>
    unfold checkUpdateReqSmfSetId discardUnexpectedUpdateReq
    rcases req.cpFeatures with _ | f
    · cases ctx.role <;> cases ctx.smfSetIdChanged <;> simp [ok] <;> no_unexpected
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
theorem checkAssocSetupResp_discard (ctx : SenderContext) (received : AssocSetupResponse) :
    (checkAssocSetupResp ctx (discardUnexpectedSetupResp ctx received)).NoUnexpectedIe := by
  unfold checkAssocSetupResp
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
theorem checkAssocUpdateResp_discard (ctx : SenderContext) (received : AssocUpdateResponse) :
    (checkAssocUpdateResp ctx (discardUnexpectedUpdateResp ctx received)).NoUnexpectedIe := by
  unfold checkAssocUpdateResp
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

/-! ## Invalid values refuse only through mandatory and conditional IEs -/

/-- The check reports an invalid value only for one of the IE types of the list. -/
def CheckResult.InvalidOnly (types : List Nat) (r : CheckResult) : Prop :=
  ∀ t, r = .err (.invalidValue t) → t ∈ types

namespace CheckResult.InvalidOnly

variable {types : List Nat}

theorem ok : CheckResult.InvalidOnly types .ok := nofun

theorem missingMandatory (t : Nat) :
    CheckResult.InvalidOnly types (.err (.missingMandatory t)) := nofun

theorem missingConditional (t : Nat) :
    CheckResult.InvalidOnly types (.err (.missingConditional t)) := nofun

theorem unexpectedIe (t : Nat) : CheckResult.InvalidOnly types (.err (.unexpectedIe t)) := nofun

theorem invalidLength (t : Nat) : CheckResult.InvalidOnly types (.err (.invalidLength t)) := nofun

theorem invalidValue {t : Nat} (h : t ∈ types) :
    CheckResult.InvalidOnly types (.err (.invalidValue t)) := by
  intro u hu
  cases hu
  exact h

theorem of_not_reports {r : CheckResult} (h : r.reportsInvalidValue = false) :
    CheckResult.InvalidOnly types r := by
  intro t ht
  subst ht
  cases h

theorem seq {a b : CheckResult} (ha : a.InvalidOnly types) (hb : b.InvalidOnly types) :
    (seqCheck a b).InvalidOnly types := by
  cases a with
  | ok => exact hb
  | err e => exact ha

theorem all {α : Type} {f : α → CheckResult} {l : List α}
    (h : ∀ x ∈ l, (f x).InvalidOnly types) : (checkAll f l).InvalidOnly types := by
  induction l with
  | nil => exact ok
  | cons x xs ih =>
    exact seq (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem presence (t : Nat) (p : Presence) (s c i : Bool) :
    (presenceToCheck t p s c i).InvalidOnly types := by
  unfold presenceToCheck
  split
  · exact ok
  · exact missingMandatory _
  · exact missingConditional _

end CheckResult.InvalidOnly

section InvalidOnly

open CheckResult (InvalidOnly)
open CheckResult.InvalidOnly

theorem mem_discardInvalidPools {pools : List UeIpPoolInfo} {x : UeIpPoolInfo}
    (h : x ∈ discardInvalidPools pools) : (checkUeIpPoolInfo x).reportsInvalidValue = false := by
  simpa using (List.mem_filter.1 h).2

/-- Closes a goal about a check whose invalid values all belong to the listed IE types. -/
local macro "invalid_only" : tactic =>
  `(tactic| (repeat' (first
    | exact ok
    | exact missingMandatory _
    | exact missingConditional _
    | exact unexpectedIe _
    | exact invalidLength _
    | (with_reducible refine invalidValue ?_; decide)
    | exact presence _ _ _ _ _
    | split
    | dsimp only
    | with_reducible refine seq ?_ ?_)))

/-- The IEs whose invalid value may refuse an association message: the Node ID, the conditional
IEs, and the IEs that are mandatory or conditional inside a conditional grouped IE. -/
def refusingIeTypes : List Nat :=
  [ieTypeNodeId, ieTypeCause, ieTypeSmfSetId, ieTypeNfInstanceId, ieTypeN6DelayMeasProtocols,
    ieTypeRemoteGtpuPeer, ieTypeTransportLevelMarking, ieTypeMeasurementPeriod,
    ieTypeMeasEndpointAddr, ieTypeNetworkInstance]

theorem checkGtpuPathQosControlInfo_invalidOnly (info : GtpuPathQosControlInfo) :
    (checkGtpuPathQosControlInfo info).InvalidOnly refusingIeTypes := by
  unfold checkGtpuPathQosControlInfo checkGtpuPeerAndInterface checkGtpuReportTrigger
    checkGtpuDscps checkGtpuMeasurementPeriod checkGtpuThresholds
  invalid_only

theorem checkClockDriftControlInfo_invalidOnly (info : ClockDriftControlInfo) :
    (checkClockDriftControlInfo info).InvalidOnly refusingIeTypes := by
  unfold checkClockDriftControlInfo checkClockDriftMandatory checkClockDriftTimeDomainNumber
    checkClockDriftConfiguredDomain checkClockDriftTimeOffset checkClockDriftRateRatio
  invalid_only

theorem checkProtocolSpecificConfig_invalidOnly (p : ProtocolSpecificConfigParams) :
    (checkProtocolSpecificConfig (discardOwampTwampIes (discardStampIes
      { p with
        endpointPort := p.endpointPort.filter (fun port => port ≤ 65535)
        owampTwampKeyPairs := p.owampTwampKeyPairs.filter fun kp =>
          !kp.keyId.isEmpty && !kp.sharedSecret.isEmpty }))).InvalidOnly refusingIeTypes := by
  obtain ⟨protocol, port, securityMode, key, reflector, owampMode, pairs⟩ := p
  have hport : ∀ n, port.filter (fun port => port ≤ 65535) = some n → n ≤ 65535 := by
    intro n hn
    simpa using (Option.filter_eq_some_iff.1 hn).2
  have hpairs : (pairs.filter fun kp => !kp.keyId.isEmpty && !kp.sharedSecret.isEmpty).any
      (fun kp => kp.keyId.isEmpty || kp.sharedSecret.isEmpty) = false := by
    refine List.any_eq_false.2 fun kp hkp => ?_
    have h := (List.mem_filter.1 hkp).2
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp [h.1, h.2]
  unfold checkProtocolSpecificConfig
  refine seq ?_ (seq ?port (seq ?_ (seq ?_ (seq ?_ (seq ?_ ?pairs)))))
  case port =>
    have hp : (discardOwampTwampIes (discardStampIes
        ⟨protocol, port.filter (fun port => port ≤ 65535), securityMode, key, reflector, owampMode,
          pairs.filter fun kp => !kp.keyId.isEmpty && !kp.sharedSecret.isEmpty⟩)).endpointPort =
        port.filter (fun port => port ≤ 65535) := by
      rcases protocol with _ | protocol <;> try cases protocol
      all_goals rfl
    unfold checkProtoConfigPort
    rw [hp]
    split
    · exact ok
    · rename_i n hn
      rw [ite_eq_left (hport n hn)]
      exact ok
  all_goals
    rcases protocol with _ | protocol <;> try cases protocol
    all_goals
      dsimp only [discardStampIes, discardOwampTwampIes]
      simp only [checkProtoConfigMandatory, checkProtoConfigStampSecurity,
        checkProtoConfigStampHmacKey, checkProtoConfigStampReflector,
        checkProtoConfigOwampSecurity, checkProtoConfigOwampKeyPairs, List.isEmpty_nil,
        ↓reduceIte, hpairs, Bool.false_eq_true]
      invalid_only

/-- After the invalid optional sub-IEs are dropped, the port and the key pairs of an N6 Delay
Measurement Control Information IE are never found invalid. -/
theorem checkN6DelayMeasControlInfo_invalidOnly (info : N6DelayMeasControlInfo) :
    (checkN6DelayMeasControlInfo (discardN6Unexpected (discardInvalidN6 info))).InvalidOnly
      refusingIeTypes := by
  have h : (discardN6Unexpected (discardInvalidN6 info)).protocolParams =
      (discardInvalidN6 info).protocolParams.map
        (fun p => discardOwampTwampIes (discardStampIes p)) := by
    unfold discardN6Unexpected discardN6Thresholds
    cases (discardInvalidN6 info).reportingType with
    | none => rfl
    | some t => cases t <;> rfl
  have hparams : (checkN6ProtoParamsField
      (discardN6Unexpected (discardInvalidN6 info))).InvalidOnly refusingIeTypes := by
    unfold checkN6ProtoParamsField
    rw [h]
    unfold discardInvalidN6
    cases info.protocolParams with
    | none => exact ok
    | some p => exact checkProtocolSpecificConfig_invalidOnly p
  unfold checkN6DelayMeasControlInfo
  refine seq ?_ (seq ?_ (seq ?_ (seq ?_ (seq hparams (seq ?_ (seq ?_ ?_))))))
  all_goals
    try unfold checkN6CtrlId
    try unfold checkN6EndpointAddrs
    try unfold checkN6NetworkInstance
    try unfold checkN6MeasProtocols
    try unfold checkN6ReportingType
    try unfold checkN6MeasPeriod
    try unfold checkN6EventThresholds
    invalid_only

/-- The checks of an Association Setup Request report an invalid value only for a mandatory or
conditional IE when the five optional IEs that can hold one do not report it. -/
private theorem invalidOnly_setupReq (ctx : SenderContext) (r : AssocSetupRequest)
    (alt : (checkSetupReqAltSmfAddrs r).InvalidOnly refusingIeTypes)
    (retention : (checkSetupReqSessionRetention r).InvalidOnly refusingIeTypes)
    (pools : (checkSetupReqUeIpPools ctx r).InvalidOnly refusingIeTypes)
    (flags : (checkSetupReqFlags ctx r).InvalidOnly refusingIeTypes)
    (n6 : (checkSetupReqN6DelayCtrl ctx r).InvalidOnly refusingIeTypes) :
    (checkAssocSetupReq ctx r).InvalidOnly refusingIeTypes := by
  unfold checkAssocSetupReq
  refine seq ?nodeId (seq ?recovery (seq ?up (seq ?cp (seq alt (seq ?smfSet (seq retention
    (seq pools (seq ?gtpu (seq ?drift (seq ?upfId (seq flags (seq n6 (seq ?n6p
    (seq ?caps ?inspection))))))))))))))
  case nodeId => unfold checkSetupReqNodeId; invalid_only
  case recovery => unfold checkSetupReqRecoveryTs; invalid_only
  case up => unfold checkSetupReqUpFeatures; invalid_only
  case cp => unfold checkSetupReqCpFeatures; invalid_only
  case smfSet => unfold checkSetupReqSmfSetId; invalid_only
  case upfId => unfold checkSetupReqUpfInstanceId; invalid_only
  case n6p => unfold checkSetupReqN6Protocols; invalid_only
  case caps => unfold checkSetupReqOpConfigCaps; invalid_only
  case inspection => unfold checkSetupReqPacketInspection; invalid_only
  case gtpu =>
    unfold checkSetupReqGtpuPathQos
    split
    · exact ok
    · split
      · exact unexpectedIe _
      · exact all fun x _ => checkGtpuPathQosControlInfo_invalidOnly x
  case drift =>
    unfold checkSetupReqClockDrift
    split
    · exact ok
    · split
      · exact unexpectedIe _
      · exact all fun x _ => checkClockDriftControlInfo_invalidOnly x

/-- An Association Setup Request is refused for an invalid value only of a mandatory or
conditional IE. -/
theorem checkAssocSetupReq_invalidOnly (ctx : SenderContext) (req : AssocSetupRequest) :
    (checkAssocSetupReq ctx
      (discardUnexpectedSetupReq ctx (discardInvalidSetupReq ctx req))).InvalidOnly
      refusingIeTypes := by
  refine invalidOnly_setupReq ctx _ ?alt ?retention ?pools ?flags ?n6
  case alt =>
    unfold checkSetupReqAltSmfAddrs
    have hvalid : (discardUnexpectedSetupReq ctx (discardInvalidSetupReq ctx req)).altSmfAddrs.any
        (fun a => !a.valid) = false := by
      refine List.any_eq_false.2 fun a ha => ?_
      have hmem : a ∈ (discardInvalidSetupReq ctx req).altSmfAddrs := by
        unfold discardUnexpectedSetupReq at ha
        dsimp only at ha
        split at ha <;> split at ha <;> first | exact ha | cases ha
      simp [(List.mem_filter.1 hmem).2]
    simp only [hvalid]
    invalid_only
  case retention =>
    unfold checkSetupReqSessionRetention discardUnexpectedSetupReq discardInvalidSetupReq
    dsimp only
    cases req.sessionRetention with
    | none => exact InvalidOnly.ok
    | some info => simp [InvalidOnly.ok]
  case pools =>
    unfold checkSetupReqUeIpPools
    split
    · exact InvalidOnly.ok
    · split
      · exact unexpectedIe _
      · refine all fun x hx => ?_
        have hmem : x ∈ discardInvalidPools req.ueIpPools := by
          unfold discardUnexpectedSetupReq at hx
          dsimp only at hx
          split at hx
          · exact hx
          · cases hx
        exact of_not_reports (mem_discardInvalidPools hmem)
  case flags =>
    unfold checkSetupReqFlags discardUnexpectedSetupReq discardInvalidSetupReq
    dsimp only
    rcases req.flags with _ | ⟨⟨uupsi⟩⟩
    · exact InvalidOnly.ok
    · cases uupsi <;> cases ctx.role <;>
        simp [Option.filter, PfcpAsReqFlags.anySet, InvalidOnly.ok]
  case n6 =>
    unfold checkSetupReqN6DelayCtrl
    split
    · exact InvalidOnly.ok
    · split
      · exact unexpectedIe _
      · refine all fun x hx => ?_
        unfold discardUnexpectedSetupReq discardInvalidSetupReq at hx
        dsimp only at hx
        split at hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
          exact checkN6DelayMeasControlInfo_invalidOnly z
        · cases hx

/-- The checks of an Association Update Request report an invalid value only for a mandatory or
conditional IE when the six optional or nested fields that can hold one do not report it. -/
private theorem invalidOnly_updateReq (ctx : SenderContext) (r : AssocUpdateRequest)
    (flags : (checkUpdateReqFlags ctx r).InvalidOnly refusingIeTypes)
    (alt : (checkUpdateReqAltSmfAddrs r).InvalidOnly refusingIeTypes)
    (smfSet : (checkUpdateReqSmfSetId ctx r).InvalidOnly refusingIeTypes)
    (pools : (checkUpdateReqUeIpPools ctx r).InvalidOnly refusingIeTypes)
    (usage : (checkUpdateReqUeIpUsage ctx r).InvalidOnly refusingIeTypes)
    (n6 : (checkUpdateReqN6DelayCtrl ctx r).InvalidOnly refusingIeTypes) :
    (checkAssocUpdateReq ctx r).InvalidOnly refusingIeTypes := by
  unfold checkAssocUpdateReq
  refine seq ?nodeId (seq ?up (seq ?cp (seq ?release (seq ?graceful (seq flags (seq alt
    (seq smfSet (seq ?drift (seq pools (seq ?gtpu (seq usage (seq n6 (seq ?n6p
    (seq ?caps ?inspection))))))))))))))
  case nodeId => unfold checkUpdateReqNodeId; invalid_only
  case up => unfold checkUpdateReqUpFeatures; invalid_only
  case cp => unfold checkUpdateReqCpFeatures; invalid_only
  case release => unfold checkUpdateReqReleaseFlag; invalid_only
  case graceful => unfold checkUpdateReqGracefulRelease; invalid_only
  case n6p => unfold checkUpdateReqN6Protocols; invalid_only
  case caps => unfold checkUpdateReqOpConfigCaps; invalid_only
  case inspection => unfold checkUpdateReqPacketInspection; invalid_only
  case drift =>
    unfold checkUpdateReqClockDrift
    dsimp only
    refine seq (presence _ _ _ _ _) ?_
    split
    · exact InvalidOnly.ok
    · exact InvalidOnly.ok
    · exact all fun x _ => checkClockDriftControlInfo_invalidOnly x
  case gtpu =>
    unfold checkUpdateReqGtpuPathQos
    dsimp only
    refine seq (presence _ _ _ _ _) ?_
    split
    · exact InvalidOnly.ok
    · exact InvalidOnly.ok
    · exact all fun x _ => checkGtpuPathQosControlInfo_invalidOnly x

/-- An Association Update Request is refused for an invalid value only of a mandatory or
conditional IE. -/
theorem checkAssocUpdateReq_invalidOnly (ctx : SenderContext) (req : AssocUpdateRequest) :
    (checkAssocUpdateReq ctx
      (discardUnexpectedUpdateReq ctx (discardInvalidUpdateReq ctx req))).InvalidOnly
      refusingIeTypes := by
  refine invalidOnly_updateReq ctx _ ?flags ?alt ?smfSet ?pools ?usage ?n6
  case flags =>
    have hset : ∀ fl, (discardUnexpectedUpdateReq ctx (discardInvalidUpdateReq ctx req)).flags =
        some fl → fl.anySet = true := by
      intro fl h
      exact (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1).2
    unfold checkUpdateReqFlags
    split
    · exact InvalidOnly.ok
    · rename_i fl h
      simp only [hset fl h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      invalid_only
  case alt =>
    have hvalid : (discardUnexpectedUpdateReq ctx (discardInvalidUpdateReq ctx req)).altSmfAddrs.any
        (fun a => !a.valid) = false := by
      refine List.any_eq_false.2 fun a ha => ?_
      have hmem : a ∈ (discardInvalidUpdateReq ctx req).altSmfAddrs := by
        unfold discardUnexpectedUpdateReq at ha
        dsimp only at ha
        split at ha <;> first | exact ha | cases ha
      simp [(List.mem_filter.1 hmem).2]
    unfold checkUpdateReqAltSmfAddrs
    simp only [hvalid]
    invalid_only
  case smfSet =>
    have hid : ∀ fqdn, (discardUnexpectedUpdateReq ctx (discardInvalidUpdateReq ctx req)).smfSetId =
        some fqdn → fqdn.isEmpty = false := by
      intro fqdn h
      have h' : (discardInvalidUpdateReq ctx req).smfSetId = some fqdn := by
        unfold discardUnexpectedUpdateReq at h
        dsimp only at h
        split at h <;> first | exact h | cases h
      simpa using (Option.filter_eq_some_iff.1 h').2
    unfold checkUpdateReqSmfSetId
    split
    · exact InvalidOnly.ok
    · rename_i fqdn h
      simp only [hid fqdn h]
      invalid_only
  case pools =>
    unfold checkUpdateReqUeIpPools
    split
    · exact InvalidOnly.ok
    · split
      · exact unexpectedIe _
      · refine all fun x hx => ?_
        have hmem : x ∈ discardInvalidPools req.ueIpPools := by
          unfold discardUnexpectedUpdateReq at hx
          dsimp only at hx
          split at hx
          · exact hx
          · cases hx
        exact of_not_reports (mem_discardInvalidPools hmem)
  case usage =>
    unfold checkUpdateReqUeIpUsage
    split
    · exact InvalidOnly.ok
    · split
      · exact unexpectedIe _
      · refine all fun x hx => ?_
        unfold discardUnexpectedUpdateReq discardInvalidUpdateReq at hx
        dsimp only at hx
        split at hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact of_not_reports (by simpa using (List.mem_filter.1 hy).2)
        · cases hx
  case n6 =>
    have hitems : ∀ items, (discardUnexpectedUpdateReq ctx
        (discardInvalidUpdateReq ctx req)).n6DelayUpdate = some (.replace items) →
        ∀ x ∈ items, (checkN6DelayMeasControlInfo x).InvalidOnly refusingIeTypes := by
      intro items h x hx
      unfold discardUnexpectedUpdateReq discardInvalidUpdateReq at h
      dsimp only at h
      cases hu : req.n6DelayUpdate with
      | none => simp [hu] at h
      | some update =>
        cases update with
        | stopAll => simp [hu] at h
        | replace received =>
          simp only [hu, Option.map_some, Option.some.injEq,
            N6DelayMeasUpdate.replace.injEq] at h
          subst h
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
          exact checkN6DelayMeasControlInfo_invalidOnly z
    unfold checkUpdateReqN6DelayCtrl
    dsimp only
    refine seq (presence _ _ _ _ _) ?_
    split
    · exact InvalidOnly.ok
    · exact InvalidOnly.ok
    · rename_i items h
      exact all (hitems items h)

end InvalidOnly

end FiveGLean.TS29244.AssocMsg
