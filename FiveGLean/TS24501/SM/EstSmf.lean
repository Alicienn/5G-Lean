/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstAccept

/-!
# TS 24.501 clause 6.4.1.3: the SMF creates the PDU SESSION ESTABLISHMENT ACCEPT

`smfAccept` builds the ACCEPT for a request (`ReqView`, what the SMF reads from the PDU SESSION
ESTABLISHMENT REQUEST, the UL NAS TRANSPORT parameters and the indications of the AMF) from the
decisions of the network (`Policy`: subscription, SMF configuration, authorized QoS ... which the
clause does not define). The function applies every rule of the clause that constrains the
content of the message:

* the selected PDU session type and the cause #50 / #51 (`selectType`),
* the selected SSC mode (`selectSsc`),
* the PDU address IE of the selected type, S-NSSAI and DNN IEs (only for non-emergency PDU
  sessions that are not for onboarding), alternative S-NSSAI,
* the number of packet filters of the authorized QoS rules, which does not exceed the maximum
  number supported by the UE,
* the Always-on PDU session indication, the ATSSS container, the control plane only indication,
  the header compression configurations, the 5GSM network feature support, the EAP message, the
  EPCO indications (RDS, EDC, MAC address range, URSP provisioning in EPS) and the RQ timer.

It returns `none` when a requirement cannot be met by the policy (for example more packet filters
than the UE supports).
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.IE.Mm2
  FiveGLean.TS24501.IE.Common2

/-- What the SMF reads from the request. -/
structure ReqView where
  requestType : RequestType
  sessionType : Option PduSessionType
  sscMode : Option SscMode
  capability : Option Capability5GSM
  maxPacketFilters : Nat
  alwaysOnRequested : Bool
  epco : List EpcoItem
  ipHc : Bool
  ehc : Bool
  slaa : Bool
  onboarding : Bool
  /-- The AMF indicated that the UE supports non-3GPP access path switching. -/
  napsFromAmf : Bool
  snssai : Option SNssai
  dnn : Option Dnn
  alternativeSnssai : Option SNssai
  maUpgradeAllowed : Bool
  deriving DecidableEq

/-- The view of a request. -/
def Request.view (r : Request) (onboarding napsFromAmf : Bool) : ReqView :=
  { requestType := r.info.requestType.getD .initialRequest
    sessionType := r.sessionType
    sscMode := r.sscMode
    capability := r.capability
    maxPacketFilters := (r.maxPf.map (·.count)).getD 16
    alwaysOnRequested := r.alwaysOn.isSome
    epco := r.epco
    ipHc := r.ipHc
    ehc := r.ehc
    slaa := r.slaa.isSome
    onboarding := onboarding
    napsFromAmf := napsFromAmf
    snssai := r.info.snssai
    dnn := r.info.dnn
    alternativeSnssai := r.info.alternativeSnssai
    maUpgradeAllowed := r.info.maInfo == some .networkUpgradeAllowed }

/-- The decisions of the network. -/
structure Policy where
  /-- Subscription or SMF configuration limits the PDU session type of the DNN to one IP version. -/
  limit : Option PduSessionType := none
  /-- The SMF's choice for "IPv4v6" when it is not limited, and the type of an existing PDU session. -/
  chosenType : PduSessionType := .ipv4v6
  /-- Default SSC mode of the subscription or the SMF configuration. -/
  defaultSsc : SscMode := .mode1
  /-- The SMF accepts the SSC mode of the request (subscription, session type, configuration). -/
  acceptsSsc : SscMode → Bool := fun _ => true
  qosRules : List QosRule := []
  flows : Option (List QosFlowDescription) := none
  ambr : SessionAmbr := ⟨⟨6, 1⟩, ⟨6, 1⟩⟩
  /-- Interworking with EPS is supported for the PDU session. -/
  interworking : Bool := false
  mapped : Option (List MappedEpsBearerContext) := none
  /-- The DNN and S-NSSAI of the PDU session if they differ from the ones received with the
  request; the mapped S-NSSAI is part of the S-NSSAI. -/
  dnn : Option Dnn := none
  snssai : Option SNssai := none
  /-- Address allocated to the UE. -/
  ipv4 : Bytes := [10, 0, 0, 1]
  interfaceId : Bytes := [0, 0, 0, 0, 0, 0, 0, 1]
  /-- The PDU session was established by the W-AGF on behalf of the FN-RG: the SMF's IPv6 link local
  address. -/
  smfLinkLocal : Option Bytes := none
  rqTimer : Option Nat := none
  /-- Network features and decisions. -/
  networkEptS1 : Bool := false
  smfNaps : Bool := false
  eapSuccess : Bool := false
  alwaysOnNeeded : Bool := false
  maSession : Bool := false
  cpOnly : Bool := false
  rdsAccepted : Bool := false
  edcAllowed : Bool := false
  edcRequired : Bool := false
  macRangeSupport : Bool := false
  urspInEps : Bool := false
  n3qai : Bool := false
  slaaResponse : Option Bytes := none
  mbs : Option ReceivedMbsContainer := none
  /-- Conditions that require the Authorized QoS flow descriptions IE (clause 6.4.1.3): at least one
  GBR QoS flow, a QFI different from the 5QI, a QoS flow mappable to an EPS bearer, a PDU session
  used for relaying. -/
  hasGbrFlow : Bool := false
  qfiDiffers5qi : Bool := false
  mappableToEps : Bool := false
  relaying : Bool := false
  /-- DNS server addresses and P-CSCF addresses to provide (EPCO). -/
  dnsServers : Option Bytes := none
  pcscf : Option Bytes := none
  imsSignalling : Bool := false
  ipHcConfig : Bool := false
  ehcConfig : Bool := false
  deriving Inhabited

/-- The selected PDU session type and the 5GSM cause of the ACCEPT (clause 6.4.1.3). -/
def selectType (req : Option PduSessionType) (pol : Policy) : PduSessionType × Option Cause5GSM :=
  match req with
  | some .ipv4v6 =>
    match pol.limit with
    | some .ipv4 => (.ipv4, some ⟨50⟩)
    | some .ipv6 => (.ipv6, some ⟨51⟩)
    | _ => ((match pol.chosenType with | .ipv4 => .ipv4 | .ipv6 => .ipv6 | _ => .ipv4v6), none)
  | some t => (t, none)
  | none => (pol.chosenType, none)

/-- "Ethernet" and "Unstructured" PDU sessions use "SSC mode 1" or "SSC mode 2" only. -/
def clampSsc : PduSessionType → SscMode → SscMode
  | .ethernet, .mode3 | .unstructured, .mode3 => .mode1
  | _, m => m

theorem clampSsc_no_mode3 (ty : PduSessionType) (m : SscMode)
    (ht : ty = .ethernet ∨ ty = .unstructured) : clampSsc ty m ≠ .mode3 := by
  rcases ht with rfl | rfl <;> cases m <;> simp [clampSsc]

/-- The selected SSC mode (clause 6.4.1.3): "SSC mode 1" for an emergency PDU session; the requested
mode if the SMF accepts it, otherwise the default mode; for "Ethernet" and "Unstructured" only
"SSC mode 1" or "SSC mode 2". -/
def selectSsc (emergency : Bool) (ty : PduSessionType) (req : Option SscMode) (pol : Policy) : SscMode :=
  if emergency then .mode1
  else
    clampSsc ty (match req with
      | some m => if pol.acceptsSsc m then m else pol.defaultSsc
      | none => pol.defaultSsc)

/-- The PDU address IE of the selected type. -/
def address (ty : PduSessionType) (pol : Policy) (wagf : Bool) : Option PduAddress :=
  let ll := if wagf then pol.smfLinkLocal else none
  match ty with
  | .ipv4 => some ⟨.ipv4 pol.ipv4, none⟩
  | .ipv6 => some ⟨.ipv6 pol.interfaceId, ll⟩
  | .ipv4v6 => some ⟨.ipv4v6 pol.interfaceId pol.ipv4, ll⟩
  | _ => none

/-- Number of packet filters of the rules. -/
def filterCount (rules : List QosRule) : Nat := (rules.map fun r => r.pfs.length).sum

/-- The EPCO indications of the ACCEPT: each one answers a feature indicated in the request. -/
def epcoTx (v : ReqView) (pol : Policy) (ueEdc : Bool) : List EpcoRx :=
  (if pol.rdsAccepted && v.epco.contains .rdsRequest then [.rdsAccepted] else []) ++
  (if ueEdc && pol.edcAllowed then [.edcUsageAllowed] else []) ++
  (if ueEdc && pol.edcRequired then [.edcUsageRequired] else []) ++
  (if pol.macRangeSupport && v.epco.contains .macAddressRangeSupport then [.macAddressRangeSupport] else []) ++
  (match pol.dnsServers with
    | some d => if v.epco.contains .dnsIpv4Request || v.epco.contains .dnsIpv6Request then [.dnsServers d] else []
    | none => []) ++
  (match pol.pcscf with
    | some d => if pol.imsSignalling && v.epco.contains .pcscfRequest then [.pcscfAddresses d] else []
    | none => []) ++
  (if pol.urspInEps && v.epco.contains .urspProvisioningInEps then [.urspProvisioningInEps] else [])

/-- The flow descriptions are required by the conditions of clause 6.4.1.3. -/
def flowsRequired (pol : Policy) : Bool :=
  pol.hasGbrFlow || pol.qfiDiffers5qi || pol.mappableToEps || pol.relaying

/-- The interworking contexts are consistent with the flow descriptions: each mapped EPS bearer
context created has a flow description carrying its EPS bearer identity and each EPS bearer identity
of a created flow description has a mapped context (clause 6.4.1.3). -/
def epsConsistent (flows : Option (List QosFlowDescription)) (mapped : Option (List MappedEpsBearerContext)) : Bool :=
  let fl := flows.getD []
  let ms := mapped.getD []
  let flowEbis := fl.flatMap fun d => d.params.filterMap fun | .epsBearerId i => some i | _ => none
  (ms.all fun c => c.op != .create || flowEbis.contains c.ebi) &&
  (fl.all fun d => d.op != .create || d.params.all fun
    | .epsBearerId i => ms.any (·.ebi == i)
    | _ => true)

/-- The PDU SESSION ESTABLISHMENT ACCEPT of the SMF. -/
@[req "REQ-24501-6.4.1.3-001" "REQ-24501-6.4.1.3-003" "REQ-24501-6.4.1.3-004"
  "REQ-24501-6.4.1.3-011" "REQ-24501-6.4.1.3-012" "REQ-24501-6.4.1.3-023"
  "REQ-24501-6.4.1.3-024" "REQ-24501-6.4.1.3-026" "REQ-24501-6.4.1.3-034"
  "REQ-24501-6.4.1.3-035" "REQ-24501-6.4.1.3-036" "REQ-24501-6.4.1.3-037"
  "REQ-24501-6.4.1.3-041" "REQ-24501-6.4.1.3-042" "REQ-24501-6.4.1.3-044"
  "REQ-24501-6.4.1.3-046" "REQ-24501-6.4.1.3-047" "REQ-24501-6.4.1.3-051"
  "REQ-24501-6.4.1.3-053" "REQ-24501-6.4.1.3-054" "REQ-24501-6.4.1.3-055"
  "REQ-24501-6.4.1.3-183" "REQ-24501-6.4.1.3-048" "REQ-24501-6.4.1.3-052"
  "REQ-24501-8.3.2.5-001" "REQ-24501-8.3.2.11-001" "REQ-24501-8.3.2.16-001"
  "REQ-24501-8.3.2.17-004" "REQ-24501-8.3.2.18-004"]
def smfAccept (v : ReqView) (pol : Policy) (ueEdc wagf : Bool) : Option AcceptMsg :=
  let ty := (selectType v.sessionType pol).1
  let cause := (selectType v.sessionType pol).2
  let emergency := v.requestType == .initialEmergencyRequest || v.requestType == .existingEmergencyPduSession
  let noSlice := emergency || v.onboarding
  let rqos := (v.capability.map (·.rqos)).getD false
  if filterCount pol.qosRules ≤ v.maxPacketFilters && (!flowsRequired pol || pol.flows.isSome) &&
      (!pol.interworking || epsConsistent pol.flows pol.mapped) then
    some
      { pduType := ty
        ssc := selectSsc emergency ty v.sscMode pol
        qosRules := pol.qosRules
        ambr := pol.ambr
        cause := cause
        pduAddress := address ty pol wagf
        -- the S-NSSAI and the DNN of the PDU session are those received with the request unless
        -- the network decided otherwise
        snssai := if noSlice then none else
          (match v.alternativeSnssai with | some a => some a | none => pol.snssai <|> v.snssai)
        alwaysOn :=
          if pol.alwaysOnNeeded then some ⟨true⟩
          else if v.alwaysOnRequested then some ⟨false⟩ else none
        mapped := if pol.interworking then pol.mapped else none
        flows := pol.flows
        epco := epcoTx v pol ueEdc
        dnn := if noSlice then none else pol.dnn <|> v.dnn
        nfs := if (pol.networkEptS1 && ty == .ethernet && (v.capability.map (·.eptS1)).getD false) || pol.smfNaps && v.napsFromAmf
          then some ⟨pol.networkEptS1 && ty == .ethernet && (v.capability.map (·.eptS1)).getD false,
                     pol.smfNaps && v.napsFromAmf, 0⟩
          else none
        atsss := if pol.maSession then some ⟨[]⟩ else none
        cpOnly := pol.cpOnly
        ipHc := pol.ipHcConfig && v.ipHc
        ehc := pol.ehcConfig && v.ehc
        slaa := if v.slaa then pol.slaaResponse else none
        mbs := pol.mbs
        eap := pol.eapSuccess
        rqTimer := if rqos && (ty == .ipv4 || ty == .ipv6 || ty == .ipv4v6 || ty == .ethernet)
          then pol.rqTimer else none
        n3qai := pol.n3qai && pol.flows.isSome }
  else none

/-- An ACCEPT carries the authorized QoS flow descriptions of the PDU session when there is a GBR
QoS flow, a QFI that differs from its 5QI, a QoS flow that can be mapped to an EPS bearer, or a
PDU session used for relaying. -/
@[req "REQ-24501-6.4.1.3-007" "REQ-24501-6.4.1.3-008" "REQ-24501-6.4.1.3-009"
  "REQ-24501-6.4.1.3-010"]
theorem smfAccept_flows {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a)
    (hc : pol.hasGbrFlow = true ∨ pol.qfiDiffers5qi = true ∨ pol.mappableToEps = true ∨
      pol.relaying = true) : a.flows = pol.flows ∧ a.flows.isSome = true := by
  unfold smfAccept at h
  simp only at h
  split at h
  · rename_i hg
    simp only [Option.some.injEq] at h
    subst h
    have hf : flowsRequired pol = true := by
      rcases hc with hc | hc | hc | hc <;> simp [flowsRequired, hc]
    simp only [hf, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hg
    exact ⟨rfl, hg.1.2⟩
  · simp at h

/-! ## Theorems -/

theorem selectType_limit4 (pol : Policy) (h : pol.limit = some .ipv4) :
    selectType (some .ipv4v6) pol = (.ipv4, some ⟨50⟩) := by simp [selectType, h]

theorem selectType_limit6 (pol : Policy) (h : pol.limit = some .ipv6) :
    selectType (some .ipv4v6) pol = (.ipv6, some ⟨51⟩) := by simp [selectType, h]

/-- A request for "IPv4v6" gets "IPv4", "IPv6" or "IPv4v6". -/
theorem selectType_v4v6 (pol : Policy) :
    (selectType (some .ipv4v6) pol).1 = .ipv4 ∨ (selectType (some .ipv4v6) pol).1 = .ipv6 ∨
    (selectType (some .ipv4v6) pol).1 = .ipv4v6 := by
  unfold selectType
  simp only
  split
  · simp
  · simp
  · split <;> simp

/-- The cause #50 or #51 comes with a single-stack type. -/
theorem selectType_cause (req : Option PduSessionType) (pol : Policy) (c : Cause5GSM)
    (h : (selectType req pol).2 = some c) :
    ((selectType req pol).1 = .ipv4 ∧ c = ⟨50⟩) ∨ ((selectType req pol).1 = .ipv6 ∧ c = ⟨51⟩) := by
  unfold selectType at *
  rcases req with _ | t
  · simp at h
  · cases t
    case ipv4v6 =>
      rcases hl : pol.limit with _ | l
      · simp [hl] at h
      · cases l <;> simp [hl] at h ⊢ <;> subst h <;> simp
    all_goals simp at h

theorem selectSsc_emergency (ty : PduSessionType) (r : Option SscMode) (pol : Policy) :
    selectSsc true ty r pol = .mode1 := by simp [selectSsc]

/-- "Ethernet" and "Unstructured" never get "SSC mode 3". -/
theorem selectSsc_no_mode3 (e : Bool) (ty : PduSessionType) (r : Option SscMode) (pol : Policy)
    (ht : ty = .ethernet ∨ ty = .unstructured) : selectSsc e ty r pol ≠ .mode3 := by
  unfold selectSsc
  cases e
  · exact clampSsc_no_mode3 ty _ ht
  · simp

/-- The selected type, the cause, the SSC mode and the PDU address of the ACCEPT sent. -/
theorem smfAccept_selected {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a) :
    a.pduType = (selectType v.sessionType pol).1 ∧ a.cause = (selectType v.sessionType pol).2 ∧
    a.ssc = selectSsc (v.requestType == .initialEmergencyRequest ||
      v.requestType == .existingEmergencyPduSession) a.pduType v.sscMode pol ∧
    a.pduAddress = address a.pduType pol wagf := by
  unfold smfAccept at h
  simp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp at h

/-- The ACCEPT of a non-emergency PDU session carries the received SSC mode when the SMF accepts
it, and the default SSC mode of the subscription or of the SMF configuration when the request has
none, as far as the PDU session type allows that mode. -/
@[req "REQ-24501-6.4.1.3-018" "REQ-24501-6.4.1.3-019"]
theorem smfAccept_sscRequested {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a)
    (h1 : v.requestType ≠ .initialEmergencyRequest)
    (h2 : v.requestType ≠ .existingEmergencyPduSession) :
    (∀ m, v.sscMode = some m → pol.acceptsSsc m = true → clampSsc a.pduType m = m → a.ssc = m) ∧
    (v.sscMode = none → clampSsc a.pduType pol.defaultSsc = pol.defaultSsc →
      a.ssc = pol.defaultSsc) := by
  obtain ⟨_, _, hs, _⟩ := smfAccept_selected h
  have he : (v.requestType == .initialEmergencyRequest ||
      v.requestType == .existingEmergencyPduSession) = false := by simp [h1, h2]
  rw [he] at hs
  refine ⟨fun m hm ha hc => ?_, fun hm hc => ?_⟩
  · rw [hs]; simp [selectSsc, hm, ha, hc]
  · rw [hs]; simp [selectSsc, hm, hc]

/-- The selected SSC mode of the ACCEPT: "SSC mode 1" for an emergency PDU session, "SSC mode 1"
or "SSC mode 2" for "Ethernet" and "Unstructured", any of the three modes for the IP types of a
non-emergency PDU session. -/
@[req "REQ-24501-6.4.1.3-020" "REQ-24501-6.4.1.3-021" "REQ-24501-6.4.1.3-022"]
theorem smfAccept_sscValues {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a) :
    (v.requestType = .initialEmergencyRequest ∨ v.requestType = .existingEmergencyPduSession →
      a.ssc = .mode1) ∧
    (a.pduType = .ethernet ∨ a.pduType = .unstructured → a.ssc = .mode1 ∨ a.ssc = .mode2) ∧
    (v.requestType ≠ .initialEmergencyRequest → v.requestType ≠ .existingEmergencyPduSession →
      a.pduType = .ipv4 ∨ a.pduType = .ipv6 ∨ a.pduType = .ipv4v6 →
      (a.ssc = .mode1 ∨ a.ssc = .mode2 ∨ a.ssc = .mode3) ∧
      (∀ m, v.sscMode = some m → pol.acceptsSsc m = true → a.ssc = m)) := by
  have hr := smfAccept_sscRequested h
  obtain ⟨_, _, hs, _⟩ := smfAccept_selected h
  refine ⟨fun he => ?_, fun ht => ?_, fun h1 h2 ht => ⟨?_, fun m hm ha => ?_⟩⟩
  · rw [hs]
    have : (v.requestType == .initialEmergencyRequest ||
        v.requestType == .existingEmergencyPduSession) = true := by
      rcases he with he | he <;> simp [he]
    rw [this]; simp [selectSsc]
  · have hn := selectSsc_no_mode3 (v.requestType == .initialEmergencyRequest ||
      v.requestType == .existingEmergencyPduSession) a.pduType v.sscMode pol ht
    rw [← hs] at hn
    cases hm : a.ssc
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hm hn
  · cases a.ssc <;> simp
  · refine (hr h1 h2).1 m hm ha ?_
    rcases ht with ht | ht | ht <;> rw [ht] <;> cases m <;> rfl

/-- A request for "IPv4v6" is answered with "IPv4", "IPv6" or "IPv4v6"; when the DNN is limited to
one IP version, the ACCEPT carries the 5GSM cause #50 or #51. -/
@[req "REQ-24501-6.4.1.3-028" "REQ-24501-6.4.1.3-029"]
theorem smfAccept_type {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a) (hr : v.sessionType = some .ipv4v6) :
    (a.pduType = .ipv4 ∨ a.pduType = .ipv6 ∨ a.pduType = .ipv4v6) ∧
    (pol.limit = some .ipv4 → a.pduType = .ipv4 ∧ a.cause = some ⟨50⟩) ∧
    (pol.limit = some .ipv6 → a.pduType = .ipv6 ∧ a.cause = some ⟨51⟩) := by
  obtain ⟨ht, hc, _, _⟩ := smfAccept_selected h
  rw [hr] at ht hc
  refine ⟨ht ▸ selectType_v4v6 pol, fun hl => ?_, fun hl => ?_⟩
  · rw [ht, hc, selectType_limit4 pol hl]; exact ⟨rfl, rfl⟩
  · rw [ht, hc, selectType_limit6 pol hl]; exact ⟨rfl, rfl⟩

/-- The PDU address IE of the ACCEPT has the addresses of the selected type; for a PDU session of
the W-AGF acting on behalf of the FN-RG with IPv6, it also has the SMF's IPv6 link local
address. -/
@[req "REQ-24501-6.4.1.3-030" "REQ-24501-6.4.1.3-031" "REQ-24501-6.4.1.3-032"
  "REQ-24501-6.4.1.3-033"]
theorem smfAccept_address {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a) :
    (a.pduType = .ipv4 → a.pduAddress = some ⟨.ipv4 pol.ipv4, none⟩) ∧
    (a.pduType = .ipv6 → a.pduAddress =
      some ⟨.ipv6 pol.interfaceId, if wagf then pol.smfLinkLocal else none⟩) ∧
    (a.pduType = .ipv4v6 → a.pduAddress =
      some ⟨.ipv4v6 pol.interfaceId pol.ipv4, if wagf then pol.smfLinkLocal else none⟩) := by
  obtain ⟨_, _, _, ha⟩ := smfAccept_selected h
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩ <;> rw [ha, ht] <;> rfl

/-- The Extended protocol configuration options of the ACCEPT sent. -/
theorem smfAccept_epco_eq {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a) : a.epco = epcoTx v pol ueEdc := by
  unfold smfAccept at h
  simp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · simp at h

/-- The ACCEPT carries the Reliable Data Service accepted indicator when the network accepts the
use of the service the UE asked for, and the DNS server addresses when the SMF has them to
provide to a UE that asked for them. -/
@[req "REQ-24501-6.4.1.3-140" "REQ-24501-6.4.1.3-157"]
theorem smfAccept_epco {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a) :
    (pol.rdsAccepted = true → v.epco.contains .rdsRequest = true → .rdsAccepted ∈ a.epco) ∧
    (∀ d, pol.dnsServers = some d →
      v.epco.contains .dnsIpv4Request = true ∨ v.epco.contains .dnsIpv6Request = true →
      .dnsServers d ∈ a.epco) := by
  have ha := smfAccept_epco_eq h
  refine ⟨fun h1 h2 => ?_, fun d h1 h2 => ?_⟩
  · rw [ha]
    simp only [epcoTx, List.mem_append]
    iterate 6 left
    simp [h1, List.contains_iff_mem.mp h2]
  · have h3 : (v.epco.contains .dnsIpv4Request || v.epco.contains .dnsIpv6Request) = true := by
      rcases h2 with h2 | h2
      · rw [h2, Bool.true_or]
      · rw [h2, Bool.or_true]
    rw [ha]
    simp only [epcoTx, h1, h3, List.mem_append, ↓reduceIte]
    left; left; right
    exact List.mem_singleton.mpr rfl

/-- For a PDU session for IMS signalling, a UE that requested a P-CSCF address gets the P-CSCF
addresses in the ACCEPT. -/
@[req "REQ-24501-6.4.1.3-171"]
theorem smfAccept_pcscf {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    {d : Bytes} (h : smfAccept v pol ueEdc wagf = some a) (h1 : pol.imsSignalling = true)
    (h2 : v.epco.contains .pcscfRequest = true) (h3 : pol.pcscf = some d) :
    .pcscfAddresses d ∈ a.epco := by
  rw [smfAccept_epco_eq h]
  simp only [epcoTx, h1, h2, h3, List.mem_append, Bool.and_self, ↓reduceIte]
  left; right
  exact List.mem_singleton.mpr rfl

/-- A UE that supports EDC gets the "EDC usage allowed" or "EDC usage required" indicator in the
ACCEPT when the network allows or requires the use of EDC. -/
@[req "REQ-24501-6.4.1.3-175" "REQ-24501-6.4.1.3-177"]
theorem smfAccept_edc {v : ReqView} {pol : Policy} {wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol true wagf = some a) :
    (pol.edcAllowed = true → .edcUsageAllowed ∈ a.epco) ∧
    (pol.edcRequired = true → .edcUsageRequired ∈ a.epco) := by
  rw [smfAccept_epco_eq h]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩ <;>
    simp [epcoTx, h1]

/-- A UE that indicated MAC address range support gets the network support indicator in the
ACCEPT when the SMF supports the two MAC address range packet filter components and enables the
UE to request QoS rules with them. -/
@[req "REQ-24501-6.4.1.3-180"]
theorem smfAccept_macRange {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    {supportsComponents enablesUeRules : Bool} (h : smfAccept v pol ueEdc wagf = some a)
    (hp : pol.macRangeSupport = (supportsComponents && enablesUeRules))
    (h1 : supportsComponents = true) (h2 : enablesUeRules = true)
    (h3 : v.epco.contains .macAddressRangeSupport = true) :
    .macAddressRangeSupport ∈ a.epco := by
  rw [smfAccept_epco_eq h]
  simp [epcoTx, hp, h1, h2, List.contains_iff_mem.mp h3]

/-- A UE that indicated URSP provisioning in EPS support gets the indicator in the ACCEPT of an
SMF that supports it. -/
@[req "REQ-24501-6.4.1.3-184"]
theorem smfAccept_ursp {v : ReqView} {pol : Policy} {ueEdc wagf : Bool} {a : AcceptMsg}
    (h : smfAccept v pol ueEdc wagf = some a) (h1 : pol.urspInEps = true)
    (h2 : v.epco.contains .urspProvisioningInEps = true) :
    .urspProvisioningInEps ∈ a.epco := by
  rw [smfAccept_epco_eq h]
  simp [epcoTx, h1, List.contains_iff_mem.mp h2]

/-- The PDU address IE has the shape of the selected type. -/
theorem address_ipv4 (pol : Policy) (w : Bool) : address .ipv4 pol w = some ⟨.ipv4 pol.ipv4, none⟩ := rfl

theorem address_isSome (ty : PduSessionType) (pol : Policy) (w : Bool) :
    (address ty pol w).isSome = true ↔ (ty = .ipv4 ∨ ty = .ipv6 ∨ ty = .ipv4v6) := by
  cases ty <;> simp [address]

/-- Accepting: the packet filters of the authorized QoS rules do not exceed the UE's maximum. -/
theorem smfAccept_filters {v : ReqView} {pol : Policy} {e w : Bool} {m : AcceptMsg}
    (h : smfAccept v pol e w = some m) : filterCount m.qosRules ≤ v.maxPacketFilters := by
  unfold smfAccept at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  · simp at h

theorem smfAccept_emergency {v : ReqView} {pol : Policy} {e w : Bool} {m : AcceptMsg}
    (hem : v.requestType = .initialEmergencyRequest) (h : smfAccept v pol e w = some m) :
    m.ssc = .mode1 ∧ m.snssai = none ∧ m.dnn = none := by
  unfold smfAccept at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [hem, selectSsc]
  · simp at h

theorem smfAccept_onboarding {v : ReqView} {pol : Policy} {e w : Bool} {m : AcceptMsg}
    (hon : v.onboarding = true) (h : smfAccept v pol e w = some m) : m.snssai = none ∧ m.dnn = none := by
  unfold smfAccept at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [hon]
  · simp at h

/-- Always-on: the IE is present with "required" iff needed; with "not allowed" iff requested but
not allowed; absent otherwise. -/
theorem smfAccept_alwaysOn {v : ReqView} {pol : Policy} {e w : Bool} {m : AcceptMsg}
    (h : smfAccept v pol e w = some m) :
    (pol.alwaysOnNeeded = true → m.alwaysOn = some ⟨true⟩) ∧
    (pol.alwaysOnNeeded = false → v.alwaysOnRequested = true → m.alwaysOn = some ⟨false⟩) ∧
    (pol.alwaysOnNeeded = false → v.alwaysOnRequested = false → m.alwaysOn = none) := by
  unfold smfAccept at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    refine ⟨?_, ?_, ?_⟩ <;> intro h1 <;> simp [h1] <;> intro h2 <;> simp [h2]
  · simp at h

/-- The ATSSS container is only included for an MA PDU session. -/
theorem smfAccept_atsss {v : ReqView} {pol : Policy} {e w : Bool} {m : AcceptMsg}
    (h : smfAccept v pol e w = some m) (hm : pol.maSession = false) : m.atsss = none := by
  unfold smfAccept at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [hm]
  · simp at h

theorem smfAccept_cpOnly {v : ReqView} {pol : Policy} {e w : Bool} {m : AcceptMsg}
    (h : smfAccept v pol e w = some m) : m.cpOnly = pol.cpOnly := by
  unfold smfAccept at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp at h

/-- Mapped EPS bearer contexts only with interworking. -/
theorem smfAccept_mapped {v : ReqView} {pol : Policy} {e w : Bool} {m : AcceptMsg}
    (h : smfAccept v pol e w = some m) (hi : pol.interworking = false) : m.mapped = none := by
  unfold smfAccept at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [hi]
  · simp at h

end FiveGLean.TS24501.SM.Est
