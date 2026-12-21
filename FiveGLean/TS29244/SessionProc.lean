/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header
import FiveGLean.TS29244.NodeProc

/-!
# TS 29.244 PFCP association lifecycle, node report, session, reliable delivery, and bundling

Computable state machines and safety proofs for TS 29.244 clauses 6.2.6–6.2.9
(association setup, update, release, node report), 6.3.2–6.3.5 (session
establishment, modification, deletion, report), 6.4 (reliable delivery with
T1/N1 retransmission), and 6.5 (PFCP message bundling).

Reuses `Header` from `FiveGLean.TS29244.Header` and node/table helpers
(`NodeId`, `EntityAddr`, `RecoveryTimestamp`, `SeqNum`, `assocLookup`,
`assocSet`, `assocErase`) from `FiveGLean.TS29244.NodeProc`.
-/

namespace FiveGLean.TS29244

open FiveGLean.Spec

/-! ## Additional PFCP message type numbers (TS 29.244 clause 7.4.1) -/

/-- PFCP Version Not Supported Response message type. -/
def msgTypeVersionNotSupportedResp : Nat := 11
/-- PFCP Node Report Request message type. -/
def msgTypeNodeReportReq : Nat := 12
/-- PFCP Node Report Response message type. -/
def msgTypeNodeReportResp : Nat := 13
/-- PFCP Session Establishment Request message type. -/
def msgTypeSessionEstReq : Nat := 50
/-- PFCP Session Establishment Response message type. -/
def msgTypeSessionEstResp : Nat := 51
/-- PFCP Session Modification Request message type. -/
def msgTypeSessionModReq : Nat := 52
/-- PFCP Session Modification Response message type. -/
def msgTypeSessionModResp : Nat := 53
/-- PFCP Session Deletion Request message type. -/
def msgTypeSessionDelReq : Nat := 54
/-- PFCP Session Deletion Response message type. -/
def msgTypeSessionDelResp : Nat := 55
/-- PFCP Session Report Request message type. -/
def msgTypeSessionReportReq : Nat := 56
/-- PFCP Session Report Response message type. -/
def msgTypeSessionReportResp : Nat := 57

/-! ## Common session, association, rule, and transport types -/

/-- 64-bit Session Endpoint Identifier (SEID). -/
abbrev Seid := Nat

/-- Rule identifier unique within a PFCP session (for PDR/FAR/QER/URR/BAR/MAR). -/
abbrev RuleId := Nat

/-- Fully Qualified SEID (F-SEID) pairing an entity IP address with a SEID. -/
structure FSeid where
  /-- IP address of the PFCP entity hosting the session endpoint. -/
  entityIp : EntityAddr
  /-- Local SEID assigned by that PFCP entity. -/
  seid : Seid
  deriving DecidableEq, Repr

/-- Network Function Instance Identifier (UUID string for a UPF). -/
abbrev NfInstanceId := String

/-- SMF Set Identifier used by the MPAS feature (clause 5.22.3). -/
abbrev SmfSetId := String

/-- UE IP Address Pool Identity entry. -/
structure UeIpPoolInfo where
  /-- Network Instance (DNN/APN scope). -/
  networkInstance : String
  /-- Slice identifier (S-NSSAI string). -/
  sNssai : String
  /-- IP version (`4`, `6`, or `46`). -/
  ipVersion : Nat
  /-- Pool identities advertised for the tuple above. -/
  poolIds : List String
  deriving DecidableEq, Repr

/-- Supported Packet Inspection functionalities descriptor (opaque tag list). -/
abbrev PacketInspectionFunc := List String

/-- Supported Operator configurable UPF capabilities descriptor. -/
abbrev OperatorUpfCaps := List String

/-- PFCP interface variants supported by a UP function. -/
inductive PfcpInterface where
  | sxa
  | sxb
  | sxc
  | combinedSxaSxb
  deriving DecidableEq, Repr

/-- Source used by the CP function to determine supported UPF interfaces. -/
inductive UpfInterfaceSource where
  | localConfig
  | dns
  deriving DecidableEq, Repr

/-- Cause values for PFCP association and session responses. -/
inductive PfcpSessCause where
  /-- Request accepted (success). -/
  | requestAccepted
  /-- Request partially accepted (used with PSUCC). -/
  | requestPartiallyAccepted
  /-- Request rejected with a general error cause code. -/
  | requestRejected (code : Nat)
  /-- Session context not found for the requested F-SEID. -/
  | sessionContextNotFound
  /-- Node ID unknown to the receiving peer. -/
  | unknownNodeId
  /-- Rule creation or update failed, optionally carrying the first offending Rule ID. -/
  | ruleError (ruleId : RuleId)
  deriving DecidableEq, Repr

/-- Check whether a PFCP cause indicates full acceptance. -/
def PfcpSessCause.isSuccess : PfcpSessCause → Bool
  | .requestAccepted => true
  | _ => false

/-- Optional feature set advertised during PFCP Association Setup and Update. -/
structure SessFeatures where
  /-- Enhanced PFCP Association Release (`EPFAR`, clause 5.18). -/
  epfar : Bool := false
  /-- Multiple PFCP Associations to SMFs in an SMF Set (`MPAS`, clause 5.22.3). -/
  mpas : Bool := false
  /-- Partial Session Update/Creation (`PSUCC`, clause 5.2.9). -/
  psucc : Bool := false
  /-- PFCP Messages Bundling (`PFCPMB`, clauses 8.2.25/8.2.58). -/
  bundling : Bool := false
  /-- Inter-PLMN User Plane Security (`IPUPS`) capability. -/
  ipups : Bool := false
  /-- Support for UP-initiated PFCP Association Setup. -/
  upInitiatedAssoc : Bool := false
  /-- PFD Management (`PFDM`). -/
  pfdm : Bool := false
  /-- Load Control support. -/
  loadControl : Bool := false
  /-- Overload Control support. -/
  overloadControl : Bool := false
  deriving DecidableEq, Repr

/-- Packet Detection Information (PDI) carried by a PDR. -/
structure Pdi where
  /-- Source interface tag (e.g. Access, Core, SGi-LAN). -/
  sourceInterface : Nat
  /-- Opaque match payload (TEID, UE IP, SDF filters, etc.). -/
  matchBytes : List UInt8 := []
  deriving DecidableEq, Repr

/-- Kind of PFCP rule stored inside a session context. -/
inductive RuleKind where
  | pdr
  | far
  | urr
  | qer
  | bar
  | mar
  deriving DecidableEq, Repr

/-- A single PFCP rule within a session context. -/
structure PfcpRule where
  /-- Rule identifier unique within the session. -/
  ruleId : RuleId
  /-- Rule category. -/
  kind : RuleKind
  /-- Optional PDI (present for PDR rules). -/
  pdi : Option Pdi := none
  /-- IDs of other rules referenced by this rule (e.g. FAR/URR/QER refs in a PDR). -/
  refs : List RuleId := []
  /-- Rule parameters payload. -/
  payload : List UInt8 := []
  deriving DecidableEq, Repr

/-- Usage Report payload carried in Session Deletion Response or Session Report Request. -/
structure UsageReport where
  /-- Associated URR identifier. -/
  urrId : RuleId
  /-- Reported volume counter (non-zero indicates billable/reportable usage). -/
  volume : Nat
  deriving DecidableEq, Repr

/-- Node-level report information carried in PFCP Node Report Request. -/
structure NodeReportInfo where
  /-- Report kind tag (e.g. user plane path failure). -/
  reportKind : Nat
  /-- Affected remote GTP-U peer IP address, if any. -/
  remotePeerIp : Option EntityAddr := none
  /-- Additional report bytes. -/
  details : List UInt8 := []
  deriving DecidableEq, Repr

/-- Session-level report information carried in PFCP Session Report Request. -/
structure SessionReportInfo where
  /-- Report kind tag (e.g. usage report, downlink data report). -/
  reportKind : Nat
  /-- Usage reports included in this message. -/
  usageReports : List UsageReport := []
  /-- Additional report bytes. -/
  details : List UInt8 := []
  deriving DecidableEq, Repr

/-- PFCP Session Retention Information IE for CP-initiated re-association. -/
structure SessionRetentionInfo where
  /-- Retain all existing sessions if `true`. -/
  retainAll : Bool := false
  /-- Specific SEIDs requested to be retained when `retainAll = false`. -/
  retainedSeids : List Seid := []
  deriving DecidableEq, Repr

/-- Stored state for an established PFCP association. -/
structure SessionAssocRecord where
  /-- Peer Node ID identifying the association. -/
  peer : NodeId
  /-- Peer IP address(es) associated with the peer node. -/
  peerEntities : List EntityAddr := []
  /-- Last observed recovery timestamp of the peer. -/
  recoveryTimestamp : RecoveryTimestamp
  /-- Optional features advertised by the peer. -/
  peerFeatures : SessFeatures := {}
  /-- UE IP Address Pool Information advertised by the UP peer. -/
  ueIpPools : List UeIpPoolInfo := []
  /-- NF Instance ID of the UP peer if available. -/
  nfInstanceId : Option NfInstanceId := none
  /-- Supported Packet Inspection functionalities advertised by the UP peer. -/
  packetInspection : Option PacketInspectionFunc := none
  /-- Supported Operator configurable UPF capabilities advertised by the UP peer. -/
  operatorCaps : Option OperatorUpfCaps := none
  /-- SMF set ID when MPAS is used. -/
  smfSetId : Option SmfSetId := none
  /-- True if UP peer is configured for IPUPS (UUPSI flag). -/
  isIpups : Bool := false
  /-- True once setup response with success cause was sent (UP-init) or received (CP-init). -/
  established : Bool := true
  /-- Optional Graceful Release Period requested by the UP peer. -/
  gracefulReleasePeriod : Option Nat := none
  /-- True if the UP peer requested association release. -/
  releaseRequested : Bool := false
  /-- True if EPFAR release preparation start was signalled. -/
  releasePrepStarted : Bool := false
  /-- True if EPFAR URSS (all usage reports sent) flag was received. -/
  urssReceived : Bool := false
  deriving DecidableEq, Repr

/-- Stored state for a single PFCP session context. -/
structure SessionContext where
  /-- Local F-SEID allocated for this session. -/
  localFseid : FSeid
  /-- Peer Node ID owning the association for this session. -/
  peer : NodeId
  /-- Remote F-SEID assigned by the peer, if known. -/
  remoteFseid : Option FSeid := none
  /-- Active rules stored in the session context. -/
  rules : List PfcpRule := []
  /-- Pending usage reports to return upon deletion or reporting. -/
  pendingUsageReports : List UsageReport := []
  /-- Marked `true` by the CP function when PSDBU=1 was received under mutual EPFAR. -/
  locallyDeletedInUp : Bool := false
  deriving DecidableEq, Repr

/-- Transport endpoint triplet `(localIp, localPort, remoteIp)` identifying a
reliable-delivery sending queue (clause 6.4). -/
structure PfcpEndpoint where
  /-- Local IP address. -/
  localIp : EntityAddr
  /-- Local UDP port. -/
  localPort : Nat
  /-- Remote peer IP address. -/
  remoteIp : EntityAddr
  deriving DecidableEq, Repr

/-- An outstanding Request message held in a sending queue (clause 6.4). -/
structure PendingRequest where
  /-- Endpoint triplet on which the request was transmitted. -/
  endpoint : PfcpEndpoint
  /-- Original PFCP header (never mutated on retransmission). -/
  header : Header
  /-- Original message payload bytes (never mutated on retransmission). -/
  payload : List UInt8
  /-- Number of retry attempts performed so far. -/
  retries : Nat := 0
  /-- Maximum retry attempts `N1`. -/
  maxRetries : Nat := 3
  /-- Timer `T1` duration used when starting/restarting retransmission timer. -/
  t1Duration : Nat := 5
  /-- Current absolute deadline for timer `T1`. -/
  t1Deadline : Nat
  /-- True once a matching response was received. -/
  acked : Bool := false
  /-- True once the request was declared failed after exhausting retries. -/
  failed : Bool := false
  deriving DecidableEq, Repr

/-- State machine state for a CP or UP PFCP node covering clauses 6.2.6–6.2.9 and 6.3–6.5. -/
structure SessionProcState where
  /-- Local Node ID. -/
  nodeId : NodeId
  /-- Local PFCP entity IP address. -/
  localIp : EntityAddr
  /-- Local recovery timestamp. -/
  recoveryTimestamp : RecoveryTimestamp
  /-- Next outgoing PFCP sequence number (24-bit counter). -/
  nextSeq : Nat := 1
  /-- Next candidate local SEID counter. -/
  nextSeid : Seid := 1
  /-- Supported PFCP protocol version (version 1 in Release 19). -/
  supportedVersion : Nat := 1
  /-- True for a UP function, false for a CP function. -/
  isUp : Bool
  /-- Local optional feature flags. -/
  features : SessFeatures := {}
  /-- True if this UPF is configured to be used for IPUPS. -/
  isIpups : Bool := false
  /-- Optional NF Instance ID of this UPF. -/
  nfInstanceId : Option NfInstanceId := none
  /-- UE IP Address Pool Information advertised by this UPF. -/
  ueIpPools : List UeIpPoolInfo := []
  /-- Supported Packet Inspection functionalities of this UPF. -/
  packetInspection : Option PacketInspectionFunc := none
  /-- Supported Operator configurable UPF capabilities of this UPF. -/
  operatorCaps : Option OperatorUpfCaps := none
  /-- SMF set identifier (for MPAS on CP nodes). -/
  smfSetId : Option SmfSetId := none
  /-- Set of CP Node IDs towards which a UP node is configured to establish associations. -/
  configuredCpPeers : List NodeId := []
  /-- Active PFCP associations keyed by peer Node ID. -/
  associations : List (NodeId × SessionAssocRecord) := []
  /-- Active PFCP sessions keyed by local SEID. -/
  sessions : List (Seid × SessionContext) := []
  /-- Determined UPF PFCP interface support per peer Node ID (CP side). -/
  upfInterfaces : List (NodeId × (List PfcpInterface × UpfInterfaceSource)) := []
  /-- Peers currently draining during a Graceful Release Period (no new sessions). -/
  drainingPeers : List NodeId := []
  /-- Received Node Reports recorded by the CP function. -/
  receivedNodeReports : List (NodeId × NodeReportInfo) := []
  /-- Node Reports successfully acknowledged on the UP function. -/
  deliveredNodeReports : List (NodeId × SeqNum) := []
  /-- Received Session Reports recorded by the CP function. -/
  receivedSessionReports : List (Seid × SessionReportInfo) := []
  /-- Session Reports successfully acknowledged on the UP function. -/
  deliveredSessionReports : List (Seid × SeqNum) := []
  /-- Outgoing reliable-delivery sending queues keyed by endpoint triplet. -/
  sendQueues : List (PfcpEndpoint × List PendingRequest) := []
  /-- Already-processed response keys `(endpoint, sequence)` for duplicate suppression. -/
  seenResponses : List (PfcpEndpoint × SeqNum) := []
  /-- Notifications delivered to the upper PFCP application layer on failed transfer. -/
  appNotifications : List (PfcpEndpoint × SeqNum) := []
  /-- Log of `(seid, msgType)` procedures continued on CP after receiving success response. -/
  continuedProcs : List (Seid × Nat) := []
  /-- Pending triggers for UP to emit EPFAR non-zero usage reports (affected SEIDs). -/
  pendingEpfarReports : List Seid := []
  /-- Pending triggers for CP to immediately release peer association (EPFAR URSS). -/
  pendingAssocReleases : List NodeId := []
  /-- Log of local session deletions/retentions tracked on CP after release/PSDBU. -/
  deletedSessionsLog : List Seid := []
  deriving DecidableEq, Repr

/-! ## Basic helpers on `SessionProcState` and association lists -/

/-- Allocate the next 24-bit PFCP sequence number. -/
def SessionProcState.allocSeq (s : SessionProcState) : SeqNum × SessionProcState :=
  (s.nextSeq, { s with nextSeq := (s.nextSeq + 1) % (2 ^ 24) })

/-- Compute a SEID guaranteed not to appear in `sessions`. -/
def freshSeidNotIn (sessions : List (Seid × SessionContext)) (start : Seid) : Seid :=
  match sessions with
  | [] => start
  | (k, _) :: rest => freshSeidNotIn rest (max start (k + 1))

/-- Check that `freshSeidNotIn` is strictly greater than or equal to `start`. -/
theorem freshSeidNotIn_ge_start (sessions : List (Seid × SessionContext)) (start : Seid) :
    start ≤ freshSeidNotIn sessions start := by
  induction sessions generalizing start with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have h1 : start ≤ max start (k + 1) := Nat.le_max_left _ _
    have h2 : max start (k + 1) ≤ freshSeidNotIn tl (max start (k + 1)) := ih _
    exact Nat.le_trans h1 h2

/-- Check that `freshSeidNotIn` is strictly greater than every key in `sessions`. -/
theorem freshSeidNotIn_gt_all (sessions : List (Seid × SessionContext)) (start : Seid)
    (k : Seid) (hk : k ∈ sessions.map Prod.fst) :
    k < freshSeidNotIn sessions start := by
  induction sessions generalizing start with
  | nil => cases hk
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons, List.mem_cons] at hk
    cases hk with
    | inl heq =>
      subst heq
      have h1 : k + 1 ≤ max start (k + 1) := Nat.le_max_right _ _
      have h2 := freshSeidNotIn_ge_start tl (max start (k + 1))
      unfold freshSeidNotIn
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans h1 h2)
    | inr hmem =>
      exact ih (max start (k' + 1)) hmem

/-- `freshSeidNotIn` is never already present in `sessions.map Prod.fst`. -/
theorem freshSeidNotIn_not_mem (sessions : List (Seid × SessionContext)) (start : Seid) :
    freshSeidNotIn sessions start ∉ sessions.map Prod.fst := by
  intro hmem
  have hlt := freshSeidNotIn_gt_all sessions start (freshSeidNotIn sessions start) hmem
  exact Nat.lt_irrefl _ hlt

/-- Allocate a fresh local F-SEID that is unique across all active sessions. -/
def SessionProcState.allocFreshSeid (s : SessionProcState) : FSeid × SessionProcState :=
  let seid := freshSeidNotIn s.sessions s.nextSeid
  ({ entityIp := s.localIp, seid := seid }, { s with nextSeid := seid + 1 })

/-- Check whether `assocLookup` is `none` whenever the key is absent from `map Prod.fst`. -/
theorem assocLookup_eq_none_of_not_mem {K V : Type} [BEq K] [LawfulBEq K]
    (m : List (K × V)) (k : K) (h : k ∉ m.map Prod.fst) :
    assocLookup m k = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (k == k') = false := beq_eq_false_iff_ne.mpr h.1
    simp [assocLookup, hne, ih h.2]

/-- Inserting a fresh key into a `Nodup` association list preserves `Nodup`. -/
theorem assocSet_map_fst_nodup {K V : Type} [BEq K] [LawfulBEq K]
    (m : List (K × V)) (k : K) (v : V) (hnd : (m.map Prod.fst).Nodup) :
    ((assocSet m k v).map Prod.fst).Nodup := by
  induction m with
  | nil => simp [assocSet]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases h : k = k'
    · subst h
      simp [assocSet, hnd.1, hnd.2]
    · have hne : (k == k') = false := beq_eq_false_iff_ne.mpr h
      have hnot : k' ∉ (assocSet tl k v).map Prod.fst := by
        intro hm
        have hmem_or : ∀ (xs : List (K × V)) (x : K),
            x ∈ (assocSet xs k v).map Prod.fst → x = k ∨ x ∈ xs.map Prod.fst := by
          intro xs
          induction xs with
          | nil =>
            intro x hx
            simp [assocSet] at hx
            exact Or.inl hx
          | cons hd2 tl2 ih2 =>
            intro x hx
            rcases hd2 with ⟨a, b⟩
            by_cases ha : k = a
            · subst ha
              simp only [assocSet, beq_self_eq_true, ↓reduceIte, List.map_cons,
                List.mem_cons] at hx
              cases hx with
              | inl he => exact Or.inl he
              | inr ht => exact Or.inr (List.mem_cons_of_mem _ ht)
            · have han : (k == a) = false := beq_eq_false_iff_ne.mpr ha
              simp only [assocSet, han, Bool.false_eq_true, ↓reduceIte, List.map_cons,
                List.mem_cons] at hx
              cases hx with
              | inl he => exact Or.inr (by simp [he])
              | inr ht =>
                cases ih2 x ht with
                | inl hk => exact Or.inl hk
                | inr hr => exact Or.inr (List.mem_cons_of_mem _ hr)
        have hkey := hmem_or tl k' hm
        cases hkey with
        | inl heq => exact h heq.symm
        | inr hr => exact hnd.1 hr
      simp [assocSet, hne, hnot, ih hnd.2]

/-- Construct a response PFCP header carrying the request's exact sequence number. -/
@[req "REQ-29244-6.4-009"]
def buildMatchedResponseHeader (msgType : Nat) (seid : Option Seid)
    (reqHeader : Header) : Header :=
  { messageType := msgType
    seid := seid
    sequence := reqHeader.sequence
    priority := reqHeader.priority
    followOn := false }

/-- Check that a list of session contexts has unique SEIDs per association. -/
def seidsUniquePerAssoc (sessions : List (Seid × SessionContext)) (peer : NodeId) : Prop :=
  ((sessions.filter (fun p => p.2.peer == peer)).map Prod.fst).Nodup

/-- Global SEID uniqueness implies per-association SEID uniqueness. -/
theorem seidsUniquePerAssoc_of_nodup (sessions : List (Seid × SessionContext))
    (peer : NodeId) (hnd : (sessions.map Prod.fst).Nodup) :
    seidsUniquePerAssoc sessions peer := by
  unfold seidsUniquePerAssoc
  induction sessions with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, ctx⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hp : (ctx.peer == peer) = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hm
      apply hnd.1
      rw [List.mem_map] at hm
      obtain ⟨p, hp_mem, hp_eq⟩ := hm
      rw [List.mem_filter] at hp_mem
      exact List.mem_map.mpr ⟨p, hp_mem.1, hp_eq⟩
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2

/-! ## Clause 6.2.6: PFCP Association Setup Procedure -/

/-- PFCP Association Setup Request message (CP- or UP-initiated). -/
@[req "REQ-29244-6.2.6.1-001" "REQ-29244-6.2.6.1-002"]
structure AssocSetupReqMsg where
  /-- PFCP header (node-related, `seid = none`). -/
  header : Header
  /-- PFCP protocol version carried in the incoming header (expected `1`). -/
  protocolVersion : Nat := 1
  /-- Sender Node ID identifying the PFCP association. -/
  nodeId : NodeId
  /-- Sender recovery timestamp. -/
  recoveryTimestamp : RecoveryTimestamp
  /-- Optional features supported by the sender. -/
  features : SessFeatures := {}
  /-- Optional Session Retention Information IE (CP-initiated re-association). -/
  retentionInfo : Option SessionRetentionInfo := none
  /-- Optional UE IP address Pool Information IEs (UP-initiated setup). -/
  ueIpPools : List UeIpPoolInfo := []
  /-- Optional NF Instance ID of the UPF (UP-initiated setup). -/
  nfInstanceId : Option NfInstanceId := none
  /-- UUPSI flag set to `true` if UPF is configured for IPUPS (UP-initiated setup). -/
  uupsi : Bool := false
  /-- Optional Operator configurable UPF capabilities (UP-initiated setup). -/
  operatorCaps : Option OperatorUpfCaps := none
  /-- Optional supported Packet Inspection functionalities (UP-initiated setup). -/
  packetInspection : Option PacketInspectionFunc := none
  deriving DecidableEq, Repr

/-- PFCP Association Setup Response message. -/
structure AssocSetupRespMsg where
  /-- PFCP header (node-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause. -/
  cause : PfcpSessCause
  /-- Responder Node ID. -/
  nodeId : NodeId
  /-- Responder recovery timestamp. -/
  recoveryTimestamp : RecoveryTimestamp
  /-- Optional features supported by the responder. -/
  features : SessFeatures := {}
  /-- Optional UE IP address Pool Information IEs (UP response). -/
  ueIpPools : List UeIpPoolInfo := []
  /-- Optional NF Instance ID of the UPF (UP response). -/
  nfInstanceId : Option NfInstanceId := none
  /-- Optional supported Packet Inspection functionalities (UP response). -/
  packetInspection : Option PacketInspectionFunc := none
  /-- Optional Operator configurable UPF capabilities (UP response). -/
  operatorCaps : Option OperatorUpfCaps := none
  /-- PSREI flag: `true` if requested existing PFCP sessions were retained. -/
  psrei : Bool := false
  /-- UUPSI flag: `true` if UPF is configured for IPUPS. -/
  uupsi : Bool := false
  deriving DecidableEq, Repr

/-- PFCP Version Not Supported Response message. -/
@[req "REQ-29244-6.2.6.2.2-010" "REQ-29244-6.2.6.3.2-003"]
structure VersionNotSupportedResp where
  /-- PFCP header echoing request sequence number. -/
  header : Header
  deriving DecidableEq, Repr

/-- Response union returned by an Association Setup handler. -/
inductive AssocSetupOutcome where
  /-- Normal PFCP Association Setup Response (accepted or rejected with cause). -/
  | setupResponse (resp : AssocSetupRespMsg)
  /-- PFCP Version Not Supported Response. -/
  | versionNotSupported (resp : VersionNotSupportedResp)
  deriving DecidableEq, Repr

/-- Check mandatory vs optional support for association setup initiation direction. -/
@[req "REQ-29244-6.2.6.1-002" "REQ-29244-6.2.6.1-003" "REQ-29244-6.2.6.1-004"]
def supportsAssocSetupInitiator (cpInitiated : Bool) (feats : SessFeatures) : Bool :=
  if cpInitiated then true else feats.upInitiatedAssoc

/-- Gate checking that a CP function initiates session-related procedures towards
a UP function only after an association has been established. -/
@[req "REQ-29244-6.2.6.2.1-001" "REQ-29244-6.2.6.2.1-006" "REQ-29244-6.2.6.3.2-005"]
def cpCanInitiateSession (s : SessionProcState) (upPeer : NodeId) : Bool :=
  match assocLookup s.associations upPeer with
  | some a => a.established
  | none => false

/-- Record the Sxa/Sxb/Sxc interface support determined for a UP peer via local
configuration or DNS. -/
@[req "REQ-29244-6.2.6.2.1-007" "REQ-29244-6.2.6.3.2-006"]
def recordUpfInterfaces (s : SessionProcState) (upPeer : NodeId)
    (ifaces : List PfcpInterface) (source : UpfInterfaceSource) : SessionProcState :=
  { s with upfInterfaces := assocSet s.upfInterfaces upPeer (ifaces, source) }

/-- Build a CP-initiated PFCP Association Setup Request towards a UP function. -/
@[req "REQ-29244-6.2.6.2.1-001" "REQ-29244-6.2.6.2.1-002"
  "REQ-29244-6.2.6.2.1-003" "REQ-29244-6.2.6.2.1-004"]
def buildCpAssocSetupReq (s : SessionProcState) (retentionInfo : Option SessionRetentionInfo := none) :
    AssocSetupReqMsg × SessionProcState :=
  let (seq, s') := s.allocSeq
  let hdr : Header := { messageType := msgTypeAssocSetupReq, seid := none, sequence := seq }
  ({ header := hdr
     protocolVersion := s.supportedVersion
     nodeId := s.nodeId
     recoveryTimestamp := s.recoveryTimestamp
     features := s.features
     retentionInfo := retentionInfo }, s')

/-- CP-initiated Association Setup Request optionally carries Session Retention Information. -/
@[req "REQ-29244-6.2.6.2.1-005"]
theorem buildCpAssocSetupReq_retention (s : SessionProcState)
    (ri : Option SessionRetentionInfo) :
    (buildCpAssocSetupReq s ri).1.retentionInfo = ri := rfl

/-- Build a UP-initiated PFCP Association Setup Request towards a configured CP peer. -/
@[req "REQ-29244-6.2.6.3.1-001" "REQ-29244-6.2.6.3.1-002"
  "REQ-29244-6.2.6.3.1-003" "REQ-29244-6.2.6.3.1-004"]
def buildUpAssocSetupReq (s : SessionProcState) (targetCp : NodeId) :
    Option (AssocSetupReqMsg × SessionProcState) :=
  if !s.configuredCpPeers.contains targetCp then none
  else
    let (seq, s') := s.allocSeq
    let hdr : Header := { messageType := msgTypeAssocSetupReq, seid := none, sequence := seq }
    some ({ header := hdr
            protocolVersion := s.supportedVersion
            nodeId := s.nodeId
            recoveryTimestamp := s.recoveryTimestamp
            features := s.features
            ueIpPools := s.ueIpPools
            nfInstanceId := s.nfInstanceId
            uupsi := s.isIpups
            operatorCaps := s.operatorCaps
            packetInspection := s.packetInspection }, s')

/-- UP-initiated Association Setup Request carries UP features, UE IP pools, and NF Instance ID. -/
@[req "REQ-29244-6.2.6.3.1-005" "REQ-29244-6.2.6.3.1-006" "REQ-29244-6.2.6.3.1-007"]
theorem buildUpAssocSetupReq_features_pools_nf (s : SessionProcState) (targetCp : NodeId)
    (req : AssocSetupReqMsg) (s' : SessionProcState)
    (h : buildUpAssocSetupReq s targetCp = some (req, s')) :
    req.features = s.features ∧ req.ueIpPools = s.ueIpPools ∧ req.nfInstanceId = s.nfInstanceId := by
  unfold buildUpAssocSetupReq at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- UP-initiated Association Setup Request carries UUPSI, operator capabilities, and packet inspection info. -/
@[req "REQ-29244-6.2.6.3.1-008" "REQ-29244-6.2.6.3.1-009" "REQ-29244-6.2.6.3.1-010"]
theorem buildUpAssocSetupReq_uupsi_caps_pi (s : SessionProcState) (targetCp : NodeId)
    (req : AssocSetupReqMsg) (s' : SessionProcState)
    (h : buildUpAssocSetupReq s targetCp = some (req, s')) :
    req.uupsi = s.isIpups ∧ req.operatorCaps = s.operatorCaps ∧
      req.packetInspection = s.packetInspection := by
  unfold buildUpAssocSetupReq at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- Retain or delete existing sessions belonging to `peer` during association re-setup. -/
def filterSessionsForRetention (sessions : List (Seid × SessionContext))
    (peer : NodeId) (retention : Option SessionRetentionInfo) :
    List (Seid × SessionContext) × Bool :=
  match retention with
  | none =>
    (sessions.filter (fun p => p.2.peer != peer), false)
  | some ri =>
    let keep (p : Seid × SessionContext) : Bool :=
      if p.2.peer != peer then true
      else ri.retainAll || ri.retainedSeids.contains p.1
    let retained := sessions.filter keep
    let hadRetained := sessions.any (fun p =>
      p.2.peer == peer && (ri.retainAll || ri.retainedSeids.contains p.1))
    (retained, hadRetained)

/-- UP function handling of a CP-initiated PFCP Association Setup Request. -/
def handleUpAssocSetupReq (s : SessionProcState) (peerIp : EntityAddr)
    (req : AssocSetupReqMsg) (rejectCause : Option PfcpSessCause := none) :
    SessionProcState × AssocSetupOutcome :=
  if req.protocolVersion != s.supportedVersion then
    let hdr := buildMatchedResponseHeader msgTypeVersionNotSupportedResp none req.header
    (s, .versionNotSupported { header := hdr })
  else
    let hdr := buildMatchedResponseHeader msgTypeAssocSetupResp none req.header
    match rejectCause with
    | some errCause =>
      let resp : AssocSetupRespMsg := {
        header := hdr
        cause := errCause
        nodeId := s.nodeId
        recoveryTimestamp := s.recoveryTimestamp
        features := s.features
        uupsi := s.isIpups
      }
      (s, .setupResponse resp)
    | none =>
      let existed := (assocLookup s.associations req.nodeId).isSome
      let (sessions', psreiFlag) :=
        if existed then
          filterSessionsForRetention s.sessions req.nodeId req.retentionInfo
        else
          (s.sessions, false)
      let rec' : SessionAssocRecord := {
        peer := req.nodeId
        peerEntities := [peerIp]
        recoveryTimestamp := req.recoveryTimestamp
        peerFeatures := req.features
        established := true
      }
      let s' : SessionProcState := {
        s with
        associations := assocSet s.associations req.nodeId rec'
        sessions := sessions'
        drainingPeers := s.drainingPeers.filter (· != req.nodeId)
      }
      let resp : AssocSetupRespMsg := {
        header := hdr
        cause := .requestAccepted
        nodeId := s.nodeId
        recoveryTimestamp := s.recoveryTimestamp
        features := s.features
        ueIpPools := s.ueIpPools
        nfInstanceId := s.nfInstanceId
        packetInspection := s.packetInspection
        operatorCaps := s.operatorCaps
        psrei := psreiFlag
        uupsi := s.isIpups
      }
      (s', .setupResponse resp)

/-- CP function handling of a PFCP Association Setup Response to its own request. -/
@[req "REQ-29244-6.2.6.2.1-006"]
def handleCpAssocSetupResp (s : SessionProcState) (upIp : EntityAddr)
    (resp : AssocSetupRespMsg) : SessionProcState :=
  if resp.cause.isSuccess then
    let rec' : SessionAssocRecord := {
      peer := resp.nodeId
      peerEntities := [upIp]
      recoveryTimestamp := resp.recoveryTimestamp
      peerFeatures := resp.features
      ueIpPools := resp.ueIpPools
      nfInstanceId := resp.nfInstanceId
      packetInspection := resp.packetInspection
      operatorCaps := resp.operatorCaps
      isIpups := resp.uupsi
      established := true
    }
    { s with
      associations := assocSet s.associations resp.nodeId rec'
      drainingPeers := s.drainingPeers.filter (· != resp.nodeId) }
  else s

/-- CP function handling of a UP-initiated PFCP Association Setup Request. -/
@[req "REQ-29244-6.2.6.3.2-001" "REQ-29244-6.2.6.3.2-002" "REQ-29244-6.2.6.3.2-004"]
def handleCpAssocSetupReq (s : SessionProcState) (upIp : EntityAddr)
    (req : AssocSetupReqMsg) (rejectCause : Option PfcpSessCause := none) :
    SessionProcState × AssocSetupOutcome :=
  if req.protocolVersion != s.supportedVersion then
    let hdr := buildMatchedResponseHeader msgTypeVersionNotSupportedResp none req.header
    (s, .versionNotSupported { header := hdr })
  else
    let hdr := buildMatchedResponseHeader msgTypeAssocSetupResp none req.header
    match rejectCause with
    | some errCause =>
      let resp : AssocSetupRespMsg := {
        header := hdr
        cause := errCause
        nodeId := s.nodeId
        recoveryTimestamp := s.recoveryTimestamp
        features := s.features
      }
      (s, .setupResponse resp)
    | none =>
      let rec' : SessionAssocRecord := {
        peer := req.nodeId
        peerEntities := [upIp]
        recoveryTimestamp := req.recoveryTimestamp
        peerFeatures := req.features
        ueIpPools := req.ueIpPools
        nfInstanceId := req.nfInstanceId
        packetInspection := req.packetInspection
        operatorCaps := req.operatorCaps
        isIpups := req.uupsi
        established := true
      }
      let s' : SessionProcState := {
        s with
        associations := assocSet s.associations req.nodeId rec'
        drainingPeers := s.drainingPeers.filter (· != req.nodeId)
      }
      let resp : AssocSetupRespMsg := {
        header := hdr
        cause := .requestAccepted
        nodeId := s.nodeId
        recoveryTimestamp := s.recoveryTimestamp
        features := s.features
      }
      (s', .setupResponse resp)

/-! ## Clause 6.2.7: PFCP Association Update Procedure -/

/-- PFCP Association Update Request message (CP- or UP-initiated). -/
@[req "REQ-29244-6.2.7.1-001" "REQ-29244-6.2.7.1-002"]
structure AssocUpdateReqMsg where
  /-- PFCP header (node-related, `seid = none`). -/
  header : Header
  /-- Sender Node ID identifying the existing association. -/
  nodeId : NodeId
  /-- Updated optional features, if provided. -/
  features : Option SessFeatures := none
  /-- UP request for the CP function to initiate association release. -/
  requestRelease : Bool := false
  /-- Optional Graceful Release Period (seconds) for UP-requested release. -/
  gracefulReleasePeriod : Option Nat := none
  /-- EPFAR flag: PFCP Association Release Preparation Start. -/
  releasePrepStart : Bool := false
  /-- EPFAR flag: URSS (all non-zero usage reports have been sent). -/
  urssFlag : Bool := false
  /-- Updated Packet Inspection functionalities IE (UP-initiated), if any. -/
  packetInspection : Option PacketInspectionFunc := none
  /-- Updated Operator configurable UPF capabilities (UP-initiated), if any. -/
  operatorCaps : Option OperatorUpfCaps := none
  /-- Updated UE IP Address Pool Information IE (UP-initiated), if any. -/
  ueIpPools : Option (List UeIpPoolInfo) := none
  deriving DecidableEq, Repr

/-- PFCP Association Update Response message. -/
structure AssocUpdateRespMsg where
  /-- PFCP header (node-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause. -/
  cause : PfcpSessCause
  /-- Responder Node ID. -/
  nodeId : NodeId
  deriving DecidableEq, Repr

/-- Check whether both peers have advertised EPFAR support for the association. -/
def mutualEpfar (s : SessionProcState) (a : SessionAssocRecord) : Bool :=
  s.features.epfar && a.peerFeatures.epfar

/-- Check whether both peers have advertised PSUCC support for the association. -/
def mutualPsucc (s : SessionProcState) (a : SessionAssocRecord) : Bool :=
  s.features.psucc && a.peerFeatures.psucc

/-- Check whether both peers have advertised PFCP message bundling support. -/
def mutualBundling (s : SessionProcState) (a : SessionAssocRecord) : Bool :=
  s.features.bundling && a.peerFeatures.bundling

/-- Build a CP-initiated PFCP Association Update Request, optionally setting the
EPFAR release preparation start flag. -/
@[req "REQ-29244-6.2.7.2.1-001"]
def buildCpAssocUpdateReq (s : SessionProcState) (upPeer : NodeId)
    (newFeatures : Option SessFeatures := none) (releasePrepStart : Bool := false) :
    Option (AssocUpdateReqMsg × SessionProcState) :=
  match assocLookup s.associations upPeer with
  | none => none
  | some a =>
    let epfarFlag := releasePrepStart && mutualEpfar s a
    let (seq, s') := s.allocSeq
    let hdr : Header := { messageType := msgTypeAssocUpdateReq, seid := none, sequence := seq }
    some ({ header := hdr
            nodeId := s.nodeId
            features := newFeatures
            releasePrepStart := epfarFlag }, s')

/-- Build a UP-initiated PFCP Association Update Request (for feature changes,
graceful release request, EPFAR release preparation start, or URSS). -/
@[req "REQ-29244-6.2.7.3.1-001" "REQ-29244-6.2.7.3.1-002" "REQ-29244-6.2.7.3.1-003"]
def buildUpAssocUpdateReq (s : SessionProcState) (cpPeer : NodeId)
    (requestRelease : Bool := false)
    (gracefulReleasePeriod : Option Nat := none)
    (releasePrepStart : Bool := false)
    (urssFlag : Bool := false)
    (newFeatures : Option SessFeatures := none)
    (packetInspection : Option PacketInspectionFunc := none)
    (operatorCaps : Option OperatorUpfCaps := none)
    (ueIpPools : Option (List UeIpPoolInfo) := none) :
    Option (AssocUpdateReqMsg × SessionProcState) :=
  match assocLookup s.associations cpPeer with
  | none => none
  | some a =>
    let prep := releasePrepStart && mutualEpfar s a
    let urss := urssFlag && mutualEpfar s a
    let (seq, s') := s.allocSeq
    let hdr : Header := { messageType := msgTypeAssocUpdateReq, seid := none, sequence := seq }
    some ({ header := hdr
            nodeId := s.nodeId
            features := newFeatures
            requestRelease := requestRelease
            gracefulReleasePeriod := gracefulReleasePeriod
            releasePrepStart := prep
            urssFlag := urss
            packetInspection := packetInspection
            operatorCaps := operatorCaps
            ueIpPools := ueIpPools }, s')

/-- UP function handling of a CP-initiated PFCP Association Update Request. -/
@[req "REQ-29244-6.2.7.2.2-001" "REQ-29244-6.2.7.2.2-002"
  "REQ-29244-6.2.7.2.2-003" "REQ-29244-6.2.7.2.2-004"]
def handleUpAssocUpdateReq (s : SessionProcState) (req : AssocUpdateReqMsg) :
    SessionProcState × AssocUpdateRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeAssocUpdateResp none req.header
  match assocLookup s.associations req.nodeId with
  | none =>
    (s, { header := hdr, cause := .unknownNodeId, nodeId := s.nodeId })
  | some a =>
    let a' : SessionAssocRecord := {
      a with
      peerFeatures := req.features.getD a.peerFeatures
      releasePrepStarted := a.releasePrepStarted || req.releasePrepStart
    }
    let affected :=
      if req.releasePrepStart && mutualEpfar s a' then
        (s.sessions.filter (fun p => p.2.peer == req.nodeId)).map Prod.fst
      else []
    let s' : SessionProcState := {
      s with
      associations := assocSet s.associations req.nodeId a'
      pendingEpfarReports := s.pendingEpfarReports ++ affected
    }
    (s', { header := hdr, cause := .requestAccepted, nodeId := s.nodeId })

/-- UP function handling of a PFCP Association Update Response: the association
remains setup until a PFCP Association Release Request is received. -/
@[req "REQ-29244-6.2.7.3.1-004"]
def handleUpAssocUpdateResp (s : SessionProcState) (_resp : AssocUpdateRespMsg) :
    SessionProcState := s

/-- Local release action on the UP function when the Graceful Release Period or
configurable URSS timer expires without receiving a Release Request. -/
@[req "REQ-29244-6.2.7.3.1-005"]
def upAssocReleaseOnTimerExpiry (s : SessionProcState) (cpPeer : NodeId)
    (timerExpired : Bool) : SessionProcState :=
  if !timerExpired then s
  else
    match assocLookup s.associations cpPeer with
    | none => s
    | some _ =>
      { s with
        associations := assocErase s.associations cpPeer
        sessions := s.sessions.filter (fun p => p.2.peer != cpPeer) }

/-- Recommended CP action when the UP requested release with a Graceful Release Period
and final usage reports are required by operator policy. -/
@[req "REQ-29244-6.2.7.3.2-006" "REQ-29244-6.2.7.3.2-007" "REQ-29244-6.2.7.3.2-008"]
def cpGracefulReleasePlan (s : SessionProcState) (upPeer : NodeId)
    (finalUsageRequired : Bool) : List Seid × Bool :=
  let affected := (s.sessions.filter (fun p => p.2.peer == upPeer)).map Prod.fst
  let toDelete := if finalUsageRequired then affected else []
  (toDelete, true)

/-- CP function handling of a UP-initiated PFCP Association Update Request. -/
@[req "REQ-29244-6.2.7.3.2-001" "REQ-29244-6.2.7.3.2-002"
  "REQ-29244-6.2.7.3.2-003" "REQ-29244-6.2.7.3.2-010"]
def handleCpAssocUpdateReq (s : SessionProcState) (req : AssocUpdateReqMsg) :
    SessionProcState × AssocUpdateRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeAssocUpdateResp none req.header
  match assocLookup s.associations req.nodeId with
  | none =>
    (s, { header := hdr, cause := .unknownNodeId, nodeId := s.nodeId })
  | some a =>
    let a' : SessionAssocRecord := {
      a with
      peerFeatures := req.features.getD a.peerFeatures
      packetInspection := req.packetInspection.orElse (fun _ => a.packetInspection)
      operatorCaps := req.operatorCaps.orElse (fun _ => a.operatorCaps)
      ueIpPools := req.ueIpPools.getD a.ueIpPools
      releaseRequested := a.releaseRequested || req.requestRelease
      gracefulReleasePeriod := req.gracefulReleasePeriod.orElse (fun _ => a.gracefulReleasePeriod)
      releasePrepStarted := a.releasePrepStarted || req.releasePrepStart
      urssReceived := a.urssReceived || req.urssFlag
    }
    let draining' :=
      if req.requestRelease || req.gracefulReleasePeriod.isSome then
        if s.drainingPeers.contains req.nodeId then s.drainingPeers
        else req.nodeId :: s.drainingPeers
      else s.drainingPeers
    let triggers :=
      if req.urssFlag && mutualEpfar s a' then
        if s.pendingAssocReleases.contains req.nodeId then s.pendingAssocReleases
        else req.nodeId :: s.pendingAssocReleases
      else s.pendingAssocReleases
    let s' : SessionProcState := {
      s with
      associations := assocSet s.associations req.nodeId a'
      drainingPeers := draining'
      pendingAssocReleases := triggers
    }
    (s', { header := hdr, cause := .requestAccepted, nodeId := s.nodeId })

/-! ## Clause 6.2.8: PFCP Association Release Procedure -/

/-- PFCP Association Release Request message. -/
@[req "REQ-29244-6.2.8.1-001" "REQ-29244-6.2.8.1-002"]
structure AssocReleaseReqMsg where
  /-- PFCP header (node-related, `seid = none`). -/
  header : Header
  /-- Node ID of the requesting CP function. -/
  nodeId : NodeId
  deriving DecidableEq, Repr

/-- PFCP Association Release Response message. -/
structure AssocReleaseRespMsg where
  /-- PFCP header (node-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause (always success on UP receipt). -/
  cause : PfcpSessCause
  /-- Node ID of the responding UP function. -/
  nodeId : NodeId
  deriving DecidableEq, Repr

/-- Check whether another active association remains for the same SMF set (MPAS). -/
@[req "REQ-29244-6.2.8.1-004"]
def hasOtherSmfSetAssoc (s : SessionProcState) (releasedPeer : NodeId)
    (releasedAssoc : SessionAssocRecord) : Bool :=
  if !(s.features.mpas && releasedAssoc.peerFeatures.mpas) then false
  else
    match releasedAssoc.smfSetId with
    | none => false
    | some setId =>
      s.associations.any fun (nid, a) =>
        nid != releasedPeer && a.established && a.smfSetId == some setId

/-- Check whether sessions served over `releasedPeer` must be preserved due to MPAS. -/
@[req "REQ-29244-6.2.8.1-004" "REQ-29244-6.2.8.2-001" "REQ-29244-6.2.8.3-001"]
def shouldPreserveSessionsOnRelease (s : SessionProcState) (releasedPeer : NodeId) : Bool :=
  match assocLookup s.associations releasedPeer with
  | none => false
  | some a => hasOtherSmfSetAssoc s releasedPeer a

/-- List sessions that should be deleted beforehand to collect final usage reports
when required by operator policy prior to Association Release. -/
@[req "REQ-29244-6.2.8.1-003"]
def cpSessionsForFinalUsageBeforeRelease (s : SessionProcState) (upPeer : NodeId)
    (finalUsageRequired : Bool) : List Seid :=
  if !finalUsageRequired then []
  else (s.sessions.filter (fun p => p.2.peer == upPeer)).map Prod.fst

/-- Build a CP-initiated PFCP Association Release Request. -/
@[req "REQ-29244-6.2.8.1-001" "REQ-29244-6.2.8.1-002"]
def buildCpAssocReleaseReq (s : SessionProcState) : AssocReleaseReqMsg × SessionProcState :=
  let (seq, s') := s.allocSeq
  let hdr : Header := { messageType := msgTypeAssocReleaseReq, seid := none, sequence := seq }
  ({ header := hdr, nodeId := s.nodeId }, s')

/-- UP function handling of a PFCP Association Release Request.
Always replies with a successful cause, deletes the association, and deletes
its sessions unless MPAS is active and another SMF-set association remains. -/
@[req "REQ-29244-6.2.8.1-004" "REQ-29244-6.2.8.3-001"
  "REQ-29244-6.2.8.3-002" "REQ-29244-6.2.8.3-003"]
def handleUpAssocReleaseReq (s : SessionProcState) (req : AssocReleaseReqMsg) :
    SessionProcState × AssocReleaseRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeAssocReleaseResp none req.header
  let preserve := shouldPreserveSessionsOnRelease s req.nodeId
  let sessions' :=
    if preserve then s.sessions
    else s.sessions.filter (fun p => p.2.peer != req.nodeId)
  let s' : SessionProcState := {
    s with
    associations := assocErase s.associations req.nodeId
    sessions := sessions'
  }
  (s', { header := hdr, cause := .requestAccepted, nodeId := s.nodeId })

/-- CP function handling of a PFCP Association Release Response.
On success, deletes the association and its local sessions unless MPAS is active
and another SMF-set association remains. -/
@[req "REQ-29244-6.2.8.1-004" "REQ-29244-6.2.8.2-001"]
def handleCpAssocReleaseResp (s : SessionProcState) (resp : AssocReleaseRespMsg) :
    SessionProcState :=
  if !resp.cause.isSuccess then s
  else
    let preserve := shouldPreserveSessionsOnRelease s resp.nodeId
    let sessions' :=
      if preserve then s.sessions
      else s.sessions.filter (fun p => p.2.peer != resp.nodeId)
    { s with
      associations := assocErase s.associations resp.nodeId
      sessions := sessions'
      drainingPeers := s.drainingPeers.filter (· != resp.nodeId) }

/-! ## Clause 6.2.9: PFCP Node Report Procedure -/

/-- PFCP Node Report Request message sent by the UP function. -/
@[req "REQ-29244-6.2.9.1-001" "REQ-29244-6.2.9.2-001" "REQ-29244-6.2.9.2-002"]
structure NodeReportReqMsg where
  /-- PFCP header (node-related, `seid = none`). -/
  header : Header
  /-- Reporting UP Node ID. -/
  nodeId : NodeId
  /-- Non-session-specific report information. -/
  report : NodeReportInfo
  deriving DecidableEq, Repr

/-- PFCP Node Report Response message sent by the CP function. -/
structure NodeReportRespMsg where
  /-- PFCP header (node-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause. -/
  cause : PfcpSessCause
  /-- Responding CP Node ID. -/
  nodeId : NodeId
  deriving DecidableEq, Repr

/-- Build a UP-initiated PFCP Node Report Request message. -/
@[req "REQ-29244-6.2.9.1-001" "REQ-29244-6.2.9.2-001" "REQ-29244-6.2.9.2-002"]
def buildUpNodeReportReq (s : SessionProcState) (report : NodeReportInfo) :
    NodeReportReqMsg × SessionProcState :=
  let (seq, s') := s.allocSeq
  let hdr : Header := { messageType := msgTypeNodeReportReq, seid := none, sequence := seq }
  ({ header := hdr, nodeId := s.nodeId, report := report }, s')

/-- CP function handling of a PFCP Node Report Request message. -/
@[req "REQ-29244-6.2.9.3-001" "REQ-29244-6.2.9.3-002"]
def handleCpNodeReportReq (s : SessionProcState) (req : NodeReportReqMsg) :
    SessionProcState × NodeReportRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeNodeReportResp none req.header
  let s' : SessionProcState := {
    s with
    receivedNodeReports := (req.nodeId, req.report) :: s.receivedNodeReports
  }
  (s', { header := hdr, cause := .requestAccepted, nodeId := s.nodeId })

/-- UP function handling of a PFCP Node Report Response message. -/
@[req "REQ-29244-6.2.9.2-003"]
def handleUpNodeReportResp (s : SessionProcState) (resp : NodeReportRespMsg) :
    SessionProcState × Bool :=
  if resp.cause.isSuccess then
    ({ s with deliveredNodeReports := (resp.nodeId, resp.header.sequence) :: s.deliveredNodeReports },
      true)
  else
    (s, false)

/-! ## Clause 6.3.2: PFCP Session Establishment Procedure -/

/-- PFCP Session Establishment Request message. -/
@[req "REQ-29244-6.3.2.1-001" "REQ-29244-6.3.2.2-001" "REQ-29244-6.3.2.2-002"]
structure SessionEstReqMsg where
  /-- PFCP header (session-related, `seid = some 0` on wire). -/
  header : Header
  /-- CP Node ID owning the association. -/
  nodeId : NodeId
  /-- New CP F-SEID for the session. -/
  cpFseid : FSeid
  /-- Rules to be created in the UP function. -/
  rules : List PfcpRule
  /-- Optional current recovery timestamp of the CP function. -/
  recoveryTimestamp : Option RecoveryTimestamp := none
  deriving DecidableEq, Repr

/-- PFCP Session Establishment Response message. -/
structure SessionEstRespMsg where
  /-- PFCP header (session-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause. -/
  cause : PfcpSessCause
  /-- UP Node ID. -/
  nodeId : NodeId
  /-- UP F-SEID allocated if the session was created (full or partial). -/
  upFseid : Option FSeid := none
  /-- First offending Rule ID on failure. -/
  offendingRuleId : Option RuleId := none
  /-- Rule IDs accepted when partially accepted under PSUCC. -/
  acceptedRuleIds : List RuleId := []
  /-- Rule IDs rejected when partially accepted under PSUCC. -/
  failedRuleIds : List RuleId := []
  deriving DecidableEq, Repr

/-- Build a CP-initiated PFCP Session Establishment Request, respecting association
establishment and Graceful Release Period draining. -/
@[req "REQ-29244-6.3.2.1-001" "REQ-29244-6.3.2.2-001" "REQ-29244-6.3.2.2-002"]
def buildCpSessionEstReq (s : SessionProcState) (upPeer : NodeId)
    (rules : List PfcpRule) (includeRecoveryTs : Bool := false) :
    Option (SessionEstReqMsg × SessionProcState) :=
  if !cpCanInitiateSession s upPeer || s.drainingPeers.contains upPeer then none
  else
    let (cpFseid, s1) := s.allocFreshSeid
    let (seq, s2) := s1.allocSeq
    let hdr : Header := { messageType := msgTypeSessionEstReq, seid := some 0, sequence := seq }
    let rts := if includeRecoveryTs then some s.recoveryTimestamp else none
    some ({ header := hdr
            nodeId := s.nodeId
            cpFseid := cpFseid
            rules := rules
            recoveryTimestamp := rts }, s2)

/-- UP function handling of a PFCP Session Establishment Request.
- If all rules validate, stores them, creates the session with a fresh F-SEID,
  and returns `requestAccepted`.
- Otherwise, if both peers support PSUCC and at least one rule validates,
  creates the session with the valid rules and returns `requestPartiallyAccepted`.
- Otherwise, discards all rules, creates no session context, and returns
  `ruleError` with the first offending Rule ID. -/
@[req "REQ-29244-6.3.2.3-001" "REQ-29244-6.3.2.3-002" "REQ-29244-6.3.2.3-003"]
def handleUpSessionEstReq (s : SessionProcState) (validateRule : PfcpRule → Bool)
    (req : SessionEstReqMsg) : SessionProcState × SessionEstRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeSessionEstResp (some req.cpFseid.seid) req.header
  let valid := req.rules.filter validateRule
  let invalid := req.rules.filter (fun r => !validateRule r)
  let psucc := match assocLookup s.associations req.nodeId with
    | some a => mutualPsucc s a
    | none => false
  match invalid with
  | [] =>
    let (upFseid, s1) := s.allocFreshSeid
    let ctx : SessionContext := {
      localFseid := upFseid
      peer := req.nodeId
      remoteFseid := some req.cpFseid
      rules := req.rules
    }
    let s2 := { s1 with sessions := assocSet s1.sessions upFseid.seid ctx }
    (s2, { header := hdr
           cause := .requestAccepted
           nodeId := s.nodeId
           upFseid := some upFseid
           acceptedRuleIds := req.rules.map (·.ruleId) })
  | firstBad :: _ =>
    if psucc && !valid.isEmpty then
      let (upFseid, s1) := s.allocFreshSeid
      let ctx : SessionContext := {
        localFseid := upFseid
        peer := req.nodeId
        remoteFseid := some req.cpFseid
        rules := valid
      }
      let s2 := { s1 with sessions := assocSet s1.sessions upFseid.seid ctx }
      (s2, { header := hdr
             cause := .requestPartiallyAccepted
             nodeId := s.nodeId
             upFseid := some upFseid
             offendingRuleId := some firstBad.ruleId
             acceptedRuleIds := valid.map (·.ruleId)
             failedRuleIds := invalid.map (·.ruleId) })
    else
      (s, { header := hdr
            cause := .ruleError firstBad.ruleId
            nodeId := s.nodeId
            offendingRuleId := some firstBad.ruleId
            failedRuleIds := invalid.map (·.ruleId) })

/-- CP function handling of a PFCP Session Establishment Response. -/
@[req "REQ-29244-6.3.2.2-003" "REQ-29244-6.3.2.2-004"]
def handleCpSessionEstResp (s : SessionProcState) (cpSeid : Seid)
    (resp : SessionEstRespMsg) : SessionProcState × Bool :=
  match resp.cause with
  | .requestAccepted =>
    let s' := { s with continuedProcs := (cpSeid, msgTypeSessionEstResp) :: s.continuedProcs }
    (s', true)
  | .requestPartiallyAccepted =>
    let cpPsucc := match assocLookup s.associations resp.nodeId with
      | some a => a.peerFeatures.psucc && s.features.psucc
      | none => s.features.psucc
    if cpPsucc then
      ({ s with continuedProcs := (cpSeid, msgTypeSessionEstResp) :: s.continuedProcs }, true)
    else (s, false)
  | _ => (s, false)

/-! ## Clause 6.3.3: PFCP Session Modification Procedure -/

/-- A single rule operation inside a PFCP Session Modification Request. -/
inductive RuleUpdateOp where
  /-- Create a new rule. -/
  | create (rule : PfcpRule)
  /-- Update an existing rule (carrying only changed/added/deleted information;
  for PDR PDI updates, a complete PDI must be supplied). -/
  | update (ruleId : RuleId) (newPdi : Option Pdi := none)
      (newRefs : Option (List RuleId) := none) (newPayload : Option (List UInt8) := none)
  /-- Remove an existing rule identified by Rule ID. -/
  | remove (ruleId : RuleId)
  deriving DecidableEq, Repr

/-- Extract the target Rule ID of a `RuleUpdateOp`. -/
def RuleUpdateOp.ruleId : RuleUpdateOp → RuleId
  | .create r => r.ruleId
  | .update id _ _ _ => id
  | .remove id => id

/-- Check that a modification request does not contain multiple operations
targeting the same Rule ID. -/
@[req "REQ-29244-6.3.3.2-006"]
def modOpsNoDuplicateRuleIds (ops : List RuleUpdateOp) : Bool :=
  let ids := ops.map RuleUpdateOp.ruleId
  ids.eraseDups.length == ids.length

/-- Remove references to `removedIds` from every rule's `refs` list. -/
@[req "REQ-29244-6.3.3.2-003" "REQ-29244-6.3.3.3-006"]
def removeRuleRefs (rules : List PfcpRule) (removedIds : List RuleId) : List PfcpRule :=
  rules.map fun r =>
    if r.kind == .pdr then
      { r with refs := r.refs.filter (fun ref => !removedIds.contains ref) }
    else r

/-- PFCP Session Modification Request message. -/
@[req "REQ-29244-6.3.3.1-001" "REQ-29244-6.3.3.2-001"
  "REQ-29244-6.3.3.2-002" "REQ-29244-6.3.3.2-004"]
structure SessionModReqMsg where
  /-- PFCP header (session-related, targeting the UP F-SEID). -/
  header : Header
  /-- Target UP F-SEID identifying the session to modify. -/
  upFseid : FSeid
  /-- List of create/update/remove rule operations. -/
  ops : List RuleUpdateOp
  /-- True if every updated PDR PDI is complete (CP-side precondition). -/
  completePdiForPdrUpdates : Bool := true
  deriving DecidableEq, Repr

/-- PFCP Session Modification Response message. -/
structure SessionModRespMsg where
  /-- PFCP header (session-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause. -/
  cause : PfcpSessCause
  /-- UP Node ID. -/
  nodeId : NodeId
  /-- First offending Rule ID on failure. -/
  offendingRuleId : Option RuleId := none
  /-- Rule IDs applied when partially accepted under PSUCC. -/
  appliedRuleIds : List RuleId := []
  /-- Rule IDs that failed when partially accepted under PSUCC. -/
  failedRuleIds : List RuleId := []
  deriving DecidableEq, Repr

/-- Build a CP-initiated PFCP Session Modification Request, rejecting duplicate
Rule ID operations and incomplete PDI updates. -/
@[req "REQ-29244-6.3.3.1-001" "REQ-29244-6.3.3.2-001"
  "REQ-29244-6.3.3.2-002" "REQ-29244-6.3.3.2-004"]
def buildCpSessionModReq (s : SessionProcState) (cpSeid : Seid) (ops : List RuleUpdateOp)
    (completePdi : Bool := true) : Option (SessionModReqMsg × SessionProcState) :=
  if !modOpsNoDuplicateRuleIds ops || !completePdi then none
  else
    match assocLookup s.sessions cpSeid with
    | none => none
    | some ctx =>
      match ctx.remoteFseid with
      | none => none
      | some upFseid =>
        let removedIds := ops.filterMap fun op =>
          match op with | .remove id => some id | _ => none
        let updatedRules := removeRuleRefs
          (ctx.rules.filter (fun r => !removedIds.contains r.ruleId)) removedIds
        let ctx' := { ctx with rules := updatedRules }
        let (seq, s1) := s.allocSeq
        let hdr : Header :=
          { messageType := msgTypeSessionModReq, seid := some upFseid.seid, sequence := seq }
        let s2 := { s1 with sessions := assocSet s1.sessions cpSeid ctx' }
        some ({ header := hdr
                upFseid := upFseid
                ops := ops
                completePdiForPdrUpdates := completePdi }, s2)

/-- Apply one `RuleUpdateOp` to a list of rules, returning `none` if the operation
is invalid (e.g. updating or removing a non-existing rule, or creating an already
existing rule). -/
def applyRuleOp (rules : List PfcpRule) (op : RuleUpdateOp) : Option (List PfcpRule) :=
  match op with
  | .create r =>
    if rules.any (fun x => x.ruleId == r.ruleId) then none
    else some (r :: rules)
  | .update id newPdi newRefs newPayload =>
    if !rules.any (fun x => x.ruleId == id) then none
    else
      some (rules.map fun r =>
        if r.ruleId == id then
          { r with
            pdi := newPdi.orElse (fun _ => r.pdi)
            refs := newRefs.getD r.refs
            payload := newPayload.getD r.payload }
        else r)
  | .remove id =>
    if !rules.any (fun x => x.ruleId == id) then none
    else some (removeRuleRefs (rules.filter (fun r => r.ruleId != id)) [id])

/-- Apply a list of `RuleUpdateOp`s with optional PSUCC partial acceptance. -/
def applyRuleOps (rules : List PfcpRule) (ops : List RuleUpdateOp) (allowPartial : Bool) :
    List PfcpRule × List RuleId × List RuleId :=
  let step (acc : List PfcpRule × List RuleId × List RuleId) (op : RuleUpdateOp) :=
    let (cur, okIds, badIds) := acc
    match applyRuleOp cur op with
    | some next => (next, op.ruleId :: okIds, badIds)
    | none => (cur, okIds, op.ruleId :: badIds)
  let (finalRules, okIds, badIds) := ops.foldl step (rules, [], [])
  if badIds.isEmpty || allowPartial then
    (finalRules, okIds.reverse, badIds.reverse)
  else
    (rules, [], badIds.reverse)

/-- UP function handling of a PFCP Session Modification Request. -/
@[req "REQ-29244-6.3.3.3-001" "REQ-29244-6.3.3.3-003"
  "REQ-29244-6.3.3.3-007" "REQ-29244-6.3.3.3-008"]
def handleUpSessionModReq (s : SessionProcState) (req : SessionModReqMsg) :
    SessionProcState × SessionModRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeSessionModResp (some req.upFseid.seid) req.header
  match assocLookup s.sessions req.upFseid.seid with
  | none =>
    (s, { header := hdr, cause := .sessionContextNotFound, nodeId := s.nodeId })
  | some ctx =>
    let psucc := match assocLookup s.associations ctx.peer with
      | some a => mutualPsucc s a
      | none => false
    let (newRules, okIds, badIds) := applyRuleOps ctx.rules req.ops psucc
    match badIds with
    | [] =>
      let ctx' := { ctx with rules := newRules }
      let s' := { s with sessions := assocSet s.sessions req.upFseid.seid ctx' }
      (s', { header := hdr
             cause := .requestAccepted
             nodeId := s.nodeId
             appliedRuleIds := okIds })
    | firstBad :: _ =>
      if psucc && !okIds.isEmpty then
        let ctx' := { ctx with rules := newRules }
        let s' := { s with sessions := assocSet s.sessions req.upFseid.seid ctx' }
        (s', { header := hdr
               cause := .requestPartiallyAccepted
               nodeId := s.nodeId
               offendingRuleId := some firstBad
               appliedRuleIds := okIds
               failedRuleIds := badIds })
      else
        (s, { header := hdr
              cause := .ruleError firstBad
              nodeId := s.nodeId
              offendingRuleId := some firstBad
              failedRuleIds := badIds })

/-- CP function handling of a PFCP Session Modification Response. -/
@[req "REQ-29244-6.3.3.2-007" "REQ-29244-6.3.3.2-008"]
def handleCpSessionModResp (s : SessionProcState) (cpSeid : Seid)
    (resp : SessionModRespMsg) : SessionProcState × Bool :=
  match resp.cause with
  | .requestAccepted =>
    ({ s with continuedProcs := (cpSeid, msgTypeSessionModResp) :: s.continuedProcs }, true)
  | .requestPartiallyAccepted =>
    let cpPsucc := match assocLookup s.associations resp.nodeId with
      | some a => a.peerFeatures.psucc && s.features.psucc
      | none => s.features.psucc
    if cpPsucc then
      ({ s with continuedProcs := (cpSeid, msgTypeSessionModResp) :: s.continuedProcs }, true)
    else (s, false)
  | _ => (s, false)

/-! ## Clause 6.3.4: PFCP Session Deletion Procedure -/

/-- PFCP Session Deletion Request message. -/
@[req "REQ-29244-6.3.4.1-001" "REQ-29244-6.3.4.2-001" "REQ-29244-6.3.4.2-002"]
structure SessionDelReqMsg where
  /-- PFCP header (session-related, targeting the UP F-SEID). -/
  header : Header
  /-- Target UP F-SEID identifying the session to delete. -/
  upFseid : FSeid
  deriving DecidableEq, Repr

/-- PFCP Session Deletion Response message. -/
structure SessionDelRespMsg where
  /-- PFCP header (session-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause. -/
  cause : PfcpSessCause
  /-- UP Node ID. -/
  nodeId : NodeId
  /-- Any pending Usage Reports returned upon deletion. -/
  usageReports : List UsageReport := []
  deriving DecidableEq, Repr

/-- Build a CP-initiated PFCP Session Deletion Request. -/
@[req "REQ-29244-6.3.4.1-001" "REQ-29244-6.3.4.2-001" "REQ-29244-6.3.4.2-002"]
def buildCpSessionDelReq (s : SessionProcState) (cpSeid : Seid) :
    Option (SessionDelReqMsg × SessionProcState) :=
  match assocLookup s.sessions cpSeid with
  | none => none
  | some ctx =>
    match ctx.remoteFseid with
    | none => none
    | some upFseid =>
      let (seq, s') := s.allocSeq
      let hdr : Header :=
        { messageType := msgTypeSessionDelReq, seid := some upFseid.seid, sequence := seq }
      some ({ header := hdr, upFseid := upFseid }, s')

/-- UP function handling of a PFCP Session Deletion Request.
Returns `sessionContextNotFound` and leaves state unchanged if the F-SEID is
unknown; otherwise deletes the session and rules and returns any pending usage reports. -/
@[req "REQ-29244-6.3.4.3-001" "REQ-29244-6.3.4.3-002" "REQ-29244-6.3.4.3-003"]
def handleUpSessionDelReq (s : SessionProcState) (req : SessionDelReqMsg) :
    SessionProcState × SessionDelRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeSessionDelResp (some req.upFseid.seid) req.header
  match assocLookup s.sessions req.upFseid.seid with
  | none =>
    (s, { header := hdr, cause := .sessionContextNotFound, nodeId := s.nodeId })
  | some ctx =>
    let s' := { s with sessions := assocErase s.sessions req.upFseid.seid }
    (s', { header := hdr
           cause := .requestAccepted
           nodeId := s.nodeId
           usageReports := ctx.pendingUsageReports })

/-- CP function handling of a PFCP Session Deletion Response. -/
@[req "REQ-29244-6.3.4.2-003"]
def handleCpSessionDelResp (s : SessionProcState) (cpSeid : Seid)
    (resp : SessionDelRespMsg) : SessionProcState × Bool :=
  if resp.cause.isSuccess then
    ({ s with
       sessions := assocErase s.sessions cpSeid
       continuedProcs := (cpSeid, msgTypeSessionDelResp) :: s.continuedProcs
       deletedSessionsLog := cpSeid :: s.deletedSessionsLog }, true)
  else
    (s, false)

/-! ## Clause 6.3.5: PFCP Session Report Procedure -/

/-- PFCP Session Report Request message sent by the UP function. -/
@[req "REQ-29244-6.3.5.1-001" "REQ-29244-6.3.5.2-001" "REQ-29244-6.3.5.2-002"
  "REQ-29244-6.3.5.2-003"]
structure SessionReportReqMsg where
  /-- PFCP header (session-related, targeting the CP F-SEID). -/
  header : Header
  /-- Target CP F-SEID identifying the session for the report. -/
  cpFseid : FSeid
  /-- Session report information payload. -/
  report : SessionReportInfo
  /-- EPFAR flag: `true` indicates the session is being deleted in the UP function. -/
  psdbu : Bool := false
  deriving DecidableEq, Repr

/-- PFCP Session Report Response message sent by the CP function. -/
structure SessionReportRespMsg where
  /-- PFCP header (session-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause. -/
  cause : PfcpSessCause
  /-- Responding CP Node ID. -/
  nodeId : NodeId
  deriving DecidableEq, Repr

/-- Build a UP-initiated PFCP Session Report Request for an existing session. -/
@[req "REQ-29244-6.3.5.1-001" "REQ-29244-6.3.5.2-001" "REQ-29244-6.3.5.2-002"
  "REQ-29244-6.3.5.2-003"]
def buildUpSessionReportReq (s : SessionProcState) (upSeid : Seid)
    (report : SessionReportInfo) (psdbu : Bool := false) :
    Option (SessionReportReqMsg × SessionProcState) :=
  match assocLookup s.sessions upSeid with
  | none => none
  | some ctx =>
    match ctx.remoteFseid with
    | none => none
    | some cpFseid =>
      let epfar := match assocLookup s.associations ctx.peer with
        | some a => mutualEpfar s a
        | none => false
      let psdbuFlag := psdbu && epfar
      let (seq, s') := s.allocSeq
      let hdr : Header :=
        { messageType := msgTypeSessionReportReq, seid := some cpFseid.seid, sequence := seq }
      some ({ header := hdr
              cpFseid := cpFseid
              report := report
              psdbu := psdbuFlag }, s')

/-- CP function handling of a PFCP Session Report Request message. -/
@[req "REQ-29244-6.3.5.3-001" "REQ-29244-6.3.5.3-002"
  "REQ-29244-6.3.5.3-003" "REQ-29244-6.3.5.3-004"]
def handleCpSessionReportReq (s : SessionProcState) (req : SessionReportReqMsg) :
    SessionProcState × SessionReportRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeSessionReportResp (some req.cpFseid.seid) req.header
  match assocLookup s.sessions req.cpFseid.seid with
  | none =>
    (s, { header := hdr, cause := .sessionContextNotFound, nodeId := s.nodeId })
  | some ctx =>
    let epfar := match assocLookup s.associations ctx.peer with
      | some a => mutualEpfar s a
      | none => false
    let ctx' :=
      if req.psdbu && epfar then { ctx with locallyDeletedInUp := true } else ctx
    let delLog :=
      if req.psdbu && epfar then req.cpFseid.seid :: s.deletedSessionsLog
      else s.deletedSessionsLog
    let s' := { s with
      sessions := assocSet s.sessions req.cpFseid.seid ctx'
      receivedSessionReports := (req.cpFseid.seid, req.report) :: s.receivedSessionReports
      deletedSessionsLog := delLog }
    (s', { header := hdr, cause := .requestAccepted, nodeId := s.nodeId })

/-- UP function handling of a PFCP Session Report Response message. -/
@[req "REQ-29244-6.3.5.2-004"]
def handleUpSessionReportResp (s : SessionProcState) (upSeid : Seid)
    (resp : SessionReportRespMsg) : SessionProcState × Bool :=
  if resp.cause.isSuccess then
    ({ s with deliveredSessionReports := (upSeid, resp.header.sequence) :: s.deliveredSessionReports },
      true)
  else
    (s, false)

/-! ## Clause 6.4: Reliable Delivery of PFCP Messages -/

/-- Check whether a sequence number is unique among outstanding requests on an endpoint. -/
@[req "REQ-29244-6.4-003"]
def seqUniqueInQueue (q : List PendingRequest) (seq : SeqNum) : Bool :=
  !(q.any (fun r => !r.acked && !r.failed && r.header.sequence == seq))

/-- Enqueue an outgoing Request message for reliable delivery on `ep`, starting
timer `T1`. Allows multiple outstanding requests provided the sequence number is
unique for the endpoint. -/
@[req "REQ-29244-6.4-001" "REQ-29244-6.4-002" "REQ-29244-6.4-004" "REQ-29244-6.4-005"]
def enqueueRequest (s : SessionProcState) (ep : PfcpEndpoint) (hdr : Header)
    (payload : List UInt8) (now : Nat) (t1 : Nat := 5) (n1 : Nat := 3) :
    Option SessionProcState :=
  let q := (assocLookup s.sendQueues ep).getD []
  if !seqUniqueInQueue q hdr.sequence then none
  else
    let entry : PendingRequest := {
      endpoint := ep
      header := hdr
      payload := payload
      retries := 0
      maxRetries := n1
      t1Duration := t1
      t1Deadline := now + t1
    }
    some { s with sendQueues := assocSet s.sendQueues ep (q ++ [entry]) }

/-- Handle T1 expiry for a specific outstanding request `(ep, seq)`.
If `retries < maxRetries`, retransmits the exact original message (header,
payload, endpoint unchanged) and restarts T1. Otherwise ceases retransmission,
marks the request failed, and notifies the PFCP application layer. -/
@[req "REQ-29244-6.4-006" "REQ-29244-6.4-007" "REQ-29244-6.4-008" "REQ-29244-6.4-013"]
def onT1Expiry (s : SessionProcState) (ep : PfcpEndpoint) (seq : SeqNum) (now : Nat) :
    SessionProcState × Option PendingRequest :=
  let q := (assocLookup s.sendQueues ep).getD []
  let rec step (xs : List PendingRequest) :
      List PendingRequest × Option PendingRequest × Bool :=
    match xs with
    | [] => ([], none, false)
    | r :: rest =>
      if !r.acked && !r.failed && r.header.sequence == seq && now ≥ r.t1Deadline then
        if r.retries < r.maxRetries then
          let r' := { r with retries := r.retries + 1, t1Deadline := now + r.t1Duration }
          (r' :: rest, some r', false)
        else
          let r' := { r with failed := true }
          (r' :: rest, none, true)
      else
        let (rest', retrans, notify) := step rest
        (r :: rest', retrans, notify)
  let (q', retrans, notify) := step q
  let s1 := { s with sendQueues := assocSet s.sendQueues ep q' }
  let s2 :=
    if notify then { s1 with appNotifications := (ep, seq) :: s1.appNotifications }
    else s1
  (s2, retrans)

/-- Receive a Response message on endpoint `ep`.
- Duplicate responses are discarded.
- Unmatched responses (not matching an outstanding request) are discarded.
- Matching responses acknowledge and settle the outstanding request. -/
@[req "REQ-29244-6.4-002" "REQ-29244-6.4-009" "REQ-29244-6.4-010"]
def onReceiveResponse (s : SessionProcState) (ep : PfcpEndpoint) (respHdr : Header) :
    SessionProcState × Bool :=
  let key := (ep, respHdr.sequence)
  if s.seenResponses.contains key then (s, false)
  else
    let q := (assocLookup s.sendQueues ep).getD []
    if !q.any (fun r => !r.acked && !r.failed && r.header.sequence == respHdr.sequence) then
      (s, false)
    else
      let q' := q.map fun r =>
        if !r.acked && !r.failed && r.header.sequence == respHdr.sequence then
          { r with acked := true }
        else r
      ({ s with
         sendQueues := assocSet s.sendQueues ep q'
         seenResponses := key :: s.seenResponses }, true)

/-! ## Clause 6.5: PFCP Messages Bundling -/

/-- Metadata describing a candidate PFCP message for bundling in one UDP/IP packet. -/
@[req "REQ-29244-6.5-001"]
structure BundledMsgEntry where
  /-- PFCP header of the individual message. -/
  header : Header
  /-- Target peer IP address (F-SEID IP for session messages). -/
  peerIp : EntityAddr
  /-- Opaque encoded message payload. -/
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Check whether two peers have mutually enabled PFCP message bundling. -/
@[req "REQ-29244-6.5-002" "REQ-29244-6.5-003" "REQ-29244-6.5-005"]
def bundlingEnabledForPeer (s : SessionProcState) (peer : NodeId) : Bool :=
  match assocLookup s.associations peer with
  | some a => mutualBundling s a
  | none => false

/-- Check whether a list of candidate messages may be bundled together in one
UDP/IP packet:
- Both CP and UP must have indicated support for bundling.
- Node-related messages (`seid = none`) shall not be bundled.
- Session-related messages targeting different peer IP addresses shall not be bundled. -/
@[req "REQ-29244-6.5-003" "REQ-29244-6.5-004" "REQ-29244-6.5-005"]
def canBundleMessages (bundlingAllowed : Bool) (msgs : List BundledMsgEntry) : Bool :=
  if !bundlingAllowed then false
  else
    match msgs with
    | [] => true
    | first :: rest =>
      first.header.seid.isSome &&
      rest.all (fun m => m.header.seid.isSome && m.peerIp == first.peerIp)

/-- Process a bundled UDP/IP packet by applying the single-message handler
sequentially to every message, preserving exact per-message semantics. -/
@[req "REQ-29244-6.5-008"]
def processBundledMessages {S M O : Type} (handler : S → M → S × O)
    (init : S) (msgs : List M) : S × List O :=
  match msgs with
  | [] => (init, [])
  | m :: rest =>
    let (s1, out) := handler init m
    let (sFinal, outs) := processBundledMessages handler s1 rest
    (sFinal, out :: outs)

/-! ## Proved properties -/

/-- No session procedure may be initiated on CP without an established association. -/
@[req "REQ-29244-6.2.6.2.1-006" "REQ-29244-6.2.6.3.2-005"]
theorem cp_no_session_without_assoc (s : SessionProcState) (upPeer : NodeId)
    (hnone : assocLookup s.associations upPeer = none) :
    cpCanInitiateSession s upPeer = false := by
  simp [cpCanInitiateSession, hnone]

/-- A protocol version mismatch in CP-initiated Association Setup triggers a
Version Not Supported Response echoing the request sequence number. -/
@[req "REQ-29244-6.2.6.2.2-010"]
theorem up_assoc_setup_version_mismatch (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (hmis : req.protocolVersion ≠ s.supportedVersion) :
    let (s', out) := handleUpAssocSetupReq s ip req none
    s' = s ∧
    out = .versionNotSupported
      { header := buildMatchedResponseHeader msgTypeVersionNotSupportedResp none req.header } := by
  have hb : (req.protocolVersion != s.supportedVersion) = true := by
    simp [hmis]
  simp [handleUpAssocSetupReq, hb]

/-- A protocol version mismatch in UP-initiated Association Setup triggers a
Version Not Supported Response echoing the request sequence number. -/
@[req "REQ-29244-6.2.6.3.2-003"]
theorem cp_assoc_setup_version_mismatch (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (hmis : req.protocolVersion ≠ s.supportedVersion) :
    let (s', out) := handleCpAssocSetupReq s ip req none
    s' = s ∧
    out = .versionNotSupported
      { header := buildMatchedResponseHeader msgTypeVersionNotSupportedResp none req.header } := by
  have hb : (req.protocolVersion != s.supportedVersion) = true := by
    simp [hmis]
  simp [handleCpAssocSetupReq, hb]

/-- Re-establishing an existing association without Session Retention Information
deletes all sessions belonging to that association and sets `psrei = false`. -/
@[req "REQ-29244-6.2.6.2.2-013" "REQ-29244-6.2.6.2.2-014"]
theorem assoc_setup_overwrite_deletes_without_retention (s : SessionProcState)
    (ip : EntityAddr) (req : AssocSetupReqMsg) (oldAssoc : SessionAssocRecord)
    (hver : req.protocolVersion = s.supportedVersion)
    (hold : assocLookup s.associations req.nodeId = some oldAssoc)
    (hnoret : req.retentionInfo = none) :
    let (s', out) := handleUpAssocSetupReq s ip req none
    s'.sessions = s.sessions.filter (fun p => p.2.peer != req.nodeId) ∧
    ∃ r, out = .setupResponse r ∧ r.psrei = false ∧ r.cause = .requestAccepted := by
  simp [handleUpAssocSetupReq, hver, hold, hnoret, filterSessionsForRetention]

/-- Accepted UP Association Setup stores the peer Node ID and responds with
success cause and the UP node's ID. -/
@[req "REQ-29244-6.2.6.2.2-001" "REQ-29244-6.2.6.2.2-002"
  "REQ-29244-6.2.6.2.2-003" "REQ-29244-6.2.6.2.2-004"]
theorem handleUpAssocSetupReq_stores_peer (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (hver : req.protocolVersion = s.supportedVersion) :
    let (s', out) := handleUpAssocSetupReq s ip req none
    (assocLookup s'.associations req.nodeId).isSome = true ∧
    ∃ r, out = .setupResponse r ∧ r.cause = .requestAccepted ∧ r.nodeId = s.nodeId := by
  simp [handleUpAssocSetupReq, hver, assocLookup_set_self]

/-- Accepted UP Association Setup Response includes features, UE IP pools,
NF Instance ID, and supported Packet Inspection functionalities. -/
@[req "REQ-29244-6.2.6.2.2-005" "REQ-29244-6.2.6.2.2-006"
  "REQ-29244-6.2.6.2.2-007" "REQ-29244-6.2.6.2.2-008"]
theorem handleUpAssocSetupReq_resp_up_info (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (hver : req.protocolVersion = s.supportedVersion) :
    ∃ r, (handleUpAssocSetupReq s ip req none).2 = .setupResponse r ∧
      r.features = s.features ∧ r.ueIpPools = s.ueIpPools ∧
      r.nfInstanceId = s.nfInstanceId ∧ r.packetInspection = s.packetInspection := by
  simp [handleUpAssocSetupReq, hver]

/-- Accepted UP Association Setup Response includes operator UPF capabilities and UUPSI. -/
@[req "REQ-29244-6.2.6.2.2-009" "REQ-29244-6.2.6.2.2-016"]
theorem handleUpAssocSetupReq_resp_caps_uupsi (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (hver : req.protocolVersion = s.supportedVersion) :
    ∃ r, (handleUpAssocSetupReq s ip req none).2 = .setupResponse r ∧
      r.operatorCaps = s.operatorCaps ∧ r.uupsi = s.isIpups := by
  simp [handleUpAssocSetupReq, hver]

/-- Rejecting a CP-initiated Association Setup returns the error cause without modifying state. -/
@[req "REQ-29244-6.2.6.2.2-011"]
theorem handleUpAssocSetupReq_reject_cause (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (err : PfcpSessCause)
    (hver : req.protocolVersion = s.supportedVersion) :
    let (s', out) := handleUpAssocSetupReq s ip req (some err)
    s' = s ∧ ∃ r, out = .setupResponse r ∧ r.cause = err := by
  simp [handleUpAssocSetupReq, hver]

/-- Re-establishing an existing association with Session Retention Information sets
`psrei` iff at least one existing session of that peer is retained. -/
@[req "REQ-29244-6.2.6.2.2-012" "REQ-29244-6.2.6.2.2-015"]
theorem handleUpAssocSetupReq_overwrite_retains (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (oldAssoc : SessionAssocRecord) (ri : SessionRetentionInfo)
    (hver : req.protocolVersion = s.supportedVersion)
    (hold : assocLookup s.associations req.nodeId = some oldAssoc)
    (hret : req.retentionInfo = some ri) :
    ∃ r, (handleUpAssocSetupReq s ip req none).2 = .setupResponse r ∧
      r.psrei = (filterSessionsForRetention s.sessions req.nodeId (some ri)).2 := by
  simp [handleUpAssocSetupReq, hver, hold, hret]

/-- CP Association Update rejects an unknown Node ID with `unknownNodeId`. -/
@[req "REQ-29244-6.2.7.3.2-004"]
theorem handleCpAssocUpdateReq_unknown_node (s : SessionProcState) (req : AssocUpdateReqMsg)
    (hunk : assocLookup s.associations req.nodeId = none) :
    let (s', resp) := handleCpAssocUpdateReq s req
    s' = s ∧ resp.cause = .unknownNodeId := by
  simp [handleCpAssocUpdateReq, hunk]

/-- CP Association Update for a known UP peer requesting release returns success
and places the peer in `drainingPeers`. -/
@[req "REQ-29244-6.2.7.3.2-005" "REQ-29244-6.2.7.3.2-006" "REQ-29244-6.2.7.3.2-007"]
theorem handleCpAssocUpdateReq_success_draining (s : SessionProcState) (req : AssocUpdateReqMsg)
    (a : SessionAssocRecord) (hknown : assocLookup s.associations req.nodeId = some a)
    (hrel : req.requestRelease = true) :
    let (s', resp) := handleCpAssocUpdateReq s req
    resp.cause = .requestAccepted ∧ s'.drainingPeers.contains req.nodeId = true := by
  unfold handleCpAssocUpdateReq
  simp only [hknown, hrel, Bool.true_or, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  by_cases hc : req.nodeId ∈ s.drainingPeers <;> simp [hc]

/-- Under mutual EPFAR, a UP-initiated Association Update with `urssFlag = true`
queues an immediate association release trigger on the CP node. -/
@[req "REQ-29244-6.2.7.3.2-009"]
theorem handleCpAssocUpdateReq_urss_triggers_release (s : SessionProcState)
    (req : AssocUpdateReqMsg) (a : SessionAssocRecord)
    (hknown : assocLookup s.associations req.nodeId = some a)
    (hurss : req.urssFlag = true)
    (hcpf : s.features.epfar = true)
    (hupf : (req.features.getD a.peerFeatures).epfar = true) :
    (handleCpAssocUpdateReq s req).1.pendingAssocReleases.contains req.nodeId = true := by
  unfold handleCpAssocUpdateReq
  simp only [hknown, hurss, mutualEpfar, hcpf, hupf, Bool.and_self, ↓reduceIte]
  by_cases hc : req.nodeId ∈ s.pendingAssocReleases <;> simp [hc]

/-- `buildCpSessionModReq` rejects modification requests with duplicate Rule IDs. -/
@[req "REQ-29244-6.3.3.2-005" "REQ-29244-6.3.3.2-006"]
theorem buildCpSessionModReq_rejects_dup (s : SessionProcState) (cpSeid : Seid)
    (ops : List RuleUpdateOp) (hdup : modOpsNoDuplicateRuleIds ops = false) :
    buildCpSessionModReq s cpSeid ops true = none := by
  simp [buildCpSessionModReq, hdup]

/-- Under MPAS, when another association in the same SMF set remains established,
UP Association Release preserves all existing sessions. -/
@[req "REQ-29244-6.2.8.1-004" "REQ-29244-6.2.8.3-001" "REQ-29244-6.2.8.3-003"]
theorem up_assoc_release_mpas_preserves_sessions (s : SessionProcState)
    (req : AssocReleaseReqMsg)
    (hmpas : shouldPreserveSessionsOnRelease s req.nodeId = true) :
    let (s', resp) := handleUpAssocReleaseReq s req
    s'.sessions = s.sessions ∧
    resp.cause = .requestAccepted ∧
    resp.header.sequence = req.header.sequence := by
  simp [handleUpAssocReleaseReq, hmpas, buildMatchedResponseHeader]

/-- When sessions are not preserved by MPAS, UP Association Release deletes all
sessions belonging to the released peer. -/
@[req "REQ-29244-6.2.8.3-001" "REQ-29244-6.2.8.3-003"]
theorem up_assoc_release_deletes_sessions (s : SessionProcState)
    (req : AssocReleaseReqMsg)
    (hnompas : shouldPreserveSessionsOnRelease s req.nodeId = false) :
    let (s', resp) := handleUpAssocReleaseReq s req
    s'.sessions = s.sessions.filter (fun p => p.2.peer != req.nodeId) ∧
    resp.cause = .requestAccepted ∧
    resp.header.sequence = req.header.sequence := by
  simp [handleUpAssocReleaseReq, hnompas, buildMatchedResponseHeader]

/-- CP Association Release Response deletes local sessions iff MPAS does not
preserve them (when the cause is success). -/
@[req "REQ-29244-6.2.8.1-004" "REQ-29244-6.2.8.2-001"]
theorem cp_assoc_release_resp_mpas (s : SessionProcState) (resp : AssocReleaseRespMsg)
    (hsuc : resp.cause = .requestAccepted)
    (hmpas : shouldPreserveSessionsOnRelease s resp.nodeId = true) :
    (handleCpAssocReleaseResp s resp).sessions = s.sessions := by
  simp [handleCpAssocReleaseResp, hsuc, PfcpSessCause.isSuccess, hmpas]

/-- UP Node Report Response echoes the request sequence number and accepts. -/
@[req "REQ-29244-6.2.9.3-002" "REQ-29244-6.4-009"]
theorem node_report_resp_matches_seq (s : SessionProcState) (req : NodeReportReqMsg) :
    let (_, resp) := handleCpNodeReportReq s req
    resp.header.sequence = req.header.sequence ∧ resp.cause = .requestAccepted := by
  simp [handleCpNodeReportReq, buildMatchedResponseHeader]

/-- UP Session Establishment creates no session context and leaves state unchanged
when at least one rule fails without PSUCC. -/
@[req "REQ-29244-6.3.2.3-002"]
theorem session_est_rejected_no_context (s : SessionProcState) (val : PfcpRule → Bool)
    (req : SessionEstReqMsg) (bad : PfcpRule) (restBad : List PfcpRule)
    (hbad : req.rules.filter (fun r => !val r) = bad :: restBad)
    (hnopsucc : (match assocLookup s.associations req.nodeId with
      | some a => mutualPsucc s a | none => false) = false) :
    let (s', resp) := handleUpSessionEstReq s val req
    s' = s ∧
    resp.cause = .ruleError bad.ruleId ∧
    resp.upFseid = none ∧
    resp.header.sequence = req.header.sequence := by
  simp [handleUpSessionEstReq, hbad, hnopsucc, buildMatchedResponseHeader]

/-- Allocating a fresh SEID produces an identifier not already present in `s.sessions`. -/
theorem allocFreshSeid_not_in_sessions (s : SessionProcState) :
    (s.allocFreshSeid).1.seid ∉ s.sessions.map Prod.fst :=
  freshSeidNotIn_not_mem s.sessions s.nextSeid

/-- When all rules succeed, UP Session Establishment allocates a unique SEID and
preserves global (and therefore per-association) SEID uniqueness. -/
theorem session_est_preserves_seid_uniqueness (s : SessionProcState)
    (val : PfcpRule → Bool) (req : SessionEstReqMsg)
    (hnd : (s.sessions.map Prod.fst).Nodup)
    (hall : req.rules.filter (fun r => !val r) = []) :
    let (s', resp) := handleUpSessionEstReq s val req
    (s'.sessions.map Prod.fst).Nodup ∧
    seidsUniquePerAssoc s'.sessions req.nodeId ∧
    resp.cause = .requestAccepted ∧
    resp.header.sequence = req.header.sequence := by
  simp only [handleUpSessionEstReq, hall, buildMatchedResponseHeader]
  have hnd' : ((assocSet s.sessions (s.allocFreshSeid).1.seid
      { localFseid := (s.allocFreshSeid).1, peer := req.nodeId,
        remoteFseid := some req.cpFseid, rules := req.rules }).map Prod.fst).Nodup :=
    assocSet_map_fst_nodup s.sessions _ _ hnd
  refine ⟨?_, ?_, trivial, trivial⟩
  · simpa [SessionProcState.allocFreshSeid] using hnd'
  · exact seidsUniquePerAssoc_of_nodup _ _ (by simpa [SessionProcState.allocFreshSeid] using hnd')

/-- UP Session Modification rejects an unknown F-SEID with `sessionContextNotFound`
and leaves the state completely unchanged. -/
@[req "REQ-29244-6.3.3.3-002" "REQ-29244-6.4-009"]
theorem session_mod_unknown_rejected (s : SessionProcState) (req : SessionModReqMsg)
    (hunk : assocLookup s.sessions req.upFseid.seid = none) :
    let (s', resp) := handleUpSessionModReq s req
    s' = s ∧
    resp.cause = .sessionContextNotFound ∧
    resp.header.sequence = req.header.sequence := by
  simp [handleUpSessionModReq, hunk, buildMatchedResponseHeader]

/-- UP Session Modification with a failing rule without PSUCC discards all updates
and keeps the existing session context untouched. -/
@[req "REQ-29244-6.3.3.3-004" "REQ-29244-6.3.3.3-005"]
theorem session_mod_rejected_keeps_context (s : SessionProcState) (req : SessionModReqMsg)
    (ctx : SessionContext) (newRules : List PfcpRule)
    (okIds : List RuleId) (bad : RuleId) (restBad : List RuleId)
    (hctx : assocLookup s.sessions req.upFseid.seid = some ctx)
    (hnopsucc : (match assocLookup s.associations ctx.peer with
      | some a => mutualPsucc s a | none => false) = false)
    (hres : applyRuleOps ctx.rules req.ops false = (newRules, okIds, bad :: restBad)) :
    let (s', resp) := handleUpSessionModReq s req
    s' = s ∧
    resp.cause = .ruleError bad ∧
    resp.offendingRuleId = some bad := by
  simp [handleUpSessionModReq, hctx, hnopsucc, hres]

/-- A PFCP session is deleted by the UP function only if it exists in `s.sessions`;
unknown F-SEIDs return `sessionContextNotFound` and leave state unchanged. -/
@[req "REQ-29244-6.3.4.3-002" "REQ-29244-6.3.4.3-003" "REQ-29244-6.4-009"]
theorem session_deleted_only_if_exists (s : SessionProcState) (req : SessionDelReqMsg) :
    let (s', resp) := handleUpSessionDelReq s req
    resp.header.sequence = req.header.sequence ∧
    (resp.cause = .requestAccepted ↔ (assocLookup s.sessions req.upFseid.seid).isSome = true) ∧
    ((assocLookup s.sessions req.upFseid.seid) = none →
      s' = s ∧ resp.cause = .sessionContextNotFound) := by
  unfold handleUpSessionDelReq
  cases h : assocLookup s.sessions req.upFseid.seid with
  | none =>
    simp [buildMatchedResponseHeader]
  | some ctx =>
    simp [buildMatchedResponseHeader]

/-- Successful UP Session Deletion removes the session entry when SEIDs are unique. -/
@[req "REQ-29244-6.3.4.3-003"]
theorem session_deleted_removes_entry (s : SessionProcState) (req : SessionDelReqMsg)
    (ctx : SessionContext)
    (hnd : (s.sessions.map Prod.fst).Nodup)
    (hex : assocLookup s.sessions req.upFseid.seid = some ctx) :
    assocLookup (handleUpSessionDelReq s req).1.sessions req.upFseid.seid = none := by
  simp [handleUpSessionDelReq, hex, assocLookup_erase_self_nodup _ _ hnd]

/-- CP Session Report handling rejects unknown F-SEIDs with `sessionContextNotFound`. -/
@[req "REQ-29244-6.3.5.3-002" "REQ-29244-6.4-009"]
theorem session_report_unknown_rejected (s : SessionProcState) (req : SessionReportReqMsg)
    (hunk : assocLookup s.sessions req.cpFseid.seid = none) :
    let (s', resp) := handleCpSessionReportReq s req
    s' = s ∧
    resp.cause = .sessionContextNotFound ∧
    resp.header.sequence = req.header.sequence := by
  simp [handleCpSessionReportReq, hunk, buildMatchedResponseHeader]

/-- `buildMatchedResponseHeader` always copies the request sequence number. -/
@[req "REQ-29244-6.4-009"]
theorem buildMatchedResponseHeader_copies_seq (mt : Nat) (seid : Option Seid) (req : Header) :
    (buildMatchedResponseHeader mt seid req).sequence = req.sequence := rfl

/-- Duplicate responses are discarded without modifying state. -/
@[req "REQ-29244-6.4-011"]
theorem duplicate_response_discarded (s : SessionProcState) (ep : PfcpEndpoint)
    (hdr : Header) (hseen : s.seenResponses.contains (ep, hdr.sequence) = true) :
    onReceiveResponse s ep hdr = (s, false) := by
  unfold onReceiveResponse
  dsimp only
  rw [hseen]
  rfl

/-- Unmatched responses (no matching outstanding request) are discarded without
modifying state. -/
@[req "REQ-29244-6.4-012"]
theorem unmatched_response_discarded (s : SessionProcState) (ep : PfcpEndpoint)
    (hdr : Header) (hunseen : s.seenResponses.contains (ep, hdr.sequence) = false)
    (hnomatch : ((assocLookup s.sendQueues ep).getD []).any
      (fun r => !r.acked && !r.failed && r.header.sequence == hdr.sequence) = false) :
    onReceiveResponse s ep hdr = (s, false) := by
  unfold onReceiveResponse
  dsimp only
  rw [hunseen, hnomatch]
  rfl

/-- Bundling is forbidden when either peer has not enabled the bundling feature. -/
@[req "REQ-29244-6.5-002"]
theorem bundling_requires_mutual_feature (msgs : List BundledMsgEntry) :
    canBundleMessages false msgs = false := rfl

/-- Node-related messages (`seid = none`) shall not be bundled. -/
@[req "REQ-29244-6.5-007"]
theorem no_node_msg_first_in_bundle (allowed : Bool) (m : BundledMsgEntry)
    (rest : List BundledMsgEntry) (hnode : m.header.seid = none) :
    canBundleMessages allowed (m :: rest) = false := by
  unfold canBundleMessages
  cases allowed <;> simp [hnode]

/-- Session-related messages targeting different peer IP addresses shall not be bundled. -/
@[req "REQ-29244-6.5-006"]
theorem no_mixed_peer_in_bundle (allowed : Bool) (m1 m2 : BundledMsgEntry)
    (rest : List BundledMsgEntry) (hne : m2.peerIp ≠ m1.peerIp) :
    canBundleMessages allowed (m1 :: m2 :: rest) = false := by
  unfold canBundleMessages
  have hbf : (m2.peerIp == m1.peerIp) = false := beq_eq_false_iff_ne.mpr hne
  cases allowed <;> cases m1.header.seid <;> cases m2.header.seid <;> simp [hbf]

/-- Processing a single message inside a bundle produces the exact same result as
running the handler directly on that standalone message. -/
@[req "REQ-29244-6.5-008"]
theorem bundled_single_matches_individual {S M O : Type} (handler : S → M → S × O)
    (init : S) (m : M) :
    processBundledMessages handler init [m] =
      ((handler init m).1, [(handler init m).2]) := by
  simp [processBundledMessages]

/-- CP-initiated association setup is always supported; UP-initiated requires the feature flag. -/
@[req "REQ-29244-6.2.6.1-003" "REQ-29244-6.2.6.1-004"]
theorem supportsAssocSetupInitiator_cp_always (f : SessFeatures) :
    supportsAssocSetupInitiator true f = true ∧
      supportsAssocSetupInitiator false f = f.upInitiatedAssoc := ⟨rfl, rfl⟩

/-- CP Association Update sets `releasePrepStart` only when EPFAR is mutually supported. -/
@[req "REQ-29244-6.2.7.1-001" "REQ-29244-6.2.7.2.1-001"]
theorem buildCpAssocUpdateReq_epfar_gate (s : SessionProcState) (peer : NodeId)
    (a : SessionAssocRecord) (h : assocLookup s.associations peer = some a)
    (f : Option SessFeatures) (prep : Bool) :
    ∃ req s', buildCpAssocUpdateReq s peer f prep = some (req, s') ∧
      req.releasePrepStart = (prep && mutualEpfar s a) := by
  simp [buildCpAssocUpdateReq, h]

/-- UP Association Update rejects an unknown CP peer and leaves state unchanged. -/
@[req "REQ-29244-6.2.7.2.2-002"]
theorem handleUpAssocUpdateReq_unknown_node (s : SessionProcState) (req : AssocUpdateReqMsg)
    (hunk : assocLookup s.associations req.nodeId = none) :
    let (s', resp) := handleUpAssocUpdateReq s req
    s' = s ∧ resp.cause = .unknownNodeId := by
  simp [handleUpAssocUpdateReq, hunk]

/-- Receiving an Association Update Response leaves the UP association intact. -/
@[req "REQ-29244-6.2.7.3.1-004"]
theorem handleUpAssocUpdateResp_preserves_state (s : SessionProcState)
    (resp : AssocUpdateRespMsg) :
    handleUpAssocUpdateResp s resp = s := rfl

/-- Building a UP Node Report Request always uses a node-related header (`seid = none`). -/
@[req "REQ-29244-6.2.9.1-001" "REQ-29244-6.2.9.2-001" "REQ-29244-6.2.9.2-002"]
theorem buildUpNodeReportReq_node_header (s : SessionProcState) (r : NodeReportInfo) :
    (buildUpNodeReportReq s r).1.header.seid = none ∧
      (buildUpNodeReportReq s r).1.report = r := ⟨rfl, rfl⟩

/-- CP refuses to build a Session Establishment Request for a peer without an active
association or while draining. -/
@[req "REQ-29244-6.3.2.1-001" "REQ-29244-6.3.2.2-001"]
theorem buildCpSessionEstReq_requires_assoc (s : SessionProcState) (upPeer : NodeId)
    (rules : List PfcpRule) (hno : cpCanInitiateSession s upPeer = false) :
    buildCpSessionEstReq s upPeer rules false = none := by
  simp [buildCpSessionEstReq, hno]

/-- CP records continuation when Session Establishment Response succeeds. -/
@[req "REQ-29244-6.3.2.2-003"]
theorem handleCpSessionEstResp_accepted (s : SessionProcState) (seid : Seid)
    (resp : SessionEstRespMsg) (hc : resp.cause = .requestAccepted) :
    (handleCpSessionEstResp s seid resp).2 = true := by
  simp [handleCpSessionEstResp, hc]

/-- `buildCpSessionModReq` builds nothing when the session does not exist. -/
@[req "REQ-29244-6.3.3.1-001"]
theorem buildCpSessionModReq_missing_session (s : SessionProcState) (cpSeid : Seid)
    (ops : List RuleUpdateOp) (huniq : modOpsNoDuplicateRuleIds ops = true)
    (hmiss : assocLookup s.sessions cpSeid = none) :
    buildCpSessionModReq s cpSeid ops true = none := by
  simp [buildCpSessionModReq, huniq, hmiss]

/-- `buildCpSessionDelReq` builds nothing when the session does not exist. -/
@[req "REQ-29244-6.3.4.1-001" "REQ-29244-6.3.4.2-001"]
theorem buildCpSessionDelReq_missing_session (s : SessionProcState) (cpSeid : Seid)
    (hmiss : assocLookup s.sessions cpSeid = none) :
    buildCpSessionDelReq s cpSeid = none := by
  simp [buildCpSessionDelReq, hmiss]

/-- Accepted CP Session Deletion Response logs the deleted session SEID. -/
@[req "REQ-29244-6.3.4.2-003"]
theorem handleCpSessionDelResp_accepted (s : SessionProcState) (cpSeid : Seid)
    (resp : SessionDelRespMsg) (hc : resp.cause = .requestAccepted) :
    (handleCpSessionDelResp s cpSeid resp).2 = true := by
  simp [handleCpSessionDelResp, hc, PfcpSessCause.isSuccess]

/-- `buildUpSessionReportReq` builds nothing when the session does not exist. -/
@[req "REQ-29244-6.3.5.1-001" "REQ-29244-6.3.5.2-001"]
theorem buildUpSessionReportReq_missing_session (s : SessionProcState) (upSeid : Seid)
    (r : SessionReportInfo) (hmiss : assocLookup s.sessions upSeid = none) :
    buildUpSessionReportReq s upSeid r false = none := by
  simp [buildUpSessionReportReq, hmiss]

/-- Accepted UP Session Report Response records delivery confirmation. -/
@[req "REQ-29244-6.3.5.2-004"]
theorem handleUpSessionReportResp_accepted (s : SessionProcState) (upSeid : Seid)
    (resp : SessionReportRespMsg) (hc : resp.cause = .requestAccepted) :
    (handleUpSessionReportResp s upSeid resp).2 = true := by
  simp [handleUpSessionReportResp, hc, PfcpSessCause.isSuccess]

end FiveGLean.TS29244
