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

/-- Cause "No established PFCP Association" (value 72). -/
def noAssociationCause : PfcpSessCause := .requestRejected 72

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

/-- A rule reference. A Rule ID identifies a rule only among the rules of its type. -/
abbrev RuleKey := RuleKind × RuleId

/-- A single PFCP rule within a session context. -/
structure PfcpRule where
  /-- Rule identifier unique within the session. -/
  ruleId : RuleId
  /-- Rule category. -/
  kind : RuleKind
  /-- Optional PDI (present for PDR rules). -/
  pdi : Option Pdi := none
  /-- Other rules referenced by this rule (e.g. the FAR, QERs and URRs of a PDR). -/
  refs : List RuleKey := []
  /-- Rule parameters payload. -/
  payload : List UInt8 := []
  deriving DecidableEq, Repr

/-- The type and Rule ID of a rule, which identify it inside its session. -/
def PfcpRule.key (r : PfcpRule) : RuleKey := (r.kind, r.ruleId)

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
  /-- CP PFCP Entity IP Address IEs: the sessions of these CP entities are kept. Without any
  such IE all the sessions are kept. -/
  cpEntityIps : List EntityAddr := []
  deriving DecidableEq, Repr

/-- Whether the retention information covers the CP PFCP entity `ip`. -/
def SessionRetentionInfo.covers (ri : SessionRetentionInfo) (ip : EntityAddr) : Bool :=
  ri.cpEntityIps.isEmpty || ri.cpEntityIps.contains ip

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

/-- A single rule operation inside a PFCP Session Modification Request. -/
inductive RuleUpdateOp where
  /-- Create a new rule. -/
  | create (rule : PfcpRule)
  /-- Update an existing rule (carrying only changed/added/deleted information;
  for PDR PDI updates, a complete PDI must be supplied). -/
  | update (kind : RuleKind) (ruleId : RuleId) (newPdi : Option Pdi := none)
      (newRefs : Option (List RuleKey) := none) (newPayload : Option (List UInt8) := none)
  /-- Remove an existing rule identified by its type and Rule ID. -/
  | remove (kind : RuleKind) (ruleId : RuleId)
  deriving DecidableEq, Repr

/-- The rule a `RuleUpdateOp` targets. -/
def RuleUpdateOp.key : RuleUpdateOp → RuleKey
  | .create r => r.key
  | .update kind id _ _ _ => (kind, id)
  | .remove kind id => (kind, id)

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
  /-- Rule operations of the CP requests that wait for their response, keyed by CP SEID and
  sequence number. -/
  pendingOps : List ((Seid × SeqNum) × List RuleUpdateOp) := []
  /-- Usage reports the CP function has received, with the CP SEID of their session. -/
  collectedUsageReports : List (Seid × UsageReport) := []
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

/-- A response carries the message priority of its request. -/
@[req "REQ-29244-6.2.4.5.2-006"]
theorem buildMatchedResponseHeader_priority (msgType : Nat) (seid : Option Seid)
    (reqHeader : Header) :
    (buildMatchedResponseHeader msgType seid reqHeader).priority = reqHeader.priority := rfl

/-- SEID that the peer gave for the session of local SEID `seid`, and 0 when the session is
unknown or the peer's SEID is not available. -/
def peerSeidOf (s : SessionProcState) (seid : Seid) : Seid :=
  (((assocLookup s.sessions seid).bind (·.remoteFseid)).map (·.seid)).getD 0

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
  /-- SMF Set ID of a CP function that uses MPAS. -/
  smfSetId : Option SmfSetId := none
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
@[req "REQ-29244-6.2.6.1-002" "REQ-29244-6.2.6.1-004"]
def supportsAssocSetupInitiator (cpInitiated : Bool) (feats : SessFeatures) : Bool :=
  if cpInitiated then true else feats.upInitiatedAssoc

/-- Gate checking that a CP function initiates session-related procedures towards
a UP function only after an association has been established. -/
@[req "REQ-29244-6.2.6.2.1-006" "REQ-29244-6.2.6.3.2-005"]
def cpCanInitiateSession (s : SessionProcState) (upPeer : NodeId) : Bool :=
  match assocLookup s.associations upPeer with
  | some a => a.established
  | none => false

/-- Record the Sxa/Sxb/Sxc interface support determined for a UP peer via local
configuration or DNS. -/
def recordUpfInterfaces (s : SessionProcState) (upPeer : NodeId)
    (ifaces : List PfcpInterface) (source : UpfInterfaceSource) : SessionProcState :=
  { s with upfInterfaces := assocSet s.upfInterfaces upPeer (ifaces, source) }

/-- Build a CP-initiated PFCP Association Setup Request towards a UP function. -/
@[req "REQ-29244-6.2.6.2.1-003" "REQ-29244-6.2.6.2.1-004" "REQ-29244-7.4.4.1.1-001"
  "REQ-29244-6.2.6.2.1-005"]
def buildCpAssocSetupReq (s : SessionProcState) (retentionInfo : Option SessionRetentionInfo := none) :
    AssocSetupReqMsg × SessionProcState :=
  let (seq, s') := s.allocSeq
  let hdr : Header := { messageType := msgTypeAssocSetupReq, seid := none, sequence := seq }
  ({ header := hdr
     protocolVersion := s.supportedVersion
     nodeId := s.nodeId
     recoveryTimestamp := s.recoveryTimestamp
     features := s.features
     retentionInfo := retentionInfo
     smfSetId := if s.features.mpas then s.smfSetId else none }, s')

/-- Under MPAS each SMF's own Association Setup Request gives its Node ID and its SMF Set ID. -/
@[req "REQ-29244-5.22.3-001"]
theorem buildCpAssocSetupReq_mpas_ids (s : SessionProcState) (ri : Option SessionRetentionInfo)
    (h : s.features.mpas = true) :
    (buildCpAssocSetupReq s ri).1.nodeId = s.nodeId ∧
      (buildCpAssocSetupReq s ri).1.smfSetId = s.smfSetId := by
  simp [buildCpAssocSetupReq, h]

/-- CP-initiated Association Setup Request optionally carries Session Retention Information. -/
theorem buildCpAssocSetupReq_retention (s : SessionProcState)
    (ri : Option SessionRetentionInfo) :
    (buildCpAssocSetupReq s ri).1.retentionInfo = ri := rfl

/-- The UP Function Features IE indicates the features the UP function supports. -/
def advertisedUpFeatures (s : SessionProcState) : SessFeatures := s.features

/-- The optional content of a UP initiated Association Setup Request: features, UE IP
address pools and NF Instance ID, then IPUPS use, operator capabilities and packet
inspection. -/
@[req "REQ-29244-6.2.6.3.1-005" "REQ-29244-6.2.6.3.1-006" "REQ-29244-6.2.6.3.1-007"
  "REQ-29244-6.2.6.3.1-008"]
def upAssocSetupReqOptional (s : SessionProcState) (req : AssocSetupReqMsg) : AssocSetupReqMsg :=
  { req with
    features := advertisedUpFeatures s
    ueIpPools := s.ueIpPools
    nfInstanceId := s.nfInstanceId
    uupsi := s.isIpups
    operatorCaps := s.operatorCaps
    packetInspection := s.packetInspection }

/-- Build a UP-initiated PFCP Association Setup Request towards a configured CP peer. -/
@[req "REQ-29244-6.2.6.3.1-003" "REQ-29244-6.2.6.3.1-004" "REQ-29244-6.2.6.3.1-009"
  "REQ-29244-6.2.6.3.1-010"]
def buildUpAssocSetupReq (s : SessionProcState) (targetCp : NodeId) :
    Option (AssocSetupReqMsg × SessionProcState) :=
  if !s.configuredCpPeers.contains targetCp then none
  else
    let (seq, s') := s.allocSeq
    let hdr : Header := { messageType := msgTypeAssocSetupReq, seid := none, sequence := seq }
    some (upAssocSetupReqOptional s
      { header := hdr
        protocolVersion := s.supportedVersion
        nodeId := s.nodeId
        recoveryTimestamp := s.recoveryTimestamp }, s')

/-- UP-initiated Association Setup Request carries UP features, UE IP pools, and NF Instance ID. -/
@[req "REQ-29244-7.4.4.1.1-004"]
theorem buildUpAssocSetupReq_features_pools_nf (s : SessionProcState) (targetCp : NodeId)
    (req : AssocSetupReqMsg) (s' : SessionProcState)
    (h : buildUpAssocSetupReq s targetCp = some (req, s')) :
    req.features = s.features ∧ req.ueIpPools = s.ueIpPools ∧ req.nfInstanceId = s.nfInstanceId := by
  unfold buildUpAssocSetupReq at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- UP-initiated Association Setup Request carries UUPSI, operator capabilities, and packet inspection info. -/
theorem buildUpAssocSetupReq_uupsi_caps_pi (s : SessionProcState) (targetCp : NodeId)
    (req : AssocSetupReqMsg) (s' : SessionProcState)
    (h : buildUpAssocSetupReq s targetCp = some (req, s')) :
    req.uupsi = s.isIpups ∧ req.operatorCaps = s.operatorCaps ∧
      req.packetInspection = s.packetInspection := by
  unfold buildUpAssocSetupReq at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- Whether the retention information of an Association Setup keeps a session: it does when the
IP address of the CP F-SEID of the session is covered. -/
@[req "REQ-29244-7.4.4.1.1-029" "REQ-29244-7.4.4.1.1-030" "REQ-29244-7.4.4.1.1-031"]
def keptByRetention (retention : Option SessionRetentionInfo) (cpIp : Option EntityAddr) : Bool :=
  match retention with
  | none => false
  | some ri => ri.cpEntityIps.isEmpty || cpIp.any ri.cpEntityIps.contains

/-- Retain or delete existing sessions belonging to `peer` during association re-setup.
The second component tells whether a session of the peer was retained. -/
@[req "REQ-29244-6.2.6.2.2-014"]
def filterSessionsForRetention (sessions : List (Seid × SessionContext))
    (peer : NodeId) (retention : Option SessionRetentionInfo) :
    List (Seid × SessionContext) × Bool :=
  let cpIp (p : Seid × SessionContext) := p.2.remoteFseid.map (·.entityIp)
  (sessions.filter (fun p => p.2.peer != peer || keptByRetention retention (cpIp p)),
    sessions.any (fun p => p.2.peer == peer && keptByRetention retention (cpIp p)))

/-- Delete the sessions `keep` rejects, and forget their pending requests. -/
def SessionProcState.dropSessions (s : SessionProcState)
    (keep : Seid × SessionContext → Bool) : SessionProcState :=
  let gone := (s.sessions.filter (fun p => !keep p)).map Prod.fst
  { s with
    sessions := s.sessions.filter keep
    pendingOps := s.pendingOps.filter (fun p => !gone.contains p.1.1) }

/-- The UP function stores the association it accepts under the Node ID of the CP function,
which identifies it. -/
@[req "REQ-29244-6.2.6.2.2-001" "REQ-29244-5.8.1-002" "REQ-29244-5.8.1-007"]
def upStoreAssociation (associations : List (NodeId × SessionAssocRecord)) (peerIp : EntityAddr)
    (req : AssocSetupReqMsg) : List (NodeId × SessionAssocRecord) :=
  assocSet associations req.nodeId
    { peer := req.nodeId
      peerEntities := [peerIp]
      recoveryTimestamp := req.recoveryTimestamp
      peerFeatures := req.features
      smfSetId := req.smfSetId
      established := true }

/-- UP function handling of a CP-initiated PFCP Association Setup Request. -/
@[req "REQ-29244-6.2.6.1-001" "REQ-29244-6.2.6.2.2-013" "REQ-29244-7.4.4.1.1-012"
  "REQ-29244-6.2.6.2.2-010"]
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
      let s' : SessionProcState := {
        s with
        associations := upStoreAssociation s.associations peerIp req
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

/-- CP function handling of a PFCP Association Setup Response to its own request, which asked
to retain the sessions `retention` covers. The UP function has deleted the other sessions of an
association it overwrote, so the CP function deletes them too: all of them unless the PSREI
flag says some were retained. -/
@[req "REQ-29244-5.8.1-006"]
def handleCpAssocSetupResp (s : SessionProcState) (upIp : EntityAddr)
    (resp : AssocSetupRespMsg) (retention : Option SessionRetentionInfo := none) :
    SessionProcState :=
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
    let s1 := s.dropSessions fun p =>
      p.2.peer != resp.nodeId ||
        (resp.psrei && keptByRetention retention (some p.2.localFseid.entityIp))
    { s1 with
      associations := assocSet s.associations resp.nodeId rec'
      drainingPeers := s.drainingPeers.filter (· != resp.nodeId) }
  else s

/-- The PFCP Association Setup procedure initiated by the CP function: the CP function sends
the request, the UP function handles it and the CP function takes the response. Neither side makes
it depend on a feature flag. -/
@[req "REQ-29244-5.8.1-004"]
def cpInitiatedAssocSetup (cp up : SessionProcState) : SessionProcState × SessionProcState :=
  let (req, cp') := buildCpAssocSetupReq cp
  match handleUpAssocSetupReq up cp.localIp req with
  | (up', .setupResponse resp) => (handleCpAssocSetupResp cp' up.localIp resp, up')
  | (up', .versionNotSupported _) => (cp', up')

/-- Both functions support the CP initiated Association Setup whatever features they have:
with a common protocol version each ends with an established association with the other. -/
@[req "REQ-29244-6.2.6.1-003"]
theorem cpInitiatedAssocSetup_supported (cp up : SessionProcState)
    (h : cp.supportedVersion = up.supportedVersion) :
    cpCanInitiateSession (cpInitiatedAssocSetup cp up).1 up.nodeId = true ∧
      cpCanInitiateSession (cpInitiatedAssocSetup cp up).2 cp.nodeId = true := by
  simp [cpInitiatedAssocSetup, buildCpAssocSetupReq, handleUpAssocSetupReq, upStoreAssociation,
    handleCpAssocSetupResp, cpCanInitiateSession, PfcpSessCause.isSuccess,
    SessionProcState.allocSeq, SessionProcState.dropSessions, h, assocLookup_set_self]

/-- CP function handling of a UP-initiated PFCP Association Setup Request. -/
@[req "REQ-29244-6.2.6.3.2-001" "REQ-29244-6.2.6.3.2-002" "REQ-29244-6.2.6.3.2-004"
  "REQ-29244-6.2.6.3.2-003"]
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
      -- The Recovery Time Stamp of the request is ignored (TS 23.007 clause 19A): a restart
      -- is detected by the heartbeats, so the sessions stay.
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

/-- An SMF of an SMF set that uses MPAS releases with EPFAR only the last association between the
UP function and any SMF of the set. -/
@[req "REQ-29244-5.18.1-012"]
def epfarAllowed (mpas lastAssociation : Bool) : Bool := !mpas || lastAssociation

/-- Check whether both peers have advertised PSUCC support for the association. -/
def mutualPsucc (s : SessionProcState) (a : SessionAssocRecord) : Bool :=
  s.features.psucc && a.peerFeatures.psucc

/-- Check whether both peers have advertised PFCP message bundling support. -/
def mutualBundling (s : SessionProcState) (a : SessionAssocRecord) : Bool :=
  s.features.bundling && a.peerFeatures.bundling

/-- Build a CP-initiated PFCP Association Update Request, optionally setting the
EPFAR release preparation start flag. `otherSetAssoc` says that another SMF of the SMF set still
has an association with that UP function. -/
@[req "REQ-29244-6.2.7.2.1-001" "REQ-29244-6.2.7.1-001" "REQ-29244-7.4.4.3-001"]
def buildCpAssocUpdateReq (s : SessionProcState) (upPeer : NodeId) (otherSetAssoc : Bool)
    (newFeatures : Option SessFeatures := none) (releasePrepStart : Bool := false) :
    Option (AssocUpdateReqMsg × SessionProcState) :=
  match assocLookup s.associations upPeer with
  | none => none
  | some a =>
    let epfarFlag := releasePrepStart && mutualEpfar s a &&
      epfarAllowed (s.features.mpas && a.peerFeatures.mpas) (!otherSetAssoc)
    let (seq, s') := s.allocSeq
    let hdr : Header := { messageType := msgTypeAssocUpdateReq, seid := none, sequence := seq }
    let s'' := if epfarFlag then
      { s' with drainingPeers := upPeer :: s'.drainingPeers }
    else s'
    some ({ header := hdr
            nodeId := s.nodeId
            features := newFeatures
            releasePrepStart := epfarFlag }, s'')

/-- Build a UP-initiated PFCP Association Update Request (for feature changes,
graceful release request, EPFAR release preparation start, or URSS). The URSS flag is
only set once no usage report is pending for any PFCP session of that peer. -/
@[req "REQ-29244-6.2.7.3.1-001" "REQ-29244-6.2.7.3.1-002"]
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
    let urss := urssFlag && mutualEpfar s a &&
      s.sessions.all (fun p => p.2.peer != cpPeer || !s.pendingEpfarReports.contains p.1)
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

/-- When both functions support EPFAR and the CP function, or the UP function, determines that
the association is to be released, it builds a PFCP Association Update Request for its peer with
the PFCP Association Release Preparation Start flag set. -/
@[req "REQ-29244-5.18.1-002"]
theorem releasePrepStart_told_to_peer (cp up : SessionProcState) (upPeer cpPeer : NodeId)
    (otherSetAssoc : Bool) :
    (∀ a, assocLookup cp.associations upPeer = some a → mutualEpfar cp a = true →
      epfarAllowed (cp.features.mpas && a.peerFeatures.mpas) (!otherSetAssoc) = true →
      ∃ req s', buildCpAssocUpdateReq cp upPeer otherSetAssoc none true = some (req, s') ∧
        req.header.messageType = msgTypeAssocUpdateReq ∧ req.releasePrepStart = true) ∧
    (∀ a, assocLookup up.associations cpPeer = some a → mutualEpfar up a = true →
      ∃ req s', buildUpAssocUpdateReq up cpPeer (releasePrepStart := true) = some (req, s') ∧
        req.header.messageType = msgTypeAssocUpdateReq ∧ req.releasePrepStart = true) := by
  refine ⟨fun a ha he hm => ?_, fun a ha he => ?_⟩
  · simp [buildCpAssocUpdateReq, ha, he, hm]
  · simp [buildUpAssocUpdateReq, ha, he]

/-- UP function handling of a CP-initiated PFCP Association Update Request. -/
@[req "REQ-29244-6.2.7.2.2-001" "REQ-29244-6.2.7.2.2-002" "REQ-29244-6.2.7.2.2-003"]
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

/-- Recommended CP action when the UP requested release with a Graceful Release Period
and final usage reports are required by operator policy. -/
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
      if req.requestRelease || req.gracefulReleasePeriod.isSome || req.releasePrepStart then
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

/-- Whether the CP function preserves its sessions when the association with `releasedPeer`
is released. `otherSetAssoc` tells whether another PFCP association remains established
between that UP function and an SMF of the SMF set; this SMF does not see it in its own
association table. -/
def shouldPreserveSessionsOnRelease (s : SessionProcState) (releasedPeer : NodeId)
    (otherSetAssoc : Bool) : Bool :=
  match assocLookup s.associations releasedPeer with
  | none => false
  | some a => s.features.mpas && a.peerFeatures.mpas && otherSetAssoc

/-- Another established association of the SMF set of `releasedPeer`, under MPAS. -/
def smfSetSuccessor (s : SessionProcState) (releasedPeer : NodeId) : Option NodeId :=
  match assocLookup s.associations releasedPeer with
  | none => none
  | some r =>
    if !(s.features.mpas && r.peerFeatures.mpas) then none
    else
      match r.smfSetId with
      | none => none
      | some setId =>
        (s.associations.find? fun (p : NodeId × SessionAssocRecord) =>
          p.1 != releasedPeer && p.2.established && p.2.smfSetId == some setId).map Prod.fst

/-- List sessions that should be deleted beforehand to collect final usage reports
when required by operator policy prior to Association Release. -/
def cpSessionsForFinalUsageBeforeRelease (s : SessionProcState) (upPeer : NodeId)
    (finalUsageRequired : Bool) : List Seid :=
  if !finalUsageRequired then []
  else (s.sessions.filter (fun p => p.2.peer == upPeer)).map Prod.fst

/-- Build a CP-initiated PFCP Association Release Request. -/
@[req "REQ-29244-6.2.8.1-002" "REQ-29244-7.4.4.5-001"]
def buildCpAssocReleaseReq (s : SessionProcState) : AssocReleaseReqMsg × SessionProcState :=
  let (seq, s') := s.allocSeq
  let hdr : Header := { messageType := msgTypeAssocReleaseReq, seid := none, sequence := seq }
  ({ header := hdr, nodeId := s.nodeId }, s')

/-- The Association Release Request that the CP function sends at once when a release is pending
for that UP function. -/
def nextAssocReleaseReq (s : SessionProcState) (upPeer : NodeId) :
    Option (AssocReleaseReqMsg × SessionProcState) :=
  if s.pendingAssocReleases.contains upPeer then
    some (buildCpAssocReleaseReq
      { s with pendingAssocReleases := s.pendingAssocReleases.filter (· != upPeer) })
  else none

/-- UP function handling of a PFCP Association Release Request.
Always replies with a successful cause and deletes the association. Its sessions are deleted,
unless MPAS is active and another association of the SMF set remains: that SMF then takes them
over, so that they are deleted with the last association of the set. -/
@[req "REQ-29244-6.2.8.3-001" "REQ-29244-6.2.8.3-002" "REQ-29244-6.2.8.3-003"
  "REQ-29244-6.2.8.1-001"]
def handleUpAssocReleaseReq (s : SessionProcState) (req : AssocReleaseReqMsg) :
    SessionProcState × AssocReleaseRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeAssocReleaseResp none req.header
  let s1 :=
    match smfSetSuccessor s req.nodeId with
    | some next =>
      { s with sessions := s.sessions.map fun (p : Seid × SessionContext) =>
          if p.2.peer == req.nodeId then (p.1, { p.2 with peer := next }) else p }
    | none => s.dropSessions fun p => p.2.peer != req.nodeId
  let s' : SessionProcState := { s1 with associations := assocErase s.associations req.nodeId }
  (s', { header := hdr, cause := .requestAccepted, nodeId := s.nodeId })

/-- CP function handling of a PFCP Association Release Response.
On success, deletes the association and its local sessions unless MPAS is active
and another SMF-set association remains. -/
@[req "REQ-29244-6.2.8.2-001"]
def handleCpAssocReleaseResp (s : SessionProcState) (resp : AssocReleaseRespMsg)
    (otherSetAssoc : Bool := false) : SessionProcState :=
  if !resp.cause.isSuccess then s
  else
    let s1 :=
      if shouldPreserveSessionsOnRelease s resp.nodeId otherSetAssoc then s
      else s.dropSessions fun p => p.2.peer != resp.nodeId
    { s1 with
      associations := assocErase s.associations resp.nodeId
      drainingPeers := s.drainingPeers.filter (· != resp.nodeId) }

/-- Local release action on the UP function when the Graceful Release Period or
configurable URSS timer expires without receiving a Release Request: it behaves as if the
Release Request had been received. -/
def upAssocReleaseOnTimerExpiry (s : SessionProcState) (cpPeer : NodeId)
    (timerExpired : Bool) : SessionProcState :=
  if !timerExpired then s
  else
    match assocLookup s.associations cpPeer with
    | none => s
    | some _ =>
      (handleUpAssocReleaseReq s
        { header := { messageType := msgTypeAssocReleaseReq, seid := none, sequence := 0 }
          nodeId := cpPeer }).1

/-! ## Clause 6.2.9: PFCP Node Report Procedure -/

/-- PFCP Node Report Request message sent by the UP function. -/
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
@[req "REQ-29244-6.2.9.1-001" "REQ-29244-6.2.9.2-001" "REQ-29244-6.2.9.2-002"
  "REQ-29244-7.4.5.1.1-002"]
def buildUpNodeReportReq (s : SessionProcState) (report : NodeReportInfo) :
    NodeReportReqMsg × SessionProcState :=
  let (seq, s') := s.allocSeq
  let hdr : Header := { messageType := msgTypeNodeReportReq, seid := none, sequence := seq }
  ({ header := hdr, nodeId := s.nodeId, report := report }, s')

/-- CP function handling of a PFCP Node Report Request message. -/
@[req "REQ-29244-6.2.9.3-002"]
def handleCpNodeReportReq (s : SessionProcState) (req : NodeReportReqMsg) :
    SessionProcState × NodeReportRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeNodeReportResp none req.header
  match assocLookup s.associations req.nodeId with
  | none => (s, { header := hdr, cause := noAssociationCause, nodeId := s.nodeId })
  | some _ =>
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

/-! ## Rules of a session: references, operations and admission -/

/-- Every rule that `r` references is one of `rules`. -/
def PfcpRule.resolves (rules : List PfcpRule) (r : PfcpRule) : Bool :=
  r.refs.all fun k => rules.any (fun x => x.key == k)

/-- A PDR has a PDI, at most one FAR and at most one MAR, and any number of QERs and URRs. -/
def PfcpRule.shaped (r : PfcpRule) : Bool :=
  r.kind != .pdr ||
    (r.pdi.isSome && decide ((r.refs.filter (·.1 == .far)).length ≤ 1) &&
      decide ((r.refs.filter (·.1 == .mar)).length ≤ 1))

/-- The rules of one session: a type and Rule ID names one rule, no reference is left without
its rule, and every PDR is well formed. -/
def rulesConsistent (rules : List PfcpRule) : Bool :=
  decide (rules.map PfcpRule.key).Nodup && rules.all (PfcpRule.resolves rules) &&
    rules.all PfcpRule.shaped

/-- Remove the references to `removed` rules from every rule. -/
def removeRuleRefs (rules : List PfcpRule) (removed : List RuleKey) : List PfcpRule :=
  rules.map fun r => { r with refs := r.refs.filter (fun k => !removed.contains k) }

/-- Apply one `RuleUpdateOp` to a list of rules, returning `none` if the operation
is invalid (updating or removing a non-existing rule, or creating an already
existing rule). An update changes only the information it carries. -/
@[req "REQ-29244-6.3.3.2-003" "REQ-29244-6.3.3.3-006"]
def applyRuleOp (rules : List PfcpRule) (op : RuleUpdateOp) : Option (List PfcpRule) :=
  match op with
  | .create r =>
    if rules.any (fun x => x.key == r.key) then none
    else some (r :: rules)
  | .update kind id newPdi newRefs newPayload =>
    if !rules.any (fun x => x.key == (kind, id)) then none
    else
      some (rules.map fun r =>
        if r.key == (kind, id) then
          { r with
            pdi := newPdi.orElse (fun _ => r.pdi)
            refs := newRefs.getD r.refs
            payload := newPayload.getD r.payload }
        else r)
  | .remove kind id =>
    if !rules.any (fun x => x.key == (kind, id)) then none
    else some (removeRuleRefs (rules.filter (fun r => r.key != (kind, id))) [(kind, id)])

/-- Removing a PDR, FAR, URR or QER removes the rule that the operation identifies and no other. -/
@[req "REQ-29244-7.5.4.6-003" "REQ-29244-7.5.4.7-002" "REQ-29244-7.5.4.8-002"
  "REQ-29244-7.5.4.9-002"]
theorem applyRuleOp_remove_exact (rules out : List PfcpRule) (kind : RuleKind) (id : RuleId)
    (h : applyRuleOp rules (.remove kind id) = some out) :
    (∃ x ∈ rules, x.key = (kind, id)) ∧
      out.map PfcpRule.key = (rules.map PfcpRule.key).filter (· != (kind, id)) := by
  simp only [applyRuleOp] at h
  split at h
  · contradiction
  · rename_i hex
    injection h with h
    subst h
    refine ⟨by simpa using hex, ?_⟩
    simp [removeRuleRefs, List.filter_map, Function.comp_def, PfcpRule.key]

/-- The rule carried by a Remove PDR, FAR, URR or QER is gone once the removal is applied. -/
@[req "REQ-29244-7.5.4.1-003" "REQ-29244-7.5.4.1-005" "REQ-29244-7.5.4.1-007"
  "REQ-29244-7.5.4.1-009"]
theorem applyRuleOp_remove_gone (rules out : List PfcpRule) (kind : RuleKind) (id : RuleId)
    (h : applyRuleOp rules (.remove kind id) = some out) : (kind, id) ∉ out.map PfcpRule.key := by
  rw [(applyRuleOp_remove_exact rules out kind id h).2]
  simp

/-- A Remove BAR or Remove MAR removes the identified rule and no other. -/
@[req "REQ-29244-7.5.4.1-011" "REQ-29244-7.5.4.1-061" "REQ-29244-7.5.4.12-002"
  "REQ-29244-7.5.4.15-002"]
theorem applyRuleOp_remove_bar_mar (rules out : List PfcpRule) (kind : RuleKind) (id : RuleId)
    (_hk : kind = .bar ∨ kind = .mar) (h : applyRuleOp rules (.remove kind id) = some out) :
    out.map PfcpRule.key = (rules.map PfcpRule.key).filter (· != (kind, id)) :=
  (applyRuleOp_remove_exact rules out kind id h).2

/-- An update reaches the rule that it identifies: every other rule is left as it was, and no
rule appears, disappears or changes identity. -/
theorem applyRuleOp_update_only_identified (rules out : List PfcpRule) (kind : RuleKind)
    (id : RuleId) (pdi : Option Pdi) (refs : Option (List RuleKey)) (payload : Option (List UInt8))
    (h : applyRuleOp rules (.update kind id pdi refs payload) = some out) :
    (∃ x ∈ rules, x.key = (kind, id)) ∧ out.map PfcpRule.key = rules.map PfcpRule.key ∧
      ∀ x ∈ rules, x.key ≠ (kind, id) → x ∈ out := by
  simp only [applyRuleOp] at h
  split at h
  · contradiction
  · rename_i hex
    injection h with h
    subst h
    refine ⟨by simpa using hex, ?_, fun x hx hne => ?_⟩
    · rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      split <;> rfl
    · exact List.mem_map.2 ⟨x, hx, by simp [hne]⟩

/-- A list of rule IDs given in an update becomes the whole list of the identified rule. -/
@[req "REQ-29244-7.5.4.2-009" "REQ-29244-7.5.4.2-011"]
theorem applyRuleOp_update_refs (rules out : List PfcpRule) (kind : RuleKind) (id : RuleId)
    (pdi : Option Pdi) (refs : List RuleKey) (payload : Option (List UInt8))
    (h : applyRuleOp rules (.update kind id pdi (some refs) payload) = some out) :
    ∀ x ∈ out, x.key = (kind, id) → x.refs = refs := by
  simp only [applyRuleOp] at h
  split at h
  · contradiction
  · injection h with h
    subst h
    intro x hx hkey
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    split at hkey
    · rename_i hy
      simp [hy]
    · rename_i hy
      exact absurd (by simpa using hkey) hy

/-- Among the rules of one type that a session holds, a Rule ID designates one rule. -/
@[req "REQ-29244-7.5.2.2-002" "REQ-29244-7.5.2.3-002" "REQ-29244-7.5.2.4-002"
  "REQ-29244-7.5.2.5-002"]
theorem rulesConsistent_unique_id (rules : List PfcpRule) (h : rulesConsistent rules = true) :
    ∀ a ∈ rules, ∀ b ∈ rules, a.kind = b.kind → a.ruleId = b.ruleId → a = b := by
  intro a ha b hb hk hi
  have hn : (rules.map PfcpRule.key).Nodup := by
    simp only [rulesConsistent, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have hkey : a.key = b.key := by simp [PfcpRule.key, hk, hi]
  clear h hk hi
  induction rules with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', hkey.symm⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨a, ha', hkey⟩) hn.1
    · exact ih ha' hb' hn.2

/-- The Rule ID of an Update PDR, FAR, MAR or BAR IE identifies one rule among all the rules of
that type configured for the session. -/
@[req "REQ-29244-7.5.4.3-002" "REQ-29244-7.5.4.11-002" "REQ-29244-7.5.4.16-002"
  "REQ-29244-7.5.4.2-002"]
theorem update_identifies_one_rule (rules out : List PfcpRule) (kind : RuleKind) (id : RuleId)
    (pdi : Option Pdi) (refs : Option (List RuleKey)) (payload : Option (List UInt8))
    (hc : rulesConsistent rules = true)
    (h : applyRuleOp rules (.update kind id pdi refs payload) = some out) :
    ∃ x ∈ rules, x.key = (kind, id) ∧ ∀ y ∈ rules, y.key = (kind, id) → y = x := by
  obtain ⟨x, hx, hk⟩ := (applyRuleOp_update_only_identified rules out kind id pdi refs
    payload h).1
  refine ⟨x, hx, hk, fun y hy hyk => ?_⟩
  have he : y.key = x.key := hyk.trans hk.symm
  simp only [PfcpRule.key, Prod.mk.injEq] at he
  exact rulesConsistent_unique_id rules hc y hy x hx he.1 he.2

/-- A rule cannot be created with a Rule ID that a rule of the same type already uses. -/
@[req "REQ-29244-7.5.2.6-002" "REQ-29244-7.5.2.8-002" "REQ-29244-7.5.4.4-002"
  "REQ-29244-7.5.4.5-002"]
theorem applyRuleOp_create_used_id (rules : List PfcpRule) (r x : PfcpRule) (hx : x ∈ rules)
    (hk : x.kind = r.kind) (hi : x.ruleId = r.ruleId) : applyRuleOp rules (.create r) = none := by
  have h : rules.any (fun y => y.key == r.key) = true :=
    List.any_eq_true.2 ⟨x, hx, by simp [PfcpRule.key, hk, hi]⟩
  simp [applyRuleOp, h]

/-- Apply the operations in order. The second component lists those that could not be applied. -/
def runOps : List PfcpRule → List RuleUpdateOp → List PfcpRule × List RuleUpdateOp
  | rules, [] => (rules, [])
  | rules, op :: ops =>
    match applyRuleOp rules op with
    | some next => runOps next ops
    | none => ((runOps rules ops).1, op :: (runOps rules ops).2)

/-- The operations whose rule is not among the failed ones. -/
def keptOps (ops : List RuleUpdateOp) (failed : List RuleKey) : List RuleUpdateOp :=
  ops.filter fun o => !failed.contains o.key

/-- The rules after the operations on all rules but the failed ones. The UP function and, on
receipt of the response, the CP function both compute their rules this way. -/
def mirrorOps (rules : List PfcpRule) (ops : List RuleUpdateOp) (failed : List RuleKey) :
    List PfcpRule :=
  (runOps rules (keptOps ops failed)).1

/-- The operations that cannot be applied, or that leave their rule with a dangling
reference, once the `failed` rules are left out. -/
def newFailures (rules : List PfcpRule) (ops : List RuleUpdateOp) (failed : List RuleKey) :
    List RuleUpdateOp :=
  (keptOps ops failed).filter fun o =>
    (runOps rules (keptOps ops failed)).2.contains o ||
      (mirrorOps rules ops failed).any fun r =>
        r.key == o.key && !r.resolves (mirrorOps rules ops failed)

theorem keptOps_length_lt (rules : List PfcpRule) (ops : List RuleUpdateOp)
    (failed : List RuleKey) (h : (newFailures rules ops failed).isEmpty = false) :
    (keptOps ops (failed ++ (newFailures rules ops failed).map RuleUpdateOp.key)).length <
      (keptOps ops failed).length := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ newFailures rules ops failed := by
    cases hn : newFailures rules ops failed with
    | nil => simp [hn] at h
    | cons a l => exact ⟨a, List.mem_cons_self ..⟩
  have hmem : x ∈ keptOps ops failed := (List.mem_filter.mp hx).1
  have heq : keptOps ops (failed ++ (newFailures rules ops failed).map RuleUpdateOp.key) =
      (keptOps ops failed).filter
        (fun o => !((newFailures rules ops failed).map RuleUpdateOp.key).contains o.key) := by
    unfold keptOps
    rw [List.filter_filter]
    congr 1
    funext o
    simp [Bool.and_comm]
  rw [heq]
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨x, hmem, ?_⟩
  have : x.key ∈ (newFailures rules ops failed).map RuleUpdateOp.key := List.mem_map_of_mem hx
  simp [this]

/-- The rules that fail: those given in `failed`, then, until nothing else fails, those whose
operation cannot be applied or leaves a reference to a rule that does not exist. -/
def settle (rules : List PfcpRule) (ops : List RuleUpdateOp) (failed : List RuleKey) :
    List RuleKey :=
  if _h : (newFailures rules ops failed).isEmpty = true then failed
  else settle rules ops (failed ++ (newFailures rules ops failed).map RuleUpdateOp.key)
termination_by (keptOps ops failed).length
decreasing_by exact keptOps_length_lt rules ops failed (by simpa using _h)

/-- What a UP function does with the rule operations of a request. -/
inductive Admission where
  /-- All the operations are applied. -/
  | full (rules : List PfcpRule)
  /-- Partial success: the `failed` rules are left out. -/
  | partly (rules : List PfcpRule) (failed : List RuleKey)
  /-- The request is refused; `offending` caused the first error. -/
  | refused (offending : RuleKey)
  deriving DecidableEq, Repr

/-- Admit the operations on a session with the rules `rules`; `invalid` names the rules the UP
function cannot store. Without PSUCC one failure refuses the whole request. The result is
never a set of rules with a dangling reference. -/
def admitOps (psucc : Bool) (rules : List PfcpRule) (ops : List RuleUpdateOp)
    (invalid : List RuleKey) : Admission :=
  let failed := settle rules ops invalid
  let out := mirrorOps rules ops failed
  match failed with
  | [] => if rulesConsistent out then .full out else .refused (.pdr, 0)
  | k :: _ =>
    if psucc && !(keptOps ops failed).isEmpty && rulesConsistent out then .partly out failed
    else .refused k

theorem admitOps_full {psucc : Bool} {rules out : List PfcpRule} {ops : List RuleUpdateOp}
    {invalid : List RuleKey} (h : admitOps psucc rules ops invalid = .full out) :
    out = mirrorOps rules ops [] ∧ rulesConsistent out = true := by
  unfold admitOps at h
  dsimp only at h
  split at h
  · rename_i hf
    split at h
    · cases h
      rw [hf]
      rw [hf] at *
      exact ⟨rfl, by assumption⟩
    · cases h
  · split at h <;> cases h

theorem admitOps_partly {psucc : Bool} {rules out : List PfcpRule} {ops : List RuleUpdateOp}
    {invalid failed : List RuleKey}
    (h : admitOps psucc rules ops invalid = .partly out failed) :
    psucc = true ∧ out = mirrorOps rules ops failed ∧ rulesConsistent out = true := by
  unfold admitOps at h
  dsimp only at h
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1.1, rfl, hc.2⟩
    · cases h

/-! ## Clause 6.3.2: PFCP Session Establishment Procedure -/

/-- PFCP Session Establishment Request message. -/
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
  /-- First offending rule on failure. -/
  offendingRuleId : Option RuleKey := none
  /-- Rules accepted when partially accepted under PSUCC. -/
  acceptedRuleIds : List RuleKey := []
  /-- Rules rejected when partially accepted under PSUCC. -/
  failedRuleIds : List RuleKey := []
  deriving DecidableEq, Repr

/-- Build a CP-initiated PFCP Session Establishment Request, respecting association
establishment and Graceful Release Period draining. The CP function keeps the session and the
rules it asked for until the response tells which of them the UP function has created. -/
@[req "REQ-29244-6.3.2.2-001" "REQ-29244-6.3.2.2-002" "REQ-29244-5.8.1-001" "REQ-29244-5.8.2-005"]
def buildCpSessionEstReq (s : SessionProcState) (upPeer : NodeId)
    (rules : List PfcpRule) (includeRecoveryTs : Bool := false) :
    Option (SessionEstReqMsg × SessionProcState) :=
  if !cpCanInitiateSession s upPeer || s.drainingPeers.contains upPeer then none
  else
    let (cpFseid, s1) := s.allocFreshSeid
    let (seq, s2) := s1.allocSeq
    let hdr : Header := { messageType := msgTypeSessionEstReq, seid := some 0, sequence := seq }
    let rts := if includeRecoveryTs then some s.recoveryTimestamp else none
    let ctx : SessionContext := { localFseid := cpFseid, peer := upPeer }
    some ({ header := hdr
            nodeId := s.nodeId
            cpFseid := cpFseid
            rules := rules
            recoveryTimestamp := rts },
      { s2 with
        sessions := assocSet s2.sessions cpFseid.seid ctx
        pendingOps := assocSet s2.pendingOps (cpFseid.seid, seq) (rules.map .create) })

/-- Whether Partial Success is in use with the peer: both functions support it. -/
def psuccWith (s : SessionProcState) (peer : NodeId) : Bool :=
  match assocLookup s.associations peer with
  | some a => mutualPsucc s a
  | none => false

/-- Store a new session in the UP function and answer with its F-SEID. -/
@[req "REQ-29244-7.5.3.1-006"]
def createUpSession (s : SessionProcState) (req : SessionEstReqMsg) (rules : List PfcpRule) :
    SessionProcState × FSeid :=
  let (upFseid, s1) := s.allocFreshSeid
  let ctx : SessionContext := {
    localFseid := upFseid
    peer := req.nodeId
    remoteFseid := some req.cpFseid
    rules := rules
  }
  ({ s1 with sessions := assocSet s1.sessions upFseid.seid ctx }, upFseid)

/-- UP function handling of a PFCP Session Establishment Request.
A request from a CP function without association is refused. If all rules can be stored,
with every reference resolved, the session is created and the cause is `requestAccepted`.
Otherwise, if both peers support PSUCC and some rules remain, the session is created with
them and the cause is `requestPartiallyAccepted`. Otherwise no session context is created
and the cause is `ruleError` with the first offending Rule ID. -/
@[req "REQ-29244-6.3.2.3-001" "REQ-29244-6.3.2.3-002" "REQ-29244-6.3.2.3-003"
  "REQ-29244-7.5.3.1-002"]
def handleUpSessionEstReq (s : SessionProcState) (validateRule : PfcpRule → Bool)
    (req : SessionEstReqMsg) : SessionProcState × SessionEstRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeSessionEstResp (some req.cpFseid.seid) req.header
  match assocLookup s.associations req.nodeId with
  | none => (s, { header := hdr, cause := noAssociationCause, nodeId := s.nodeId })
  | some _ =>
    let invalid := (req.rules.filter (fun r => !validateRule r)).map PfcpRule.key
    match admitOps (psuccWith s req.nodeId) [] (req.rules.map .create) invalid with
    | .full rules =>
      let (s2, upFseid) := createUpSession s req rules
      (s2, { header := hdr
             cause := .requestAccepted
             nodeId := s.nodeId
             upFseid := some upFseid
             acceptedRuleIds := rules.map PfcpRule.key })
    | .partly rules failed =>
      let (s2, upFseid) := createUpSession s req rules
      (s2, { header := hdr
             cause := .requestPartiallyAccepted
             nodeId := s.nodeId
             upFseid := some upFseid
             offendingRuleId := failed.head?
             acceptedRuleIds := rules.map PfcpRule.key
             failedRuleIds := failed })
    | .refused k =>
      (s, { header := hdr
            cause := .ruleError k.2
            nodeId := s.nodeId
            offendingRuleId := some k
            failedRuleIds := [k] })

/-- When both functions support PSUCC and a partial acceptance is possible (some operations
remain and the resulting rules are consistent), the failing rules are left out and the other
operations are applied. -/
@[req "REQ-29244-5.2.9-002"]
theorem admitOps_partly_of_possible (rules : List PfcpRule) (ops : List RuleUpdateOp)
    (invalid : List RuleKey) (k : RuleKey) (rest : List RuleKey)
    (hf : settle rules ops invalid = k :: rest)
    (hk : (keptOps ops (k :: rest)).isEmpty = false)
    (hc : rulesConsistent (mirrorOps rules ops (k :: rest)) = true) :
    admitOps true rules ops invalid =
      .partly (mirrorOps rules ops (k :: rest)) (k :: rest) := by
  unfold admitOps
  dsimp only
  rw [hf]
  simp [hk, hc]

/-- A partially accepted establishment request is answered with the cause "Request partially
accepted", which is only possible when both functions support PSUCC. -/
@[req "REQ-29244-8.2.1-004"]
theorem session_est_partly_cause (s : SessionProcState) (val : PfcpRule → Bool)
    (req : SessionEstReqMsg) (a : SessionAssocRecord) (rules : List PfcpRule)
    (failed : List RuleKey) (ha : assocLookup s.associations req.nodeId = some a)
    (h : admitOps (psuccWith s req.nodeId) [] (req.rules.map .create)
      ((req.rules.filter (fun r => !val r)).map PfcpRule.key) = .partly rules failed) :
    (handleUpSessionEstReq s val req).2.cause = .requestPartiallyAccepted ∧
      psuccWith s req.nodeId = true := by
  refine ⟨?_, (admitOps_partly h).1⟩
  unfold handleUpSessionEstReq
  dsimp only
  rw [ha]
  dsimp only
  rw [h]

/-- Whether the CP function takes a response with this cause as the success of its request. -/
def cpAcceptsCause (s : SessionProcState) (peer : NodeId) : PfcpSessCause → Bool
  | .requestAccepted => true
  | .requestPartiallyAccepted =>
    match assocLookup s.associations peer with
    | some a => a.peerFeatures.psucc && s.features.psucc
    | none => s.features.psucc
  | _ => false

/-- CP function handling of a PFCP Session Establishment Response. It must answer a pending
request of the session. On success the CP function keeps the UP F-SEID and the rules that
were created; otherwise it drops the session. -/
@[req "REQ-29244-6.3.2.2-004" "REQ-29244-5.2.9-004"]
def handleCpSessionEstResp (s : SessionProcState) (cpSeid : Seid)
    (resp : SessionEstRespMsg) : SessionProcState × Bool :=
  match assocLookup s.pendingOps (cpSeid, resp.header.sequence),
      assocLookup s.sessions cpSeid with
  | some ops, some ctx =>
    let abandoned : SessionProcState := { s with
      sessions := assocErase s.sessions cpSeid
      pendingOps := assocErase s.pendingOps (cpSeid, resp.header.sequence) }
    match cpAcceptsCause s resp.nodeId resp.cause, resp.upFseid with
    | true, some upFseid =>
      let ctx' := { ctx with
        remoteFseid := some upFseid
        rules := mirrorOps ctx.rules ops resp.failedRuleIds }
      ({ s with
         sessions := assocSet s.sessions cpSeid ctx'
         pendingOps := assocErase s.pendingOps (cpSeid, resp.header.sequence)
         continuedProcs := (cpSeid, msgTypeSessionEstResp) :: s.continuedProcs }, true)
    | _, _ => (abandoned, false)
  | _, _ => (s, false)

/-! ## Clause 6.3.3: PFCP Session Modification Procedure -/

/-- Check that a modification request does not contain multiple operations
targeting the same rule. -/
@[req "REQ-29244-6.3.3.2-006"]
def modOpsNoDuplicateRuleIds (ops : List RuleUpdateOp) : Bool :=
  decide (ops.map RuleUpdateOp.key).Nodup

/-- PFCP Session Modification Request message. -/
structure SessionModReqMsg where
  /-- PFCP header (session-related, targeting the UP F-SEID). -/
  header : Header
  /-- Target UP F-SEID identifying the session to modify. -/
  upFseid : FSeid
  /-- List of create/update/remove rule operations. -/
  ops : List RuleUpdateOp
  /-- True if every updated PDR PDI is complete (CP-side precondition). -/
  completePdiForPdrUpdates : Bool := true
  /-- URRs whose usage the CP function queries (Query URR). -/
  queryUrrs : List RuleId := []
  /-- Whether the usage of all URRs is queried (QAURR flag). -/
  queryAllUrrs : Bool := false
  deriving DecidableEq, Repr

/-- PFCP Session Modification Response message. -/
structure SessionModRespMsg where
  /-- PFCP header (session-related, matching request sequence number). -/
  header : Header
  /-- Outcome cause. -/
  cause : PfcpSessCause
  /-- UP Node ID. -/
  nodeId : NodeId
  /-- First offending rule on failure. -/
  offendingRuleId : Option RuleKey := none
  /-- Rules applied when partially accepted under PSUCC. -/
  appliedRuleIds : List RuleKey := []
  /-- Rules that failed when partially accepted under PSUCC. -/
  failedRuleIds : List RuleKey := []
  /-- Usage reports returned with the response. -/
  usageReports : List UsageReport := []
  deriving DecidableEq, Repr

/-- Whether the rules hold the URR `id`. -/
def hasUrr (rules : List PfcpRule) (id : RuleId) : Bool :=
  rules.any fun r => r.key == (.urr, id)

/-- Whether a PDR of the rules is associated to the URR `id`. -/
def pdrUsesUrr (rules : List PfcpRule) (id : RuleId) : Bool :=
  rules.any fun r => r.kind == .pdr && r.refs.contains (.urr, id)

/-- A modification removed the URR, or the last PDR associated to it. -/
@[req "REQ-29244-7.5.5.1-037"]
def urrReleased (before after : List PfcpRule) (id : RuleId) : Bool :=
  (hasUrr before id && !hasUrr after id) || (pdrUsesUrr before id && !pdrUsesUrr after id)

/-- Whether the UP function returns a pending usage report in the response to a modification:
its URR is queried, or it has been released and the measurement is not null. -/
@[req "REQ-29244-7.5.5.1-034" "REQ-29244-7.5.5.1-035" "REQ-29244-7.5.5.1-038"]
def reportedOnModification (queryAll : Bool) (query : List RuleId)
    (before after : List PfcpRule) (u : UsageReport) : Bool :=
  queryAll || query.contains u.urrId || (urrReleased before after u.urrId && u.volume != 0)

/-- Build a CP-initiated PFCP Session Modification Request, rejecting duplicate
Rule ID operations and incomplete PDI updates. The rules of the CP function change only when
the response accepts them. The model keeps one request at a time per session. -/
def buildCpSessionModReq (s : SessionProcState) (cpSeid : Seid) (ops : List RuleUpdateOp)
    (completePdi : Bool := true) (queryUrrs : List RuleId := []) (queryAllUrrs : Bool := false) :
    Option (SessionModReqMsg × SessionProcState) :=
  if !modOpsNoDuplicateRuleIds ops || !completePdi then none
  else if s.pendingOps.any (fun p => p.1.1 == cpSeid) then none
  else
    match assocLookup s.sessions cpSeid with
    | none => none
    | some ctx =>
      if ctx.locallyDeletedInUp then none
      else match ctx.remoteFseid with
      | none => none
      | some upFseid =>
        let (seq, s1) := s.allocSeq
        let hdr : Header :=
          { messageType := msgTypeSessionModReq, seid := some upFseid.seid, sequence := seq }
        some ({ header := hdr
                upFseid := upFseid
                ops := ops
                completePdiForPdrUpdates := completePdi
                queryUrrs := queryUrrs
                queryAllUrrs := queryAllUrrs },
          { s1 with pendingOps := assocSet s1.pendingOps (cpSeid, seq) ops })

/-- UP function handling of a PFCP Session Modification Request. A request for an unknown
session, for a rule that does not exist, or that would leave a dangling reference is
refused and changes nothing, unless Partial Success lets the other operations through. -/
@[req "REQ-29244-6.3.3.3-003" "REQ-29244-6.3.3.3-007" "REQ-29244-6.3.3.3-008"
  "REQ-29244-7.5.5.1-002"]
def handleUpSessionModReq (s : SessionProcState) (req : SessionModReqMsg)
    (validateRule : PfcpRule → Bool := fun _ => true) :
    SessionProcState × SessionModRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeSessionModResp
    (some (peerSeidOf s req.upFseid.seid)) req.header
  match assocLookup s.sessions req.upFseid.seid with
  | none =>
    (s, { header := hdr, cause := .sessionContextNotFound, nodeId := s.nodeId })
  | some ctx =>
    let invalid := req.ops.filterMap fun op =>
      match op with
      | .create r => if validateRule r then none else some r.key
      | _ => none
    let reported (rules : List PfcpRule) : UsageReport → Bool :=
      reportedOnModification req.queryAllUrrs req.queryUrrs ctx.rules rules
    let store (rules : List PfcpRule) : SessionProcState :=
      { s with sessions := assocSet s.sessions req.upFseid.seid
                 { ctx with
                   rules := rules
                   pendingUsageReports :=
                     ctx.pendingUsageReports.filter fun u => !reported rules u } }
    match admitOps (psuccWith s ctx.peer) ctx.rules req.ops invalid with
    | .full rules =>
      (store rules, { header := hdr
                      cause := .requestAccepted
                      nodeId := s.nodeId
                      appliedRuleIds := req.ops.map RuleUpdateOp.key
                      usageReports := ctx.pendingUsageReports.filter (reported rules) })
    | .partly rules failed =>
      (store rules, { header := hdr
                      cause := .requestPartiallyAccepted
                      nodeId := s.nodeId
                      offendingRuleId := failed.head?
                      appliedRuleIds := (keptOps req.ops failed).map RuleUpdateOp.key
                      failedRuleIds := failed
                      usageReports := ctx.pendingUsageReports.filter (reported rules) })
    | .refused k =>
      (s, { header := hdr
            cause := .ruleError k.2
            nodeId := s.nodeId
            offendingRuleId := some k
            failedRuleIds := [k] })

/-- CP function handling of a PFCP Session Modification Response. It must answer the pending
request of the session. On success the CP function applies the operations that did not fail
and records the usage reports; otherwise its rules stay as they were. -/
@[req "REQ-29244-6.3.3.2-008" "REQ-29244-5.2.9-004"]
def handleCpSessionModResp (s : SessionProcState) (cpSeid : Seid)
    (resp : SessionModRespMsg) : SessionProcState × Bool :=
  match assocLookup s.pendingOps (cpSeid, resp.header.sequence),
      assocLookup s.sessions cpSeid with
  | some ops, some ctx =>
    let done : SessionProcState :=
      { s with pendingOps := assocErase s.pendingOps (cpSeid, resp.header.sequence) }
    if cpAcceptsCause s resp.nodeId resp.cause then
      let ctx' := { ctx with rules := mirrorOps ctx.rules ops resp.failedRuleIds }
      ({ done with
         sessions := assocSet s.sessions cpSeid ctx'
         collectedUsageReports :=
           s.collectedUsageReports ++ resp.usageReports.map (fun u => (cpSeid, u))
         continuedProcs := (cpSeid, msgTypeSessionModResp) :: s.continuedProcs }, true)
    else (done, false)
  | _, _ => (s, false)

/-! ## Clause 6.3.4: PFCP Session Deletion Procedure -/

/-- PFCP Session Deletion Request message. -/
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
@[req "REQ-29244-6.3.4.2-002"]
def buildCpSessionDelReq (s : SessionProcState) (cpSeid : Seid) :
    Option (SessionDelReqMsg × SessionProcState) :=
  match assocLookup s.sessions cpSeid with
  | none => none
  | some ctx =>
    if ctx.locallyDeletedInUp then none
    else match ctx.remoteFseid with
    | none => none
    | some upFseid =>
      let (seq, s') := s.allocSeq
      let hdr : Header :=
        { messageType := msgTypeSessionDelReq, seid := some upFseid.seid, sequence := seq }
      some ({ header := hdr, upFseid := upFseid }, s')

/-- UP function handling of a PFCP Session Deletion Request.
Returns `sessionContextNotFound` and leaves state unchanged if the F-SEID is
unknown; otherwise deletes the session and rules and returns any pending usage reports. -/
@[req "REQ-29244-6.3.4.3-002" "REQ-29244-6.3.4.3-003" "REQ-29244-5.6.2-002"]
def handleUpSessionDelReq (s : SessionProcState) (req : SessionDelReqMsg) :
    SessionProcState × SessionDelRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeSessionDelResp
    (some (peerSeidOf s req.upFseid.seid)) req.header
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
def handleCpSessionDelResp (s : SessionProcState) (cpSeid : Seid)
    (resp : SessionDelRespMsg) : SessionProcState × Bool :=
  if resp.cause.isSuccess then
    ({ s with
       sessions := assocErase s.sessions cpSeid
       pendingOps := s.pendingOps.filter (fun p => p.1.1 != cpSeid)
       collectedUsageReports :=
         s.collectedUsageReports ++ resp.usageReports.map (fun u => (cpSeid, u))
       continuedProcs := (cpSeid, msgTypeSessionDelResp) :: s.continuedProcs
       deletedSessionsLog := cpSeid :: s.deletedSessionsLog }, true)
  else
    (s, false)

/-! ## Clause 6.3.5: PFCP Session Report Procedure -/

/-- PFCP Session Report Request message sent by the UP function. -/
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
@[req "REQ-29244-6.3.5.3-002" "REQ-29244-6.3.5.3-003"]
def handleCpSessionReportReq (s : SessionProcState) (req : SessionReportReqMsg) :
    SessionProcState × SessionReportRespMsg :=
  let hdr := buildMatchedResponseHeader msgTypeSessionReportResp
    (some (peerSeidOf s req.cpFseid.seid)) req.header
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
      collectedUsageReports :=
        s.collectedUsageReports ++ req.report.usageReports.map (fun u => (req.cpFseid.seid, u))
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
def seqUniqueInQueue (q : List PendingRequest) (seq : SeqNum) : Bool :=
  !(q.any (fun r => !r.acked && !r.failed && r.header.sequence == seq))

/-- Whether a sequence number is unused by every outstanding request sourced from the
local IP/UDP endpoint of `ep`, whatever the remote peer. -/
def seqUniqueAt (queues : List (PfcpEndpoint × List PendingRequest)) (ep : PfcpEndpoint)
    (seq : SeqNum) : Bool :=
  queues.all fun p => !(p.1.localIp == ep.localIp && p.1.localPort == ep.localPort) ||
    seqUniqueInQueue p.2 seq

/-- Enqueue an outgoing Request message for reliable delivery on `ep`, starting
timer `T1`. Allows multiple outstanding requests provided the sequence number is
unique for the local IP/UDP endpoint. -/
@[req "REQ-29244-6.4-001" "REQ-29244-6.4-003" "REQ-29244-6.4-004" "REQ-29244-6.4-005"]
def enqueueRequest (s : SessionProcState) (ep : PfcpEndpoint) (hdr : Header)
    (payload : List UInt8) (now : Nat) (t1 : Nat := 5) (n1 : Nat := 3) :
    Option SessionProcState :=
  let q := (assocLookup s.sendQueues ep).getD []
  if !seqUniqueAt s.sendQueues ep hdr.sequence then none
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
    some { s with
      sendQueues := assocSet s.sendQueues ep (q ++ [entry])
      seenResponses := s.seenResponses.filter (· != (ep, hdr.sequence)) }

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

/-- A response answers the request of its own sequence number. A Version Not Supported
Response may carry any sequence number, which the receiver ignores. -/
@[req "REQ-29244-7.2.2.2-003"]
def answersRequest (resp : Header) (requestSeq : Nat) : Bool :=
  resp.messageType == msgTypeVersionNotSupportedResp || resp.sequence == requestSeq

/-- Receive a Response message on endpoint `ep`.
- Duplicate responses are discarded.
- Unmatched responses (not matching an outstanding request) are discarded.
- Matching responses acknowledge and settle the outstanding request. A Version Not Supported
  Response settles every outstanding request to that endpoint, since the peer supports none. -/
def onReceiveResponse (s : SessionProcState) (ep : PfcpEndpoint) (respHdr : Header) :
    SessionProcState × Bool :=
  let key := (ep, respHdr.sequence)
  let vns := respHdr.messageType == msgTypeVersionNotSupportedResp
  if !vns && s.seenResponses.contains key then (s, false)
  else
    let q := (assocLookup s.sendQueues ep).getD []
    if !q.any (fun r => !r.acked && !r.failed && answersRequest respHdr r.header.sequence) then
      (s, false)
    else
      let q' := q.map fun r =>
        if !r.acked && !r.failed && answersRequest respHdr r.header.sequence then
          { r with acked := true }
        else r
      ({ s with
         sendQueues := assocSet s.sendQueues ep q'
         seenResponses := if vns then s.seenResponses else key :: s.seenResponses }, true)

/-! ## Clause 6.5: PFCP Messages Bundling -/

/-- Metadata describing a candidate PFCP message for bundling in one UDP/IP packet. -/
structure BundledMsgEntry where
  /-- PFCP header of the individual message. -/
  header : Header
  /-- Target peer IP address (F-SEID IP for session messages). -/
  peerIp : EntityAddr
  /-- Encoded information elements of the message. -/
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Check whether two peers have mutually enabled PFCP message bundling. -/
@[req "REQ-29244-6.5-002"]
def bundlingEnabledForPeer (s : SessionProcState) (peer : NodeId) : Bool :=
  match assocLookup s.associations peer with
  | some a => mutualBundling s a
  | none => false

/-- Check whether a list of candidate messages may be bundled together in one
UDP/IP packet:
- Both CP and UP must have indicated support for bundling.
- Node-related messages (`seid = none`) shall not be bundled.
- Session-related messages targeting different peer IP addresses shall not be bundled. -/
@[req "REQ-29244-6.5-004"]
def canBundleMessages (bundlingAllowed : Bool) (msgs : List BundledMsgEntry) : Bool :=
  if !bundlingAllowed then false
  else
    match msgs with
    | [] => true
    | first :: rest =>
      first.header.seid.isSome &&
      rest.all (fun m => m.header.seid.isSome && m.peerIp == first.peerIp)

/-- Build the UDP payload that bundles `msgs` for `peer`: nothing is built unless both
functions support bundling and the messages may share a packet. -/
def buildBundledPacket (s : SessionProcState) (peer : NodeId) (msgs : List BundledMsgEntry) :
    Option (List UInt8) :=
  if canBundleMessages (bundlingEnabledForPeer s peer) msgs then
    some (encodeBundle
      ((setFollowOn (msgs.map fun m => ⟨m.header, m.payload⟩)).map RawMessage.encode))
  else none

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
theorem cp_no_session_without_assoc (s : SessionProcState) (upPeer : NodeId)
    (hnone : assocLookup s.associations upPeer = none) :
    cpCanInitiateSession s upPeer = false := by
  simp [cpCanInitiateSession, hnone]

/-- With an established association, and while the UP function has not announced that it will
shut down, the CP function may establish a PFCP session on it. -/
@[req "REQ-29244-5.8.2-004"]
theorem cp_session_with_assoc (s : SessionProcState) (upPeer : NodeId) (rules : List PfcpRule)
    (ts : Bool) (hassoc : cpCanInitiateSession s upPeer = true)
    (hdrain : s.drainingPeers.contains upPeer = false) :
    (buildCpSessionEstReq s upPeer rules ts).isSome = true := by
  unfold buildCpSessionEstReq
  rw [hassoc, hdrain]
  rfl

/-- The CP initiated Association Setup provisions the UP function with the features of the CP
function: the UP function stores them for that CP function. -/
@[req "REQ-29244-5.8.2-002"]
theorem cpInitiatedAssocSetup_provisions_features (cp up : SessionProcState)
    (h : cp.supportedVersion = up.supportedVersion) :
    (assocLookup (cpInitiatedAssocSetup cp up).2.associations cp.nodeId).map (·.peerFeatures) =
      some cp.features := by
  simp [cpInitiatedAssocSetup, buildCpAssocSetupReq, handleUpAssocSetupReq, upStoreAssociation,
    SessionProcState.allocSeq, h, assocLookup_set_self]

/-- The CP function stops establishing new sessions in a UP function after it received a PFCP
Association Release Preparation Start indication from it, and after it sent one to it. -/
@[req "REQ-29244-5.18.1-003"]
theorem cp_no_session_after_releasePrep (s : SessionProcState) (rules : List PfcpRule)
    (ts : Bool) :
    (∀ (req : AssocUpdateReqMsg) (a : SessionAssocRecord),
      assocLookup s.associations req.nodeId = some a → req.releasePrepStart = true →
      buildCpSessionEstReq (handleCpAssocUpdateReq s req).1 req.nodeId rules ts = none) ∧
    (∀ (upPeer : NodeId) (other : Bool) (feats : Option SessFeatures) (msg : AssocUpdateReqMsg)
        (s' : SessionProcState),
      buildCpAssocUpdateReq s upPeer other feats true = some (msg, s') →
      msg.releasePrepStart = true →
      buildCpSessionEstReq s' upPeer rules ts = none) := by
  refine ⟨?_, ?_⟩
  · intro req a ha hp
    have hd : (handleCpAssocUpdateReq s req).1.drainingPeers.contains req.nodeId = true := by
      simp only [handleCpAssocUpdateReq, ha, hp, Bool.or_true, ite_true]
      split
      · assumption
      · simp
    simp only [buildCpSessionEstReq, hd, Bool.or_true, ite_true]
  · intro upPeer other feats msg s' hb hm
    have hd : s'.drainingPeers.contains upPeer = true := by
      unfold buildCpAssocUpdateReq at hb
      split at hb
      · cases hb
      · dsimp only at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨hmsg, hs⟩ := hb
        subst hmsg
        dsimp only at hm
        rw [← hs, hm]
        simp
    simp only [buildCpSessionEstReq, hd, Bool.or_true, ite_true]

/-- After the Association Setup, initiated by either side, the CP function holds the list of
features that the UP function supports. -/
@[req "REQ-29244-5.8.2-006"]
theorem assocSetup_updates_cp_with_up_features (cp up : SessionProcState)
    (h : cp.supportedVersion = up.supportedVersion) :
    (assocLookup (cpInitiatedAssocSetup cp up).1.associations up.nodeId).map (·.peerFeatures) =
        some up.features ∧
      ∀ (req : AssocSetupReqMsg) (up' : SessionProcState) (upIp : EntityAddr),
        buildUpAssocSetupReq up cp.nodeId = some (req, up') →
        (assocLookup (handleCpAssocSetupReq cp upIp req).1.associations up.nodeId).map
          (·.peerFeatures) = some up.features := by
  refine ⟨?_, ?_⟩
  · simp [cpInitiatedAssocSetup, buildCpAssocSetupReq, handleUpAssocSetupReq,
      handleCpAssocSetupResp, PfcpSessCause.isSuccess, SessionProcState.allocSeq,
      SessionProcState.dropSessions, h, assocLookup_set_self]
  · intro req up' upIp hb
    unfold buildUpAssocSetupReq at hb
    split at hb
    · cases hb
    · simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, _⟩ := hb
      simp [handleCpAssocSetupReq, upAssocSetupReqOptional, advertisedUpFeatures, h,
        assocLookup_set_self]

/-- A UP function with an association accepts the session related messages of that CP function:
an establishment and a modification whose rules it can all store, and the deletion of a session it
holds. -/
@[req "REQ-29244-5.8.2-008"]
theorem up_accepts_session_messages (s : SessionProcState) (valid : PfcpRule → Bool) :
    (∀ (req : SessionEstReqMsg) (a : SessionAssocRecord) (rules : List PfcpRule),
      assocLookup s.associations req.nodeId = some a →
      admitOps (psuccWith s req.nodeId) [] (req.rules.map .create)
        ((req.rules.filter fun r => !valid r).map PfcpRule.key) = .full rules →
      (handleUpSessionEstReq s valid req).2.cause = .requestAccepted) ∧
    (∀ (req : SessionModReqMsg) (ctx : SessionContext) (rules : List PfcpRule),
      assocLookup s.sessions req.upFseid.seid = some ctx →
      admitOps (psuccWith s ctx.peer) ctx.rules req.ops
        (req.ops.filterMap fun op => match op with
          | .create r => if valid r then none else some r.key
          | _ => none) = .full rules →
      (handleUpSessionModReq s req valid).2.cause = .requestAccepted) ∧
    (∀ (req : SessionDelReqMsg) (ctx : SessionContext),
      assocLookup s.sessions req.upFseid.seid = some ctx →
      (handleUpSessionDelReq s req).2.cause = .requestAccepted) := by
  refine ⟨?_, ?_, ?_⟩
  · intro req a rules ha hadm
    simp only [handleUpSessionEstReq, ha, hadm]
  · intro req ctx rules hc hadm
    simp only [handleUpSessionModReq, hc, hadm]
  · intro req ctx hc
    simp only [handleUpSessionDelReq, hc]

/-- A protocol version mismatch in CP-initiated Association Setup triggers a
Version Not Supported Response echoing the request sequence number. -/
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
theorem cp_assoc_setup_version_mismatch (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (hmis : req.protocolVersion ≠ s.supportedVersion) :
    let (s', out) := handleCpAssocSetupReq s ip req none
    s' = s ∧
    out = .versionNotSupported
      { header := buildMatchedResponseHeader msgTypeVersionNotSupportedResp none req.header } := by
  have hb : (req.protocolVersion != s.supportedVersion) = true := by
    simp [hmis]
  simp [handleCpAssocSetupReq, hb]

/-- A UP-initiated Association Setup never deletes sessions on the CP side, whatever Recovery
Time Stamp it carries (TS 23.007 clause 19A). -/
theorem cp_assoc_setup_keeps_sessions (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (cause : Option PfcpSessCause) :
    (handleCpAssocSetupReq s ip req cause).1.sessions = s.sessions := by
  unfold handleCpAssocSetupReq
  split
  · rfl
  · cases cause <;> rfl

/-- Re-establishing an existing association without Session Retention Information
deletes all sessions belonging to that association and sets `psrei = false`. -/
theorem assoc_setup_overwrite_deletes_without_retention (s : SessionProcState)
    (ip : EntityAddr) (req : AssocSetupReqMsg) (oldAssoc : SessionAssocRecord)
    (hver : req.protocolVersion = s.supportedVersion)
    (hold : assocLookup s.associations req.nodeId = some oldAssoc)
    (hnoret : req.retentionInfo = none) :
    let (s', out) := handleUpAssocSetupReq s ip req none
    s'.sessions = s.sessions.filter (fun p => p.2.peer != req.nodeId) ∧
    ∃ r, out = .setupResponse r ∧ r.psrei = false ∧ r.cause = .requestAccepted := by
  simp [handleUpAssocSetupReq, hver, hold, hnoret, filterSessionsForRetention, keptByRetention]

/-- Accepted UP Association Setup stores the peer Node ID and responds with
success cause and the UP node's ID. -/
@[req "REQ-29244-6.2.6.2.2-002" "REQ-29244-6.2.6.2.2-003" "REQ-29244-6.2.6.2.2-004"]
theorem handleUpAssocSetupReq_stores_peer (s : SessionProcState) (ip : EntityAddr)
    (req : AssocSetupReqMsg) (hver : req.protocolVersion = s.supportedVersion) :
    let (s', out) := handleUpAssocSetupReq s ip req none
    (assocLookup s'.associations req.nodeId).isSome = true ∧
    ∃ r, out = .setupResponse r ∧ r.cause = .requestAccepted ∧ r.nodeId = s.nodeId := by
  simp [handleUpAssocSetupReq, upStoreAssociation, hver, assocLookup_set_self]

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
@[req "REQ-29244-6.2.6.2.2-015"]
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
@[req "REQ-29244-5.18.1-010"]
theorem handleCpAssocUpdateReq_urss_triggers_release (s : SessionProcState)
    (req : AssocUpdateReqMsg) (a : SessionAssocRecord)
    (hknown : assocLookup s.associations req.nodeId = some a)
    (hurss : req.urssFlag = true)
    (hcpf : s.features.epfar = true)
    (hupf : (req.features.getD a.peerFeatures).epfar = true) :
    (handleCpAssocUpdateReq s req).2.cause = .requestAccepted ∧
      (handleCpAssocUpdateReq s req).1.pendingAssocReleases.contains req.nodeId = true := by
  unfold handleCpAssocUpdateReq
  simp only [hknown, hurss, mutualEpfar, hcpf, hupf, Bool.and_self, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  by_cases hc : req.nodeId ∈ s.pendingAssocReleases <;> simp [hc]

/-- With EPFAR on both sides and `URSS` set by the UP function, the CP function answers with
success and then has a PFCP Association Release Request to send. -/
@[req "REQ-29244-6.2.7.3.2-009" "REQ-29244-5.18.1-011"]
theorem urss_update_starts_release (s : SessionProcState) (req : AssocUpdateReqMsg)
    (a : SessionAssocRecord) (hknown : assocLookup s.associations req.nodeId = some a)
    (hurss : req.urssFlag = true) (hcpf : s.features.epfar = true)
    (hupf : (req.features.getD a.peerFeatures).epfar = true) :
    (handleCpAssocUpdateReq s req).2.cause = .requestAccepted ∧
      (nextAssocReleaseReq (handleCpAssocUpdateReq s req).1 req.nodeId).isSome = true := by
  have h := handleCpAssocUpdateReq_urss_triggers_release s req a hknown hurss hcpf hupf
  exact ⟨h.1, by simp only [nextAssocReleaseReq, h.2, ↓reduceIte, Option.isSome_some]⟩

/-- Once the UP function has requested a release with a Graceful Release Period, the CP function
creates no new PFCP session in it. -/
@[req "REQ-29244-6.2.7.3.2-007"]
theorem no_session_during_graceful_release (s : SessionProcState) (req : AssocUpdateReqMsg)
    (a : SessionAssocRecord) (hknown : assocLookup s.associations req.nodeId = some a)
    (hg : req.gracefulReleasePeriod.isSome = true) (rules : List PfcpRule) (rts : Bool) :
    buildCpSessionEstReq (handleCpAssocUpdateReq s req).1 req.nodeId rules rts = none := by
  have hd : (handleCpAssocUpdateReq s req).1.drainingPeers.contains req.nodeId = true := by
    unfold handleCpAssocUpdateReq
    simp only [hknown, hg, Bool.or_true, Bool.true_or, ite_true]
    by_cases hc : req.nodeId ∈ s.drainingPeers <;> simp [hc]
  simp only [buildCpSessionEstReq, hd, Bool.or_true, ↓reduceIte]

/-- The Association Update procedure may be initiated by the UP function or by the CP function,
to update the supported features of the UP function. -/
@[req "REQ-29244-6.2.7.1-002"]
theorem assocUpdate_either_side (sUp sCp : SessionProcState) (cpPeer upPeer : NodeId)
    (a b : SessionAssocRecord) (ha : assocLookup sUp.associations cpPeer = some a)
    (hb : assocLookup sCp.associations upPeer = some b) (f : SessFeatures) :
    (buildUpAssocUpdateReq sUp cpPeer (newFeatures := some f)).map (·.1.features) =
        some (some f) ∧
      (buildCpAssocUpdateReq sCp upPeer false (newFeatures := some f)).map (·.1.features) =
        some (some f) := by
  simp [buildUpAssocUpdateReq, buildCpAssocUpdateReq, ha, hb]

/-- Once the non-zero usage reports of all the sessions affected by the release have been sent,
the UP function sends an Association Update Request with the `URSS` flag set. -/
def sendUrssWhenReported (s : SessionProcState) (cpPeer : NodeId) :
    Option (AssocUpdateReqMsg × SessionProcState) :=
  if s.sessions.all (fun p => p.2.peer != cpPeer || !s.pendingEpfarReports.contains p.1) then
    buildUpAssocUpdateReq s cpPeer (urssFlag := true)
  else none

@[req "REQ-29244-6.2.7.3.1-003"]
theorem sendUrssWhenReported_sets_urss (s : SessionProcState) (cpPeer : NodeId)
    (a : SessionAssocRecord) (ha : assocLookup s.associations cpPeer = some a)
    (hm : mutualEpfar s a = true)
    (hr : s.sessions.all (fun p =>
      p.2.peer != cpPeer || !s.pendingEpfarReports.contains p.1) = true) :
    (sendUrssWhenReported s cpPeer).map (·.1.urssFlag) = some true := by
  unfold sendUrssWhenReported buildUpAssocUpdateReq
  simp only [hr, ha, hm, Bool.and_self, ↓reduceIte, Option.map_some]

/-- A UP function that requested a release, with a Graceful Release Period or `URSS` set, and
receives no Release Request before the timer expires may release the association locally
(`releaseLocally`), behaving as if the Release Request had been received. -/
@[req "REQ-29244-6.2.7.3.1-005"]
def upLocalRelease (s : SessionProcState) (cpPeer : NodeId) (sent : AssocUpdateReqMsg)
    (timerExpired releaseLocally : Bool) : SessionProcState :=
  if (sent.gracefulReleasePeriod.isSome || sent.urssFlag) && releaseLocally then
    upAssocReleaseOnTimerExpiry s cpPeer timerExpired
  else s

/-- `buildCpSessionModReq` rejects modification requests with duplicate Rule IDs. -/
@[req "REQ-29244-6.3.3.2-006"]
theorem buildCpSessionModReq_rejects_dup (s : SessionProcState) (cpSeid : Seid)
    (ops : List RuleUpdateOp) (completePdi : Bool) (queryUrrs : List RuleId)
    (queryAllUrrs : Bool) (hdup : modOpsNoDuplicateRuleIds ops = false) :
    buildCpSessionModReq s cpSeid ops completePdi queryUrrs queryAllUrrs = none := by
  simp [buildCpSessionModReq, hdup]

/-- Under MPAS, when another association of the SMF set remains, UP Association Release keeps
every session and hands those of the released SMF over to that association. -/
theorem up_assoc_release_mpas_preserves_sessions (s : SessionProcState)
    (req : AssocReleaseReqMsg) (next : NodeId)
    (hmpas : smfSetSuccessor s req.nodeId = some next) :
    let (s', resp) := handleUpAssocReleaseReq s req
    s'.sessions.map Prod.fst = s.sessions.map Prod.fst ∧
    s'.sessions.map (·.2.rules) = s.sessions.map (·.2.rules) ∧
    resp.cause = .requestAccepted ∧
    resp.header.sequence = req.header.sequence := by
  simp only [handleUpAssocReleaseReq, hmpas, buildMatchedResponseHeader, List.map_map]
  refine ⟨?_, ?_, trivial, trivial⟩ <;>
  · apply List.map_congr_left
    intro p _
    simp only [Function.comp]
    split <;> rfl

/-- Under MPAS the UP function moves every session of the released SMF to the remaining
association of the SMF set. -/
@[req "REQ-29244-5.22.3-011"]
theorem up_assoc_release_mpas_moves_sessions (s : SessionProcState)
    (req : AssocReleaseReqMsg) (next : NodeId)
    (hmpas : smfSetSuccessor s req.nodeId = some next)
    (p : Seid × SessionContext) (hp : p ∈ s.sessions) (hpeer : p.2.peer = req.nodeId) :
    (p.1, { p.2 with peer := next }) ∈ (handleUpAssocReleaseReq s req).1.sessions := by
  simp only [handleUpAssocReleaseReq, hmpas]
  exact List.mem_map.mpr ⟨p, hp, by simp [hpeer]⟩

/-- Otherwise UP Association Release deletes all the sessions of the released peer. -/
@[req "REQ-29244-5.22.3-012"]
theorem up_assoc_release_deletes_sessions (s : SessionProcState)
    (req : AssocReleaseReqMsg)
    (hnompas : smfSetSuccessor s req.nodeId = none) :
    let (s', resp) := handleUpAssocReleaseReq s req
    s'.sessions = s.sessions.filter (fun p => p.2.peer != req.nodeId) ∧
    resp.cause = .requestAccepted ∧
    resp.header.sequence = req.header.sequence := by
  simp [handleUpAssocReleaseReq, hnompas, buildMatchedResponseHeader,
    SessionProcState.dropSessions]

/-- CP Association Release Response deletes local sessions iff MPAS does not
preserve them (when the cause is success). -/
theorem cp_assoc_release_resp_mpas (s : SessionProcState) (resp : AssocReleaseRespMsg)
    (other : Bool) (hsuc : resp.cause = .requestAccepted)
    (hmpas : shouldPreserveSessionsOnRelease s resp.nodeId other = true) :
    (handleCpAssocReleaseResp s resp other).sessions = s.sessions := by
  simp [handleCpAssocReleaseResp, hsuc, PfcpSessCause.isSuccess, hmpas]

/-- The SMF and the UPF keep the sessions served over an association released under MPAS while
another association of the SMF set remains. -/
@[req "REQ-29244-6.2.8.1-004" "REQ-29244-5.22.3-010"]
theorem mpas_release_keeps_sessions (sCp sUp : SessionProcState) (resp : AssocReleaseRespMsg)
    (req : AssocReleaseReqMsg) (other : Bool) (next : NodeId)
    (hsuc : resp.cause = .requestAccepted)
    (hcp : shouldPreserveSessionsOnRelease sCp resp.nodeId other = true)
    (hup : smfSetSuccessor sUp req.nodeId = some next) :
    (handleCpAssocReleaseResp sCp resp other).sessions = sCp.sessions ∧
      (handleUpAssocReleaseReq sUp req).1.sessions.map Prod.fst = sUp.sessions.map Prod.fst :=
  ⟨cp_assoc_release_resp_mpas sCp resp other hsuc hcp,
    (up_assoc_release_mpas_preserves_sessions sUp req next hup).1⟩

/-- UP Node Report Response echoes the request sequence number, and accepts the report of an
associated UP function. -/
theorem node_report_resp_matches_seq (s : SessionProcState) (req : NodeReportReqMsg)
    (a : SessionAssocRecord) (h : assocLookup s.associations req.nodeId = some a) :
    let (_, resp) := handleCpNodeReportReq s req
    resp.header.sequence = req.header.sequence ∧ resp.cause = .requestAccepted := by
  simp [handleCpNodeReportReq, buildMatchedResponseHeader, h]

/-- A node report from a UP function without association is refused and not recorded. -/
theorem node_report_without_association (s : SessionProcState) (req : NodeReportReqMsg)
    (h : assocLookup s.associations req.nodeId = none) :
    (handleCpNodeReportReq s req).1 = s ∧
      (handleCpNodeReportReq s req).2.cause = noAssociationCause := by
  simp [handleCpNodeReportReq, h]

/-- `settle` only adds failed rules to those it is given. -/
theorem settle_prefix (rules : List PfcpRule) (ops : List RuleUpdateOp)
    (failed : List RuleKey) : failed <+: settle rules ops failed := by
  induction failed using settle.induct rules ops with
  | case1 failed h => rw [settle, dite_eq_left h]; exact List.prefix_rfl
  | case2 failed h ih =>
    rw [settle, dite_eq_right h]
    exact (List.prefix_append _ _).trans ih

/-- Without Partial Success, one rule that cannot be stored refuses the whole request. -/
theorem admitOps_refused_of_invalid (rules : List PfcpRule) (ops : List RuleUpdateOp)
    (k : RuleKey) (rest : List RuleKey) :
    ∃ k', admitOps false rules ops (k :: rest) = .refused k' := by
  obtain ⟨t, ht⟩ := settle_prefix rules ops (k :: rest)
  refine ⟨k, ?_⟩
  unfold admitOps
  dsimp only
  rw [← ht]
  simp

/-- Unless the CP function and the UP function both support PSUCC, one rule that cannot be
stored refuses the request, whether it establishes or modifies a session. -/
@[req "REQ-29244-5.2.9-005"]
theorem request_refused_without_psucc (s : SessionProcState) (peer : NodeId)
    (rules : List PfcpRule) (ops : List RuleUpdateOp) (k : RuleKey) (rest : List RuleKey)
    (h : psuccWith s peer = false) :
    ∃ k', admitOps (psuccWith s peer) rules ops (k :: rest) = .refused k' := by
  rw [h]
  exact admitOps_refused_of_invalid rules ops k rest

/-- UP Session Establishment creates no session context and leaves the state unchanged when
a rule cannot be stored and Partial Success is not in use. -/
theorem session_est_rejected_no_context (s : SessionProcState) (val : PfcpRule → Bool)
    (req : SessionEstReqMsg) (bad : PfcpRule) (hmem : bad ∈ req.rules)
    (hbad : val bad = false) (hnopsucc : psuccWith s req.nodeId = false) :
    let (s', resp) := handleUpSessionEstReq s val req
    s' = s ∧
    resp.upFseid = none ∧
    resp.header.sequence = req.header.sequence := by
  have hne : (req.rules.filter (fun r => !val r)).map PfcpRule.key ≠ [] := by
    simp only [ne_eq, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    exact fun h => h bad hmem (by simp [hbad])
  obtain ⟨k, rest, hk⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨k', hk'⟩ := admitOps_refused_of_invalid [] (req.rules.map .create) k rest
  unfold handleUpSessionEstReq
  dsimp only
  cases assocLookup s.associations req.nodeId with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some a =>
    dsimp only
    rw [hnopsucc, hk, hk']
    exact ⟨rfl, rfl, rfl⟩

/-- Without Partial Success, a request to create a rule that cannot be stored is answered with
"Rule creation/modification Failure", for an establishment as for a modification. -/
@[req "REQ-29244-8.2.1-016"]
theorem rule_failure_cause (s : SessionProcState) (val : PfcpRule → Bool) (bad : PfcpRule)
    (hbad : val bad = false) :
    (∀ req : SessionEstReqMsg, assocLookup s.associations req.nodeId ≠ none → bad ∈ req.rules →
      psuccWith s req.nodeId = false →
      ∃ id, (handleUpSessionEstReq s val req).2.cause = .ruleError id) ∧
    (∀ (req : SessionModReqMsg) (ctx : SessionContext),
      assocLookup s.sessions req.upFseid.seid = some ctx → .create bad ∈ req.ops →
      psuccWith s ctx.peer = false →
      ∃ id, (handleUpSessionModReq s req val).2.cause = .ruleError id) := by
  constructor
  · intro req hassoc hmem hno
    have hne : (req.rules.filter (fun r => !val r)).map PfcpRule.key ≠ [] := by
      simp only [ne_eq, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      exact fun h => h bad hmem (by simp [hbad])
    obtain ⟨k, rest, hk⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨k', hk'⟩ := admitOps_refused_of_invalid [] (req.rules.map .create) k rest
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hassoc
    refine ⟨k'.2, ?_⟩
    unfold handleUpSessionEstReq
    simp only [ha, hno, hk, hk']
  · intro req ctx hctx hmem hno
    unfold handleUpSessionModReq
    simp only [hctx]
    generalize hinv : req.ops.filterMap _ = invalid
    have hin : bad.key ∈ invalid := by
      rw [← hinv]
      exact List.mem_filterMap.2 ⟨.create bad, hmem, by simp [hbad]⟩
    obtain ⟨k, rest, hk⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hin)
    obtain ⟨k', hk'⟩ := admitOps_refused_of_invalid ctx.rules req.ops k rest
    refine ⟨k'.2, ?_⟩
    simp only [hno, hk, hk']

/-- A CP function without association cannot create a session. -/
theorem session_est_without_association (s : SessionProcState) (val : PfcpRule → Bool)
    (req : SessionEstReqMsg) (h : assocLookup s.associations req.nodeId = none) :
    (handleUpSessionEstReq s val req).1 = s ∧
      (handleUpSessionEstReq s val req).2.cause = noAssociationCause := by
  simp [handleUpSessionEstReq, h]

/-- Allocating a fresh SEID produces an identifier not already present in `s.sessions`. -/
theorem allocFreshSeid_not_in_sessions (s : SessionProcState) :
    (s.allocFreshSeid).1.seid ∉ s.sessions.map Prod.fst :=
  freshSeidNotIn_not_mem s.sessions s.nextSeid

/-- Storing a new session keeps the SEIDs unique, globally and per association. -/
theorem createUpSession_preserves_seid_uniqueness (s : SessionProcState)
    (req : SessionEstReqMsg) (rules : List PfcpRule)
    (hnd : (s.sessions.map Prod.fst).Nodup) :
    ((createUpSession s req rules).1.sessions.map Prod.fst).Nodup ∧
    seidsUniquePerAssoc (createUpSession s req rules).1.sessions req.nodeId := by
  have h : ((createUpSession s req rules).1.sessions.map Prod.fst).Nodup := by
    unfold createUpSession SessionProcState.allocFreshSeid
    exact assocSet_map_fst_nodup s.sessions _ _ hnd
  exact ⟨h, seidsUniquePerAssoc_of_nodup _ _ h⟩

/-- UP Session Modification rejects an unknown F-SEID with `sessionContextNotFound`
and leaves the state completely unchanged. -/
@[req "REQ-29244-6.3.3.3-002"]
theorem session_mod_unknown_rejected (s : SessionProcState) (req : SessionModReqMsg)
    (hunk : assocLookup s.sessions req.upFseid.seid = none) :
    let (s', resp) := handleUpSessionModReq s req
    s' = s ∧
    resp.cause = .sessionContextNotFound ∧
    resp.header.sequence = req.header.sequence := by
  simp [handleUpSessionModReq, hunk, buildMatchedResponseHeader]

/-- A node that receives a request for a session it does not hold answers
"Session context not found" with SEID 0 in the header. -/
@[req "REQ-29244-7.2.2.4.2-003"]
theorem unknown_session_responses (s : SessionProcState) :
    (∀ (m : SessionModReqMsg) (validate : PfcpRule → Bool),
      assocLookup s.sessions m.upFseid.seid = none →
      (handleUpSessionModReq s m validate).2.cause = .sessionContextNotFound ∧
      (handleUpSessionModReq s m validate).2.header.seid = some 0) ∧
    (∀ d : SessionDelReqMsg, assocLookup s.sessions d.upFseid.seid = none →
      (handleUpSessionDelReq s d).2.cause = .sessionContextNotFound ∧
      (handleUpSessionDelReq s d).2.header.seid = some 0) ∧
    (∀ r : SessionReportReqMsg, assocLookup s.sessions r.cpFseid.seid = none →
      (handleCpSessionReportReq s r).2.cause = .sessionContextNotFound ∧
      (handleCpSessionReportReq s r).2.header.seid = some 0) := by
  refine ⟨fun m validate h => ?_, fun d h => ?_, fun r h => ?_⟩
  · simp [handleUpSessionModReq, h, buildMatchedResponseHeader, peerSeidOf]
  · simp [handleUpSessionDelReq, h, buildMatchedResponseHeader, peerSeidOf]
  · simp [handleCpSessionReportReq, h, buildMatchedResponseHeader, peerSeidOf]

/-- While the peer's SEID is not available (session establishment, unknown session, or no
F-SEID received), the header still has the SEID field, with value 0. -/
@[req "REQ-29244-7.2.2.4.1-021"]
theorem unavailable_peer_seid_sent_as_zero (s : SessionProcState) :
    (∀ (p : NodeId) (rules : List PfcpRule) (rts : Bool) (m : SessionEstReqMsg)
      (s' : SessionProcState),
      buildCpSessionEstReq s p rules rts = some (m, s') → m.header.seid = some 0) ∧
    (∀ (m : SessionModReqMsg) (validate : PfcpRule → Bool),
      (assocLookup s.sessions m.upFseid.seid).bind (·.remoteFseid) = none →
      (handleUpSessionModReq s m validate).2.header.seid = some 0) ∧
    (∀ d : SessionDelReqMsg,
      (assocLookup s.sessions d.upFseid.seid).bind (·.remoteFseid) = none →
      (handleUpSessionDelReq s d).2.header.seid = some 0) ∧
    (∀ r : SessionReportReqMsg,
      (assocLookup s.sessions r.cpFseid.seid).bind (·.remoteFseid) = none →
      (handleCpSessionReportReq s r).2.header.seid = some 0) := by
  refine ⟨fun p rules rts m s' h => ?_, fun m validate h => ?_, fun d h => ?_, fun r h => ?_⟩
  · unfold buildCpSessionEstReq at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
  · have hz : peerSeidOf s m.upFseid.seid = 0 := by simp [peerSeidOf, h]
    unfold handleUpSessionModReq
    dsimp only
    rw [hz]
    split
    · rfl
    · split <;> rfl
  · have hz : peerSeidOf s d.upFseid.seid = 0 := by simp [peerSeidOf, h]
    unfold handleUpSessionDelReq
    dsimp only
    rw [hz]
    split <;> rfl
  · have hz : peerSeidOf s r.cpFseid.seid = 0 := by simp [peerSeidOf, h]
    unfold handleCpSessionReportReq
    dsimp only
    rw [hz]
    split <;> rfl

/-- Every session related message the procedures send has the SEID field, so its S flag is 1. -/
@[req "REQ-29244-7.2.2.4.1-006"]
theorem session_messages_set_s_flag (s : SessionProcState) :
    (∀ (p : NodeId) (rules : List PfcpRule) (rts : Bool) (m : SessionEstReqMsg)
      (s' : SessionProcState),
      buildCpSessionEstReq s p rules rts = some (m, s') → m.header.seid.isSome = true) ∧
    (∀ (validate : PfcpRule → Bool) (m : SessionEstReqMsg),
      (handleUpSessionEstReq s validate m).2.header.seid.isSome = true) ∧
    (∀ (k : Seid) (ops : List RuleUpdateOp) (pdi : Bool) (q : List RuleId) (all : Bool)
      (m : SessionModReqMsg) (s' : SessionProcState),
      buildCpSessionModReq s k ops pdi q all = some (m, s') → m.header.seid.isSome = true) ∧
    (∀ (m : SessionModReqMsg) (validate : PfcpRule → Bool),
      (handleUpSessionModReq s m validate).2.header.seid.isSome = true) ∧
    (∀ (k : Seid) (m : SessionDelReqMsg) (s' : SessionProcState),
      buildCpSessionDelReq s k = some (m, s') → m.header.seid.isSome = true) ∧
    (∀ d : SessionDelReqMsg, (handleUpSessionDelReq s d).2.header.seid.isSome = true) ∧
    (∀ (k : Seid) (rep : SessionReportInfo) (psdbu : Bool) (m : SessionReportReqMsg)
      (s' : SessionProcState),
      buildUpSessionReportReq s k rep psdbu = some (m, s') → m.header.seid.isSome = true) ∧
    (∀ r : SessionReportReqMsg, (handleCpSessionReportReq s r).2.header.seid.isSome = true) := by
  refine ⟨fun p rules rts m s' h => ?_, fun validate m => ?_, fun k ops pdi q all m s' h => ?_,
    fun m validate => ?_, fun k m s' h => ?_, fun d => ?_, fun k rep psdbu m s' h => ?_,
    fun r => ?_⟩
  · unfold buildCpSessionEstReq at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      rfl
  · unfold handleUpSessionEstReq
    dsimp only
    split
    · rfl
    · split <;> rfl
  · unfold buildCpSessionModReq at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  · unfold handleUpSessionModReq
    dsimp only
    split
    · rfl
    · split <;> rfl
  · unfold buildCpSessionDelReq at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  · unfold handleUpSessionDelReq
    dsimp only
    split <;> rfl
  · unfold buildUpSessionReportReq at h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  · unfold handleCpSessionReportReq
    dsimp only
    split <;> rfl

/-- With EPFAR supported by both functions, a Session Report Request with PSDBU makes the CP
function consider the session deleted in the UP function: it builds no further request
for it. -/
@[req "REQ-29244-6.3.5.3-004"]
theorem psdbu_report_ends_cp_requests (s : SessionProcState) (req : SessionReportReqMsg)
    (ctx : SessionContext) (a : SessionAssocRecord)
    (hs : assocLookup s.sessions req.cpFseid.seid = some ctx)
    (ha : assocLookup s.associations ctx.peer = some a)
    (he : mutualEpfar s a = true) (hp : req.psdbu = true)
    (ops : List RuleUpdateOp) (pdi : Bool) (q : List RuleId) (all : Bool) :
    buildCpSessionModReq (handleCpSessionReportReq s req).1 req.cpFseid.seid ops pdi q all
        = none ∧
      buildCpSessionDelReq (handleCpSessionReportReq s req).1 req.cpFseid.seid = none := by
  have hl : assocLookup (handleCpSessionReportReq s req).1.sessions req.cpFseid.seid
      = some { ctx with locallyDeletedInUp := true } := by
    simp [handleCpSessionReportReq, hs, ha, he, hp, assocLookup_set_self]
  constructor
  · unfold buildCpSessionModReq
    rw [hl]
    simp
  · unfold buildCpSessionDelReq
    rw [hl]
    simp

/-- An accepted modification returns every queried usage report that is pending. -/
@[req "REQ-29244-7.5.5.1-036"]
theorem session_mod_returns_queried_usage (s : SessionProcState) (req : SessionModReqMsg)
    (validate : PfcpRule → Bool) (ctx : SessionContext) (u : UsageReport)
    (hctx : assocLookup s.sessions req.upFseid.seid = some ctx)
    (hsuc : (handleUpSessionModReq s req validate).2.cause.isSuccess = true)
    (hu : u ∈ ctx.pendingUsageReports)
    (hq : req.queryAllUrrs = true ∨ u.urrId ∈ req.queryUrrs) :
    u ∈ (handleUpSessionModReq s req validate).2.usageReports := by
  have hr : ∀ rules,
      reportedOnModification req.queryAllUrrs req.queryUrrs ctx.rules rules u = true := by
    intro rules
    rcases hq with h | h <;> simp [reportedOnModification, h]
  unfold handleUpSessionModReq at hsuc ⊢
  simp only [hctx] at hsuc ⊢
  split at hsuc
  · simp only [List.mem_filter]; exact ⟨hu, hr _⟩
  · simp only [List.mem_filter]; exact ⟨hu, hr _⟩
  · simp [PfcpSessCause.isSuccess] at hsuc

/-- Whatever the rule checks, a rejected UP Session Modification of a known session discards
all the updates, keeps the existing session context untouched and names the failing rule. -/
@[req "REQ-29244-6.3.3.3-004" "REQ-29244-6.3.3.3-005"]
theorem session_mod_rejected_keeps_context (s : SessionProcState) (req : SessionModReqMsg)
    (validate : PfcpRule → Bool) (ctx : SessionContext)
    (hctx : assocLookup s.sessions req.upFseid.seid = some ctx)
    (hacc : (handleUpSessionModReq s req validate).2.cause ≠ .requestAccepted)
    (hpart : (handleUpSessionModReq s req validate).2.cause ≠ .requestPartiallyAccepted) :
    (handleUpSessionModReq s req validate).1 = s ∧
    ∃ bad : RuleKey, (handleUpSessionModReq s req validate).2.cause = .ruleError bad.2 ∧
      (handleUpSessionModReq s req validate).2.offendingRuleId = some bad := by
  unfold handleUpSessionModReq at hacc hpart ⊢
  simp only [hctx] at hacc hpart ⊢
  split at hacc
  · exact absurd rfl hacc
  · rename_i hr
    simp [hr] at hpart
  · rename_i k hk
    exact ⟨rfl, k, rfl, rfl⟩

/-- A Modification or Deletion Request for an F-SEID that the UP function does not hold is
answered with "Session context not found". -/
@[req "REQ-29244-8.2.1-008"]
theorem unknown_fseid_cause (s : SessionProcState) (m : SessionModReqMsg) (d : SessionDelReqMsg)
    (hm : assocLookup s.sessions m.upFseid.seid = none)
    (hd : assocLookup s.sessions d.upFseid.seid = none) :
    (handleUpSessionModReq s m).2.cause = .sessionContextNotFound ∧
      (handleUpSessionDelReq s d).2.cause = .sessionContextNotFound := by
  simp [handleUpSessionModReq, handleUpSessionDelReq, hm, hd]

/-- A PFCP session is deleted by the UP function only if it exists in `s.sessions`;
unknown F-SEIDs return `sessionContextNotFound` and leave state unchanged. -/
@[req "REQ-29244-6.3.4.3-002"]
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
theorem session_deleted_removes_entry (s : SessionProcState) (req : SessionDelReqMsg)
    (ctx : SessionContext)
    (hnd : (s.sessions.map Prod.fst).Nodup)
    (hex : assocLookup s.sessions req.upFseid.seid = some ctx) :
    assocLookup (handleUpSessionDelReq s req).1.sessions req.upFseid.seid = none := by
  simp [handleUpSessionDelReq, hex, assocLookup_erase_self_nodup _ _ hnd]

/-- CP Session Report handling rejects unknown F-SEIDs with `sessionContextNotFound`. -/
@[req "REQ-29244-6.3.5.3-002"]
theorem session_report_unknown_rejected (s : SessionProcState) (req : SessionReportReqMsg)
    (hunk : assocLookup s.sessions req.cpFseid.seid = none) :
    let (s', resp) := handleCpSessionReportReq s req
    s' = s ∧
    resp.cause = .sessionContextNotFound ∧
    resp.header.sequence = req.header.sequence := by
  simp [handleCpSessionReportReq, hunk, buildMatchedResponseHeader]

/-- `buildMatchedResponseHeader` always copies the request sequence number. -/
theorem buildMatchedResponseHeader_copies_seq (mt : Nat) (seid : Option Seid) (req : Header) :
    (buildMatchedResponseHeader mt seid req).sequence = req.sequence := rfl

/-- Duplicate responses are discarded without modifying state. -/
@[req "REQ-29244-6.4-011"]
theorem duplicate_response_discarded (s : SessionProcState) (ep : PfcpEndpoint)
    (hdr : Header) (hseen : s.seenResponses.contains (ep, hdr.sequence) = true)
    (hvns : hdr.messageType ≠ msgTypeVersionNotSupportedResp) :
    onReceiveResponse s ep hdr = (s, false) := by
  unfold onReceiveResponse
  dsimp only
  rw [hseen, beq_eq_false_iff_ne.mpr hvns]
  rfl

/-- Unmatched responses (no matching outstanding request) are discarded without
modifying state. -/
@[req "REQ-29244-6.4-012"]
theorem unmatched_response_discarded (s : SessionProcState) (ep : PfcpEndpoint)
    (hdr : Header) (hunseen : s.seenResponses.contains (ep, hdr.sequence) = false)
    (hnomatch : ((assocLookup s.sendQueues ep).getD []).any
      (fun r => !r.acked && !r.failed && answersRequest hdr r.header.sequence) = false) :
    onReceiveResponse s ep hdr = (s, false) := by
  unfold onReceiveResponse
  dsimp only
  rw [hunseen, hnomatch]
  simp

/-- Bundling is forbidden when either peer has not enabled the bundling feature. -/
theorem bundling_requires_mutual_feature (msgs : List BundledMsgEntry) :
    canBundleMessages false msgs = false := rfl

/-- No packet is built from a bundle containing a node related message (`seid = none`),
wherever the message is in the bundle. -/
@[req "REQ-29244-6.5-007"]
theorem no_node_msg_in_bundle (s : SessionProcState) (peer : NodeId)
    (msgs : List BundledMsgEntry)
    (m : BundledMsgEntry) (hm : m ∈ msgs) (hnode : m.header.seid = none) :
    buildBundledPacket s peer msgs = none := by
  suffices h : ∀ allowed, canBundleMessages allowed msgs = false by
    simp [buildBundledPacket, h]
  intro allowed
  cases allowed
  · rfl
  cases msgs with
  | nil => cases hm
  | cons first rest =>
    rw [Bool.eq_false_iff]
    intro h
    simp only [canBundleMessages, Bool.not_true, Bool.false_eq_true, ite_false,
      Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hr
    · simp [hnode] at h
    · simpa [hnode] using (h.2 m hr).1

/-- No packet is built from messages for two different peer IP addresses. -/
@[req "REQ-29244-6.5-006"]
theorem no_mixed_peer_in_bundle (s : SessionProcState) (peer : NodeId)
    (msgs : List BundledMsgEntry)
    (m1 m2 : BundledMsgEntry) (h1 : m1 ∈ msgs) (h2 : m2 ∈ msgs)
    (hne : m1.peerIp ≠ m2.peerIp) : buildBundledPacket s peer msgs = none := by
  suffices h : ∀ allowed, canBundleMessages allowed msgs = false by
    simp [buildBundledPacket, h]
  intro allowed
  cases allowed
  · rfl
  cases msgs with
  | nil => cases h1
  | cons first rest =>
    rw [Bool.eq_false_iff]
    intro h
    simp only [canBundleMessages, Bool.not_true, Bool.false_eq_true, ite_false,
      Bool.and_eq_true, List.all_eq_true] at h
    have same : ∀ m ∈ first :: rest, m.peerIp = first.peerIp := by
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hr
      · rfl
      · exact eq_of_beq (h.2 m hr).2
    exact hne ((same m1 h1).trans (same m2 h2).symm)

/-- Processing a single message inside a bundle produces the exact same result as
running the handler directly on that standalone message. -/
theorem bundled_single_matches_individual {S M O : Type} (handler : S → M → S × O)
    (init : S) (m : M) :
    processBundledMessages handler init [m] =
      ((handler init m).1, [(handler init m).2]) := by
  simp [processBundledMessages]

/-- CP-initiated association setup is always supported; UP-initiated requires the feature flag. -/
theorem supportsAssocSetupInitiator_cp_always (f : SessFeatures) :
    supportsAssocSetupInitiator true f = true ∧
      supportsAssocSetupInitiator false f = f.upInitiatedAssoc := ⟨rfl, rfl⟩

/-- CP Association Update sets `releasePrepStart` only when EPFAR is mutually supported. -/
@[req "REQ-29244-6.2.7.2.1-001"]
theorem buildCpAssocUpdateReq_epfar_gate (s : SessionProcState) (peer : NodeId)
    (a : SessionAssocRecord) (h : assocLookup s.associations peer = some a)
    (f : Option SessFeatures) (prep other : Bool) :
    ∃ req s', buildCpAssocUpdateReq s peer other f prep = some (req, s') ∧
      req.releasePrepStart = (prep && mutualEpfar s a &&
        epfarAllowed (s.features.mpas && a.peerFeatures.mpas) (!other)) := by
  simp [buildCpAssocUpdateReq, h]

/-- UP Association Update rejects an unknown CP peer and leaves state unchanged. -/
@[req "REQ-29244-6.2.7.2.2-002"]
theorem handleUpAssocUpdateReq_unknown_node (s : SessionProcState) (req : AssocUpdateReqMsg)
    (hunk : assocLookup s.associations req.nodeId = none) :
    let (s', resp) := handleUpAssocUpdateReq s req
    s' = s ∧ resp.cause = .unknownNodeId := by
  simp [handleUpAssocUpdateReq, hunk]

/-- Receiving an Association Update Response leaves the UP association intact. -/
theorem handleUpAssocUpdateResp_preserves_state (s : SessionProcState)
    (resp : AssocUpdateRespMsg) :
    handleUpAssocUpdateResp s resp = s := rfl

/-- Building a UP Node Report Request always uses a node-related header (`seid = none`). -/
theorem buildUpNodeReportReq_node_header (s : SessionProcState) (r : NodeReportInfo) :
    (buildUpNodeReportReq s r).1.header.seid = none ∧
      (buildUpNodeReportReq s r).1.report = r := ⟨rfl, rfl⟩

/-- CP refuses to build a Session Establishment Request for a peer without an active
association or while draining. -/
theorem buildCpSessionEstReq_requires_assoc (s : SessionProcState) (upPeer : NodeId)
    (rules : List PfcpRule) (hno : cpCanInitiateSession s upPeer = false) :
    buildCpSessionEstReq s upPeer rules false = none := by
  simp [buildCpSessionEstReq, hno]

/-- An accepted response to a pending establishment gives the CP function the UP F-SEID and
the requested rules, and the procedure continues. -/
theorem handleCpSessionEstResp_accepted (s : SessionProcState) (seid : Seid)
    (resp : SessionEstRespMsg) (ops : List RuleUpdateOp) (ctx : SessionContext) (u : FSeid)
    (hops : assocLookup s.pendingOps (seid, resp.header.sequence) = some ops)
    (hctx : assocLookup s.sessions seid = some ctx)
    (hc : resp.cause = .requestAccepted) (hu : resp.upFseid = some u) :
    (handleCpSessionEstResp s seid resp).2 = true ∧
      assocLookup (handleCpSessionEstResp s seid resp).1.sessions seid =
        some { ctx with
          remoteFseid := some u
          rules := mirrorOps ctx.rules ops resp.failedRuleIds } := by
  simp [handleCpSessionEstResp, hops, hctx, hc, hu, cpAcceptsCause, assocLookup_set_self]

/-- A response that answers no pending request of the session changes nothing. -/
theorem handleCpSessionEstResp_unsolicited (s : SessionProcState) (seid : Seid)
    (resp : SessionEstRespMsg)
    (hops : assocLookup s.pendingOps (seid, resp.header.sequence) = none) :
    handleCpSessionEstResp s seid resp = (s, false) := by
  simp [handleCpSessionEstResp, hops]

/-- `buildCpSessionModReq` builds nothing when the session does not exist. -/
theorem buildCpSessionModReq_missing_session (s : SessionProcState) (cpSeid : Seid)
    (ops : List RuleUpdateOp) (huniq : modOpsNoDuplicateRuleIds ops = true)
    (hmiss : assocLookup s.sessions cpSeid = none) :
    buildCpSessionModReq s cpSeid ops true = none := by
  simp [buildCpSessionModReq, huniq, hmiss]

/-- `buildCpSessionDelReq` builds nothing when the session does not exist. -/
theorem buildCpSessionDelReq_missing_session (s : SessionProcState) (cpSeid : Seid)
    (hmiss : assocLookup s.sessions cpSeid = none) :
    buildCpSessionDelReq s cpSeid = none := by
  simp [buildCpSessionDelReq, hmiss]

/-- Accepted CP Session Deletion Response logs the deleted session SEID. -/
theorem handleCpSessionDelResp_accepted (s : SessionProcState) (cpSeid : Seid)
    (resp : SessionDelRespMsg) (hc : resp.cause = .requestAccepted) :
    (handleCpSessionDelResp s cpSeid resp).2 = true := by
  simp [handleCpSessionDelResp, hc, PfcpSessCause.isSuccess]

/-- `buildUpSessionReportReq` builds nothing when the session does not exist. -/
theorem buildUpSessionReportReq_missing_session (s : SessionProcState) (upSeid : Seid)
    (r : SessionReportInfo) (hmiss : assocLookup s.sessions upSeid = none) :
    buildUpSessionReportReq s upSeid r false = none := by
  simp [buildUpSessionReportReq, hmiss]

/-- After a sequence number is used again for a new request, its response is accepted, even
though an earlier response carried the same number. -/
theorem response_accepted_after_reuse (s s' : SessionProcState) (ep : PfcpEndpoint)
    (hdr : Header) (payload : List UInt8) (now : Nat)
    (h : enqueueRequest s ep hdr payload now = some s') :
    (onReceiveResponse s' ep hdr).2 = true := by
  unfold enqueueRequest at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    have hseen : ((s.seenResponses.filter (· != (ep, hdr.sequence))).contains
        (ep, hdr.sequence)) = false := by simp
    unfold onReceiveResponse
    dsimp only
    rw [hseen]
    simp [assocLookup_set_self, answersRequest]

/-- Accepted UP Session Report Response records delivery confirmation. -/
theorem handleUpSessionReportResp_accepted (s : SessionProcState) (upSeid : Seid)
    (resp : SessionReportRespMsg) (hc : resp.cause = .requestAccepted) :
    (handleUpSessionReportResp s upSeid resp).2 = true := by
  simp [handleUpSessionReportResp, hc, PfcpSessCause.isSuccess]

/-- The Cause of the Session Establishment Response: acceptance, partial acceptance or
rejection of the request. -/
@[req "REQ-29244-7.5.3.1-003"]
def establishmentResponseCause (s : SessionProcState) (validateRule : PfcpRule → Bool)
    (req : SessionEstReqMsg) : PfcpSessCause :=
  (handleUpSessionEstReq s validateRule req).2.cause

/-- The rules that failed to be applied, one per Partial Failure Information of the Session
Establishment Response. -/
@[req "REQ-29244-7.5.3.1-029"]
def establishmentResponseFailedRules (s : SessionProcState) (validateRule : PfcpRule → Bool)
    (req : SessionEstReqMsg) : List RuleKey :=
  (handleUpSessionEstReq s validateRule req).2.failedRuleIds

/-- A request from a known UP function is handled and answered with a successful cause. -/
@[req "REQ-29244-6.2.7.3.2-005"]
theorem handleCpAssocUpdateReq_known_node (s : SessionProcState) (req : AssocUpdateReqMsg)
    (a : SessionAssocRecord) (h : assocLookup s.associations req.nodeId = some a) :
    (handleCpAssocUpdateReq s req).2.cause = .requestAccepted := by
  simp [handleCpAssocUpdateReq, h]

end FiveGLean.TS29244
