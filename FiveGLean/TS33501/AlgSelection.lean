/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Exchange
import FiveGLean.TS24501.Security.Protect
import FiveGLean.Crypto.Kdf

/-!
# TS 33.501 clauses 6.7.1 and 6.7.3: algorithm negotiation

Each AMF and gNB/ng-eNB has operator-ordered lists of allowed algorithms and
picks the first entry that the UE security capabilities contain. The handover
and state transition clauses say when the choice is signalled to the UE.
-/

namespace FiveGLean.TS33501

/-- An algorithm identity (0 is the null algorithm). -/
abbrev AlgId := Fin 8

/-- UE security capabilities: the supported ciphering and integrity algorithms. -/
structure UeSecurityCapabilities where
  ciphering : List AlgId
  integrity : List AlgId
  deriving DecidableEq, Repr

/-- The algorithms that the target AMF assumes the UE supports when the source MME sends no 5G
security capabilities, for NAS, RRC and UP: NEA0, 128-NEA1 and 128-NEA2 for ciphering,
128-NIA1 and 128-NIA2 for integrity protection. -/
def assumedUeCapabilities (received : Option UeSecurityCapabilities) : UeSecurityCapabilities :=
  received.getD ⟨[0, 1, 2], [1, 2]⟩

/-- Without 5G security capabilities from the source MME, the target AMF assumes NEA0,
128-NEA1 and 128-NEA2 for ciphering and 128-NIA1 and 128-NIA2 for integrity protection. -/
@[req "REQ-33501-8.4.2-034" "REQ-33501-8.4.2-035"]
theorem assumed_capabilities_without_mme :
    assumedUeCapabilities none = { ciphering := [0, 1, 2], integrity := [1, 2] } := rfl

/-- Operator configuration: allowed algorithms, highest priority first. -/
structure AlgorithmLists where
  ciphering : List AlgId
  integrity : List AlgId
  deriving DecidableEq, Repr

/-- The first configured algorithm that the UE supports. -/
def selectAlg (priority supported : List AlgId) : Option AlgId :=
  priority.find? (supported.contains ·)

/-- The selected algorithm is allowed and supported. -/
theorem selectAlg_mem {p s : List AlgId} {a : AlgId} (h : selectAlg p s = some a) :
    a ∈ p ∧ a ∈ s := by
  unfold selectAlg at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- No algorithm of higher priority was supported by the UE. -/
theorem selectAlg_first {p s : List AlgId} {a : AlgId} (h : selectAlg p s = some a) :
    ∃ before after, p = before ++ a :: after ∧ ∀ b ∈ before, b ∉ s := by
  unfold selectAlg at h
  obtain ⟨_, l1, l2, e, hn⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨l1, l2, e, fun b hb => by simpa using hn b hb⟩

/-- Selection fails exactly when the UE supports no allowed algorithm. -/
theorem selectAlg_none_iff (p s : List AlgId) :
    selectAlg p s = none ↔ ∀ a ∈ p, a ∉ s := by
  simp [selectAlg, List.find?_eq_none]

/-- Highest priority: every allowed algorithm that the UE supports is the selected
one or ranks after it. -/
theorem selectAlg_optimal {p s : List AlgId} {a : AlgId} (h : selectAlg p s = some a)
    {b : AlgId} (hb : b ∈ p) (hs : b ∈ s) :
    ∃ before after, p = before ++ a :: after ∧ (b = a ∨ b ∈ after) := by
  obtain ⟨before, after, e, hn⟩ := selectAlg_first h
  refine ⟨before, after, e, ?_⟩
  rw [e] at hb
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb | hb | hb
  · exact absurd hs (hn b hb)
  · exact Or.inl hb
  · exact Or.inr hb

/-- The choice depends on the set of algorithms the UE announces, not on the
order or repetitions in the list. -/
theorem selectAlg_congr (p : List AlgId) {s s' : List AlgId} (h : ∀ a, a ∈ s ↔ a ∈ s') :
    selectAlg p s = selectAlg p s' := by
  have hf : (fun a => s.contains a) = (fun a => s'.contains a) := by
    funext a
    rw [Bool.eq_iff_iff]
    simpa using h a
  unfold selectAlg
  rw [hf]

/-- A chosen pair of algorithms. -/
structure ChosenAlgs where
  ciphering : AlgId
  integrity : AlgId
  deriving DecidableEq, Repr

/-- One protection as an application sees it: whether it is on, and its algorithm. -/
structure VisibleProtection where
  active : Bool
  algorithm : AlgId
  deriving DecidableEq, Repr

/-- What the UE holds about its security: the serving network identifier, the selected NAS
and AS algorithms, and for each PDU session its bearers and whether ciphering and integrity are
on for them. -/
structure UeSecurityState where
  servingNetworkId : String
  nas : ChosenAlgs
  accessStratum : ChosenAlgs
  sessions : Nat → Option (List Nat × Bool × Bool)

/-- The security information of the UE for one PDU session. -/
structure UeSecurityInfo where
  asConfidentiality : VisibleProtection
  asIntegrity : VisibleProtection
  bearers : List Nat
  nasConfidentiality : VisibleProtection
  nasIntegrity : VisibleProtection
  deriving DecidableEq, Repr

/-- The information of one PDU session, built from the security state: AS confidentiality and
integrity with their algorithms and the bearers, NAS confidentiality and integrity with their
algorithms. A protection with the null algorithm is off. -/
@[req "REQ-33501-5.10.1-002" "REQ-33501-5.10.1-003" "REQ-33501-5.10.1-004"
  "REQ-33501-5.10.1-005"]
def ueSecurityInfo (s : UeSecurityState) (pduSession : Nat) : Option UeSecurityInfo :=
  (s.sessions pduSession).map fun (bearers, ciphering, integrity) =>
    { asConfidentiality :=
        ⟨ciphering && s.accessStratum.ciphering != 0, s.accessStratum.ciphering⟩,
      asIntegrity := ⟨integrity && s.accessStratum.integrity != 0, s.accessStratum.integrity⟩,
      bearers,
      nasConfidentiality := ⟨s.nas.ciphering != 0, s.nas.ciphering⟩,
      nasIntegrity := ⟨s.nas.integrity != 0, s.nas.integrity⟩ }

/-- What an application in the UE reads through the API: the security information of the PDU
session that it names, and the serving network identifier. -/
@[req "REQ-33501-5.10.1-006" "REQ-33501-5.10.1-007"]
def applicationSecurityInfo (s : UeSecurityState) (pduSession : Nat) :
    Option UeSecurityInfo × String :=
  (ueSecurityInfo s pduSession, s.servingNetworkId)

/-- The AMF chooses one NAS ciphering and one NAS integrity algorithm by
priority among those the UE supports. -/
@[req "REQ-33501-6.7.1.1-004"]
def chooseAlgs (l : AlgorithmLists) (c : UeSecurityCapabilities) : Option ChosenAlgs := do
  let e ← selectAlg l.ciphering c.ciphering
  let i ← selectAlg l.integrity c.integrity
  pure { ciphering := e, integrity := i }

/-- The order of the operator's lists is the priority: each chosen algorithm is one the UE
announced, and no algorithm listed before it was announced. -/
@[req "REQ-33501-6.7.1.1-003" "REQ-33501-6.7.1.1-006" "REQ-33501-6.7.1.2-002"]
theorem chooseAlgs_highest_priority {l : AlgorithmLists} {c : UeSecurityCapabilities}
    {r : ChosenAlgs} (h : chooseAlgs l c = some r) :
    (r.ciphering ∈ c.ciphering ∧ ∃ before after,
        l.ciphering = before ++ r.ciphering :: after ∧ ∀ b ∈ before, b ∉ c.ciphering) ∧
      (r.integrity ∈ c.integrity ∧ ∃ before after,
        l.integrity = before ++ r.integrity :: after ∧ ∀ b ∈ before, b ∉ c.integrity) := by
  unfold chooseAlgs at h
  cases he : selectAlg l.ciphering c.ciphering with
  | none => simp [he] at h
  | some e =>
    cases hi : selectAlg l.integrity c.integrity with
    | none => simp [he, hi] at h
    | some i =>
      simp [he, hi] at h
      subst h
      exact ⟨⟨(selectAlg_mem he).2, selectAlg_first he⟩,
        ⟨(selectAlg_mem hi).2, selectAlg_first hi⟩⟩

/-- Network management configures one list per protection kind, at the AMF and at
each gNB/ng-eNB. -/
structure NodeConfig where
  nas : AlgorithmLists
  as : AlgorithmLists
  deriving Repr

def NodeConfig.lists (c : NodeConfig) (nas : Bool) : AlgorithmLists :=
  if nas then c.nas else c.as

/-- The AS choice of a gNB/ng-eNB, from the capabilities received from the AMF. -/
def nodeChooseAs (c : NodeConfig) (caps : UeSecurityCapabilities) : Option ChosenAlgs :=
  chooseAlgs (c.lists false) caps

theorem chooseAlgs_supported {l : AlgorithmLists} {c : UeSecurityCapabilities}
    {r : ChosenAlgs} (h : chooseAlgs l c = some r) :
    r.ciphering ∈ c.ciphering ∧ r.integrity ∈ c.integrity := by
  unfold chooseAlgs at h
  cases he : selectAlg l.ciphering c.ciphering <;> simp [he] at h
  cases hi : selectAlg l.integrity c.integrity <;> simp [hi] at h
  subst h
  exact ⟨(selectAlg_mem he).2, (selectAlg_mem hi).2⟩

/-- The serving network chooses among the algorithms both allowed by the operator list and
announced in the UE security capabilities, the one of highest priority, for ciphering and for
integrity. -/
@[req "REQ-33501-5.11.2-002"]
theorem chooseAlgs_optimal {l : AlgorithmLists} {c : UeSecurityCapabilities}
    {r : ChosenAlgs} (h : chooseAlgs l c = some r) :
    (r.ciphering ∈ l.ciphering ∧ r.ciphering ∈ c.ciphering) ∧
    (r.integrity ∈ l.integrity ∧ r.integrity ∈ c.integrity) ∧
    (∀ b ∈ l.ciphering, b ∈ c.ciphering →
      ∃ before after, l.ciphering = before ++ r.ciphering :: after ∧ (b = r.ciphering ∨ b ∈ after)) ∧
    (∀ b ∈ l.integrity, b ∈ c.integrity →
      ∃ before after, l.integrity = before ++ r.integrity :: after ∧ (b = r.integrity ∨ b ∈ after)) := by
  unfold chooseAlgs at h
  cases he : selectAlg l.ciphering c.ciphering <;> simp [he] at h
  cases hi : selectAlg l.integrity c.integrity <;> simp [hi] at h
  subst h
  exact ⟨selectAlg_mem he, selectAlg_mem hi, fun b hb hs => selectAlg_optimal he hb hs,
    fun b hb hs => selectAlg_optimal hi hb hs⟩

/-- The chosen algorithms are among the allowed ones. -/
theorem chooseAlgs_allowed {l : AlgorithmLists} {c : UeSecurityCapabilities}
    {r : ChosenAlgs} (h : chooseAlgs l c = some r) :
    r.ciphering ∈ l.ciphering ∧ r.integrity ∈ l.integrity := by
  unfold chooseAlgs at h
  cases he : selectAlg l.ciphering c.ciphering <;> simp [he] at h
  cases hi : selectAlg l.integrity c.integrity <;> simp [hi] at h
  subst h
  exact ⟨(selectAlg_mem he).1, (selectAlg_mem hi).1⟩

/-- An AMF only uses NAS algorithms of the lists it is configured with: the ciphering
algorithm comes from the NAS ciphering list and the integrity algorithm from the NAS
integrity list. -/
@[req "REQ-33501-6.7.1.1-001" "REQ-33501-6.7.1.1-002"]
theorem amf_chooses_from_configured_lists (cfg : NodeConfig) (caps : UeSecurityCapabilities)
    (r : ChosenAlgs) (h : chooseAlgs (cfg.lists true) caps = some r) :
    r.ciphering ∈ cfg.nas.ciphering ∧ r.integrity ∈ cfg.nas.integrity :=
  chooseAlgs_allowed h

/-- A gNB/ng-eNB only uses AS algorithms of the lists it is configured with: the ciphering
algorithm comes from the AS ciphering list and the integrity algorithm from the AS integrity
list. -/
@[req "REQ-33501-6.7.3.0-001" "REQ-33501-6.7.3.0-002"]
theorem node_chooses_from_configured_lists (cfg : NodeConfig) (caps : UeSecurityCapabilities)
    (r : ChosenAlgs) (h : nodeChooseAs cfg caps = some r) :
    r.ciphering ∈ cfg.as.ciphering ∧ r.integrity ∈ cfg.as.integrity :=
  chooseAlgs_allowed h

/-- The gNB or ng-eNB takes for ciphering the algorithm of highest priority of its operator
ordered ciphering list that the UE supports: it is in the UE security capabilities and no
algorithm listed before it is. -/
@[req "REQ-33501-6.7.3.0-005"]
theorem node_takes_priority_ciphering (cfg : NodeConfig) (caps : UeSecurityCapabilities)
    (r : ChosenAlgs) (h : nodeChooseAs cfg caps = some r) :
    r.ciphering ∈ caps.ciphering ∧ ∃ before after,
      cfg.as.ciphering = before ++ r.ciphering :: after ∧ ∀ a ∈ before, a ∉ caps.ciphering := by
  have hs : selectAlg cfg.as.ciphering caps.ciphering = some r.ciphering := by
    simp only [nodeChooseAs, NodeConfig.lists, Bool.false_eq_true, ite_false, chooseAlgs] at h
    cases he : selectAlg cfg.as.ciphering caps.ciphering <;> simp [he] at h
    cases hi : selectAlg cfg.as.integrity caps.integrity <;> simp [hi] at h
    rw [← h]
  exact ⟨(selectAlg_mem hs).2, selectAlg_first hs⟩

/-- The same for integrity, from the operator ordered integrity list. -/
@[req "REQ-33501-6.7.3.0-006"]
theorem node_takes_priority_integrity (cfg : NodeConfig) (caps : UeSecurityCapabilities)
    (r : ChosenAlgs) (h : nodeChooseAs cfg caps = some r) :
    r.integrity ∈ caps.integrity ∧ ∃ before after,
      cfg.as.integrity = before ++ r.integrity :: after ∧ ∀ a ∈ before, a ∉ caps.integrity := by
  have hs : selectAlg cfg.as.integrity caps.integrity = some r.integrity := by
    simp only [nodeChooseAs, NodeConfig.lists, Bool.false_eq_true, ite_false, chooseAlgs] at h
    cases he : selectAlg cfg.as.ciphering caps.ciphering <;> simp [he] at h
    cases hi : selectAlg cfg.as.integrity caps.integrity <;> simp [hi] at h
    rw [← h]
  exact ⟨(selectAlg_mem hs).2, selectAlg_first hs⟩

/-- Both configured lists are read in the priority order that the operator gave them: in each,
no algorithm that the UE supports comes before the chosen one. -/
@[req "REQ-33501-6.7.3.0-003"]
theorem node_follows_operator_priority (cfg : NodeConfig) (caps : UeSecurityCapabilities)
    (r : ChosenAlgs) (h : nodeChooseAs cfg caps = some r) :
    (∃ before after,
      cfg.as.ciphering = before ++ r.ciphering :: after ∧ ∀ a ∈ before, a ∉ caps.ciphering) ∧
    (∃ before after,
      cfg.as.integrity = before ++ r.integrity :: after ∧ ∀ a ∈ before, a ∉ caps.integrity) :=
  ⟨(node_takes_priority_ciphering cfg caps r h).2, (node_takes_priority_integrity cfg caps r h).2⟩

/-- Kind of the node, for the signalling rule between gNB and ng-eNB. -/
inductive NodeKind where
  | gnb
  | ngEnb
  deriving DecidableEq, Repr

/-- The Xn handover request: capabilities and the algorithms of the source cell. -/
structure HandoverRequest where
  caps : UeSecurityCapabilities
  source : ChosenAlgs
  sourceKind : NodeKind
  deriving Repr

@[req "REQ-33501-6.7.3.1-001"]
def sourceHandoverRequest (kind : NodeKind) (caps : UeSecurityCapabilities)
    (current : ChosenAlgs) : HandoverRequest :=
  { caps, source := current, sourceKind := kind }

/-- The source to target transparent container of an N2 handover: the AS algorithms of the
source cell. -/
structure SourceContainer where
  source : ChosenAlgs
  deriving DecidableEq, Repr

@[req "REQ-33501-6.7.3.2-004"]
def sourceTransparentContainer (current : ChosenAlgs) : SourceContainer := { source := current }

/-- The target node selects from its own list; the Handover Command signals the
choice when it differs from the source's, and always between gNB and ng-eNB. -/
@[req "REQ-33501-6.7.3.1-002" "REQ-33501-6.7.3.1-003" "REQ-33501-6.7.3.1-004" "REQ-33501-6.7.3.2-003"]
def targetHandover (target : NodeKind) (c : NodeConfig) (r : HandoverRequest) :
    Option (ChosenAlgs × Option ChosenAlgs) :=
  (nodeChooseAs c r.caps).map fun a =>
    (a, if a = r.source ∧ target = r.sourceKind then none else some a)

/-- The UE ends up with the target's choice, whether it was signalled or not. -/
theorem ue_and_target_agree (t : NodeKind) (c : NodeConfig) (r : HandoverRequest)
    (a : ChosenAlgs) (cmd : Option ChosenAlgs) (h : targetHandover t c r = some (a, cmd)) :
    cmd.getD r.source = a := by
  unfold targetHandover at h
  cases hs : nodeChooseAs c r.caps with
  | none => simp [hs] at h
  | some x =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    split
    · rename_i e; simp [e.1]
    · rfl

/-- With an intra-node handover and no new indication the UE keeps its
algorithms. -/
@[req "REQ-33501-6.7.3.3-001"]
def ueAlgsAfterIntraHandover (current : ChosenAlgs) (indication : Option ChosenAlgs) :
    ChosenAlgs := indication.getD current

/-- The NGAP messages in which the AMF gives a node the UE security capabilities it
stores. -/
structure CapsFromAmf where
  caps : UeSecurityCapabilities
  deriving DecidableEq, Repr

/-- Initial context setup: the gNB/ng-eNB that is to establish AS security gets the
capabilities. -/
@[req "REQ-33501-6.7.3.0-004"]
def amfInitialContextSetupCaps (stored : UeSecurityCapabilities) : CapsFromAmf :=
  { caps := stored }

/-- N2 handover: the target AMF sends the capabilities in HANDOVER REQUEST. -/
@[req "REQ-33501-6.7.3.2-001"]
def amfHandoverRequestCaps (stored : UeSecurityCapabilities) : CapsFromAmf :=
  { caps := stored }

/-- The target node selects from its list with the capabilities received from the AMF. -/
@[req "REQ-33501-6.7.3.2-002"]
def n2TargetSelect (c : NodeConfig) (request : CapsFromAmf) : Option ChosenAlgs :=
  nodeChooseAs c request.caps

/-- The capabilities part of the NGAP Path Switch Request. -/
structure PathSwitchRequestCaps where
  caps : UeSecurityCapabilities
  deriving DecidableEq, Repr

/-- Xn handover: in the Path Switch message the target sends the AMF the capabilities it
received from the source, whatever it selected from them. -/
@[req "REQ-33501-6.7.3.1-005"]
def targetPathSwitchRequest (request : HandoverRequest) : PathSwitchRequestCaps :=
  { caps := request.caps }

/-- What the AMF answers to a Path Switch: its stored capabilities when they
differ from those of the target node, and it can log the event. -/
structure PathSwitchAck where
  correctedCaps : Option UeSecurityCapabilities
  logMismatch : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.7.3.1-006" "REQ-33501-6.7.3.1-007"]
def amfPathSwitch (stored received : UeSecurityCapabilities) : PathSwitchAck :=
  if received = stored then { correctedCaps := none, logMismatch := false }
  else { correctedCaps := some stored, logMismatch := true }

/-- An entry of the AMF's log of capability mismatches found at Path Switch. -/
structure CapabilityMismatch where
  stored : UeSecurityCapabilities
  received : UeSecurityCapabilities
  deriving DecidableEq, Repr

/-- The AMF's log after comparing the capabilities of a Path Switch: a mismatch adds an entry
with both sets. An alarm is raised on a mismatch when the operator chose so
(`raisesAlarm`). -/
@[req "REQ-33501-6.7.3.1-008"]
def amfLogCapabilityMismatch (raisesAlarm : Bool) (log : List CapabilityMismatch)
    (stored received : UeSecurityCapabilities) : List CapabilityMismatch × Bool :=
  if received = stored then (log, false) else (⟨stored, received⟩ :: log, raisesAlarm)

/-- The intra-cell handover command: the new algorithms and an NCC. -/
structure IntraCellCommand where
  algs : ChosenAlgs
  ncc : Fin 8
  deriving DecidableEq, Repr

/-- The target node takes the corrected capabilities, selects again, and if the
choice differs from the algorithms used at the source starts an intra-cell handover
carrying the choice and an NCC. -/
@[req "REQ-33501-6.7.3.1-009" "REQ-33501-6.7.3.1-010" "REQ-33501-6.7.3.1-011"]
def targetOnAck (c : NodeConfig) (used : ChosenAlgs) (caps : UeSecurityCapabilities)
    (ack : PathSwitchAck) (ncc : Fin 8) :
    UeSecurityCapabilities × Option IntraCellCommand :=
  let caps' := ack.correctedCaps.getD caps
  (caps', match nodeChooseAs c caps' with
    | some a => if a = used then none else some { algs := a, ncc }
    | none => none)

/-- A bidding-down of the capabilities by the target node is corrected by the AMF. -/
theorem pathSwitch_restores (stored received : UeSecurityCapabilities) (caps) :
    ((amfPathSwitch stored received).correctedCaps.getD caps) =
      if received = stored then caps else stored := by
  unfold amfPathSwitch; split <;> rfl

/-- RRC_INACTIVE resumption: the target keeps the old algorithms only if it
supports them and would choose them; otherwise it falls back to a new
connection (RRCSetup). -/
inductive ResumeDecision where
  | resume (algs : ChosenAlgs)
  | rrcSetupFallback
  deriving DecidableEq, Repr

structure RetrieveContextResponse where
  caps : UeSecurityCapabilities
  used : ChosenAlgs
  deriving Repr

@[req "REQ-33501-6.7.3.4-001" "REQ-33501-6.7.3.5-001"]
def retrieveContextResponse (caps : UeSecurityCapabilities) (used : ChosenAlgs) :
    RetrieveContextResponse := { caps, used }

def targetResume (c : NodeConfig) (r : RetrieveContextResponse) : ResumeDecision :=
  if nodeChooseAs c r.caps = some r.used then .resume r.used else .rrcSetupFallback

/-- The first message of the target to a UE that asks to resume, with the signalling radio
bearer that carries it. -/
inductive ResumeFirstMessage where
  | rrcResumeOnSrb1 (algs : ChosenAlgs)
  | rrcSetupOnSrb0
  deriving DecidableEq, Repr

/-- The target checks that it supports the received algorithms (`supported`) and then checks
them against its locally configured lists. It resumes with them on SRB1 only when both checks
pass; when it lacks support or prefers other algorithms it sends RRCSetup on SRB0, and the UE
proceeds as from RRC_IDLE. -/
@[req "REQ-33501-6.7.3.4-002" "REQ-33501-6.7.3.4-004" "REQ-33501-6.8.2.1.3-013"
  "REQ-33501-6.8.2.1.3-014"]
def targetAnswersResume (supported : AlgorithmLists) (c : NodeConfig)
    (r : RetrieveContextResponse) : ResumeFirstMessage :=
  if r.used.ciphering ∈ supported.ciphering ∧ r.used.integrity ∈ supported.integrity then
    if nodeChooseAs c r.caps = some r.used then .rrcResumeOnSrb1 r.used else .rrcSetupOnSrb0
  else .rrcSetupOnSrb0

theorem resume_uses_old_algs (c : NodeConfig) (r : RetrieveContextResponse) (a : ChosenAlgs)
    (h : targetResume c r = .resume a) : a = r.used ∧ a.ciphering ∈ r.caps.ciphering := by
  unfold targetResume at h
  split at h
  · rename_i e
    simp only [ResumeDecision.resume.injEq] at h
    exact ⟨h.symm, h ▸ (chooseAlgs_supported e).1⟩
  · simp at h

/-- The algorithms of a resumed connection are ones the target is configured with. -/
theorem resume_only_configured (c : NodeConfig) (r : RetrieveContextResponse) (a : ChosenAlgs)
    (h : targetResume c r = .resume a) :
    a.ciphering ∈ c.as.ciphering ∧ a.integrity ∈ c.as.integrity := by
  unfold targetResume at h
  split at h
  · rename_i e
    simp only [ResumeDecision.resume.injEq] at h
    exact h ▸ chooseAlgs_allowed e
  · simp at h

/-- What the target sends to a UE that asks to resume. -/
inductive RrcResumeAnswer where
  /-- RRCResume on SRB1, protected with these RRC keys. -/
  | rrcResume (kRrcInt kRrcEnc : List UInt8)
  /-- RRCSetup on SRB0: the UE proceeds as from RRC_IDLE. -/
  | rrcSetup
  deriving DecidableEq, Repr

def resumeReply (c : NodeConfig) (r : RetrieveContextResponse) (kgnb : List UInt8) :
    RrcResumeAnswer :=
  match targetResume c r with
  | .resume a =>
    .rrcResume (FiveGLean.Crypto.Kdf.algKey kgnb .rrcInt (UInt8.ofNat a.integrity.val) 128)
      (FiveGLean.Crypto.Kdf.algKey kgnb .rrcEnc (UInt8.ofNat a.ciphering.val) 128)
  | .rrcSetupFallback => .rrcSetup

/-- With the same algorithms the target derives the RRC keys with them to protect
RRCResume. -/
theorem resume_protects_with_derived_keys (c : NodeConfig) (r : RetrieveContextResponse)
    (kgnb : List UInt8) (h : nodeChooseAs c r.caps = some r.used) :
    resumeReply c r kgnb =
      .rrcResume (FiveGLean.Crypto.Kdf.algKey kgnb .rrcInt (UInt8.ofNat r.used.integrity.val) 128)
        (FiveGLean.Crypto.Kdf.algKey kgnb .rrcEnc (UInt8.ofNat r.used.ciphering.val) 128) := by
  simp [resumeReply, targetResume, h]

/-- Algorithms the target would not choose lead to RRCSetup. -/
theorem resume_falls_back (c : NodeConfig) (r : RetrieveContextResponse)
    (kgnb : List UInt8) (h : nodeChooseAs c r.caps ≠ some r.used) :
    resumeReply c r kgnb = .rrcSetup := by
  simp [resumeReply, targetResume, h]

end FiveGLean.TS33501
