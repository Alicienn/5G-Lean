/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Exchange
import FiveGLean.TS24501.Security.Protect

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

/-- A chosen pair of algorithms. -/
structure ChosenAlgs where
  ciphering : AlgId
  integrity : AlgId
  deriving DecidableEq, Repr

/-- The AMF chooses one NAS ciphering and one NAS integrity algorithm by
priority among those the UE supports. -/
@[req "REQ-33501-6.7.1.1-003" "REQ-33501-6.7.1.1-004" "REQ-33501-6.7.1.1-006" "REQ-33501-6.7.1.2-002"]
def chooseAlgs (l : AlgorithmLists) (c : UeSecurityCapabilities) : Option ChosenAlgs := do
  let e ← selectAlg l.ciphering c.ciphering
  let i ← selectAlg l.integrity c.integrity
  pure { ciphering := e, integrity := i }

/-- Network management configures one list per protection kind, at the AMF and at
each gNB/ng-eNB. -/
structure NodeConfig where
  nas : AlgorithmLists
  as : AlgorithmLists
  deriving Repr

@[req "REQ-33501-6.7.1.1-001" "REQ-33501-6.7.1.1-002" "REQ-33501-6.7.3.0-001" "REQ-33501-6.7.3.0-002"]
def NodeConfig.lists (c : NodeConfig) (nas : Bool) : AlgorithmLists :=
  if nas then c.nas else c.as

/-- The AS choice of a gNB/ng-eNB, from the capabilities received from the AMF. -/
@[req "REQ-33501-6.7.3.0-004" "REQ-33501-6.7.3.0-005" "REQ-33501-6.7.3.0-006" "REQ-33501-6.7.3.0-003"]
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

@[req "REQ-33501-6.7.3.1-001" "REQ-33501-6.7.3.2-004"]
def sourceHandoverRequest (kind : NodeKind) (caps : UeSecurityCapabilities)
    (current : ChosenAlgs) : HandoverRequest :=
  { caps, source := current, sourceKind := kind }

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

/-- The N2 handover: the target AMF sends the capabilities, the target node
selects from its list. -/
@[req "REQ-33501-6.7.3.2-001" "REQ-33501-6.7.3.2-002"]
def n2TargetSelect (c : NodeConfig) (capsFromAmf : UeSecurityCapabilities) : Option ChosenAlgs :=
  nodeChooseAs c capsFromAmf

/-- What the AMF answers to a Path Switch: its stored capabilities when they
differ from those of the target node, and it can log the event. -/
structure PathSwitchAck where
  correctedCaps : Option UeSecurityCapabilities
  logMismatch : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.7.3.1-005" "REQ-33501-6.7.3.1-006" "REQ-33501-6.7.3.1-007" "REQ-33501-6.7.3.1-008"]
def amfPathSwitch (stored received : UeSecurityCapabilities) : PathSwitchAck :=
  if received = stored then { correctedCaps := none, logMismatch := false }
  else { correctedCaps := some stored, logMismatch := true }

/-- The target node takes the corrected capabilities, selects again, and if the
choice changes starts an intra-cell handover carrying it. -/
@[req "REQ-33501-6.7.3.1-009" "REQ-33501-6.7.3.1-010" "REQ-33501-6.7.3.1-011"]
def targetOnAck (c : NodeConfig) (used : ChosenAlgs) (caps : UeSecurityCapabilities)
    (ack : PathSwitchAck) : UeSecurityCapabilities × Option ChosenAlgs :=
  let caps' := ack.correctedCaps.getD caps
  (caps', match nodeChooseAs c caps' with
    | some a => if a = used then none else some a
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

@[req "REQ-33501-6.7.3.4-002" "REQ-33501-6.7.3.4-003" "REQ-33501-6.7.3.4-004"]
def targetResume (c : NodeConfig) (r : RetrieveContextResponse) : ResumeDecision :=
  if nodeChooseAs c r.caps = some r.used then .resume r.used else .rrcSetupFallback

theorem resume_uses_old_algs (c : NodeConfig) (r : RetrieveContextResponse) (a : ChosenAlgs)
    (h : targetResume c r = .resume a) : a = r.used ∧ a.ciphering ∈ r.caps.ciphering := by
  unfold targetResume at h
  split at h
  · rename_i e
    simp only [ResumeDecision.resume.injEq] at h
    exact ⟨h.symm, h ▸ (chooseAlgs_supported e).1⟩
  · simp at h

end FiveGLean.TS33501
