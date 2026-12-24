/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24501.IE.SmA
import FiveGLean.TS24501.IE.SmB
import FiveGLean.TS24501.IE.SmD
import FiveGLean.TS24501.IE.SmE
import FiveGLean.TS24501.SM.GenIp

/-!
# TS 24.501 clause 6.2.5: QoS (signalled QoS rules, session-AMBR, packet marking, MA PDU sessions)

* clause 6.2.5.1.1.1: forwarding treatment per PDU session type;
* clause 6.2.5.1.1.2: well-formedness of signalled QoS rules (`SRule.wf`) and of the set of
  rules of a PDU session (`setWf`), the precedence range reserved for the network
  (`uePrecedenceOk`), and the clean-up to the default rule in NB-N1 mode (`nbN1Delete`);
* clause 6.2.5.1.1.4: averaging window of GBR QoS flows (`gbrAveragingWindowMs`);
* clause 6.2.5.1.2: the session-AMBR averaging window;
* clause 6.2.5.1.3: classification of an UL user data packet (`ulClassify`), by increasing order
  of precedence over signalled and derived QoS rules, discarding when nothing matches;
* clause 6.2.5.2: the sets of QoS rules, QoS flow descriptions and session-AMBR of an MA PDU
  session (`qosSetCount`, `setIndexFor`).

Derived QoS rules (reflective QoS) are in `GenReflective.lean`. Packets are abstract: the
matching of a packet filter against a packet is a parameter (`Matcher`).
-/

namespace FiveGLean.TS24501.SM.Gen

open FiveGLean.TS24501.IE.Sm

/-! ## Signalled QoS rules -/

/-- A signalled QoS rule: QRI, default QoS rule indication, QFI, precedence and the set of
packet filters (the decoded content of the QoS rules IE, clause 9.11.4.13). -/
structure SRule where
  qri : Nat
  dqr : Bool
  qfi : Nat
  precedence : Nat
  filters : List PacketFilter
  deriving DecidableEq, Repr

/-- The match-all packet filter. -/
def isMatchAll (f : PacketFilter) : Bool := decide (f.comps = [PfComponent.matchAll])

/-- The packet filters of the UL direction or of both directions. -/
def ulBiFilters (fs : List PacketFilter) : List PacketFilter :=
  fs.filter fun f => decide (f.dir ≠ PfDir.downlinkOnly)

/-- The packet filters for UL and DL directions of the default QoS rule: either a single
match-all filter (for UL or for both directions), or no match-all filter at all (cases A to E of
clause 6.2.5.1.1.2). -/
def defaultUlBiOk (fs : List PacketFilter) : Bool :=
  match ulBiFilters fs with
  | [_] => true
  | l => l.all fun f => !isMatchAll f

/-- The highest precedence value, the value of the default QoS rule that contains a match-all
packet filter (the precedence is one octet; the value 255 is the one evaluated last, so that
the match-all filter acts as a catch-all; see ambiguity AMB-SM-Gen-02). -/
def maxPrecedence : Nat := 255

/-- Is the set of packet filters of a signalled QoS rule allowed for a PDU session of IPv4, IPv6,
IPv4v6 or Ethernet type? -/
@[req "REQ-24501-6.2.5.1.1.2-001" "REQ-24501-6.2.5.1.1.2-002" "REQ-24501-6.2.5.1.1.2-003"
  "REQ-24501-6.2.5.1.1.2-004" "REQ-24501-6.2.5.1.1.2-005"]
def SRule.wfIp (r : SRule) : Bool :=
  if r.dqr then
    !r.filters.isEmpty && defaultUlBiOk r.filters &&
      (!(r.filters.any isMatchAll) || r.precedence == maxPrecedence)
  else
    !r.filters.isEmpty && (ulBiFilters r.filters).all fun f => !isMatchAll f

/-- A signalled QoS rule of a PDU session of the given type: IP and Ethernet types follow
`wfIp`; for the Unstructured type the only rule has an empty set of packet filters. -/
def SRule.wf (t : PduSessionType) (r : SRule) : Bool :=
  match t with
  | .unstructured => r.dqr && r.filters.isEmpty
  | _ => r.wfIp

/-- The signalled rules of a PDU session. Each has a unique QRI, there is at least one, exactly
one is the default QoS rule (a rule per QFI is not limited), and for the Unstructured type
there is only one. -/
def setWf (t : PduSessionType) (rs : List SRule) : Bool :=
  !rs.isEmpty && (rs.map SRule.qri).Nodup &&
    (rs.filter SRule.dqr).length == 1 && rs.all (SRule.wf t) &&
    (t != .unstructured || rs.length == 1)

/-- "If the UE requests a new QoS rule, it shall assign a precedence value for the signalled QoS
rule which is not in the range from 70 to 99 (decimal)." -/
@[req "REQ-24501-6.2.5.1.1.2-006"]
def uePrecedenceOk (p : Nat) : Bool := p < 70 || 99 < p

/-- The cases in which the SMF has to remove the non-default QoS rules: the UE moved into a
tracking area in NB-N1 mode from WB-N1 mode, from WB-S1 mode or from NR connected to 5GCN. -/
inductive NbN1Entry where
  | fromWbN1 | fromWbS1 | fromNrToNb
  deriving DecidableEq, Repr

/-- In NB-N1 mode there is only the default QoS rule: for each PDU session kept active the SMF
initiates the PDU session modification procedure (clause 6.3.3.2) to delete every QoS rule that
is not the default QoS rule, if any. The result is the list of QRIs to delete, `none` when
there is nothing to delete (no procedure). -/
@[req "REQ-24501-6.2.5.1.1.2-007"]
def nbN1Delete (_ : NbN1Entry) (rs : List SRule) : Option (List Nat) :=
  match (rs.filter fun r => !r.dqr).map SRule.qri with
  | [] => none
  | l => some l

/-- The rules that remain after the modification of `nbN1Delete`. -/
def nbN1Remaining (rs : List SRule) : List SRule := rs.filter SRule.dqr

/-- After the modification only default rules remain, and a well-formed set keeps exactly its
default rule. -/
theorem nbN1Remaining_default (rs : List SRule) :
    ∀ r ∈ nbN1Remaining rs, r.dqr = true := by
  intro r hr; simpa [nbN1Remaining] using (List.mem_filter.mp hr).2

theorem nbN1Remaining_len (t : PduSessionType) (rs : List SRule) (h : setWf t rs = true) :
    (nbN1Remaining rs).length = 1 := by
  simp only [setWf, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

/-- Nothing is deleted when only the default rule exists. -/
theorem nbN1Delete_none (e : NbN1Entry) (rs : List SRule) (h : ∀ r ∈ rs, r.dqr = true) :
    nbN1Delete e rs = none := by
  have : (rs.filter fun r => !r.dqr) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro r hr; simp [h r hr]
  simp [nbN1Delete, this]

/-- A rule that a UE requests with a precedence in the reserved range is refused by the UE's
own check. -/
theorem uePrecedenceOk_reserved (p : Nat) (h1 : 70 ≤ p) (h2 : p ≤ 99) :
    uePrecedenceOk p = false := by simp [uePrecedenceOk]; omega

/-- The default QoS rule with a match-all filter is evaluated last: no other well-formed
precedence is higher. (Direct from `maxPrecedence` being the maximum of the octet.) -/
theorem wfIp_default_matchAll (r : SRule) (h : r.wfIp = true) (hd : r.dqr = true)
    (hm : r.filters.any isMatchAll = true) : r.precedence = maxPrecedence := by
  simp only [SRule.wfIp, hd, ite_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h.2 with h2 | h2
  · simp_all
  · exact h2

/-- A default rule must not be empty, and neither must another rule. -/
theorem wfIp_nonempty (r : SRule) (h : r.wfIp = true) : r.filters ≠ [] := by
  intro e
  cases hd : r.dqr <;> simp [SRule.wfIp, hd, e] at h

/-! ## Averaging windows (clauses 6.2.5.1.1.4 and 6.2.5.1.2) -/

/-- The standardized averaging window in milliseconds: two seconds. It is used for the
UE's enforcement of the session-AMBR (clause 6.2.5.1.2) and for GBR QoS flows without an
averaging window whose 5QI is not in table 5.7.4-1 of TS 23.501. -/
def standardAveragingWindowMs : Nat := 2000

/-- The averaging window of a GBR QoS flow: the one in the description, else the one of the
5QI in table 5.7.4-1 of TS 23.501 (`table`, a parameter), else two seconds. -/
def gbrAveragingWindowMs (inDescription : Option Nat) (fiveQi : Nat)
    (table : Nat → Option Nat) : Nat :=
  inDescription.getD ((table fiveQi).getD standardAveragingWindowMs)

theorem gbrAveragingWindowMs_default (fiveQi : Nat) :
    gbrAveragingWindowMs none fiveQi (fun _ => none) = 2000 := rfl

/-! ## Clause 6.2.5.1.3: classification of an UL user data packet -/

/-- Signalled or derived QoS rule. -/
inductive RuleKind where
  | signalled | derived
  deriving DecidableEq, Repr

/-- A QoS rule as the classification sees it: for a derived rule the filter list is the single
packet filter for UL direction. -/
structure QRule where
  kind : RuleKind
  qfi : Nat
  precedence : Nat
  filters : List PacketFilter
  deriving DecidableEq, Repr

/-- A signalled rule seen by the classification. -/
def SRule.toQRule (r : SRule) : QRule := ⟨.signalled, r.qfi, r.precedence, r.filters⟩

/-- Matching of one packet filter against a packet. -/
abbrev Matcher (Pkt : Type) := PacketFilter → Pkt → Bool

/-- A rule matches when one of its packet filters for the UL direction, or for both UL and DL
directions, matches the packet (for a derived rule: its packet filter for UL direction). -/
@[req "REQ-24501-6.2.5.1.3-002" "REQ-24501-6.2.5.1.3-003"]
def QRule.matches {Pkt : Type} (m : Matcher Pkt) (pkt : Pkt) (r : QRule) : Bool :=
  r.filters.any fun f => decide (f.dir ≠ PfDir.downlinkOnly) && m f pkt

/-- The matching rule of lowest precedence value, i.e. the first one in "increasing order of
their precedence values"; on equal values, the first in the list. -/
def bestRule {Pkt : Type} (m : Matcher Pkt) (pkt : Pkt) : List QRule → Option QRule
  | [] => none
  | r :: rs =>
    match bestRule m pkt rs with
    | none => if r.matches m pkt then some r else none
    | some r' => if r.matches m pkt && decide (r.precedence ≤ r'.precedence) then some r
                 else some r'

/-- The decision of the UE for an UL user data packet. -/
inductive UlDecision where
  /-- Pass the packet to the lower layers together with the QFI. -/
  | send (qfi : Nat)
  /-- Discard the packet. -/
  | discard
  deriving DecidableEq, Repr

/-- Classification of an UL user data packet (clause 6.2.5.1.3). For IP and Ethernet sessions
the rules, signalled and derived together, are evaluated in increasing order of precedence
until one matches, and the packet is sent with its QFI, or discarded when no rule matches. For
the Unstructured type the packet is associated with the QFI of the default QoS rule. -/
@[req "REQ-24501-6.2.5.1.3-001" "REQ-24501-6.2.5.1.3-002" "REQ-24501-6.2.5.1.3-003"
  "REQ-24501-6.2.5.1.3-004" "REQ-24501-6.2.5.1.3-005" "REQ-24501-6.2.5.1.3-006"]
def ulClassify {Pkt : Type} (t : PduSessionType) (m : Matcher Pkt) (signalled : List SRule)
    (derived : List QRule) (pkt : Pkt) : UlDecision :=
  match t with
  | .unstructured =>
    match signalled.find? SRule.dqr with
    | some r => .send r.qfi
    | none => .discard
  | _ =>
    match bestRule m pkt (signalled.map SRule.toQRule ++ derived) with
    | some r => .send r.qfi
    | none => .discard

/-- `bestRule` finds nothing exactly when no rule matches. -/
theorem bestRule_none_iff {Pkt : Type} (m : Matcher Pkt) (pkt : Pkt) (rs : List QRule) :
    bestRule m pkt rs = none ↔ ∀ r ∈ rs, r.matches m pkt = false := by
  induction rs with
  | nil => simp [bestRule]
  | cons r rs ih =>
    simp only [bestRule, List.mem_cons, forall_eq_or_imp]
    cases h : bestRule m pkt rs with
    | none =>
      have := ih.mp h
      by_cases hr : r.matches m pkt = true
      · constructor
        · intro e; simp [hr] at e
        · intro hh; have h1 := hh.1; simp [hr] at h1
      · have hr' : r.matches m pkt = false := by simpa using hr
        constructor
        · intro _; exact ⟨hr', this⟩
        · intro _; simp [hr']
    | some r' =>
      have hn : ¬ ∀ r ∈ rs, r.matches m pkt = false := fun hh => by
        have := ih.mpr hh; simp [h] at this
      constructor
      · intro e
        have key : ∀ (c : Bool) (a b : QRule),
            (if c = true then some a else some b) ≠ none := by
          intro c a b; split <;> simp
        exact absurd e (key _ _ _)
      · intro hh; exact absurd hh.2 hn

/-- The selected rule belongs to the list, matches the packet and has the lowest precedence
value among the matching rules. -/
theorem bestRule_some {Pkt : Type} (m : Matcher Pkt) (pkt : Pkt) (rs : List QRule) (r : QRule)
    (h : bestRule m pkt rs = some r) :
    r ∈ rs ∧ r.matches m pkt = true ∧
      ∀ r' ∈ rs, r'.matches m pkt = true → r.precedence ≤ r'.precedence := by
  induction rs generalizing r with
  | nil => simp [bestRule] at h
  | cons x xs ih =>
    simp only [bestRule] at h
    cases hb : bestRule m pkt xs with
    | none =>
      rw [hb] at h
      have hn := (bestRule_none_iff m pkt xs).mp hb
      by_cases hx : x.matches m pkt = true
      · simp only [hx, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨by simp, hx, ?_⟩
        intro r' hr' hm
        rcases List.mem_cons.mp hr' with e | e
        · subst e; exact Nat.le_refl _
        · simp [hn r' e] at hm
      · simp [hx] at h
    | some y =>
      rw [hb] at h
      obtain ⟨hy1, hy2, hy3⟩ := ih y hb
      by_cases hc : (x.matches m pkt && decide (x.precedence ≤ y.precedence)) = true
      · simp only [hc, ite_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨by simp, hc.1, ?_⟩
        intro r' hr' hm
        rcases List.mem_cons.mp hr' with e | e
        · subst e; exact Nat.le_refl _
        · exact Nat.le_trans hc.2 (hy3 r' e hm)
      · simp only [hc, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        refine ⟨by simp [hy1], hy2, ?_⟩
        intro r' hr' hm
        rcases List.mem_cons.mp hr' with e | e
        · subst e
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
          have := hc hm
          omega
        · exact hy3 r' e hm

/-- A packet that no rule matches is discarded (IP and Ethernet types). -/
theorem ulClassify_discard {Pkt : Type} (t : PduSessionType) (ht : t ≠ .unstructured)
    (m : Matcher Pkt) (sg : List SRule) (dv : List QRule) (pkt : Pkt)
    (h : ∀ r ∈ sg.map SRule.toQRule ++ dv, r.matches m pkt = false) :
    ulClassify t m sg dv pkt = .discard := by
  have := (bestRule_none_iff m pkt _).mpr h
  cases t <;> simp_all [ulClassify]

/-- A packet is sent with the QFI of a rule that matches it and has the lowest precedence value
among the matching rules. -/
theorem ulClassify_send {Pkt : Type} (t : PduSessionType) (ht : t ≠ .unstructured)
    (m : Matcher Pkt) (sg : List SRule) (dv : List QRule) (pkt : Pkt) (q : Nat)
    (h : ulClassify t m sg dv pkt = .send q) :
    ∃ r ∈ sg.map SRule.toQRule ++ dv, r.qfi = q ∧ r.matches m pkt = true ∧
      ∀ r' ∈ sg.map SRule.toQRule ++ dv, r'.matches m pkt = true → r.precedence ≤ r'.precedence := by
  cases t <;> first | exact absurd rfl ht | skip
  all_goals
    simp only [ulClassify] at h
    cases hb : bestRule m pkt (sg.map SRule.toQRule ++ dv) with
    | none => simp [hb] at h
    | some r =>
      simp only [hb, UlDecision.send.injEq] at h
      obtain ⟨a, b, c⟩ := bestRule_some m pkt _ r hb
      exact ⟨r, a, h, b, c⟩

/-- Unstructured sessions: the packet goes with the QFI of the default QoS rule. -/
theorem ulClassify_unstructured {Pkt : Type} (m : Matcher Pkt) (sg : List SRule)
    (dv : List QRule) (pkt : Pkt) (r : SRule) (h : sg.find? SRule.dqr = some r) :
    ulClassify .unstructured m sg dv pkt = .send r.qfi := by
  simp [ulClassify, h]

/-! ## Clause 6.2.5.2: MA PDU sessions -/

/-- The access over which a 5GSM message of an MA PDU session is exchanged. -/
inductive Channel where
  | nasOver3gpp
  | nasOverNon3gpp
  /-- Extended protocol configuration options of the PDN connection (EPS). -/
  | epcoViaPdn
  deriving DecidableEq, Repr

/-- The number of sets of QoS rules, QoS flow descriptions and session-AMBR values of the UE
for an MA PDU session: two if the session is established over non-3GPP access and has a PDN
connection as a user-plane resource, one otherwise. -/
def qosSetCount (establishedOverNon3gpp hasPdnConnection : Bool) : Nat :=
  if establishedOverNon3gpp && hasPdnConnection then 2 else 1

/-- The set that a message received over a channel acts on. With one set, whichever access
carries the message, the same set is modified or deleted (the UE supports modification or
deletion via an access of what was created via the same or the other access). With two sets
(session established over non-3GPP access with a PDN connection as user-plane resource), set 0
is the one maintained via non-3GPP access and set 1 the one of the EPS bearer contexts,
maintained via the Extended protocol configuration options of the PDN connection. -/
def setIndexFor (establishedOverNon3gpp hasPdnConnection : Bool) : Channel → Nat
  | .epcoViaPdn => qosSetCount establishedOverNon3gpp hasPdnConnection - 1
  | _ => 0

/-- One set of QoS rules, QoS flow descriptions and session-AMBR of an MA PDU session. -/
structure QosSet where
  rules : List QRule := []
  flows : List QosFlowDescription := []
  ambr : Option SessionAmbr := none
  deriving DecidableEq, Repr

/-- The sets of a new MA PDU session, as many as `qosSetCount`. -/
def initialQosSets (establishedOverNon3gpp hasPdnConnection : Bool) : List QosSet :=
  List.replicate (qosSetCount establishedOverNon3gpp hasPdnConnection) {}

/-- A change received over a channel is applied to the set of that channel. -/
def updateQosSets (establishedOverNon3gpp hasPdnConnection : Bool) (c : Channel)
    (f : QosSet → QosSet) (sets : List QosSet) : List QosSet :=
  sets.modify (setIndexFor establishedOverNon3gpp hasPdnConnection c) f

/-- Unless the session is established over non-3GPP access and has a PDN connection as a
user-plane resource, the UE has one set, and a change over either access applies to it. -/
@[req "REQ-24501-6.2.5.2-001"]
theorem qosSets_one (non3gpp pdn : Bool) (h : ¬(non3gpp = true ∧ pdn = true)) (c : Channel)
    (f : QosSet → QosSet) (s : QosSet) :
    initialQosSets non3gpp pdn = [{}] ∧ updateQosSets non3gpp pdn c f [s] = [f s] := by
  cases non3gpp <;> cases pdn <;> cases c <;>
    simp_all [initialQosSets, updateQosSets, setIndexFor, qosSetCount]

/-- With both, the UE has two sets: the first is maintained via non-3GPP access, the second is the
one of the EPS bearer contexts, maintained via the Extended protocol configuration options of the
PDN connection. -/
@[req "REQ-24501-6.2.5.2-003"]
theorem qosSets_two (f : QosSet → QosSet) (a b : QosSet) :
    initialQosSets true true = [{}, {}] ∧
    updateQosSets true true .nasOverNon3gpp f [a, b] = [f a, b] ∧
    updateQosSets true true .epcoViaPdn f [a, b] = [a, f b] :=
  ⟨rfl, rfl, rfl⟩

theorem setIndexFor_single_set (non3gpp pdn : Bool) (c₁ c₂ : Channel)
    (h : ¬(non3gpp = true ∧ pdn = true)) :
    setIndexFor non3gpp pdn c₁ = setIndexFor non3gpp pdn c₂ := by
  cases non3gpp <;> cases pdn <;> cases c₁ <;> cases c₂ <;> simp_all [setIndexFor, qosSetCount]

theorem setIndexFor_lt (non3gpp pdn : Bool) (c : Channel) :
    setIndexFor non3gpp pdn c < qosSetCount non3gpp pdn := by
  cases non3gpp <;> cases pdn <;> cases c <;> simp [setIndexFor, qosSetCount]

/-! ## Tests -/

private def dlF : PacketFilter := ⟨.downlinkOnly, 1, [.protocolId 17]⟩
private def ulMa : PacketFilter := ⟨.uplinkOnly, 2, [.matchAll]⟩
private def biMa : PacketFilter := ⟨.bidirectional, 1, [.matchAll]⟩
private def ulP : PacketFilter := ⟨.uplinkOnly, 3, [.localPort 5000]⟩
private def biP : PacketFilter := ⟨.bidirectional, 4, [.remotePort 80]⟩

private def defRule : SRule := ⟨1, true, 1, 255, [biMa]⟩

#guard defRule.wf .ipv4
#guard !({ defRule with precedence := 100 } : SRule).wf .ipv4
#guard !({ defRule with filters := [] } : SRule).wf .ipv4
#guard ({ defRule with filters := [dlF, ulMa] } : SRule).wf .ipv6
#guard !({ defRule with filters := [ulMa, biMa] } : SRule).wf .ipv6
#guard !({ defRule with filters := [ulMa, ulP] } : SRule).wf .ipv6
#guard ({ defRule with filters := [ulP, biP], precedence := 7 } : SRule).wf .ethernet
#guard ({ defRule with filters := [dlF], precedence := 7 } : SRule).wf .ipv4v6
#guard !({ qri := 2, dqr := false, qfi := 5, precedence := 10, filters := [ulMa] } : SRule).wf .ipv4
#guard ({ qri := 2, dqr := false, qfi := 5, precedence := 10, filters := [dlF, ulP] } : SRule).wf .ipv4
#guard !({ qri := 2, dqr := false, qfi := 5, precedence := 10, filters := [] } : SRule).wf .ipv4
#guard ({ qri := 1, dqr := true, qfi := 1, precedence := 255, filters := [] } : SRule).wf .unstructured
#guard setWf .ipv4 [defRule, { qri := 2, dqr := false, qfi := 5, precedence := 10, filters := [ulP] }]
#guard !setWf .ipv4 [defRule, { qri := 1, dqr := false, qfi := 5, precedence := 10, filters := [ulP] }]
#guard !setWf .ipv4 [{ defRule with dqr := false, filters := [ulP] }]
#guard !setWf .unstructured [defRule]
#guard uePrecedenceOk 69 && uePrecedenceOk 100 && !uePrecedenceOk 70 && !uePrecedenceOk 99
#guard nbN1Delete .fromWbN1
  [defRule, { qri := 2, dqr := false, qfi := 5, precedence := 10, filters := [ulP] }] = some [2]
#guard nbN1Delete .fromWbS1 [defRule] = none

/-- Test packets: a destination port. -/
private def portMatcher : Matcher Nat := fun f p =>
  f.comps.all fun c => match c with
    | .matchAll => true
    | .localPort q => q == p
    | _ => false

private def r5 : SRule := ⟨2, false, 5, 10, [ulP]⟩
private def derivedPort : QRule := ⟨.derived, 9, 80, [⟨.uplinkOnly, 0, [.localPort 7777]⟩]⟩

#guard ulClassify .ipv4 portMatcher [defRule, r5] [] 5000 = .send 5      -- precedence 10 < 255
#guard ulClassify .ipv4 portMatcher [defRule, r5] [] 1234 = .send 1      -- match-all catches
#guard ulClassify .ipv4 portMatcher [r5] [] 1234 = .discard               -- nothing matches
#guard ulClassify .ipv4 portMatcher [defRule, r5] [derivedPort] 7777 = .send 9
#guard ulClassify .ethernet portMatcher [defRule, r5]
  [{ derivedPort with precedence := 5, filters := [⟨.uplinkOnly, 0, [.localPort 5000]⟩] }] 5000 = .send 9
#guard ulClassify .unstructured portMatcher
  [{ qri := 1, dqr := true, qfi := 3, precedence := 255, filters := [] }] [] 42 = .send 3
#guard qosSetCount true true = 2 && qosSetCount true false = 1 && qosSetCount false true = 1
#guard setIndexFor true true .epcoViaPdn = 1 && setIndexFor true true .nasOverNon3gpp = 0
#guard setIndexFor false true .epcoViaPdn = 0 && setIndexFor true false .epcoViaPdn = 0
#guard gbrAveragingWindowMs none 99 (fun _ => none) = 2000
#guard gbrAveragingWindowMs none 1 (fun q => if q = 1 then some 1500 else none) = 1500
#guard gbrAveragingWindowMs (some 800) 1 (fun _ => some 1500) = 800

end FiveGLean.TS24501.SM.Gen
