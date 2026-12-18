/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.UeContextRel

/-!
# The UE context group (clause 8.3): NG-RAN node and AMF composed

`ueLink kind cg ord ca = Machine.connect kind (gnb cg ord) (amf ca)`: the timed NG-RAN node
(timer `TNGRELOCOverall`, every expiry order `ord`) and the AMF, linked by two FIFO channels
(`.reliable` or `.lossy`), for every configuration (including the three reading parameters
`relocExpiryReading`, `qosResume`, `rangingCei`) and every schedule (environment inputs and ticks
of both nodes, deliveries, losses). Everything is proved on the real machines; see
`Composition/NotesUeContext.md`.

Files: `UeContextStep` (handler level facts), `UeContextAgree` (identifier agreement),
`UeContextAcc` (responses and requests), `UeContextGate` (interface precondition),
`UeContextRel` (static shape of the messages, release accounting), this file (statements).

## (1) UE NGAP IDs

* `gnb_ids_provenance`, `amf_ids_provenance`: a node never invents an identifier.
* `ids_in_messages`: identifiers in the messages a node sends are its own association, or an echo of
  the input, or absent.
* `agree_run` (`UeContextAgree`): under a coherent environment `Coh A R`, the only identifiers anywhere
  are `A` and `R`; `coherent_agreement` restates it for the two nodes.
* Counterexamples (`#guard`): without coherence the ends disagree; during a New AMF UE NGAP ID
  modification the ends disagree; a message in flight after the node reset.
* `messages_carry_ids`: static shape of every message in flight, delivered or sent.
* `gnb_release_complete_clean`, `release_complete_delivered_clean`: after UE CONTEXT RELEASE COMPLETE
  neither side keeps the association.

## (2) Responses (`UeContextAcc`): `net_ics`, `net_mod`, `net_release`, `net_suspend`,
`net_resume`, `net_mt`.

## (3) Interface precondition (`UeContextGate`): `Gated`, `gated_processed_up`,
`gated_link_processed_up`, `gated_never_before_setup`, `gate_up_needs_ng_setup`.
-/

namespace FiveGLean.TS38413.Composition.UeCtx

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.UeContext

/-! ## Provenance of identifiers -/

/-- A step of the NG-RAN node machine (any input, any tick, any expiry order) never invents an
identifier: the AMF UE NGAP ID after the step is the one before, absent, an earlier one (New AMF
UE NGAP ID procedure), or arrives with the input; the same for the RAN UE NGAP ID. -/
theorem gnb_ids_provenance (cfg : GnbCfg) (ord : ExpiryOrder Tm) (s : TState GnbState Tm)
    (i : NgMsg ⊕ GnbEnv) :
    AmfSrcG s.st i ((gnb cfg ord).step s i).1.st.amfId ∧
    RanSrcG s.st i ((gnb cfg ord).step s i).1.st.ranId :=
  ⟨(gnb_step_ok cfg ord s i).1, (gnb_step_ok cfg ord s i).2.1⟩

theorem amf_ids_provenance (cfg : Params) (s : AmfState) (i : NgMsg ⊕ AmfEnv) :
    AmfSrcA s i ((amf cfg).step s i).1.amfId ∧ RanSrcA s i ((amf cfg).step s i).1.ranId :=
  ⟨(amf_step_ok cfg s i).1, (amf_step_ok cfg s i).2.1⟩

/-- Every identifier a node puts in a message it sends is one of its own (before or after the
step), an earlier AMF UE NGAP ID, one that arrived with the input (the node answers a request with
the identifiers of the request), or absent. -/
theorem ids_in_messages_gnb (cfg : GnbCfg) (ord : ExpiryOrder Tm) (s : TState GnbState Tm)
    (i : NgMsg ⊕ GnbEnv) (y : NgMsg) (hy : Sum.inl y ∈ ((gnb cfg ord).step s i).2) :
    (AmfSrcG s.st i y.amfUeId ∨ y.amfUeId = ((gnb cfg ord).step s i).1.st.amfId) ∧
    (RanSrcG s.st i y.ranUeId ∨ y.ranUeId = ((gnb cfg ord).step s i).1.st.ranId) :=
  ⟨(gnb_step_ok cfg ord s i).2.2.2.1 y hy, (gnb_step_ok cfg ord s i).2.2.2.2 y hy⟩

theorem ids_in_messages_amf (cfg : Params) (s : AmfState) (i : NgMsg ⊕ AmfEnv) (y : NgMsg)
    (hy : Sum.inl y ∈ ((amf cfg).step s i).2) :
    (AmfSrcA s i y.amfUeId ∨ y.amfUeId = ((amf cfg).step s i).1.amfId) ∧
    (RanSrcA s i y.ranUeId ∨ y.ranUeId = ((amf cfg).step s i).1.ranId) :=
  ⟨(amf_step_ok cfg s i).2.2.2.2.1 y hy, (amf_step_ok cfg s i).2.2.2.2.2.1 y hy⟩

/-! ## Agreement -/

/-- In a coherent run both nodes agree on the pair: whenever both hold a complete pair, they hold the
same pair `(A, R)`. -/
theorem coherent_agreement (A R : Nat) (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm)
    (ca : Params) (is : List UIn) (hc : ∀ i ∈ is, Coh A R i) {a r a' r' : Nat}
    (hg : ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1.a.st.amfId = some a ∧
      ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1.a.st.ranId = some r)
    (hb : ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1.b.amfId = some a' ∧
      ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1.b.ranId = some r') :
    a = a' ∧ r = r' := by
  have h := agree_run A R kind cg ord ca is _ (Agree.init A R kind cg ord ca) hc
  have e1 := h.g.1 a hg.1
  have e2 := h.g.2.1 r hg.2
  have e3 := h.a.1 a' hb.1
  have e4 := h.a.2.1 r' hb.2
  exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩

/-! ### The naive form is false -/

namespace Witness

def cfg0 : GnbCfg :=
  { params := ⟨fun _ => true, fun _ => true⟩, allowedEnc := [0], allowedInt := [0],
    views := { traceView := fun _ => {}, allowedPniNpn := fun _ => false, arpExempt := fun _ => false,
               pagingCapComplete := fun _ => true } }

def link0 := ueLink .reliable cfg0 .canonical cfg0.params

def runL (is : List UIn) := (link0.run link0.init is).1

/-- The environments of the nodes name different pairs: the two ends disagree. -/
def wrongPair := runL [.envA (.attach 7 9), .envB (.attach 8 9)]
#guard wrongPair.a.st.amfId == some 7 && wrongPair.b.amfId == some 8

/-- A UE CONTEXT RELEASE COMPLETE in flight: the node has already forgotten the association while
the AMF still holds it. -/
def inFlight := runL [.envA (.attach 7 9), .envB (.attach 7 9), .envB (.sendRelease (.radioNetwork 4)),
  .deliverBA, .envA (.releaseDone [])]
#guard inFlight.a.st.amfId == none && inFlight.b.amfId == some 7 && inFlight.ab.length == 1
-- after the delivery neither side keeps it
def afterComplete := runL [.envA (.attach 7 9), .envB (.attach 7 9), .envB (.sendRelease (.radioNetwork 4)),
  .deliverBA, .envA (.releaseDone []), .deliverAB]
#guard afterComplete.a.st.amfId == none && afterComplete.b.amfId == none &&
  afterComplete.b.ranId == none && !afterComplete.b.relPending

/-- A New AMF UE NGAP ID: the node adopts it on reception, the AMF only when the response comes
back. -/
def newId := runL [.envA (.attach 7 9), .envB (.attach 7 9),
  .envB (.sendIcs 7 [] false true {}), .deliverBA,
  .envB (.sendMod [ie idNewAMFUENGAPID .reject (.int 12)]), .deliverBA]
#guard newId.a.st.amfId == some 12 && newId.b.amfId == some 7

/-- The identifiers of an INITIAL CONTEXT SETUP REQUEST replace those of the node: a node that holds
another pair agrees with the AMF afterwards. -/
def icsHeals := runL [.envA (.attach 7 9), .envB (.attach 8 9),
  .envB (.sendIcs 8 [] false true {}), .deliverBA]
#guard icsHeals.a.st.amfId == some 8 && icsHeals.b.amfId == some 8

end Witness

/-! ## Static shape of the messages -/

theorem msgs_shape_stable (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params) :
    (ueLink kind cg ord ca).Stable (fun n =>
      (∀ x ∈ n.ab, GStat x) ∧ (∀ x ∈ n.recvAB, GStat x) ∧ (∀ x ∈ n.sentAB, GStat x) ∧
      (∀ x ∈ n.ba, AStat x) ∧ (∀ x ∈ n.recvBA, AStat x) ∧ (∀ x ∈ n.sentBA, AStat x) ∧
      (n.b.amfId.isSome = n.b.ranId.isSome)) := by
  intro n i hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  cases i with
  | envA e =>
    have hy : ∀ y ∈ peerMsgs ((gnb cg ord).step n.a (.inr e)).2, GStat y :=
      fun y hy => (gnb_step_stat cg ord n.a (.inr e)).1 y (mem_peerMsgs.mp hy)
    refine ⟨?_, h2, ?_, h4, h5, h6, h7⟩
    · intro x hx; rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · exact hy x hx
    · intro x hx; rcases List.mem_append.mp hx with hx | hx
      · exact h3 x hx
      · exact hy x hx
  | envB e =>
    have hy : ∀ y ∈ peerMsgs ((amf ca).step n.b (.inr e)).2, AStat y :=
      fun y hy => (amf_step_stat ca n.b (.inr e)).1 h7 y (mem_peerMsgs.mp hy)
    refine ⟨h1, h2, h3, ?_, h5, ?_, (amf_step_stat ca n.b (.inr e)).2.1 h7⟩
    · intro x hx; rcases List.mem_append.mp hx with hx | hx
      · exact h4 x hx
      · exact hy x hx
    · intro x hx; rcases List.mem_append.mp hx with hx | hx
      · exact h6 x hx
      · exact hy x hx
  | deliverAB =>
    simp only [ueLink, Machine.connect]
    cases hab : n.ab with
    | nil => simp only [hab]; exact ⟨fun x hx => by simp at hx, h2, h3, h4, h5, h6, h7⟩
    | cons x rest =>
      simp only [hab]
      have hy : ∀ y ∈ peerMsgs ((amf ca).step n.b (.inl x)).2, AStat y :=
        fun y hy => (amf_step_stat ca n.b (.inl x)).1 h7 y (mem_peerMsgs.mp hy)
      have hx : GStat x := h1 x (by rw [hab]; simp)
      refine ⟨fun z hz => h1 z (by rw [hab]; exact List.mem_cons_of_mem _ hz), ?_, h3, ?_, h5, ?_,
        (amf_step_stat ca n.b (.inl x)).2.1 h7⟩
      · intro z hz; rcases List.mem_append.mp hz with hz | hz
        · exact h2 z hz
        · simp at hz; rw [hz]; exact hx
      · intro z hz; rcases List.mem_append.mp hz with hz | hz
        · exact h4 z hz
        · exact hy z hz
      · intro z hz; rcases List.mem_append.mp hz with hz | hz
        · exact h6 z hz
        · exact hy z hz
  | deliverBA =>
    simp only [ueLink, Machine.connect]
    cases hba : n.ba with
    | nil => simp only [hba]; exact ⟨h1, h2, h3, fun x hx => by simp at hx, h5, h6, h7⟩
    | cons x rest =>
      simp only [hba]
      have hy : ∀ y ∈ peerMsgs ((gnb cg ord).step n.a (.inl x)).2, GStat y :=
        fun y hy => (gnb_step_stat cg ord n.a (.inl x)).1 y (mem_peerMsgs.mp hy)
      have hx : AStat x := h4 x (by rw [hba]; simp)
      refine ⟨?_, h2, ?_, fun z hz => h4 z (by rw [hba]; exact List.mem_cons_of_mem _ hz), ?_, h6, h7⟩
      · intro z hz; rcases List.mem_append.mp hz with hz | hz
        · exact h1 z hz
        · exact hy z hz
      · intro z hz; rcases List.mem_append.mp hz with hz | hz
        · exact h3 z hz
        · exact hy z hz
      · intro z hz; rcases List.mem_append.mp hz with hz | hz
        · exact h5 z hz
        · simp at hz; rw [hz]; exact hx
  | loseAB =>
    simp only [ueLink, Machine.connect]
    cases kind with
    | reliable => exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    | lossy => exact ⟨fun x hx => h1 x (List.mem_of_mem_drop hx), h2, h3, h4, h5, h6, h7⟩
  | loseBA =>
    simp only [ueLink, Machine.connect]
    cases kind with
    | reliable => exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    | lossy => exact ⟨h1, h2, h3, fun x hx => h4 x (List.mem_of_mem_drop hx), h5, h6, h7⟩

theorem msgs_shape_run (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    ((∀ x ∈ n.ab, GStat x) ∧ (∀ x ∈ n.recvAB, GStat x) ∧ (∀ x ∈ n.sentAB, GStat x)) ∧
    ((∀ x ∈ n.ba, AStat x) ∧ (∀ x ∈ n.recvBA, AStat x) ∧ (∀ x ∈ n.sentBA, AStat x)) ∧
    n.b.amfId.isSome = n.b.ranId.isSome := by
  have := Machine.invariant (m := ueLink kind cg ord ca)
    (P := fun n => (∀ x ∈ n.ab, GStat x) ∧ (∀ x ∈ n.recvAB, GStat x) ∧ (∀ x ∈ n.sentAB, GStat x) ∧
      (∀ x ∈ n.ba, AStat x) ∧ (∀ x ∈ n.recvBA, AStat x) ∧ (∀ x ∈ n.sentBA, AStat x) ∧
      (n.b.amfId.isSome = n.b.ranId.isSome))
    (by simp [ueLink, Machine.connect, amf]) (msgs_shape_stable kind cg ord ca) is
  obtain ⟨a, b, c, d, e, f, g⟩ := this
  exact ⟨⟨a, b, c⟩, ⟨d, e, f⟩, g⟩

/-- Every message of the group in flight, delivered or sent carries identifiers in the shape of its
procedure: the messages of the NG-RAN node (except the RAN CP RELOCATION INDICATION, which carries only
the RAN UE NGAP ID, and the non-UE-associated RETRIEVE UE INFORMATION) carry both identifiers, those
of the AMF (except the non-UE-associated UE INFORMATION TRANSFER) carry both, over every schedule. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003"]
theorem messages_carry_ids (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (∀ x ∈ n.ab ++ n.recvAB ++ n.sentAB,
      (x.ep ≠ .rancpRelocationIndication → x.ep ≠ .retrieveUEInformation →
        x.amfUeId.isSome = true ∧ x.ranUeId.isSome = true)) ∧
    (∀ x ∈ n.ba ++ n.recvBA ++ n.sentBA,
      (x.ep ≠ .ueInformationTransfer → x.amfUeId.isSome = true ∧ x.ranUeId.isSome = true)) := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, g⟩ := msgs_shape_run kind cg ord ca is
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact (a x hx).2.2.1
      · exact (b x hx).2.2.1
    · exact (c x hx).2.2.1
  · intro x hx h
    have hs : AStat x := by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact d x hx
        · exact e x hx
      · exact f x hx
    exact hs.2.1 h

/-! ## The release handshake -/

theorem connect_req_B {σa σb ιa ιb οa οb mab mba : Type} (kind : LinkKind)
    (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa)) (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb))
    (pend : σb → Nat) (reqMsg : mba → Nat) (respMsg : mab → Nat) (out : mba ⊕ οb → Nat)
    (inp : mab ⊕ ιb → Nat) (h1 : ∀ x, out (.inl x) = reqMsg x) (h2 : ∀ o, out (.inr o) = 0)
    (h3 : ∀ x, inp (.inl x) = respMsg x) (h4 : ∀ e, inp (.inr e) = 0)
    (hB : ∀ s i, ((B.step s i).2.map out).sum + pend s ≤ inp i + pend (B.step s i).1) :
    (Machine.connect kind A B).Stable
      (fun n => (n.sentBA.map reqMsg).sum ≤ (n.recvAB.map respMsg).sum + pend n.b) := by
  intro n i hn
  cases i with
  | envA e => simpa [Machine.connect] using hn
  | envB e =>
    have := hB n.b (.inr e)
    have h5 := sum_peerMsgs reqMsg out h1 h2 (os := (B.step n.b (.inr e)).2)
    simp only [Machine.connect, List.map_append, List.sum_append, h5]
    simp only [h4] at this
    omega
  | deliverAB =>
    simp only [Machine.connect]
    cases hab : n.ab with
    | nil => simpa [hab] using hn
    | cons x rest =>
      simp only [hab]
      have := hB n.b (.inl x)
      have h5 := sum_peerMsgs reqMsg out h1 h2 (os := (B.step n.b (.inl x)).2)
      simp only [List.map_append, List.sum_append, h5, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      simp only [h3] at this
      omega
  | deliverBA =>
    simp only [Machine.connect]
    cases hba : n.ba with
    | nil => simpa [hba] using hn
    | cons x rest => simpa [hba] using hn
  | loseAB =>
    simp only [Machine.connect]
    cases kind <;> simpa using hn
  | loseBA =>
    simp only [Machine.connect]
    cases kind <;> simpa using hn

/-- The messages delivered to the AMF followed by those in flight are a subsequence of those sent. -/
theorem chan_sub_AB (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params)
    (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    (n.recvAB ++ n.ab).Sublist n.sentAB := by
  cases kind with
  | reliable =>
    have h := Machine.invariant (m := ueLink .reliable cg ord ca) (P := Machine.ReliableInv)
      ⟨rfl, rfl⟩ (Machine.reliableInv_stable (gnb cg ord) (amf ca)) is
    simp only
    rw [h.1]
    exact List.Sublist.refl _
  | lossy =>
    exact (Machine.invariant (m := ueLink .lossy cg ord ca) (P := Machine.LossyInv)
      ⟨List.Sublist.refl _, List.Sublist.refl _⟩ (Machine.lossyInv_stable (gnb cg ord) (amf ca)) is).1

theorem le_sum_map_of_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) (f : α → Nat) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- A UE CONTEXT RELEASE COMPLETE in flight to the AMF implies that the AMF is waiting for it: the
AMF has a release pending. Over every schedule. -/
@[req "REQ-38413-8.3.3.2-002" "REQ-38413-8.3.3.2-003"]
theorem release_complete_in_flight_pending (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm)
    (ca : Params) (is : List UIn) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    ∀ x ∈ n.ab, x.ep = .ueContextRelease → x.kind ≠ .initiating → n.b.relPending = true := by
  intro n
  have hn : ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1 = n := rfl
  clear_value n
  have hrel := net_release kind cg ord ca is
  have hreq := Machine.invariant (m := ueLink kind cg ord ca)
    (P := fun n => (n.sentBA.map (reqN .ueContextRelease)).sum ≤
      (n.recvAB.map (respN .ueContextRelease)).sum + relP n.b)
    (by simp [ueLink, Machine.connect, amf, relP])
    (connect_req_B kind (gnb cg ord) (amf ca) relP (reqN .ueContextRelease) (respN .ueContextRelease)
      cmdO cmpI (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun s i => (amf_step_stat ca s i).2.2)) is
  have hsub := sum_map_le_of_sublist (chan_sub_AB kind cg ord ca is) (respN .ueContextRelease)
  simp only at hrel hreq hsub
  rw [hn] at hrel hreq hsub
  intro x hx hep hk
  have hx1 := le_sum_map_of_mem hx (respN .ueContextRelease)
  have hx2 : respN .ueContextRelease x = 1 := by simp [respN, hep, hk]
  simp only [List.map_append, List.sum_append] at hsub
  cases hp : n.b.relPending with
  | true => rfl
  | false =>
    have : relP n.b = 0 := by simp [relP, hp]
    omega

/-- UE CONTEXT RELEASE COMPLETE, NG-RAN node side: a step of the node that sends one leaves the node
with no state at all (no identifiers, no UE context, no pending procedure), and the complete carries the
identifiers the node held. -/
@[req "REQ-38413-8.3.3.2-002"]
theorem gnb_release_complete_clean (cfg : GnbCfg) (ord : ExpiryOrder Tm) (s : TState GnbState Tm)
    (i : NgMsg ⊕ GnbEnv) (y : NgMsg) (hy : Sum.inl y ∈ ((gnb cfg ord).step s i).2)
    (hep : y.ep = .ueContextRelease) :
    ((gnb cfg ord).step s i).1.st = {} ∧ y.kind = .successful ∧ s.st.relCmd = true ∧
      y.amfUeId = s.st.amfId ∧ y.ranUeId = s.st.ranId := by
  have h := gnb_step_stat cfg ord s i
  have h1 := h.2 y hy hep
  exact ⟨h1.2.1, (h.1 y hy).2.2.2 hep, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩

/-- UE CONTEXT RELEASE COMPLETE, end to end, over every coherent schedule: when the AMF is given a
UE CONTEXT RELEASE COMPLETE, it keeps no association (no identifiers), and, when it held an
association, it also has no release, initial context setup or modification pending. -/
@[req "REQ-38413-8.3.3.2-003" "REQ-38413-8.3.3.2-002"]
theorem release_complete_delivered_clean (A R : Nat) (kind : LinkKind) (cg : GnbCfg)
    (ord : ExpiryOrder Tm) (ca : Params) (is : List UIn) (hc : ∀ i ∈ is, Coh A R i) :
    let n := ((ueLink kind cg ord ca).run (ueLink kind cg ord ca).init is).1
    ∀ x rest, n.ab = x :: rest → x.ep = .ueContextRelease → x.kind = .successful →
      let n' := ((ueLink kind cg ord ca).step n .deliverAB).1
      n'.b.amfId = none ∧ n'.b.ranId = none ∧
      (n.b.amfId.isSome = true → n'.b.relPending = false ∧ n'.b.icsPending = none ∧
        n'.b.modPending = none) := by
  intro n x rest hab hep hk
  have hag := agree_run A R kind cg ord ca is _ (Agree.init A R kind cg ord ca) hc
  obtain ⟨⟨hab', _, _⟩, ⟨_, _, _⟩, hboth⟩ := msgs_shape_run kind cg ord ca is
  have hxs : GStat x := hab' x (by rw [hab]; simp)
  obtain ⟨hxa, hxr⟩ : x.amfUeId.isSome = true ∧ x.ranUeId.isSome = true :=
    hxs.2.2.1 (by rw [hep]; intro h; cases h) (by rw [hep]; intro h; cases h)
  have hpend := release_complete_in_flight_pending kind cg ord ca is x (by rw [hab]; simp) hep
    (by rw [hk]; intro h; cases h)
  have hid := hag.ab x (by rw [hab]; simp)
  simp only [ueLink, Machine.connect, hab]
  have hstep : ((amf ca).step n.b (.inl x)).1 = (recvRelComplete ca n.b x).1 := by
    simp [amf, amfRecv, hep, hk]
  rw [hstep]
  cases hup : n.b.amfId with
  | none =>
    have hr : n.b.ranId = none := by
      have := hboth; rw [hup] at this; simpa using this.symm
    refine ⟨?_, ?_, by simp [hup]⟩
    · unfold recvRelComplete; split <;> simp [hup]
    · unfold recvRelComplete; split <;> simp [hr]
  | some a0 =>
    have hr : n.b.ranId.isSome = true := by
      have := hboth; rw [hup] at this; simpa using this.symm
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨xa, hxa'⟩ := Option.isSome_iff_exists.mp hxa
    obtain ⟨xr, hxr'⟩ := Option.isSome_iff_exists.mp hxr
    have e1 := hag.a.1 a0 hup
    have e2 := hag.a.2.1 r0 hr0
    have e3 := hid.1 xa hxa'
    have e4 := hid.2 xr hxr'
    have hm : n.b.relPending = true ∧ n.b.idsMatch x = true := by
      refine ⟨hpend, ?_⟩
      simp [AmfState.idsMatch, AmfState.up, hup, hr0, hxa', hxr']
      omega
    have := recvRelComplete_clean ca n.b x hm
    exact ⟨this.2.1, this.2.2.1, fun _ => ⟨this.1, this.2.2.2⟩⟩

end FiveGLean.TS38413.Composition.UeCtx
