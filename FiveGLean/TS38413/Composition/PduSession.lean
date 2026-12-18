/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.Net
import FiveGLean.TS38413.Composition.PduSessionLedger

/-!
# PDU session management (clause 8.2) of the connected NG-RAN node and AMF

`plink kind cg ca ig ia = Machine.connect kind (gnb cg ig) (amf ca ia)`: the PDU session machines of
one UE-associated logical connection, for every link kind (reliable, lossy), every configuration
of the NG-RAN node (including both readings of AMB-6301 and AMB-6302) and of the AMF, every pair of
UE NGAP IDs `ig` (NG-RAN node machine) and `ia` (AMF machine), and every input sequence (environment
inputs of both nodes, deliveries, losses). Everything is proved on the real machines; the single
inductive invariant is `PInv`.

* (1) UE NGAP IDs (`pdu_ids_stable`, `pdu_msgs_carry`, `pdu_ids_agree`, `pdu_mismatch_no_response`).
* (2) Responses (`pdu_responses`, `pdu_response_has_request`, `pdu_response_count`).

The gate (interface phase) is in `PduSessionGate.lean`, its link to the NG interface machines in
`PduSessionJoint.lean`. See `Composition/NotesPduSession.md`.
-/

namespace FiveGLean.TS38413.Composition.Pdu

open FiveGLean.Core FiveGLean.TS38413.PduSession

abbrev PNet := Net GnbState AmfState NgMsg NgMsg

abbrev PNetInput := NetInput GnbEnv AmfEnv

/-- The connected PDU session machines. `ig` is the UE NGAP ID pair of the NG-RAN node machine, `ia`
the one of the AMF machine. -/
def plink (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) :=
  Machine.connect kind (gnb cg ig) (amf ca ia)

theorem mem_peerMsgs {α β : Type} {l : List (α ⊕ β)} {m : α} : m ∈ peerMsgs l ↔ Sum.inl m ∈ l := by
  simp only [peerMsgs, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl a => simp at h; subst h; exact hx
    | inr b => simp at h
  · intro h; exact ⟨_, h, rfl⟩

/-- The inductive invariant of the connected PDU session machines. -/
structure PInv (ig ia : Hdr) (n : PNet) : Prop where
  /-- The ledger of the NG-RAN node (identity, requests in progress, responses). -/
  g : GLedger ig n.a n.recvBA n.sentAB
  /-- Every message of the NG-RAN node carries its UE NGAP ID pair. -/
  gCarry : ∀ m ∈ n.sentAB, m.apIds = some (ig.amf, ig.ran)
  /-- The AMF's pair never changes. -/
  aIds : n.b.ids = ia
  /-- Every message of the AMF carries its UE NGAP ID pair. -/
  aCarry : ∀ m ∈ n.sentBA, m.apIds = some (ia.amf, ia.ran)
  abSent : ∀ m ∈ n.ab, m ∈ n.sentAB
  recvABSent : ∀ m ∈ n.recvAB, m ∈ n.sentAB
  baSent : ∀ m ∈ n.ba, m ∈ n.sentBA
  recvBASent : ∀ m ∈ n.recvBA, m ∈ n.sentBA

theorem PInv.init (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) :
    PInv ig ia (plink kind cg ca ig ia).init :=
  { g := GLedger.init cg ig, gCarry := by simp [plink, Machine.connect],
    aIds := rfl, aCarry := by simp [plink, Machine.connect],
    abSent := by simp [plink, Machine.connect], recvABSent := by simp [plink, Machine.connect],
    baSent := by simp [plink, Machine.connect], recvBASent := by simp [plink, Machine.connect] }

theorem gnb_carry (cg : GnbCfg) (s : GnbState) (i : NgMsg ⊕ GnbEnv) :
    ∀ m ∈ peerMsgs (gnbStep cg s i).2, m.apIds = some (s.ids.amf, s.ids.ran) := by
  intro m hm
  exact gnb_msg_ids cg s i _ (mem_peerMsgs.1 hm) m rfl

theorem amf_carry (ca : AmfCfg) (s : AmfState) (i : NgMsg ⊕ AmfEnv) :
    ∀ m ∈ peerMsgs (amfStep ca s i).2, m.apIds = some (s.ids.amf, s.ids.ran) := by
  intro m hm
  exact amf_msg_ids ca s i _ (mem_peerMsgs.1 hm) m rfl

theorem pInv_step (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) {n n' : PNet}
    (h : PInv ig ia n) (hs : StepRel kind (gnb cg ig) (amf ca ia) n n') : PInv ig ia n' := by
  have hgi : n.a.ids = ig := h.g.idsEq
  have hai : n.b.ids = ia := h.aIds
  have mono : ∀ {l l' : List NgMsg} (x : List NgMsg), l' = l ++ x → ∀ m ∈ l, m ∈ l' :=
    fun x e m hm => e ▸ List.mem_append_left _ hm
  cases hs with
  | envA e =>
    refine ⟨?_, ?_, h.aIds, h.aCarry, ?_, fun m hm => List.mem_append_left _ (h.recvABSent m hm),
      h.baSent, h.recvBASent⟩
    · exact h.g.step cg (.inr e) (R' := n.recvBA) (by intro p; simp [newKeys])
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.gCarry m hm
      · have := gnb_carry cg n.a (.inr e) m hm
        rwa [hgi] at this
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ (h.abSent m hm)
      · exact List.mem_append_right _ hm
  | envB e =>
    refine ⟨h.g, h.gCarry, ?_, ?_, h.abSent, h.recvABSent, ?_,
      fun m hm => List.mem_append_left _ (h.recvBASent m hm)⟩
    · exact (amfStep_ids ca n.b (.inr e)).trans hai
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.aCarry m hm
      · have := amf_carry ca n.b (.inr e) m hm
        rwa [hai] at this
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ (h.baSent m hm)
      · exact List.mem_append_right _ hm
  | deliverAB x rest hx =>
    refine ⟨h.g, h.gCarry, ?_, ?_, ?_, ?_, ?_,
      fun m hm => List.mem_append_left _ (h.recvBASent m hm)⟩
    · exact (amfStep_ids ca n.b (.inl x)).trans hai
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.aCarry m hm
      · have := amf_carry ca n.b (.inl x) m hm
        rwa [hai] at this
    · intro m hm
      apply h.abSent
      rw [hx]
      exact List.mem_cons_of_mem _ hm
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.recvABSent m hm
      · simp at hm; rw [hm]; exact h.abSent x (by rw [hx]; simp)
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ (h.baSent m hm)
      · exact List.mem_append_right _ hm
  | deliverBA x rest hx =>
    refine ⟨?_, ?_, h.aIds, h.aCarry, ?_, fun m hm => List.mem_append_left _ (h.recvABSent m hm),
      ?_, ?_⟩
    · exact h.g.step cg (.inl x) (R' := n.recvBA ++ [x]) (by intro p; simp [newKeys])
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.gCarry m hm
      · have := gnb_carry cg n.a (.inl x) m hm
        rwa [hgi] at this
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ (h.abSent m hm)
      · exact List.mem_append_right _ hm
    · intro m hm
      apply h.baSent
      rw [hx]
      exact List.mem_cons_of_mem _ hm
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.recvBASent m hm
      · simp at hm; rw [hm]; exact h.baSent x (by rw [hx]; simp)
  | same => exact h
  | loseAB hk =>
    exact ⟨h.g, h.gCarry, h.aIds, h.aCarry, fun m hm => h.abSent m (List.mem_of_mem_drop hm),
      h.recvABSent, h.baSent, h.recvBASent⟩
  | loseBA hk =>
    exact ⟨h.g, h.gCarry, h.aIds, h.aCarry, h.abSent, h.recvABSent,
      fun m hm => h.baSent m (List.mem_of_mem_drop hm), h.recvBASent⟩

theorem pInv_stable (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) :
    (plink kind cg ca ig ia).Stable (PInv ig ia) :=
  fun n i h => pInv_step kind cg ca ig ia h (stepRel_connect kind (gnb cg ig) (amf ca ia) n i)

theorem pInv_inductive (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) :
    (plink kind cg ca ig ia).toLTS.Inductive (PInv ig ia) where
  init s hs := by
    have : s = (plink kind cg ca ig ia).init := hs
    rw [this]; exact PInv.init kind cg ca ig ia
  step := (pInv_stable kind cg ca ig ia).toLTS

/-- `PInv` after any sequence of inputs. -/
theorem pInv_run (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) (is : List PNetInput) :
    PInv ig ia ((plink kind cg ca ig ia).run (plink kind cg ca ig ia).init is).1 :=
  Machine.invariant (PInv.init kind cg ca ig ia) (pInv_stable kind cg ca ig ia) is

theorem pInv_reachable (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) {n : PNet}
    (h : (plink kind cg ca ig ia).toLTS.Reachable n) : PInv ig ia n :=
  (pInv_inductive kind cg ca ig ia).reachable h

/-! ## (1) UE NGAP IDs -/

theorem hdrOf_of_apIds {m : NgMsg} {a r : Nat} (h : m.apIds = some (a, r)) :
    hdrOf m = some ⟨a, r⟩ := by
  unfold NgMsg.apIds at h
  unfold hdrOf
  cases ha : m.amfUeId <;> cases hr : m.ranUeId <;> simp_all

/-- (1a) The UE NGAP ID pair of each end never changes: the NG-RAN node machine keeps `ig`, the AMF
machine `ia`. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003"]
theorem pdu_ids_stable (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) {n : PNet}
    (hn : (plink kind cg ca ig ia).toLTS.Reachable n) : n.a.ids = ig ∧ n.b.ids = ia :=
  let h := pInv_reachable kind cg ca ig ia hn
  ⟨h.g.idsEq, h.aIds⟩

/-- (1b) The true form of "every message carries the pair": every message sent by the NG-RAN node
machine, in flight to the AMF, or delivered to it, carries the pair of the NG-RAN node machine, and
every message of the AMF machine carries the pair of the AMF machine. The two pairs are the same
only if the two machines were created for the same connection (`pdu_ids_agree`); the naive form
"every message in flight carries the pair of the receiver" is false for `ig ≠ ia`, see
`Witness.mismatch`. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003"]
theorem pdu_msgs_carry (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) {n : PNet}
    (hn : (plink kind cg ca ig ia).toLTS.Reachable n) :
    (∀ m ∈ n.ab ++ n.sentAB ++ n.recvAB, m.apIds = some (ig.amf, ig.ran)) ∧
    (∀ m ∈ n.ba ++ n.sentBA ++ n.recvBA, m.apIds = some (ia.amf, ia.ran)) := by
  have h := pInv_reachable kind cg ca ig ia hn
  constructor
  · intro m hm
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact h.gCarry m (h.abSent m hm)
    · exact h.gCarry m hm
    · exact h.gCarry m (h.recvABSent m hm)
  · intro m hm
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact h.aCarry m (h.baSent m hm)
    · exact h.aCarry m hm
    · exact h.aCarry m (h.recvBASent m hm)

/-- (1c) When both machines are created for the same connection, the pair is stable and agreed at
both ends, and every message in flight or delivered, in both directions, carries it. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003"]
theorem pdu_ids_agree (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig : Hdr) {n : PNet}
    (hn : (plink kind cg ca ig ig).toLTS.Reachable n) :
    n.a.ids = n.b.ids ∧ n.a.ids = ig ∧
    ∀ m ∈ n.ab ++ n.sentAB ++ n.recvAB ++ (n.ba ++ n.sentBA ++ n.recvBA),
      m.apIds = some (n.a.ids.amf, n.a.ids.ran) ∧ m.apIds = some (n.b.ids.amf, n.b.ids.ran) := by
  obtain ⟨h1, h2⟩ := pdu_ids_stable kind cg ca ig ig hn
  obtain ⟨c1, c2⟩ := pdu_msgs_carry kind cg ca ig ig hn
  refine ⟨by rw [h1, h2], h1, ?_⟩
  intro m hm
  rw [h1, h2]
  rcases List.mem_append.mp hm with hm | hm
  · exact ⟨c1 m hm, c1 m hm⟩
  · exact ⟨c2 m hm, c2 m hm⟩

/-- (1d) If the machines were created for different connections, no request is ever accepted: no
response is ever sent and no request is in progress. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003"]
theorem pdu_mismatch_no_response (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {ig ia : Hdr}
    (hne : ig ≠ ia) {n : PNet} (hn : (plink kind cg ca ig ia).toLTS.Reachable n) (p : Proc) :
    n.sentAB.filter (isResp p) = [] ∧ p.pend n.a = [] := by
  have h := pInv_reachable kind cg ca ig ia hn
  have hnil : n.recvBA.flatMap (reqKey ig p) = [] := by
    apply List.flatMap_eq_nil_iff.2
    intro q hq
    apply reqKey_nil
    rw [hdrOf_of_apIds (h.aCarry q (h.recvBASent q hq))]
    intro e
    exact hne (Option.some.inj e).symm
  have hp : ∃ rs : List Resp, n.sentAB.filter (isResp p) = rs.map p.respMsg ∧
      List.Perm (rs.map respKey ++ p.pend n.a) (n.recvBA.flatMap (reqKey ig p)) := by
    cases p
    · exact h.g.setup
    · exact h.g.modify
    · exact h.g.release
  obtain ⟨rs, h1, h2⟩ := hp
  rw [hnil] at h2
  have := h2.eq_nil
  have hrs : rs = [] := by
    cases rs with
    | nil => rfl
    | cons r rs => simp at this
  subst hrs
  exact ⟨by simpa using h1, by simpa using this⟩

/-! ## (2) Responses -/

theorem GLedger.get {ids : Hdr} {s : GnbState} {R S : List NgMsg} (h : GLedger ids s R S)
    (p : Proc) : Ledger ids p s R S := by
  cases p
  · exact h.setup
  · exact h.modify
  · exact h.release

/-- (2a) Ledger of each procedure, for every schedule: the responses sent (PDU SESSION RESOURCE
SETUP / MODIFY / RELEASE RESPONSE, `p`) are `rs`, and the responses together with the requests still
in progress at the NG-RAN node are a permutation of the requests it accepted (those received with
its UE NGAP ID pair), each described by the set of its PDU session IDs. -/
@[req "REQ-38413-8.2.1.2-005" "REQ-38413-8.2.2.2-003" "REQ-38413-8.2.3.2-026"]
theorem pdu_responses (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) {n : PNet}
    (hn : (plink kind cg ca ig ia).toLTS.Reachable n) (p : Proc) :
    ∃ rs : List Resp, n.sentAB.filter (isResp p) = rs.map p.respMsg ∧
      List.Perm (rs.map respKey ++ p.pend n.a) (n.recvBA.flatMap (reqKey ig p)) :=
  (pInv_reachable kind cg ca ig ia hn).g.get p

/-- (2b) Every response is preceded by a matching request: if `m` is a response of procedure `p` in
the log of the messages sent by the NG-RAN node (in flight, delivered or not), then `m` is the
message of a response view `r`, and the AMF sent, and the NG-RAN node received and accepted, a
request of `p` with the UE NGAP ID pair of the connection whose set of PDU session IDs is exactly the
one of `r` (the response reports each PDU session of the request, successful or failed, and no other). -/
@[req "REQ-38413-8.2.1.2-005" "REQ-38413-8.2.2.2-003" "REQ-38413-8.2.3.2-026"]
theorem pdu_response_has_request (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr)
    {n : PNet} (hn : (plink kind cg ca ig ia).toLTS.Reachable n) (p : Proc) {m : NgMsg}
    (hm : m ∈ n.sentAB) (hr : isResp p m = true) :
    ∃ r : Resp, m = p.respMsg r ∧ ∃ q ∈ n.recvBA, q ∈ n.sentBA ∧ reqKey ig p q = [respKey r] := by
  have h := pInv_reachable kind cg ca ig ia hn
  obtain ⟨rs, h1, h2⟩ := h.g.get p
  have hmf : m ∈ n.sentAB.filter (isResp p) := List.mem_filter.2 ⟨hm, hr⟩
  rw [h1] at hmf
  obtain ⟨r, hrs, rfl⟩ := List.mem_map.1 hmf
  have hk : respKey r ∈ n.recvBA.flatMap (reqKey ig p) :=
    h2.subset (List.mem_append_left _ (List.mem_map.2 ⟨r, hrs, rfl⟩))
  obtain ⟨q, hq, hkq⟩ := List.mem_flatMap.1 hk
  refine ⟨r, rfl, q, hq, h.recvBASent q hq, ?_⟩
  -- a request key is empty or a singleton
  cases p <;> simp only [reqKey] at hkq ⊢ <;>
    (split at hkq <;> simp_all <;> split at hkq <;> simp_all)

/-- (2c) Exactly one response per request: for every set of PDU session IDs, the number of
responses sent with this set plus the number of requests in progress with this set is the number of
accepted requests with this set. A request is thus answered at most once, a request in progress has
no response yet, and a response exists only for a request. -/
@[req "REQ-38413-8.2.1.2-005" "REQ-38413-8.2.2.2-003" "REQ-38413-8.2.3.2-026"]
theorem pdu_response_count (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr)
    {n : PNet} (hn : (plink kind cg ca ig ia).toLTS.Reachable n) (p : Proc) :
    ∃ rs : List Resp, n.sentAB.filter (isResp p) = rs.map p.respMsg ∧
      (∀ k : Finset Nat, (rs.map respKey).count k + (p.pend n.a).count k =
        (n.recvBA.flatMap (reqKey ig p)).count k) ∧
      (n.sentAB.filter (isResp p)).length + (p.pend n.a).length =
        (n.recvBA.flatMap (reqKey ig p)).length := by
  obtain ⟨rs, h1, h2⟩ := pdu_responses kind cg ca ig ia hn p
  refine ⟨rs, h1, fun k => ?_, ?_⟩
  · rw [← List.count_append]; exact h2.count_eq k
  · rw [h1, List.length_map, ← List.length_map respKey, ← List.length_append]
    exact h2.length_eq

/-! ## Executable witnesses -/

namespace Witness

def codec0 : Codec where
  decSetup := fun o => match o with
    | [n] => some { ulTnl := n.toNat, flows := [{ qfi := 1, gbr := false }] }
    | _ => none
  decMod := fun _ => none
  decRel := fun _ => some ⟨false⟩
  decCfm := fun _ => none
  decModIndUnsucc := fun _ => none
  encSetupRes := fun _ => []
  encSetupUnsucc := fun _ => []
  encModRes := fun _ => []
  encModUnsucc := fun _ => []
  encRelRes := fun _ => []
  encNotify := fun _ => []
  encNotifyRel := fun _ => []
  encModInd := fun _ => []

def cfg0 : GnbCfg := { codec := codec0 }
def req1 : AmfEnv := .startSetup none none [⟨1, none, none, [7]⟩]

/-- The naive form of (1) is false: with two machines created for different connections, a message
in flight carries the pair of the sender, not the pair of the receiver, and the receiver does not
process it (no response, state unchanged). -/
def mismatch : PNet :=
  let m := plink .reliable cfg0 {} ⟨5, 9⟩ ⟨6, 9⟩
  (m.run m.init [.envB req1, .deliverBA]).1

#guard mismatch.sentBA.map NgMsg.apIds == [some (6, 9)]
#guard mismatch.a.ids == ⟨5, 9⟩
#guard mismatch.a == (plink .reliable cfg0 {} ⟨5, 9⟩ ⟨6, 9⟩).init.a
#guard mismatch.ab.isEmpty && mismatch.sentAB.isEmpty

/-- With the same pair at both ends: a request, its response, all carrying the pair. -/
def nominal : PNet :=
  let m := plink .reliable cfg0 {} ⟨5, 9⟩ ⟨5, 9⟩
  (m.run m.init [.envB req1, .deliverBA, .envA (.setupDone 0 fun _ => .fail (.radioNetwork 22)),
    .deliverAB]).1

#guard (nominal.sentAB.filter (isResp .setup)).length == 1
#guard nominal.recvBA.flatMap (reqKey ⟨5, 9⟩ .setup) == [keyOf [⟨1, none, none, [7]⟩]]
#guard nominal.sentAB.all fun m => m.apIds == some (5, 9)
#guard (nominal.sentAB.filter (isResp .setup)).length + (Proc.setup.pend nominal.a).length == 1
#guard nominal.b.setups.isEmpty

end Witness

end FiveGLean.TS38413.Composition.Pdu
