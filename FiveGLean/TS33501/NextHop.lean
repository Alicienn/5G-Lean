/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.TransitionSteps

/-!
# TS 33.501 clause 6.9.2: AS key handling in mobility

The NH chain and its chaining counter NCC (three bits), vertical and horizontal
K_NG-RAN* derivation at the source gNB, the path switch, and the way the UE
catches up with the NH chain. `ue_catches_up` shows that the UE, iterating until
its NCC matches the received one, lands on the network's NH as long as the
network is fewer than eight hops ahead.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-- A position in the NH chain: the key (K_gNB at position 0, then NH values) and
its NCC. -/
structure Chain where
  key : Octets
  ncc : Fin 8
  deriving DecidableEq, Repr

/-- One step of Annex A.10: the next NH, NCC increased modulo 8. -/
def Chain.next (kamf : Octets) (c : Chain) : Chain :=
  { key := nextHop kamf c.key, ncc := c.ncc + 1 }

/-- `n` steps along the chain. -/
def Chain.advance (kamf : Octets) : Nat → Chain → Chain
  | 0, c => c
  | n + 1, c => Chain.advance kamf n (c.next kamf)

theorem Chain.ncc_advance (kamf : Octets) (n : Nat) (c : Chain) :
    (c.advance kamf n).ncc.val = (c.ncc.val + n) % 8 := by
  induction n generalizing c with
  | zero => simp only [Chain.advance, Nat.add_zero]; omega
  | succ n ih =>
    simp only [Chain.advance, ih, Chain.next, Fin.val_add]
    omega

/-- The AS context that starts at K_gNB, with NCC 0. -/
def initialChain (kgnbKey : Octets) : Chain := { key := kgnbKey, ncc := 0 }

theorem Chain.advance_succ (kamf : Octets) (n : Nat) (c : Chain) :
    c.advance kamf (n + 1) = (c.advance kamf n).next kamf := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (c.next kamf)

/-- The SYNC input of Annex A.10 along a chain is the newly derived K_gNB for the first NH
and the previous NH for every later one. -/
@[req "REQ-33501-A.10-002"]
theorem nh_sync_input (kamf kgnbKey : Octets) (n : Nat) :
    ((initialChain kgnbKey).advance kamf 1).key = nextHop kamf kgnbKey ∧
      ((initialChain kgnbKey).advance kamf (n + 2)).key =
        nextHop kamf ((initialChain kgnbKey).advance kamf (n + 1)).key := by
  refine ⟨rfl, ?_⟩
  rw [Chain.advance_succ]
  rfl

/-- For an initial AS security context the AMF and the UE derive K_gNB from K_AMF and the
uplink NAS COUNT, and the first NH from K_gNB (Annex A.10). -/
@[req "REQ-33501-6.9.2.1.1-001"]
def initialAsKeys (kamf : Octets) (ulCount : UInt32) : Octets × Octets :=
  (kgnb kamf ulCount .threeGpp, nextHop kamf (kgnb kamf ulCount .threeGpp))

/-- On the Initial Context Setup Request the gNB takes the K_gNB and sets the NCC to zero. -/
@[req "REQ-33501-6.9.2.1.1-003"]
def gnbOnInitialContextSetup (msg : InitialContextSetupKey) : Chain := { key := msg.kgnb, ncc := 0 }

/-- The UE's synchronisation: iterate Annex A.10 until the NCC matches the one in
the Handover Command. -/
@[req "REQ-33501-6.9.2.3.4-018"]
def ueSync (kamf : Octets) (mine : Chain) (received : Fin 8) : Chain :=
  mine.advance kamf ((received.val + 8 - mine.ncc.val) % 8)

theorem ueSync_ncc (kamf : Octets) (mine : Chain) (r : Fin 8) :
    (ueSync kamf mine r).ncc = r := by
  apply Fin.ext
  rw [ueSync, Chain.ncc_advance]
  have := mine.ncc.isLt
  have := r.isLt
  omega

/-- If the network is `d < 8` steps ahead of the UE on the same chain, the UE
reaches exactly the network's NH. -/
theorem ue_catches_up (kamf : Octets) (mine : Chain) (d : Nat) (hd : d < 8) :
    ueSync kamf mine (mine.advance kamf d).ncc = mine.advance kamf d := by
  unfold ueSync
  have h := Chain.ncc_advance kamf d mine
  have := mine.ncc.isLt
  have e : ((mine.advance kamf d).ncc.val + 8 - mine.ncc.val) % 8 = d := by omega
  rw [e]

/-- The limit of three bits: eight steps ahead looks like no step at all. -/
theorem eight_steps_alias (kamf : Octets) (mine : Chain) :
    ueSync kamf mine (mine.advance kamf 8).ncc = mine := by
  have h : (mine.advance kamf 8).ncc = mine.ncc := by
    apply Fin.ext
    rw [Chain.ncc_advance]
    have := mine.ncc.isLt
    omega
  rw [h, ueSync]
  have : (mine.ncc.val + 8 - mine.ncc.val) % 8 = 0 := by omega
  rw [this, Chain.advance]

/-- The target cell of a handover; `eutra` for a cell of an ng-eNB, whose frequency is an
EARFCN-DL. -/
structure TargetCell where
  pci : Octets
  arfcnDl : Octets
  eutra : Bool := false
  deriving DecidableEq, Repr

/-- K_NG-RAN* for the target cell: Annex A.11 for a gNB, Annex A.12 for an ng-eNB. -/
def kngStar (key : Octets) (t : TargetCell) : Octets :=
  if t.eutra then kngranStarEutra key t.pci t.arfcnDl else kngranStarNr key t.pci t.arfcnDl

/-- The NG-RAN (a gNB, or an ng-eNB that uses K_gNB as K_eNB) derives all further access
stratum keys: the RRC and user plane keys from the K_gNB it holds, and K_NG-RAN* for a
target cell from an NH it holds, else from that K_gNB. -/
@[req "REQ-33501-6.2.2.1-022"]
def ngRanFurtherAsKeys (kgnbKey : Octets) (nh : Option Octets) (target : TargetCell)
    (ciphering integrity : UInt8) : AsKeys × Octets :=
  (gnbAsKeys kgnbKey ciphering integrity, kngStar (nh.getD kgnbKey) target)

/-- The source gNB uses an unused {NH, NCC} pair when it has one (vertical
derivation), else the current K_gNB (horizontal). The result is what the target
uses directly as K_gNB, with the NCC it was derived at. -/
@[req "REQ-33501-6.9.2.3.2-001" "REQ-33501-6.9.2.3.2-002"]
def sourceDerive (current : Chain) (unused : Option Chain) (t : TargetCell) : Chain :=
  let base := unused.getD current
  { key := kngStar base.key t, ncc := base.ncc }

/-- The Xn Handover Request of the source gNB carries the pair to the target gNB. -/
structure XnHandoverRequest where
  pair : Chain
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.2.3.2-003"]
def sourceXnRequest (current : Chain) (unused : Option Chain) (t : TargetCell) :
    XnHandoverRequest :=
  ⟨sourceDerive current unused t⟩

/-- At an intra-gNB-CU handover the gNB says whether K_gNB is retained. -/
inductive KgnbInstruction where
  | retain
  | change
  deriving DecidableEq, Repr

/-- What the Handover Command tells the UE about the keys. -/
structure HoCommandKeys where
  ncc : Fin 8
  instruction : KgnbInstruction
  deriving DecidableEq, Repr

/-- The target gNB uses the received K_NG-RAN* as its K_gNB, keeps the received NCC with it
and puts that NCC into the Handover Command. -/
@[req "REQ-33501-6.9.2.3.2-004" "REQ-33501-6.9.2.3.2-005" "REQ-33501-6.9.2.3.2-006"]
def targetPrepare (r : XnHandoverRequest) : Chain × HoCommandKeys :=
  (r.pair, ⟨r.pair.ncc, .change⟩)

/-- What the UE does with the Handover Command: the NCC equal to the current one
means a horizontal derivation from the current K_gNB, a different NCC a vertical
one from the synchronized NH. `nh` is the UE's chain position. -/
@[req "REQ-33501-6.9.2.3.4-017" "REQ-33501-6.9.2.3.4-019" "REQ-33501-6.9.2.3.4-020"]
def ueHandover (kamf : Octets) (current nh : Chain) (received : Fin 8) (t : TargetCell) : Chain :=
  if received = current.ncc then { key := kngStar current.key t, ncc := received }
  else { key := kngStar (ueSync kamf nh received).key t, ncc := received }

/-- The KEY input of the K_NG-RAN* derivation (Annex A.11 for a gNB, A.12 for an ng-eNB) is
the synchronized NH when the NCC of the command moved on, else the current K_gNB/K_eNB. -/
theorem ueHandover_key_input (kamf : Octets) (current nh : Chain) (received : Fin 8)
    (t : TargetCell) :
    (ueHandover kamf current nh received t).key =
      kngStar (if received = current.ncc then current.key else (ueSync kamf nh received).key)
        t := by
  unfold ueHandover
  split <;> rfl

/-- The KEY input at both ends: the source takes the fresh NH when it holds one, else its
current key; the UE takes the NH when the NCC of the command moved on, else its current key. -/
@[req "REQ-33501-A.11-002" "REQ-33501-A.12-002" "REQ-33501-6.9.2.3.1-004"]
theorem handover_key_input (kamf : Octets) (current nh : Chain) (unused : Option Chain)
    (received : Fin 8) (t : TargetCell) :
    (sourceDerive current unused t).key = kngStar (unused.getD current).key t ∧
    (ueHandover kamf current nh received t).key =
      kngStar (if received = current.ncc then current.key else (ueSync kamf nh received).key)
        t :=
  ⟨rfl, ueHandover_key_input kamf current nh received t⟩

/-- Horizontal derivation: UE and source agree. -/
theorem horizontal_agree (kamf : Octets) (current nh : Chain) (t : TargetCell) :
    ueHandover kamf current nh current.ncc t = sourceDerive current none t := by
  simp [ueHandover, sourceDerive]

/-- Vertical derivation: with the NH chain `d < 8` steps ahead and a fresh NCC,
UE and source derive the same K_NG-RAN*. -/
theorem vertical_agree (kamf : Octets) (current nh : Chain) (d : Nat) (hd : d < 8)
    (t : TargetCell) (hf : (nh.advance kamf d).ncc ≠ current.ncc) :
    ueHandover kamf current nh (nh.advance kamf d).ncc t =
      sourceDerive current (some (nh.advance kamf d)) t := by
  simp [ueHandover, sourceDerive, hf, ue_catches_up kamf nh d hd]

/-- The kinds of handover. -/
inductive HandoverKind where
  | intraGnbCu
  | intraNgEnb
  | xn
  | n2
  deriving DecidableEq, Repr

/-- The gNB policy may retain K_gNB only at an intra-gNB-CU handover. -/
@[req "REQ-33501-6.9.2.3.1-003"]
def mayRetainKgnb (k : HandoverKind) (policyRetain : Bool) : Bool :=
  k == .intraGnbCu && policyRetain

theorem only_intra_cu_retains (k : HandoverKind) (p : Bool) (h : mayRetainKgnb k p = true) :
    k = .intraGnbCu := by
  cases k <;> simp_all [mayRetainKgnb]

/-- The Handover Command of a gNB carries the NCC used for the derivation and, at an
intra-gNB-CU handover, says whether K_gNB is retained or changed. -/
@[req "REQ-33501-6.9.2.3.1-002" "REQ-33501-6.9.2.3.1-005"]
def gnbHoCommand (k : HandoverKind) (policyRetain : Bool) (derived : Chain) : HoCommandKeys :=
  ⟨derived.ncc, if mayRetainKgnb k policyRetain then .retain else .change⟩

/-- The K_gNB policy of a gNB: it says at which intra-gNB-CU handovers, given by the source
and the target cell, K_gNB can be retained. At all others a new K_gNB has to be derived. -/
structure KgnbRetentionPolicy where
  retains : (sourcePci targetPci : Octets) → Bool

/-- The gNB decides by its policy whether an intra-gNB-CU handover retains K_gNB or derives a
new one. -/
@[req "REQ-33501-6.9.2.3.1-001"]
def gnbDecidesKgnb (policy : KgnbRetentionPolicy) (sourcePci targetPci : Octets) :
    KgnbInstruction :=
  if policy.retains sourcePci targetPci then .retain else .change

/-- The key the gNB uses after the handover it commanded. -/
def gnbKeyAfter (cmd : HoCommandKeys) (current derived : Chain) : Chain :=
  match cmd.instruction with
  | .retain => current
  | .change => derived

/-- What the UE does with a Handover Command: it keeps the current K_gNB only at an
intra-gNB-CU handover that says so, and otherwise derives as for every handover. -/
def ueOnHoCommand (k : HandoverKind) (kamf : Octets) (current nh : Chain) (cmd : HoCommandKeys)
    (t : TargetCell) : Chain :=
  if k == .intraGnbCu && cmd.instruction == .retain then current
  else ueHandover kamf current nh cmd.ncc t

/-- When K_gNB is retained, the gNB and the UE both continue with the current one. -/
@[req "REQ-33501-6.9.2.3.1-007"]
theorem retained_key_continues (kamf : Octets) (current nh derived : Chain) (t : TargetCell) :
    gnbKeyAfter (gnbHoCommand .intraGnbCu true derived) current derived = current ∧
      ueOnHoCommand .intraGnbCu kamf current nh (gnbHoCommand .intraGnbCu true derived) t =
        current :=
  ⟨rfl, rfl⟩

/-- The UE derives in the same way for every kind of handover; the one exception is an
intra-gNB-CU handover whose command says to retain the key, where it keeps it. -/
@[req "REQ-33501-6.9.2.3.4-001"]
theorem ue_same_for_all_handovers (kamf : Octets) (current nh : Chain) (cmd : HoCommandKeys)
    (t : TargetCell) :
    (∀ k, k ≠ .intraGnbCu ∨ cmd.instruction ≠ .retain →
        ueOnHoCommand k kamf current nh cmd t = ueHandover kamf current nh cmd.ncc t) ∧
      (cmd.instruction = .retain →
        ueOnHoCommand .intraGnbCu kamf current nh cmd t = current) := by
  constructor
  · intro k h
    cases k <;> cases hi : cmd.instruction <;> simp_all [ueOnHoCommand]
  · intro h
    simp [ueOnHoCommand, h]

/-- After an intra-gNB-CU handover that changes the key to the derived K_NG-RAN*, the gNB and
the UE both use it as their K_gNB, with a horizontal derivation from the current K_gNB and with
a vertical one from an unused NH. -/
@[req "REQ-33501-6.9.2.3.1-006"]
theorem gnb_and_ue_use_kng_ran (kamf : Octets) (current nh : Chain) (d : Nat) (hd : d < 8)
    (t : TargetCell) (hf : (nh.advance kamf d).ncc ≠ current.ncc) :
    let horizontal := sourceDerive current none t
    let vertical := sourceDerive current (some (nh.advance kamf d)) t
    let change := fun derived => gnbHoCommand .intraGnbCu false derived
    (gnbKeyAfter (change horizontal) current horizontal = horizontal ∧
        ueOnHoCommand .intraGnbCu kamf current nh (change horizontal) t = horizontal) ∧
      (gnbKeyAfter (change vertical) current vertical = vertical ∧
        ueOnHoCommand .intraGnbCu kamf current nh (change vertical) t = vertical) :=
  ⟨⟨rfl, horizontal_agree kamf current nh t⟩, ⟨rfl, vertical_agree kamf current nh d hd t hf⟩⟩

/-! ## Path switch (clause 6.9.2.3.2) -/

/-- What the AMF keeps for the handover keys: the K_AMF of the currently active 5G NAS security
context and the {NH, NCC} pair it computed last. `asOutOfSync` is set when the AMF has activated
a new 5G NAS security context whose K_AMF the current AS security context is not based on, and no
UE Context Modification has succeeded since; it holds the uplink NAS COUNT of the most recent NAS
Security Mode Complete. -/
structure AmfHandoverKeys where
  activeNasKamf : Octets
  kept : Chain
  asOutOfSync : Option UInt32

/-- The NGAP PATH SWITCH REQUEST ACKNOWLEDGE with the {NH, NCC} pair for the target gNB and the
New Security Context Indicator. -/
structure PathSwitchRequestAcknowledge where
  nhNcc : Chain
  nsci : Bool
  deriving DecidableEq, Repr

/-- On an NGAP PATH SWITCH REQUEST the AMF increases its locally kept NCC by one, computes a
fresh NH from its stored NH (Annex A.10) with the K_AMF of the currently active 5G NAS security
context, and sends the new pair to the target gNB in the acknowledge. When the AS is not yet
based on that K_AMF, the pair is instead a new initial K_gNB with NCC 0, sent with the NSCI. -/
@[req "REQ-33501-6.9.2.3.2-008" "REQ-33501-6.9.2.3.2-009" "REQ-33501-6.9.2.3.2-010"]
def amfOnPathSwitchRequest (amf : AmfHandoverKeys) :
    AmfHandoverKeys × PathSwitchRequestAcknowledge :=
  match amf.asOutOfSync with
  | some smcComplete =>
    let fresh : Chain := { key := kgnb amf.activeNasKamf smcComplete .threeGpp, ncc := 0 }
    ({ amf with kept := fresh, asOutOfSync := none }, { nhNcc := fresh, nsci := true })
  | none =>
    let fresh : Chain := { key := nextHop amf.activeNasKamf amf.kept.key, ncc := amf.kept.ncc + 1 }
    ({ amf with kept := fresh }, { nhNcc := fresh, nsci := false })

/-- With a new K_AMF that the AS is not based on yet, the acknowledge carries as its {NH, NCC}
pair a new initial K_gNB from that K_AMF with NCC 0, and in addition the NSCI. -/
@[req "REQ-33501-6.9.2.3.2-012" "REQ-33501-6.9.2.3.2-014" "REQ-33501-6.9.2.3.2-015"]
theorem acknowledge_after_new_kamf (amf : AmfHandoverKeys) (smcComplete : UInt32)
    (h : amf.asOutOfSync = some smcComplete) :
    (amfOnPathSwitchRequest amf).2 =
      { nhNcc := { key := kgnb amf.activeNasKamf smcComplete .threeGpp, ncc := 0 },
        nsci := true } := by
  simp [amfOnPathSwitchRequest, h]

/-- The AMF's answer: the next {NH, NCC}; with a new K_AMF not yet used by the AS,
the new initial K_gNB at NCC 0 and the New Security Context Indicator. -/
structure PathSwitchKeys where
  pair : Chain
  nsci : Bool
  deriving DecidableEq, Repr

def amfPathSwitchKeys (kamf : Octets) (c : Chain) (newKamf : Option (Octets × UInt32)) :
    PathSwitchKeys :=
  match newKamf with
  | some (k, count) => { pair := initialChain (kgnb k count .threeGpp), nsci := true }
  | none => { pair := c.next kamf, nsci := false }

/-- What a gNB keeps for further handovers. -/
structure GnbKeyStore where
  unused : Option Chain
  keySetChange : Bool
  deriving DecidableEq, Repr

/-- The Path Switch Request that the target gNB sends to the AMF. -/
structure PathSwitchRequest where
  ueId : Nat
  deriving DecidableEq, Repr

/-- Where the target gNB stands in the handover signalling with the UE. -/
inductive HandoverSignalling where
  | inProgress
  | completed
  deriving DecidableEq, Repr

/-- The target gNB sends the Path Switch Request once it has completed the handover
signalling with the UE. -/
@[req "REQ-33501-6.9.2.3.2-007"]
def targetOnHandoverSignalling (ueId : Nat) : HandoverSignalling → Option PathSwitchRequest
  | .completed => some ⟨ueId⟩
  | .inProgress => none

/-- On the Path Switch Request Acknowledge the target gNB stores the received pair for
further handovers in place of the unused ones it had. -/
@[req "REQ-33501-6.9.2.3.2-011"]
def targetStorePair (_old : GnbKeyStore) (r : PathSwitchKeys) : GnbKeyStore :=
  { unused := some r.pair, keySetChange := r.nsci }

/-- Whether the target gNB performs an intra-cell handover at once. -/
def intraCellNow (s : GnbKeyStore) : Bool := s.keySetChange

/-- After an NSCI the target gNB performs an intra-cell handover immediately. -/
@[req "REQ-33501-6.9.2.3.2-017"]
theorem intra_cell_after_nsci (old : GnbKeyStore) (r : PathSwitchKeys) (h : r.nsci = true) :
    intraCellNow (targetStorePair old r) = true := h

/-- With the current K_AMF the AMF computes the next NH and sends it to the target gNB
with its NCC. -/
@[req "REQ-33501-6.2.2.1-019"]
theorem amf_sends_nh_with_ncc (kamf : Octets) (c : Chain) :
    (amfPathSwitchKeys kamf c none).pair = { key := nextHop kamf c.key, ncc := c.ncc + 1 } :=
  rfl

/-- With a new K_AMF the pair of the acknowledge is the new initial K_gNB with NCC 0. -/
theorem nsci_pair_is_initial (kamf : Octets) (c : Chain) (k : Octets) (n : UInt32) :
    (amfPathSwitchKeys kamf c (some (k, n))).pair = initialChain (kgnb k n .threeGpp) := rfl

theorem nsci_resets_ncc (kamf : Octets) (c : Chain) (k : Octets) (n : UInt32) :
    (amfPathSwitchKeys kamf c (some (k, n))).pair.ncc = 0 := rfl

/-- The keys the UE derives when it resumes: K_NG-RAN* for the target cell, from the
current K_gNB (same NCC) or from the synchronized NH (new NCC), with the ARFCN of an NR or
an E-UTRA cell, and the AS keys below it. -/
@[req "REQ-33501-6.8.2.1.3-009" "REQ-33501-6.8.2.1.3-010"]
def resumptionKeys (kamf : Octets) (current nh : Chain) (ncc : Fin 8) (t : TargetCell)
    (algs : ChosenAlgs) : ResumptionKeys :=
  let kng := (ueHandover kamf current nh ncc t).key
  { kNgRanStar := kng
    kRrcInt := algKey kng .rrcInt (UInt8.ofNat algs.integrity.val) 128
    kRrcEnc := algKey kng .rrcEnc (UInt8.ofNat algs.ciphering.val) 128
    kUpInt := algKey kng .upInt (UInt8.ofNat algs.integrity.val) 128
    kUpEnc := algKey kng .upEnc (UInt8.ofNat algs.ciphering.val) 128 }

/-- The Xn-AP Retrieve UE Context Request of the target node: the I-RNTI and the ResumeMAC-I
received from the UE, and the target Cell-ID. -/
structure RetrieveContextRequest where
  iRnti : Octets
  resumeMacI : BitVec 16
  targetCellId : Octets

/-- What the source node keeps for a suspended UE under its I-RNTI: the AS key chain, an
unused {NH, NCC} pair if it has one, the K_RRCint, the source PCI and C-RNTI, and the UE 5G AS
security context. -/
structure SuspendedUeContext where
  current : Chain
  unused : Option Chain
  krrcInt : Octets
  sourcePci : Octets
  sourceCRnti : Octets
  caps : UeSecurityCapabilities
  upPolicy : List SessionPolicy
  upActivation : List (Nat × UpActivation)
  used : ChosenAlgs

/-- What the source node answers to the target node. -/
inductive RetrieveAnswer where
  /-- Retrieve UE Context Response with the UE 5G AS security context. -/
  | response (ueContext : RetrievedAsContext)
  /-- Retrieve UE Context Failure: the source node keeps the UE context. -/
  | contextKept
  /-- The I-RNTI, the cell or the ResumeMAC-I is not accepted. -/
  | refused

/-- The source node retrieves the context stored under the I-RNTI and verifies the ResumeMAC-I
with its K_RRCint. After a successful verification it may keep the context (`relocate` false).
Otherwise it derives the new K_NG-RAN* for the target cell and responds with the UE context. -/
@[req "REQ-33501-6.8.2.1.3-011" "REQ-33501-6.8.2.1.3-012" "REQ-33501-6.8.2.2.2-006"]
def sourceAnswersRetrieve (mac : ResumeMacInput → BitVec 16)
    (encode : VarResumeMacInput → Octets) (cells : Octets → Option TargetCell)
    (contexts : Octets → Option SuspendedUeContext) (relocate : Bool)
    (request : RetrieveContextRequest) : RetrieveAnswer :=
  match contexts request.iRnti, cells request.targetCellId with
  | some ue, some cell =>
    let input := encode { sourcePci := ue.sourcePci, targetCellId := request.targetCellId,
                          sourceCRnti := ue.sourceCRnti }
    if mac (resumeMacInput ue.krrcInt input) = request.resumeMacI then
      if relocate then
        let new := sourceDerive ue.current ue.unused cell
        .response { kngranStar := new.key, ncc := new.ncc.val, caps := ue.caps,
                    upPolicy := ue.upPolicy, upActivation := ue.upActivation,
                    algorithms := ue.used }
      else .contextKept
    else .refused
  | _, _ => .refused

/-- The UE receives RRCResume. It derives the keys from the new K_NG-RAN*, deciphers the
message with the new K_RRCenc and verifies its PDCP MAC-I with the new K_RRCint. Only a
verified message replaces the current AS security context, and with it the current K_RRCint,
by one holding the new keys. `decrypt` gives back the message and its MAC-I. -/
@[req "REQ-33501-6.8.2.1.3-020" "REQ-33501-6.8.2.1.3-021"]
def ueReceivesRrcResume (decrypt : Octets → Octets → Octets × Octets)
    (pdcpMac : Octets → Octets → Octets) (kamf : Octets) (chain nh : Chain) (received : Fin 8)
    (t : TargetCell) (algs : ChosenAlgs) (current : AsContext) (protectedPdu : Octets) :
    AsContext × Option Octets :=
  let keys := resumptionKeys kamf chain nh received t algs
  let (message, macI) := decrypt keys.kRrcEnc protectedPdu
  if pdcpMac keys.kRrcInt message = macI then
    ({ kgnb := some keys.kNgRanStar, ncc := received.val, krrcInt := some keys.kRrcInt,
       krrcEnc := some keys.kRrcEnc, kupEnc := some keys.kUpEnc,
       kupInt := some keys.kUpInt }, some message)
  else (current, none)

end FiveGLean.TS33501
