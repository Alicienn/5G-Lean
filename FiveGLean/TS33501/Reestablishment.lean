/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.DualConnectivity

/-!
# TS 33.501 clause 6.11: security of RRC connection re-establishment

The source gNB prepares K_NG-RAN* keys and 16-bit tokens for several candidate
cells; the UE shows the token of the cell it picks. The integrity algorithm is a
parameter.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-- A cell that may receive the re-establishment request. -/
structure CandidateCell where
  cellId : Octets
  target : TargetCell
  deriving DecidableEq, Repr

/-- Inputs of the token: K_RRCint of the source cell, BEARER, DIRECTION and COUNT
all ones, over source C-RNTI, source PCI and target cell identity. -/
structure TokenInput where
  key : Octets
  bearer : BitVec 5
  direction : Bool
  count : BitVec 32
  cRnti : Octets
  sourcePci : Octets
  targetCellId : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.11-006" "REQ-33501-6.11-007" "REQ-33501-6.11-008" "REQ-33501-6.11-009"]
def tokenInput (krrcInt cRnti sourcePci targetCellId : Octets) : TokenInput :=
  { key := krrcInt, bearer := BitVec.allOnes 5, direction := true, count := BitVec.allOnes 32,
    cRnti, sourcePci, targetCellId }

/-- The token is the 16 least significant bits of the MAC. -/
@[req "REQ-33501-6.11-010"]
def token (mac : TokenInput → BitVec 32) (i : TokenInput) : BitVec 16 :=
  (mac i).truncate 16

/-- The source gNB computes the token with the NIA-algorithm of its 5G AS security context,
over the source C-RNTI, the source PCI and the target cell identity. -/
@[req "REQ-33501-6.11-005"]
def sourceToken (nia : AlgId → TokenInput → BitVec 32) (sourceAsAlgs : ChosenAlgs)
    (krrcInt sourceCRnti sourcePci targetCellId : Octets) : BitVec 16 :=
  token (nia sourceAsAlgs.integrity) (tokenInput krrcInt sourceCRnti sourcePci targetCellId)

/-- A prepared entry: the cell, its K_NG-RAN* and its token. -/
structure Prepared where
  cellId : Octets
  kngranStar : Octets
  token : BitVec 16
  deriving DecidableEq, Repr

/-- The source gNB prepares one entry per cell (of the target gNB or its own). -/
@[req "REQ-33501-6.11-002" "REQ-33501-6.11-003" "REQ-33501-6.11-004"]
def prepare (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci base : Octets)
    (cells : List CandidateCell) : List Prepared :=
  cells.map fun c =>
    { cellId := c.cellId, kngranStar := kngStar base c.target,
      token := token mac (tokenInput krrcInt cRnti sourcePci c.cellId) }

/-- The UE keeps the source K_gNB until the procedure completes. -/
structure UeReestablishment where
  sourceKgnb : Option Octets
  completed : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-33501-6.11-011"]
def UeReestablishment.release (idle : Bool) (s : UeReestablishment) : UeReestablishment :=
  if s.completed || idle then { s with sourceKgnb := none } else s

/-- The request carries the token of the chosen cell. -/
def ueRequestToken (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci cellId : Octets) :
    BitVec 16 := token mac (tokenInput krrcInt cRnti sourcePci cellId)

/-- The RRCReestablishmentRequest: the cell the UE tries to reconnect to and the token
for that cell. -/
structure ReestablishmentRequest where
  cellId : Octets
  token : BitVec 16
  deriving DecidableEq, Repr

@[req "REQ-33501-6.11-013"]
def ueReestablishmentRequest (mac : TokenInput → BitVec 32)
    (krrcInt cRnti sourcePci cellId : Octets) : ReestablishmentRequest :=
  { cellId, token := ueRequestToken mac krrcInt cRnti sourcePci cellId }

/-- The target's answer. -/
inductive ReestablishmentReply where
  | reestablishment (kgnb : Octets) (ncc : Nat)
  | rrcSetup
  deriving DecidableEq, Repr

/-- The context the source returns for a verified token: the UE 5G AS security context, with
the new K_NG-RAN*, its NCC, the algorithms used in the source cell and the capabilities. -/
structure FetchedSecurityContext where
  pair : Chain
  algs : ChosenAlgs
  caps : UeSecurityCapabilities
  deriving Repr

@[req "REQ-33501-6.11-015"]
def sourceRetrieveReply (verified : Option Chain) (algs : ChosenAlgs)
    (caps : UeSecurityCapabilities) : Option FetchedSecurityContext :=
  verified.map fun pair => { pair, algs, caps }

/-- The answer once the source has been asked: RRCReestablishment with the retrieved key and
NCC when the source verified the token and the target supports the source algorithms, else
RRCSetup. -/
def targetAfterRetrieve (supportsSourceAlgs : Bool) (r : Option FetchedSecurityContext) :
    ReestablishmentReply :=
  match r with
  | some c =>
    if supportsSourceAlgs then .reestablishment c.pair.key c.pair.ncc.val else .rrcSetup
  | none => .rrcSetup

/-- The target's answer. With an entry for the cell it validates the token itself; without
one it takes what the source returned. It re-establishes, with the NCC of the preparation
or of the context fetch, only when the token is verified and the source algorithms are
supported, else it answers RRCSetup. -/
@[req "REQ-33501-6.11-014"]
def targetReestablish (prepared : List Prepared) (cellId : Octets) (tok : BitVec 16)
    (supportsSourceAlgs : Bool) (preparedNcc : Nat)
    (fromSource : Option FetchedSecurityContext) : ReestablishmentReply :=
  match prepared.find? (·.cellId == cellId) with
  | some p =>
    if p.token == tok && supportsSourceAlgs then .reestablishment p.kngranStar preparedNcc
    else .rrcSetup
  | none => targetAfterRetrieve supportsSourceAlgs fromSource

/-- The RRCReestablishment carries the NCC of the preparation for a prepared cell, and the NCC
of the fetched context after a context fetch. -/
@[req "REQ-33501-6.11-017"]
theorem reestablishment_carries_ncc (prepared : List Prepared) (cellId : Octets)
    (tok : BitVec 16) (preparedNcc : Nat) :
    (∀ (p : Prepared) (fromSource : Option FetchedSecurityContext),
      prepared.find? (·.cellId == cellId) = some p →
        targetReestablish prepared cellId p.token true preparedNcc fromSource =
          .reestablishment p.kngranStar preparedNcc) ∧
      (prepared.find? (·.cellId == cellId) = none → ∀ c : FetchedSecurityContext,
        targetReestablish prepared cellId tok true preparedNcc (some c) =
          .reestablishment c.pair.key c.pair.ncc.val) := by
  refine ⟨fun p f h => ?_, fun h c => ?_⟩
  · simp [targetReestablish, h]
  · simp [targetReestablish, targetAfterRetrieve, h]

/-- The target answers RRCSetup when the token fails its own verification or that of the
source gNB, and when it does not support the source algorithms. -/
@[req "REQ-33501-6.11-018"]
theorem refused_reestablishment_gets_setup (prepared : List Prepared) (cellId : Octets)
    (tok : BitVec 16) (preparedNcc : Nat) :
    (∀ (p : Prepared) (supportsSourceAlgs : Bool) (fromSource : Option FetchedSecurityContext),
      prepared.find? (·.cellId == cellId) = some p →
        p.token ≠ tok ∨ supportsSourceAlgs = false →
          targetReestablish prepared cellId tok supportsSourceAlgs preparedNcc fromSource =
            .rrcSetup) ∧
      (prepared.find? (·.cellId == cellId) = none →
        (∀ (supportsSourceAlgs : Bool) (algs : ChosenAlgs) (caps : UeSecurityCapabilities),
          targetReestablish prepared cellId tok supportsSourceAlgs preparedNcc
            (sourceRetrieveReply none algs caps) = .rrcSetup) ∧
          ∀ fromSource : Option FetchedSecurityContext,
            targetReestablish prepared cellId tok false preparedNcc fromSource = .rrcSetup) := by
  refine ⟨fun p s f h hr => ?_, fun h => ⟨fun s algs caps => ?_, fun f => ?_⟩⟩
  · rcases hr with ht | hs
    · simp [targetReestablish, h, ht]
    · simp [targetReestablish, h, hs]
  · simp [targetReestablish, h, targetAfterRetrieve, sourceRetrieveReply]
  · cases f <;> simp [targetReestablish, h, targetAfterRetrieve]

/-- A wrong token never re-establishes from a prepared entry. -/
theorem wrong_token_setup (p : List Prepared) (c : Octets) (t : BitVec 16) (a : Bool) (n : Nat)
    (h : ∀ x ∈ p, x.cellId = c → x.token ≠ t) :
    targetReestablish p c t a n none = .rrcSetup := by
  unfold targetReestablish
  split
  · rename_i x e
    have hm := List.mem_of_find?_eq_some e
    have hc : x.cellId = c := by simpa using List.find?_some e
    simp [h x hm hc]
  · rfl

/-- The retrieved context and the NCC of the context fetch go into the
RRCReestablishment. -/
def targetAfterFetch (ctx : RetrievedAsContext) : ReestablishmentReply :=
  .reestablishment ctx.kngranStar ctx.ncc


/-- UE side: synchronize NH when the NCC differs, derive K_NG-RAN* for the chosen
cell and use it as K_gNB with the source algorithms. -/
def ueReestablishmentKey (kamf : Octets) (current nh : Chain) (ncc : Fin 8) (t : TargetCell) :
    Chain := ueHandover kamf current nh ncc t

/-- The UE and a source that prepared the cell hold the same K_gNB after a
horizontal preparation. -/
theorem reestablishment_keys_agree (kamf : Octets) (current nh : Chain) (c : CandidateCell) :
    (ueReestablishmentKey kamf current nh current.ncc c.target).key =
      kngStar current.key c.target := by
  simp [ueReestablishmentKey, ueHandover]

/-- The UE's reaction to the target's answer. -/
inductive UeReaction where
  | sendComplete (pdu : Srb1Pdu)
  | rejectUnverified
  | setupAsIdle
  deriving DecidableEq, Repr

/-- The UE answers a verified RRCReestablishment with RRCReestablishmentComplete, protected
with the new RRC keys, and on RRCSetup sets up the connection as from RRC_IDLE. -/
@[req "REQ-33501-6.11-026"]
def ueOnReply (macOk : Bool) (keys : Octets × Octets) (complete : Octets) :
    ReestablishmentReply → UeReaction
  | .reestablishment _ _ =>
    if macOk then .sendComplete (srb1Pdu keys complete) else .rejectUnverified
  | .rrcSetup => .setupAsIdle

/-! ## Request handling with and without a prepared cell (clause 6.11) -/

/-- What the target gNB does with an RRCReestablishmentRequest: validate the token
itself when it prepared the cell, otherwise ask the source gNB (Xn-AP Retrieve UE
Context Request with C-RNTI, PCI, token and target Cell-ID). -/
inductive TargetDecision where
  | validateLocally (p : Prepared)
  | retrieveFromSource
  deriving DecidableEq, Repr

def targetOnRequest (prepared : List Prepared) (cellId : Octets) : TargetDecision :=
  match prepared.find? (·.cellId == cellId) with
  | some p => .validateLocally p
  | none => .retrieveFromSource

/-- The source gNB verifies the token with its own K_RRCint; on success it derives
K_NG-RAN* for the target cell (vertical with an unused pair, else horizontal) and
returns the context. -/
def sourceOnRetrieve (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci : Octets)
    (current : Chain) (unused : Option Chain) (targetCellId : Octets) (t : TargetCell)
    (tok : BitVec 16) : Option Chain :=
  if tok == token mac (tokenInput krrcInt cRnti sourcePci targetCellId) then
    some (sourceDerive current unused t)
  else none

/-- The new RRC keys (K_RRCint, K_RRCenc) from K_gNB and the AS algorithms of the source
cell. -/
def reestablishmentRrcKeys (kgnb : Octets) (algs : ChosenAlgs) : Octets × Octets :=
  (algKey kgnb .rrcInt (UInt8.ofNat algs.integrity.val) 128,
    algKey kgnb .rrcEnc (UInt8.ofNat algs.ciphering.val) 128)

/-- A UE that has verified the MAC of the RRCReestablishment with the new K_RRCint answers with
RRCReestablishmentComplete on SRB1, integrity protected with that key and ciphered with the new
K_RRCenc. -/
@[req "REQ-33501-6.11-024"]
theorem ue_completes_with_new_rrc_keys (mac : Octets → Octets → BitVec 32) (kgnbKey : Octets)
    (algs : ChosenAlgs) (received complete sentKey : Octets) (ncc : Nat) (tag : BitVec 32)
    (h : mac (reestablishmentRrcKeys kgnbKey algs).1 received = tag) :
    ueOnReply (mac (reestablishmentRrcKeys kgnbKey algs).1 received == tag)
        (reestablishmentRrcKeys kgnbKey algs) complete (.reestablishment sentKey ncc) =
      .sendComplete
        { message := complete
          integrityKey := some (reestablishmentRrcKeys kgnbKey algs).1
          cipheringKey := some (reestablishmentRrcKeys kgnbKey algs).2 } := by
  simp [ueOnReply, srb1Pdu, h]

/-- The K_gNB and RRC keys the target uses after a successful token verification, its own
or that of the source. -/
def targetSecurityAfterToken (prepared : List Prepared) (cellId : Octets) (tok : BitVec 16)
    (supportsSourceAlgs : Bool) (ncc : Nat) (fromSource : Option FetchedSecurityContext)
    (algs : ChosenAlgs) : Option (Octets × Octets × Octets) :=
  match targetReestablish prepared cellId tok supportsSourceAlgs ncc fromSource with
  | .reestablishment kgnb _ => some (kgnb, reestablishmentRrcKeys kgnb algs)
  | .rrcSetup => none

/-- Whether a gNB supports the ciphering and integrity algorithms that the UE used with the
last source cell: each is in its configured AS list. -/
def targetSupports (cfg : NodeConfig) (algs : ChosenAlgs) : Bool :=
  (cfg.lists false).ciphering.contains algs.ciphering &&
    (cfg.lists false).integrity.contains algs.integrity

/-- What the target gNB does with a token: it checks its support of the source algorithms
before it takes a key and derives RRC keys. -/
def targetAfterToken (cfg : NodeConfig) (prepared : List Prepared) (cellId : Octets)
    (tok : BitVec 16) (ncc : Nat) (fromSource : Option FetchedSecurityContext)
    (algs : ChosenAlgs) : Option (Octets × Octets × Octets) :=
  targetSecurityAfterToken prepared cellId tok (targetSupports cfg algs) ncc fromSource algs

/-- After a token verified by the target (prepared cell) or by the source (context fetch), a
target that supports the source algorithms uses the K_NG-RAN* of the selected cell as K_gNB
and derives new RRC keys from it with those algorithms, whatever it would have selected
itself. A target that does not support them takes no key. -/
@[req "REQ-33501-6.11-016"]
theorem verified_token_new_rrc_keys (cfg : NodeConfig) (prepared : List Prepared)
    (cellId : Octets) (n : Nat) (algs : ChosenAlgs) :
    (targetSupports cfg algs = true →
      (∀ p, prepared.find? (·.cellId == cellId) = some p →
        targetAfterToken cfg prepared cellId p.token n none algs =
          some (p.kngranStar, reestablishmentRrcKeys p.kngranStar algs)) ∧
        (∀ (tok : BitVec 16) (c : FetchedSecurityContext),
          prepared.find? (·.cellId == cellId) = none →
            targetAfterToken cfg prepared cellId tok n (some c) algs =
              some (c.pair.key, reestablishmentRrcKeys c.pair.key algs))) ∧
      (targetSupports cfg algs = false →
        ∀ (tok : BitVec 16) (fromSource : Option FetchedSecurityContext),
          targetAfterToken cfg prepared cellId tok n fromSource algs = none) := by
  refine ⟨fun hs => ⟨fun p h => ?_, fun tok c h => ?_⟩, fun hs tok fromSource => ?_⟩
  · simp [targetAfterToken, targetSecurityAfterToken, targetReestablish, h, hs]
  · simp [targetAfterToken, targetSecurityAfterToken, targetReestablish, targetAfterRetrieve, h,
      hs]
  · unfold targetAfterToken targetSecurityAfterToken targetReestablish targetAfterRetrieve
    rw [hs]
    cases prepared.find? (·.cellId == cellId) <;> cases fromSource <;> simp

/-- The UE derives the new RRC keys from its new K_gNB and the source algorithms. -/
@[req "REQ-33501-6.11-022"]
def ueReestablishmentRrcKeys (kamf : Octets) (current nh : Chain) (ncc : Fin 8)
    (t : TargetCell) (algs : ChosenAlgs) : Octets × Octets :=
  reestablishmentRrcKeys (ueReestablishmentKey kamf current nh ncc t).key algs

/-- The UE synchronizes its NH first when the received NCC differs from its current one, derives
K_NG-RAN* from the physical cell ID and the ARFCN-DL of the selected cell, and uses it as the
K_gNB from which it derives the new RRC keys. -/
@[req "REQ-33501-6.11-019" "REQ-33501-6.11-020" "REQ-33501-6.11-021"]
theorem ue_uses_kngran_star_as_kgnb (kamf : Octets) (current nh : Chain) (ncc : Fin 8)
    (pci arfcnDl : Octets) (algs : ChosenAlgs) :
    let kngranStar := kngranStarNr
      (if ncc = current.ncc then current.key else (ueSync kamf nh ncc).key) pci arfcnDl
    (ueReestablishmentKey kamf current nh ncc { pci, arfcnDl }).key = kngranStar ∧
      ueReestablishmentRrcKeys kamf current nh ncc { pci, arfcnDl } algs =
        reestablishmentRrcKeys kngranStar algs := by
  have key : (ueReestablishmentKey kamf current nh ncc { pci, arfcnDl }).key =
      kngranStarNr (if ncc = current.ncc then current.key else (ueSync kamf nh ncc).key)
        pci arfcnDl := by
    simp only [ueReestablishmentKey, ueHandover_key_input, kngStar]
    rfl
  exact ⟨key, congrArg (reestablishmentRrcKeys · algs) key⟩

/-- The UE checks the PDCP MAC-I of RRCReestablishment with the K_RRCint that it has just
derived for the selected cell, from the received NCC and the source algorithms. -/
@[req "REQ-33501-6.11-023"]
def ueVerifiesReestablishment (nia : Octets → Octets → BitVec 32) (kamf : Octets)
    (current nh : Chain) (ncc : Fin 8) (t : TargetCell) (algs : ChosenAlgs) (message : Octets)
    (macI : BitVec 32) : Bool :=
  macI == nia (ueReestablishmentRrcKeys kamf current nh ncc t algs).1 message

/-- The messages of the reconfiguration that brings back the other radio bearers. -/
def reconfigurationPdus (keys : Octets × Octets) (messages : List Octets) : List Srb1Pdu :=
  messages.map (srb1Pdu keys)

/-- The reconfiguration only includes integrity protected and ciphered messages. -/
@[req "REQ-33501-6.11-025"]
theorem reconfiguration_all_protected (keys : Octets × Octets) (messages : List Octets)
    (p : Srb1Pdu) (h : p ∈ reconfigurationPdus keys messages) :
    p.integrityKey = some keys.1 ∧ p.cipheringKey = some keys.2 := by
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, rfl⟩

/-- The UE's token is accepted by the source. -/
theorem source_accepts_ue_token (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci : Octets)
    (current : Chain) (unused : Option Chain) (cellId : Octets) (t : TargetCell) :
    sourceOnRetrieve mac krrcInt cRnti sourcePci current unused cellId t
        (ueRequestToken mac krrcInt cRnti sourcePci cellId) =
      some (sourceDerive current unused t) := by
  simp [sourceOnRetrieve, ueRequestToken]

/-- A token for another cell, as the mac outputs differ, is refused. -/
theorem source_refuses_wrong_token (mac : TokenInput → BitVec 32)
    (krrcInt cRnti sourcePci : Octets) (current : Chain) (unused : Option Chain)
    (cellId : Octets) (t : TargetCell) (tok : BitVec 16)
    (h : tok ≠ token mac (tokenInput krrcInt cRnti sourcePci cellId)) :
    sourceOnRetrieve mac krrcInt cRnti sourcePci current unused cellId t tok = none := by
  simp [sourceOnRetrieve, h]

/-- At Xn handover the target uses the K_NG-RAN* keys received from the source; at N2
handover it replaces them by keys derived from the fresh NH of the AMF, cell by cell. -/
@[req "REQ-33501-6.11-012"]
def targetPrepared (n2 : Bool) (fromSource : List Prepared) (nh : Octets)
    (targetOf : Octets → TargetCell) : List Prepared :=
  if n2 then fromSource.map fun p => { p with kngranStar := kngStar nh (targetOf p.cellId) }
  else fromSource

theorem n2_keys_from_fresh_nh (l : List Prepared) (nh : Octets) (targetOf : Octets → TargetCell)
    (p : Prepared) (h : p ∈ targetPrepared true l nh targetOf) :
    p.kngranStar = kngStar nh (targetOf p.cellId) := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- Completeness: a UE that picks a prepared cell, possibly not the handover target, and
shows its token is re-established with the prepared key when the source algorithms are
supported. -/
@[req "REQ-33501-6.11-001"]
theorem prepared_cell_accepted (mac : TokenInput → BitVec 32) (krrcInt cRnti sourcePci base : Octets)
    (cells : List CandidateCell) (c : CandidateCell) (hc : c ∈ cells)
    (hu : (cells.map (·.cellId)).Nodup) (ncc : Nat) :
    targetReestablish (prepare mac krrcInt cRnti sourcePci base cells) c.cellId
        (ueRequestToken mac krrcInt cRnti sourcePci c.cellId) true ncc none =
      .reestablishment (kngStar base c.target) ncc := by
  have hf : (prepare mac krrcInt cRnti sourcePci base cells).find? (·.cellId == c.cellId) =
      some { cellId := c.cellId, kngranStar := kngStar base c.target,
             token := token mac (tokenInput krrcInt cRnti sourcePci c.cellId) } := by
    unfold prepare
    induction cells with
    | nil => simp at hc
    | cons x xs ih =>
      rw [List.map_cons, List.find?_cons]
      by_cases hx : x = c
      · subst hx; simp
      · have hne : (x.cellId == c.cellId) = false := by
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hu
          have hcx : c ∈ xs := by simpa [Ne.symm hx] using hc
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun e => hu.1 ⟨c, hcx, e.symm⟩
        simp only [hne]
        exact ih (by simpa [Ne.symm hx] using hc) (by simp only [List.map_cons, List.nodup_cons] at hu; exact hu.2)
  unfold targetReestablish
  rw [hf]
  simp [ueRequestToken]

end FiveGLean.TS33501
