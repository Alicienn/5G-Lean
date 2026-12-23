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
@[req "REQ-33501-6.9.2.3.2-008" "REQ-33501-6.9.2.3.2-009"]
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

/-- The initial AS context: K_gNB and NCC 0; the AMF does not send an NH at the
initial set-up. -/
@[req "REQ-33501-6.9.2.1.1-001" "REQ-33501-6.9.2.1.1-002" "REQ-33501-6.9.2.1.1-003"]
def initialChain (kgnbKey : Octets) : Chain := { key := kgnbKey, ncc := 0 }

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

/-- The target cell of a handover. -/
structure TargetCell where
  pci : Octets
  arfcnDl : Octets
  deriving DecidableEq, Repr

def kngStar (key : Octets) (t : TargetCell) : Octets := kngranStarNr key t.pci t.arfcnDl

/-- The source gNB uses an unused {NH, NCC} pair when it has one (vertical
derivation), else the current K_gNB (horizontal). The result is what the target
uses directly as K_gNB, with the NCC it was derived at. -/
@[req "REQ-33501-6.9.2.3.2-001" "REQ-33501-6.9.2.3.2-002" "REQ-33501-6.9.2.3.2-003" "REQ-33501-6.9.2.3.1-004"]
def sourceDerive (current : Chain) (unused : Option Chain) (t : TargetCell) : Chain :=
  let base := unused.getD current
  { key := kngStar base.key t, ncc := base.ncc }

@[req "REQ-33501-6.9.2.3.2-004" "REQ-33501-6.9.2.3.2-005" "REQ-33501-6.9.2.3.2-006" "REQ-33501-6.9.2.3.1-006"]
def targetKgnb (received : Chain) : Chain := received

/-- What the UE does with the Handover Command: the NCC equal to the current one
means a horizontal derivation from the current K_gNB, a different NCC a vertical
one from the synchronized NH. `nh` is the UE's chain position. -/
@[req "REQ-33501-6.9.2.3.4-017" "REQ-33501-6.9.2.3.4-019" "REQ-33501-6.9.2.3.4-020" "REQ-33501-6.9.2.3.1-007"]
def ueHandover (kamf : Octets) (current nh : Chain) (received : Fin 8) (t : TargetCell) : Chain :=
  if received = current.ncc then { key := kngStar current.key t, ncc := received }
  else { key := kngStar (ueSync kamf nh received).key t, ncc := received }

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

/-- Intra-gNB-CU handover: the gNB policy retains K_gNB or derives a new one, and
says so in the Handover Command; retaining is possible only there. -/
inductive HandoverKind where
  | intraGnbCu
  | intraNgEnb
  | xn
  | n2
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.2.3.1-001" "REQ-33501-6.9.2.3.1-002" "REQ-33501-6.9.2.3.1-003" "REQ-33501-6.9.2.3.4-001"]
def mayRetainKgnb (k : HandoverKind) (policyRetain : Bool) : Bool :=
  k == .intraGnbCu && policyRetain

theorem only_intra_cu_retains (k : HandoverKind) (p : Bool) (h : mayRetainKgnb k p = true) :
    k = .intraGnbCu := by
  cases k <;> simp_all [mayRetainKgnb]

/-! ## Path switch (clause 6.9.2.3.2) -/

/-- The AMF's answer: the next {NH, NCC}; with a new K_AMF not yet used by the AS,
the new initial K_gNB at NCC 0 and the New Security Context Indicator. -/
structure PathSwitchKeys where
  pair : Chain
  nsci : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.9.2.3.2-010" "REQ-33501-6.9.2.3.2-012" "REQ-33501-6.9.2.3.2-013" "REQ-33501-6.9.2.3.2-014"]
def amfPathSwitchKeys (kamf : Octets) (c : Chain) (newKamf : Option (Octets × UInt32)) :
    PathSwitchKeys :=
  match newKamf with
  | some (k, count) => { pair := initialChain (kgnb k count .threeGpp), nsci := true }
  | none => { pair := c.next kamf, nsci := false }

@[req "REQ-33501-6.9.2.3.2-015" "REQ-33501-6.9.2.3.2-016" "REQ-33501-6.9.2.3.2-011"]
def targetStorePair (r : PathSwitchKeys) : Option Chain × Bool := (some r.pair, r.nsci)

/-- With the current K_AMF the AMF computes the next NH and sends it to the target gNB
with its NCC. -/
@[req "REQ-33501-6.2.2.1-019"]
theorem amf_sends_nh_with_ncc (kamf : Octets) (c : Chain) :
    (amfPathSwitchKeys kamf c none).pair = { key := nextHop kamf c.key, ncc := c.ncc + 1 } :=
  rfl

theorem nsci_resets_ncc (kamf : Octets) (c : Chain) (k : Octets) (n : UInt32) :
    (amfPathSwitchKeys kamf c (some (k, n))).pair.ncc = 0 := rfl

end FiveGLean.TS33501
