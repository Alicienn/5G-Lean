/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Compose

/-!
# Steps of two connected peers, as a relation

`StepRel` describes the state change of `Machine.connect` for each kind of scheduling input, in
terms of the step of the peers. Invariants of the connected machine are proved once for each
constructor.
-/

namespace FiveGLean.TS38413.Composition

open FiveGLean.Core

variable {σa σb ιa ιb οa οb mab mba : Type}

/-- The state change of one step of `Machine.connect kind A B`. -/
inductive StepRel (kind : LinkKind) (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) :
    Net σa σb mab mba → Net σa σb mab mba → Prop where
  | envA (n : Net σa σb mab mba) (i : ιa) :
      StepRel kind A B n
        { n with a := (A.step n.a (.inr i)).1,
                 ab := n.ab ++ peerMsgs (A.step n.a (.inr i)).2,
                 sentAB := n.sentAB ++ peerMsgs (A.step n.a (.inr i)).2 }
  | envB (n : Net σa σb mab mba) (i : ιb) :
      StepRel kind A B n
        { n with b := (B.step n.b (.inr i)).1,
                 ba := n.ba ++ peerMsgs (B.step n.b (.inr i)).2,
                 sentBA := n.sentBA ++ peerMsgs (B.step n.b (.inr i)).2 }
  | deliverAB (n : Net σa σb mab mba) (x : mab) (rest : List mab) (h : n.ab = x :: rest) :
      StepRel kind A B n
        { n with b := (B.step n.b (.inl x)).1, ab := rest, recvAB := n.recvAB ++ [x],
                 ba := n.ba ++ peerMsgs (B.step n.b (.inl x)).2,
                 sentBA := n.sentBA ++ peerMsgs (B.step n.b (.inl x)).2 }
  | deliverBA (n : Net σa σb mab mba) (x : mba) (rest : List mba) (h : n.ba = x :: rest) :
      StepRel kind A B n
        { n with a := (A.step n.a (.inl x)).1, ba := rest, recvBA := n.recvBA ++ [x],
                 ab := n.ab ++ peerMsgs (A.step n.a (.inl x)).2,
                 sentAB := n.sentAB ++ peerMsgs (A.step n.a (.inl x)).2 }
  | same (n : Net σa σb mab mba) : StepRel kind A B n n
  | loseAB (n : Net σa σb mab mba) (h : kind = .lossy) :
      StepRel kind A B n { n with ab := n.ab.drop 1 }
  | loseBA (n : Net σa σb mab mba) (h : kind = .lossy) :
      StepRel kind A B n { n with ba := n.ba.drop 1 }

theorem stepRel_connect (kind : LinkKind) (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) (n : Net σa σb mab mba) (i : NetInput ιa ιb) :
    StepRel kind A B n ((Machine.connect kind A B).step n i).1 := by
  cases i with
  | envA e => exact .envA n e
  | envB e => exact .envB n e
  | deliverAB =>
    simp only [Machine.connect]
    cases hab : n.ab with
    | nil => exact .same n
    | cons x rest => exact .deliverAB n x rest hab
  | deliverBA =>
    simp only [Machine.connect]
    cases hba : n.ba with
    | nil => exact .same n
    | cons x rest => exact .deliverBA n x rest hba
  | loseAB =>
    simp only [Machine.connect]
    cases kind with
    | reliable => exact .same n
    | lossy => exact .loseAB n rfl
  | loseBA =>
    simp only [Machine.connect]
    cases kind with
    | reliable => exact .same n
    | lossy => exact .loseBA n rfl

end FiveGLean.TS38413.Composition
