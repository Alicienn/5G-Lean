/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Msg.Spec

/-!
# TS 24.554 clause 10: message descriptions and the generic codec

A ProSe PC5 message (discovery or signalling) or PC8 message of clause 10 is
described by a `PMsg`: the imperative part (the message identity rows and the
mandatory IEs) followed by the optional IEs, coded as in TS 24.007 clause 11.2.
The descriptions are generated in `Messages.lean` and `PMsg.decode_encode` is
the round-trip theorem for every one of them.
-/

namespace FiveGLean.TS24554

open FiveGLean.Core FiveGLean.TS24007
open FiveGLean.TS24501.Msg (IESpec)

/-- Description of one message content table of clause 10. -/
structure PMsg where
  name : String
  clause : String
  table : String
  /-- Value of the PC5 signalling message type (clause 11.3.1), when the message has one. -/
  messageType : Option UInt8
  imperative : List IESpec
  nonImperative : List IESpec
  deriving Repr

namespace PMsg

def impShapes (s : PMsg) : List IEShape := s.imperative.map (·.shape)

/-- IEI classification of the optional part, with the rule for unknown IEIs. -/
def cls (s : PMsg) : UInt8 → IEKind := classify .fiveGS (s.nonImperative.map (·.shape))

/-- The description in the form of TS 24.007. -/
def desc (s : PMsg) : MessageDesc :=
  { imperative := s.imperative.map fun i => ⟨i.name, i.shape, i.presence⟩
    nonImperative := s.nonImperative.map fun i => ⟨i.name, i.shape, i.presence⟩ }

/-- A message content. -/
structure Body where
  imp : List ImpValue
  ies : List RawIE
  deriving Repr, DecidableEq

def encode (s : PMsg) (b : Body) : Bytes :=
  encodeImperative s.impShapes b.imp ++ encodeNonImperative b.ies

def decode (s : PMsg) (bs : Bytes) : Except DecodeError Body :=
  match decodeImperative s.impShapes bs with
  | .error e => .error e
  | .ok (imp, rest) =>
    match parseNonImperative s.cls rest with
    | .error e => .error e
    | .ok ies => .ok ⟨imp, ies⟩

/-- The imperative values fit the description and every optional IE is what its
IEI classifies it as. -/
def WellFormed (s : PMsg) (b : Body) : Prop :=
  ImpMatches s.impShapes b.imp ∧ ∀ ie ∈ b.ies, ie.Consistent s.cls

theorem decode_encode (s : PMsg) (b : Body) (h : b |> s.WellFormed) :
    decode s (encode s b) = .ok b := by
  obtain ⟨h1, h2⟩ := h
  unfold decode encode
  rw [decodeImperative_encode _ _ h1]
  simp only
  rw [parseNonImperative_encode _ _ h2]

end PMsg

end FiveGLean.TS24554
