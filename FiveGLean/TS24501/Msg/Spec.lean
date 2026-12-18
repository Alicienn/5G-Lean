/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24007.Message
import FiveGLean.TS24007.Header

/-!
# TS 24.501 clause 8: message descriptions and the generic body codec

A 5GMM or 5GSM message is described by a `MsgSpec`: its name, protocol, message
type octet, direction, the imperative part (mandatory V, LV and LV-E IEs, in
order) and the IEs of the non-imperative part with IEI, presence requirement and
format. The specs of all messages of clause 8 are generated in `Msg/Tables.lean`.

The body of a message (everything after the header) is a list of imperative
values and a list of `RawIE` of the non-imperative part (TS 24.007 clause 11.2).
`Body.decode` reads IEs with the IEI classification of the message description
and the 5GS rule for unknown IEIs (TS 24.007 clause 11.2.4), and
`Body.decode_encode` is the round-trip theorem for every message description.
-/

namespace FiveGLean.TS24501.Msg

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24007

/-- Direction column of the message tables. -/
inductive Direction where
  | ueToNetwork | networkToUE | both
  deriving Repr, DecidableEq

/-- One IE row of a message content table. -/
structure IESpec where
  name : String
  /-- Clause of TS 24.501 that defines the IE (column Type/Reference). -/
  refClause : String
  presence : Presence
  shape : IEShape
  /-- Length column: bounds on the whole IE (IEI and length field included), when given. -/
  lenMin : Option Nat := none
  lenMax : Option Nat := none
  deriving Repr, DecidableEq

/-- Description of a message (one table of clause 8): IE names, presence, format and the
conditions of presence (kept to the procedures, see ambiguities.md). -/
@[req "REQ-24501-8.1-001" "REQ-24501-8.1-002" "REQ-24501-8.1-003"]
structure MsgSpec where
  name : String
  clause : String
  proto : L3Protocol
  direction : Direction
  /-- Value of the message type IE (clause 9.7). -/
  messageType : UInt8
  imperative : List IESpec
  nonImperative : List IESpec
  deriving Repr

namespace MsgSpec

def impShapes (s : MsgSpec) : List IEShape := s.imperative.map (·.shape)

def knownShapes (s : MsgSpec) : List IEShape := s.nonImperative.map (·.shape)

/-- IEI classification of the non-imperative part (5GS unknown-IEI rule). -/
def cls (s : MsgSpec) : UInt8 → IEKind := classify .fiveGS s.knownShapes

/-- The description in the form of TS 24.007. -/
def desc (s : MsgSpec) : MessageDesc :=
  { imperative := s.imperative.map fun i => ⟨i.name, i.shape, i.presence⟩
    nonImperative := s.nonImperative.map fun i => ⟨i.name, i.shape, i.presence⟩ }

end MsgSpec

/-- The content of a message after the header. -/
structure Body where
  imp : List ImpValue
  ies : List RawIE
  deriving Repr, DecidableEq

namespace Body

def encode (s : MsgSpec) (b : Body) : Bytes :=
  encodeImperative s.impShapes b.imp ++ encodeNonImperative b.ies

/-- The body is a succession of the imperative part and the non-imperative part,
which runs to the end of the message. -/
@[req "REQ-24501-9.11.1-001"]
def decode (s : MsgSpec) (bs : Bytes) : Except DecodeError Body :=
  match decodeImperative s.impShapes bs with
  | .error e => .error e
  | .ok (imp, rest) =>
    match parseNonImperative s.cls rest with
    | .error e => .error e
    | .ok ies => .ok ⟨imp, ies⟩

/-- Well-formed bodies: the imperative values fit the shapes of the description
and every IE of the non-imperative part is what its IEI classifies it as. -/
def WellFormed (s : MsgSpec) (b : Body) : Prop :=
  ImpMatches s.impShapes b.imp ∧ ∀ ie ∈ b.ies, ie.Consistent s.cls

theorem decode_encode (s : MsgSpec) (b : Body) (h : b.WellFormed s) :
    decode s (encode s b) = .ok b := by
  obtain ⟨h1, h2⟩ := h
  unfold decode encode
  rw [decodeImperative_encode _ _ h1]
  simp only
  rw [parseNonImperative_encode _ _ h2]

end Body

end FiveGLean.TS24501.Msg
