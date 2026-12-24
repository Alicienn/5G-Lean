/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.SbaAuthz

/-!
# TS 33.501 clause 5.9.3.2: the originating network identifier

The SEPP handling of the `3gpp-Sbi-Originating-Network-Id` header. The other
requirements of clause 5 are formalized by the declarations that model the
behaviour (see `FeatureAlgorithms.lean`, `FeatureEvidence.lean` and the modules
of the procedures) or are listed in `Waivers.md`.
-/

namespace FiveGLean.TS33501

/-- The sending SEPP compares a header inserted by the NF or SCP with the
networks it represents and discards a message naming another one; without a
header it inserts its only identifier, or the configured one when it represents
several. The result is the header of the forwarded message, `none` for a
discarded message. -/
@[req "REQ-33501-5.9.3.2-026" "REQ-33501-5.9.3.2-027"]
def sendingSeppHeader (represented : List String) (configured : String) :
    Option String → Option String
  | some id => if represented.contains id then some id else none
  | none => match represented with
    | [only] => some only
    | _ => some configured

@[req "REQ-33501-5.9.3.2-030"]
theorem single_network_header (id c : String) : sendingSeppHeader [id] c none = some id := rfl

/-- A signaling message as the sending SEPP passes it to the receiving SEPP, with the value of
its `3gpp-Sbi-Originating-Network-Id` header. -/
structure ForwardedToSepp (α : Type) where
  receivingSepp : String
  originatingNetworkId : String
  message : α

/-- The sending SEPP forwards a signaling message to the receiving SEPP with the originating
network identifier header, or nothing when it discards it. `choice` is the one of the
represented identifiers that configuration and deployment select for a message without header. -/
def sendingSeppForward {α : Type} (receivingSepp : String) (represented : List String)
    (choice : Fin represented.length) (inserted : Option String) (message : α) :
    Option (ForwardedToSepp α) :=
  (sendingSeppHeader represented represented[choice] inserted).map fun id =>
    ⟨receivingSepp, id, message⟩

/-- A message whose header names a represented network is forwarded to the receiving SEPP. -/
@[req "REQ-33501-5.9.3.2-028"]
theorem matching_message_forwarded {α : Type} (peer : String) (represented : List String)
    (choice : Fin represented.length) (id : String) (message : α)
    (h : represented.contains id = true) :
    sendingSeppForward peer represented choice (some id) message =
      some ⟨peer, id, message⟩ := by
  unfold sendingSeppForward sendingSeppHeader
  simp only [h, ite_true, Option.map_some]

/-- A message without the header is sent to the receiving SEPP with the header inserted, naming
a represented network. -/
@[req "REQ-33501-5.9.3.2-029"]
theorem missing_header_inserted {α : Type} (peer : String) (represented : List String)
    (choice : Fin represented.length) (message : α) :
    ∃ id ∈ represented, sendingSeppForward peer represented choice none message =
      some ⟨peer, id, message⟩ := by
  unfold sendingSeppForward sendingSeppHeader
  match represented, choice with
  | [only], _ => exact ⟨only, List.mem_cons_self, rfl⟩
  | a :: b :: l, c => exact ⟨(a :: b :: l)[c], List.getElem_mem _, rfl⟩

/-- With several represented networks, the header carries the one that configuration and
deployment select among them. -/
@[req "REQ-33501-5.9.3.2-031"]
theorem several_networks_header {α : Type} (peer a b : String) (l : List String)
    (choice : Fin (a :: b :: l).length) (message : α) :
    sendingSeppForward peer (a :: b :: l) choice none message =
      some ⟨peer, (a :: b :: l)[choice], message⟩ := rfl

/-- The receiving SEPP forwards a message to the target NF only if its header
names a network of the peer SEPP, and discards it otherwise. -/
@[req "REQ-33501-5.9.3.2-032" "REQ-33501-5.9.3.2-033" "REQ-33501-5.9.3.2-034"]
def receivingSeppForward {α : Type} (peer : List String) (header : String) (message : α) :
    Option α :=
  if peer.contains header then some message else none

end FiveGLean.TS33501
