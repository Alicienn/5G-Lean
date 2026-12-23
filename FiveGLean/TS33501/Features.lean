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
@[req "REQ-33501-5.9.3.2-026" "REQ-33501-5.9.3.2-027" "REQ-33501-5.9.3.2-028"
  "REQ-33501-5.9.3.2-029"]
def sendingSeppHeader (represented : List String) (configured : String) :
    Option String → Option String
  | some id => if represented.contains id then some id else none
  | none => match represented with
    | [only] => some only
    | _ => some configured

@[req "REQ-33501-5.9.3.2-030"]
theorem single_network_header (id c : String) : sendingSeppHeader [id] c none = some id := rfl

@[req "REQ-33501-5.9.3.2-031"]
theorem several_networks_header (a b : String) (l : List String) (c : String) :
    sendingSeppHeader (a :: b :: l) c none = some c := rfl

/-- The receiving SEPP forwards a message to the target NF only if its header
names a network of the peer SEPP, and discards it otherwise. -/
@[req "REQ-33501-5.9.3.2-032" "REQ-33501-5.9.3.2-033" "REQ-33501-5.9.3.2-034"]
def receivingSeppForward {α : Type} (peer : List String) (header : String) (message : α) :
    Option α :=
  if peer.contains header then some message else none

end FiveGLean.TS33501
