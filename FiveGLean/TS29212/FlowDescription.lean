/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.212 clauses 5.1, 5.2 and 5.4.2: application identity and the Flow-Description AVP

The Flow-Description AVP is a restricted IPFilterRule: action `permit`, direction `out`, no
options and no inverted addresses. Addresses and ports are kept as text tokens.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- Application identifier of the Gx application (IANA registration). -/
def gxApplicationId : Nat := 16777238

/-- An application identity announced by a peer or carried in a command. -/
structure ApplicationIdentity where
  authApplicationId : Nat
  vendorId : Nat
  deriving DecidableEq, Repr

/-- The identity put in `Auth-Application-Id`, and in the `Vendor-Specific-Application-Id` of the
capabilities exchange together with the 3GPP vendor id. -/
@[req "REQ-29212-5.1-001" "REQ-29212-5.2-001" "REQ-29212-5.6.1-001"]
def gxIdentity : ApplicationIdentity := ⟨gxApplicationId, 10415⟩

/-- Protocol of a filter: a number, or `ip` when it is not used for matching. -/
inductive Protocol where
  | any
  | number (n : Nat)
  deriving DecidableEq, Repr

/-- A port or a port range. -/
inductive PortSpec where
  | single (p : Nat)
  | range (low high : Nat)
  deriving DecidableEq, Repr

/-- An address: a masked address text, `any` (source) or `assigned` (destination). -/
inductive Address where
  | unused
  | literal (text : String)
  deriving DecidableEq, Repr

/-- The restricted IPFilterRule. The source is the remote side and the destination is the UE
side (direction `out`). -/
structure FlowDescription where
  protocol : Protocol
  source : Address
  sourcePort : Option PortSpec := none
  destination : Address
  destinationPort : Option PortSpec := none
  deriving DecidableEq, Repr

def Protocol.print : Protocol → String
  | .any => "ip"
  | .number n => toString n

def PortSpec.print : PortSpec → String
  | .single p => toString p
  | .range l h => toString l ++ "-" ++ toString h

def Address.print (keyword : String) : Address → String
  | .unused => keyword
  | .literal t => t

/-- The words of the textual rule. -/
@[req "REQ-29212-5.4.2-001" "REQ-29212-5.4.2-002" "REQ-29212-5.4.2-003" "REQ-29212-5.4.2-004"]
def FlowDescription.words (f : FlowDescription) : List String :=
  ["permit", "out", f.protocol.print, "from", f.source.print "any"] ++
    (f.sourcePort.map PortSpec.print).toList ++
    ["to", f.destination.print "assigned"] ++
    (f.destinationPort.map PortSpec.print).toList

/-- The textual value of the AVP. -/
@[req "REQ-29212-5.4.2-005" "REQ-29212-5.4.2-006" "REQ-29212-5.4.2-007"]
def FlowDescription.print (f : FlowDescription) : String := " ".intercalate f.words

theorem FlowDescription.words_start (f : FlowDescription) :
    f.words.take 2 = ["permit", "out"] := by
  simp [FlowDescription.words]

/-- A token an address may not be: an inverted address or an option keyword. -/
def forbiddenToken (t : String) : Bool :=
  t.startsWith "!" || ["frag", "established", "setup", "tcpflags", "tcpoptions",
    "ipoptions", "icmptypes"].contains t

/-- A rule is admissible when no address is inverted and no option keyword appears. -/
@[req "REQ-29212-5.4.2-008" "REQ-29212-5.4.2-009"]
def FlowDescription.admissible (f : FlowDescription) : Bool :=
  !(f.words.any forbiddenToken)

end FiveGLean.TS29212
