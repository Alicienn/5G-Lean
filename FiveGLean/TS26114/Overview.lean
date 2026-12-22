/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clause 4: system description

The network functions around an MTSI client.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- The functions that may stand in the path of an MTSI session. -/
inductive NetworkFunction where
  | applicationServer | mediaResourceFunctionProcessor | mediaGateway
  deriving DecidableEq, Repr

/-- What each function is there for: application servers in the control plane give supplementary
services; an MRFP does conferences and transcoding and acts as an MTSI client, with the MRFC; a
media gateway, also with more limited bit rates, interworks with other networks such as
3G-324M. -/
@[req "REQ-26114-4.1-001" "REQ-26114-4.3-001" "REQ-26114-4.3-002" "REQ-26114-4.3-003"]
def NetworkFunction.purpose : NetworkFunction → List String
  | .applicationServer => ["call hold and resume", "call forwarding", "multi-party calls"]
  | .mediaResourceFunctionProcessor => ["conference", "transcoding"]
  | .mediaGateway => ["3G-324M interworking", "network interworking"]

/-- A media gateway may support fewer bit rates than other clients. -/
@[req "REQ-26114-4.3-004"]
def gatewayRates (clientRates supported : List Nat) : List Nat :=
  clientRates.filter supported.contains

theorem gatewayRates_sublist (c s : List Nat) : (gatewayRates c s).Sublist c :=
  List.filter_sublist

/-- An MTSI client may support several inputs and outputs of one media type, and also
non-conversational media such as messaging. -/
@[req "REQ-26114-4.2-001" "REQ-26114-4.2-002"]
def clientMedia (inputs outputs : Nat) (messaging : Bool) : Nat × Nat × Bool :=
  (inputs, outputs, messaging)

end FiveGLean.TS26114
