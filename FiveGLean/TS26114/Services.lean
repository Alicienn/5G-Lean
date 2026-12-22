/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clauses 13 and 14: interworking with messaging and supplementary services
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- MSRP messaging in MTSI follows TS 26.141 with the strength of each statement there. -/
@[req "REQ-26114-13-001"]
def messagingSpec : String := "TS 26.141"

/-- A supplementary service that creates, renders or manipulates media meets the MTSI client
requirements: the codecs of clauses 5.2.1 to 5.2.3 where applicable and the transport of
clause 7. -/
@[req "REQ-26114-14.2-001" "REQ-26114-14.2-002" "REQ-26114-14.2-003"]
def serviceCodecClauses (speech video text : Bool) : List String :=
  (if speech then ["5.2.1"] else []) ++ (if video then ["5.2.2"] else []) ++
    (if text then ["5.2.3"] else []) ++ ["7"]

/-- The actions that keep a change of media flow state smooth. -/
inductive Transition where
  | resetSpeechDecoder | fullIntraRefresh
  deriving DecidableEq, Repr

/-- After a state change of the session, nodes originating or ending media reset the speech
decoders and start video with a full intra refresh, even on encoders still active. -/
@[req "REQ-26114-14.3-001" "REQ-26114-14.3-002" "REQ-26114-14.3-003"
  "REQ-26114-14.3-004"]
def transitionActions (speech video : Bool) : List Transition :=
  (if speech then [.resetSpeechDecoder] else []) ++ (if video then [.fullIntraRefresh] else [])

/-- A data channel media description marked `inactive` is suspended during a hold. -/
@[req "REQ-26114-14.3-005"]
def dataChannelSuspended (direction : String) : Bool := direction == "inactive"

end FiveGLean.TS26114
