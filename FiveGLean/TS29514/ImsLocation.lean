/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.ImsGate

/-!
# TS 29.514 clauses B.8 and B.9: access network information and resource sharing
-/

namespace FiveGLean.TS29514.Ims.Location

open FiveGLean.Spec FiveGLean.TS29514

/-- The service operations of the P-CSCF. -/
inductive Op where
  | create
  | update
  | subscribe
  | delete
  deriving DecidableEq, Repr

/-- The event subscription that asks for the access network information once. -/
structure AniRequest where
  event : String := "ANI_REPORT"
  notifMethod : String := "ONE_TIME"
  reqAnis : List String

/-- A request for `reqAnis` (user location and/or time zone). -/
def aniRequest (reqAnis : List String) : AniRequest := ⟨"ANI_REPORT", "ONE_TIME", reqAnis⟩

/-- The operation that carries the request: without a context the P-CSCF creates one, by Subscribe
  when there is no session information and by Create when there is. -/
def aniOperation (contextExists sessionInfo : Bool) : Op :=
  if contextExists then .update else if sessionInfo then .create else .subscribe

/-- The geographical identifier may be derived from a TNAP or TWAP identifier. -/
def mapsToGeographicalId (name : String) : Bool :=
  name == "tnapId" || name == "twapId"

@[req "REQ-29514-B.8.2-001"]
def retrieveBeforeInvite : Duty := cShall (All [F "originating", F "locationRequiredByPolicy"])
  "retrieve the access network information"
/-- Operations allowed before forwarding a SIP INVITE or UPDATE. -/
@[req "REQ-29514-B.8.2-002" "REQ-29514-B.8.2-003"]
def inviteOperations : List Op := [.create, .update, .subscribe]
@[req "REQ-29514-B.8.2-004"]
theorem initial_invite_creates (s : Bool) :
    aniOperation false s = (if s then .create else .subscribe) := by cases s <;> rfl
@[req "REQ-29514-B.8.2-005" "REQ-29514-B.8.2-006"]
def forwardInfo : Duty := cShould (F "accessNetworkInfoReceived")
  "include the access network information in forwarded requests"
/-- The request for a SIP MESSAGE: Subscribe with the UE address and media component number 0. -/
@[req "REQ-29514-B.8.2-007" "REQ-29514-B.8.2-008" "REQ-29514-B.8.2-009"]
def messageRequest (ueAddress : String) (reqAnis : List String) :
    Op × String × Nat × AniRequest := (.subscribe, ueAddress, 0, aniRequest reqAnis)
@[req "REQ-29514-B.8.2-010" "REQ-29514-B.8.2-011"]
def forwardInMessage : Duty := cShould (F "accessNetworkInfoReceived")
  "include the access network information in forwarded SIP MESSAGE requests"
@[req "REQ-29514-B.8.2-012"]
def dropRetrievalContext : Duty := cMay (F "contextOnlyForLocation") "delete the session context"

@[req "REQ-29514-B.8.3-001"]
def retrieveForAnswer : Duty :=
  cShall (F "locationRequiredBeforeAnswer") "apply the retrieval procedures"
/-- On the SDP offer the Create request may carry the access network information request. -/
@[req "REQ-29514-B.8.3-002" "REQ-29514-B.8.3-003" "REQ-29514-B.8.3-004" "REQ-29514-B.8.3-005"]
def offerRequest (reqAnis : List String) : AniRequest := aniRequest reqAnis
/-- If not requested on the offer, the Update on the answer carries it. -/
@[req "REQ-29514-B.8.3-006" "REQ-29514-B.8.3-007" "REQ-29514-B.8.3-008" "REQ-29514-B.8.3-009"]
def answerRequest (requestedOnOffer : Bool) (reqAnis : List String) : Option AniRequest :=
  if requestedOnOffer then none else some (aniRequest reqAnis)
@[req "REQ-29514-B.8.3-010" "REQ-29514-B.8.3-011"]
def forwardConfirmation : Duty := cShould (F "accessNetworkInfoReceived")
  "include the access network information in the response confirmation"

@[req "REQ-29514-B.8.4-001"]
def retrieveTerminating : Duty := cShall (All [F "terminating", F "locationRequiredByPolicy"])
  "apply the terminating procedures"
/-- On an initial INVITE the P-CSCF creates a new context. -/
@[req "REQ-29514-B.8.4-002" "REQ-29514-B.8.4-003"]
def terminatingOperation (hasSessionInfo : Bool) : Op := aniOperation false hasSessionInfo
/-- With an SDP offer: the request carries the ANI event. -/
@[req "REQ-29514-B.8.4-004" "REQ-29514-B.8.4-005" "REQ-29514-B.8.4-006" "REQ-29514-B.8.4-007"]
def inviteWithOffer (reqAnis : List String) : AniRequest := aniRequest reqAnis
/-- The offer derived service information is preliminary. -/
@[req "REQ-29514-B.8.4-008" "REQ-29514-B.8.4-009"]
def offerStatus : String := statusOfOffer
/-- Without an SDP offer the request carries the ANI event only. -/
@[req "REQ-29514-B.8.4-010" "REQ-29514-B.8.4-011" "REQ-29514-B.8.4-012" "REQ-29514-B.8.4-013"]
def inviteWithoutOffer (reqAnis : List String) : AniRequest := aniRequest reqAnis
/-- On a response, request the information only if not already requested on the INVITE. -/
@[req "REQ-29514-B.8.4-014" "REQ-29514-B.8.4-015"]
def responseOperation (alreadyRequested contextExists sessionInfo : Bool) : Option Op :=
  if alreadyRequested then none else some (aniOperation contextExists sessionInfo)
/-- Response with an SDP answer: request with service information. -/
@[req "REQ-29514-B.8.4-016" "REQ-29514-B.8.4-017" "REQ-29514-B.8.4-018" "REQ-29514-B.8.4-019"]
def responseWithAnswer (reqAnis : List String) : AniRequest := aniRequest reqAnis
/-- Response without an SDP body. -/
@[req "REQ-29514-B.8.4-020" "REQ-29514-B.8.4-021" "REQ-29514-B.8.4-022" "REQ-29514-B.8.4-023"]
def responseWithoutSdp (reqAnis : List String) : AniRequest := aniRequest reqAnis
/-- Response with an SDP offer. -/
@[req "REQ-29514-B.8.4-024" "REQ-29514-B.8.4-025" "REQ-29514-B.8.4-026" "REQ-29514-B.8.4-027"]
def responseWithOffer (reqAnis : List String) : AniRequest := aniRequest reqAnis
@[req "REQ-29514-B.8.4-028" "REQ-29514-B.8.4-029"]
theorem response_offer_preliminary : offerStatus = "PRELIMINARY" := rfl
@[req "REQ-29514-B.8.4-030" "REQ-29514-B.8.4-031"]
def forwardResponse : Duty := cShould (F "accessNetworkInfoReceived")
  "include the access network information in the SIP response"
@[req "REQ-29514-B.8.4-032"]
def messageResponse : Duty := cShall (F "locationRequiredOnMessageResponse") "behave as in B.8.2"

/-- At session release the P-CSCF uses the Delete operation with the ANI request. -/
@[req "REQ-29514-B.8.5-001" "REQ-29514-B.8.5-002"]
def releaseRequest (reqAnis : List String) : Op × AniRequest := (.delete, aniRequest reqAnis)
@[req "REQ-29514-B.8.5-003" "REQ-29514-B.8.5-004" "REQ-29514-B.8.5-005"]
theorem release_is_one_shot (r : List String) :
    (releaseRequest r).2.event = "ANI_REPORT" ∧ (releaseRequest r).2.notifMethod = "ONE_TIME" :=
  ⟨rfl, rfl⟩
@[req "REQ-29514-B.8.5-006" "REQ-29514-B.8.5-007"]
def forwardRelease : Duty := cShall (F "releaseInfoReceived")
  "include the access network information before forwarding"

/-- At mid call a trigger leads to an Update carrying the ANI request. -/
@[req "REQ-29514-B.8.6-001" "REQ-29514-B.8.6-002"]
def midCallRequest (reqAnis : List String) : Op × AniRequest := (.update, aniRequest reqAnis)
@[req "REQ-29514-B.8.6-003" "REQ-29514-B.8.6-004" "REQ-29514-B.8.6-005" "REQ-29514-B.8.6-006"]
theorem mid_call_is_update (r : List String) : (midCallRequest r).1 = .update := rfl
@[req "REQ-29514-B.8.6-007" "REQ-29514-B.8.6-008"]
def forwardMidCall : Duty := cShould (F "accessNetworkInfoReceived")
  "include the access network information in the SIP message"

@[req "REQ-29514-B.9-001" "REQ-29514-B.9-002"]
def indicateSharing : Duty := cMay (F "resourceSharingPossible")
  "include sharing keys at creation of the session context"
/-- The sharing keys of the media components of one context are pairwise distinct. -/
@[req "REQ-29514-B.9-003"]
def distinctKeys (keys : List Nat) : Bool := decide keys.Nodup
/-- No sharing keys for an emergency session. -/
@[req "REQ-29514-B.9-004"]
def keysAllowed (emergency : Bool) (keys : List Nat) : Bool := !emergency || keys.isEmpty
/-- The PCF does not put sharing keys in the rules of RTCP traffic. -/
@[req "REQ-29514-B.9-005"]
def ruleKey (rtcp : Bool) (key : Option Nat) : Option Nat := if rtcp then none else key

theorem rtcp_has_no_key (k : Option Nat) : ruleKey true k = none := rfl

/-- All duties of this block. -/
def duties : List Duty :=
  [retrieveBeforeInvite, forwardInfo, forwardInMessage, dropRetrievalContext, retrieveForAnswer,
    forwardConfirmation, retrieveTerminating, forwardResponse, messageResponse, forwardRelease,
    forwardMidCall, indicateSharing]
end FiveGLean.TS29514.Ims.Location

