/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Subscription

/-!
# TS 29.501 subscribe and notify tests

Executable `#guard` tests for `FiveGLean.TS29501.Subscription`.
-/

namespace FiveGLean.TS29501.SubscriptionTests

open FiveGLean.TS29501

#guard SubOp.create.methods == [.post] && SubOp.modify.methods == [.put, .patch]
#guard implicitSubscriptionOk false false false && !implicitSubscriptionOk true true false

#guard subscribeRequestOk { callbackUri := "https://nf.example.org/cb/1" }
#guard !subscribeRequestOk { callbackUri := "https://nf.example.org/cb?x=1" }

-- confirmed expiry
#guard confirmedExpiryOk 100 (some 500) (some 400)
#guard !confirmedExpiryOk 100 (some 500) (some 600)
#guard !confirmedExpiryOk 100 (some 500) none
#guard !confirmedExpiryOk 100 none (some 50)
#guard confirmedExpiryOk 100 none none

#guard subscribeReplyOk 100 { callbackUri := "https://a.b/c", suggestedExpiry := some 500 }
  { status := 201, location := some "https://a.b/s/1", confirmedExpiry := some 450 }
#guard !subscribeReplyOk 100 { callbackUri := "https://a.b/c" }
  { status := 201, location := none }
#guard !subscribeReplyOk 100 { callbackUri := "https://a.b/c" } { status := 200, location := some "x" }
#guard subscribeServingOk 1 1 false none .https "smf.example.org"
#guard !subscribeServingOk 1 1 false none .https "10.0.0.1"

#guard consumerMustResubscribe 600 (some 500) true && !consumerMustResubscribe 400 (some 500) true
#guard !consumerMustResubscribe 600 none true && !consumerMustResubscribe 600 (some 500) false
#guard expiriesSpread [1, 2, 3] && !expiriesSpread [1, 2, 2]
#guard subscriptionFailureOk 404 true && !subscriptionFailureOk 201 true

private def putReq : UpdateRequest :=
  { method := .put, toIndividualSubscription := true, hasContent := true, expiry := some 500 }
private def patchReq : UpdateRequest := { putReq with method := .patch }

#guard putRequestOk putReq && !putRequestOk patchReq && patchRequestOk patchReq
#guard !putRequestOk { putReq with toIndividualSubscription := false }
#guard putReplyOk putReq { status := 204, hasBody := false }
#guard putReplyOk putReq { status := 200, hasBody := true, expiry := some 400 }
#guard !putReplyOk putReq { status := 200, hasBody := true, expiry := some 900 }
#guard !putReplyOk putReq { status := 204, hasBody := true }
#guard expiryAfterPut putReq { status := 204, hasBody := false } == some 500
#guard expiryAfterPut putReq { status := 200, hasBody := true, expiry := some 300 } == some 300
#guard patchReplyOk patchReq { status := 204, hasBody := false }
#guard !patchReplyOk patchReq { status := 200, hasBody := true, expiry := none }
#guard patchReplyOk patchReq { status := 200, hasBody := true, expiry := some 450 }
#guard updateRefusalStatus false true == some 404 && updateRefusalStatus true false == some 403
#guard updateRefusalStatus true true == none

#guard unsubscribeOk { method := .delete, toIndividualSubscription := true, hasContent := false } 204 true
#guard !unsubscribeOk { method := .delete, toIndividualSubscription := true, hasContent := true } 204 true

#guard notificationOk .post true false 204 true && notificationOk .post true true 200 false
#guard !notificationOk .post true true 204 true && !notificationOk .put true false 204 true
#guard defaultSubscriptionAllowed true "https://nf.example.org/cb"
#guard scopeSpecified true (some .collectionOnly) && !scopeSpecified true none && scopeSpecified false none
#guard notificationFailureOk 500 true

#guard nextUri "https://amf1.example.org:8080/namf-comm/v1/ue-contexts/1" "amf2.example.org" ==
  "https://amf2.example.org/namf-comm/v1/ue-contexts/1"
#guard amfHandling true "x" == (200, none) && amfHandling false "https://amf2/x" == (307, some "https://amf2/x")
#guard acceptsNotificationFrom [1, 2, 3] 2 && !acceptsNotificationFrom [1, 2, 3] 9

end FiveGLean.TS29501.SubscriptionTests
