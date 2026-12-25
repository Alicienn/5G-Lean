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
#guard subscriptionActive 600 none && !subscriptionActive 600 (some 600)
#guard emitsNotification 1 [] none "e" && emitsNotification 1 ["e"] (some 2) "e"
#guard !emitsNotification 1 ["f"] none "e" && !emitsNotification 2 [] (some 2) "e"
#guard expiriesSpread 1 [1, 2, 3] && !expiriesSpread 1 [1, 2, 2] && expiriesSpread 2 [1, 2, 2]
#guard confirmExpiry 100 50 (some 500) == some 150 && confirmExpiry 100 900 (some 500) == some 500
#guard confirmExpiry 100 0 none == some 101
#guard confirmExpiry 100 50 none == some 150 && confirmExpiry 100 50 (some 10) == some 150
#guard subscriptionCreatedReply "https://a.b/s/1" "r" ==
  { status := 201, location := some "https://a.b/s/1", body := some "r" }
#guard subscriptionFailureReply 404 "x" == { status := 404, body := some "x" }

private def info : SubscribeRequest := { callbackUri := "https://a.b/c", suggestedExpiry := some 500 }
private def putReq : UpdateRequest := putSubscriptionRequest "/s/1" info
private def patchReq : UpdateRequest := patchSubscriptionRequest "/s/1" [("x", none)] (some 500)

#guard putReq.method == .put && putReq.target == "/s/1" && putReq.expiry == some 500
#guard putReq.content == some (.replacement info)
#guard patchReq.method == .patch && patchReq.content == some (.modification [("x", none)])
#guard putSubscriptionReply 100 900 putReq true "r" == { status := 204 }
#guard putSubscriptionReply 100 50 putReq false "r" ==
  { status := 200, body := some "r", expiry := some 150 }
#guard patchSubscriptionReply 100 900 patchReq false "m" ==
  { status := 200, body := some "m", expiry := some 500 }
#guard expiryAfterPut putReq { status := 204 } == some 500
#guard expiryAfterPut putReq { status := 200, body := some "r", expiry := some 300 } == some 300
#guard acceptedByNoContent putReq { status := 204 } == some (some (.replacement info), some 500)
#guard acceptedByNoContent (putSubscriptionRequest "/s/1" { callbackUri := "https://c.example/n" })
  { status := 204 } == some (some (.replacement { callbackUri := "https://c.example/n" }), none)
#guard acceptedByNoContent putReq { status := 200, body := some "r" } == none
#guard expiryAfterPatch (some 90) patchReq { status := 204 } == some 500
#guard expiryAfterPatch (some 90) (patchSubscriptionRequest "/s/1" [] none) { status := 204 } == some 90
#guard updateRefusal false true "x" == some { status := 404 }
#guard updateRefusal true false "x" == some { status := 403, body := some "x" }
#guard updateRefusal true true "x" == none

#guard unsubscribeRequest "/s/1" == { method := .delete, target := "/s/1", content := none }
#guard unsubscribeReply == { status := 204 }

#guard notificationRequest "/cb" "n" == (.post, "/cb", "n")
#guard notificationReply none == { status := 204 } && notificationReply (some "i") == { status := 200, body := some "i" }
#guard notificationFailureReply 500 "x" == { status := 500, body := some "x" }
#guard defaultSubscriptionAllowed true "https://nf.example.org/cb"
#guard scopeSpecified true (some .collectionOnly) && !scopeSpecified true none && scopeSpecified false none

#guard nextUri "https://amf1.example.org:8080/namf-comm/v1/ue-contexts/1" "amf2.example.org" ==
  "https://amf2.example.org/namf-comm/v1/ue-contexts/1"
#guard amfHandling true (readReply "r") (some "u") == readReply "r"
#guard amfHandling false (readReply "r") (some "https://amf2/x") == { status := 307, location := some "https://amf2/x" }
#guard amfHandling false (readReply "r") none == { status := 404 }
#guard acceptsNotificationFrom [1, 2, 3] 2 && !acceptsNotificationFrom [1, 2, 3] 9

end FiveGLean.TS29501.SubscriptionTests
