/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29504.GroupIdMap

/-!
# TS 29.504: executable scenarios
-/

namespace FiveGLean.TS29504.Tests

open FiveGLean.TS29504

private def am : ResourceId := ⟨.subscription, ["imsi-001010000000001", "am-data"]⟩

private def store : Store :=
  { archetype := fun r => if r.path.length == 1 then .store else .document }

private def put : Request :=
  { nfType := "UDM", method := .put, target := am, content := some [("gpsi", "msisdn-33600000000")] }

private def allowUdm : Policy := fun a => a.nfType == "UDM"

private def created : Store := (step allowUdm store put).1

#guard (step allowUdm store put).2.status == 201
#guard (step allowUdm created { put with method := .get, content := none }).2.status == 200
#guard (step allowUdm created { put with nfType := "AMF" }).2.status == 403
#guard (step allowUdm created put).2.status == 204
#guard (step allowUdm created { put with ifMatch := some 99 }).2.status == 412
#guard (step allowUdm created
  { put with method := .get, content := none, ifNoneMatch := some 1 }).2.status == 304
#guard (step allowUdm created
  { put with method := .get, content := none, filters := [("gpsi", "x")] }).2.status == 404
#guard (step allowUdm created { put with method := .delete, content := none }).2.status == 204
#guard (step allowUdm store { put with method := .delete, content := none }).2.status == 404

private def sub : SubData :=
  { callbackReference := "https://udm.example/notify", monitored := [⟨none, am.path.take 1⟩],
    expiry := some 100 }

private def subs : Subs := (subscribe created {} 10 (some 1000) [] .subscription sub).1

#guard (subscribe created {} 10 none [] .subscription sub).2.status == 201
#guard (subs.list.map (·.data.expiry)) == [some 100]
#guard (subscribe created subs 10 none [] .subscription sub).2.subscription.map (·.expiry)
  == some (some 99)
#guard (notifications subs 20 am).length == 1
#guard (notifications subs 200 am).isEmpty
#guard (notifications subs 20 ⟨.policy, am.path⟩).isEmpty

open GroupIdMap

#guard exampleNotify.ok
#guard (parseSubscriberId "imsi-001010000000001").map (·.1) == some .imsi
#guard (parseSubscriberId "rid-12").map (·.1) == some .routingIndicator
#guard (parseSubscriberId "extid-a@b").map (·.1) == some .extid
#guard parseSubscriberId "" == none

private def state : State :=
  { assignments := [⟨"UDM", .imsi, ⟨"12345600000", "12345600099"⟩, "UDM_GROUP_1"⟩] }

#guard (getGroupIds state ["UDM", "UDR"] "imsi-12345600007").groups == [("UDM", "UDM_GROUP_1")]
#guard (getGroupIds state ["UDM"] "imsi-99999999999").status == 404
#guard (getGroupIds state ["UDM"] "nai-a@b").cause == some "USER_NOT_FOUND"

private def watching : State :=
  (GroupIdMap.subscribe state 0 none
    { notificationUri := "https://nrf.example/n", nfType := "UDM", nfGroupId := "UDM_GROUP_1" }).1

#guard (mappingNotifications watching 1 "imsi-12345600000"
  ⟨"UDM", .imsi, ⟨"12345600000", "12345600099"⟩, "UDM_GROUP_2"⟩ (some "UDM_GROUP_1")).length == 1
#guard (GroupIdMap.unsubscribe watching 1 none).2.status == 204

end FiveGLean.TS29504.Tests
