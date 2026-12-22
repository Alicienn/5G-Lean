/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.DataMbs
import FiveGLean.TS29518.DataAiot
import FiveGLean.TS29518.DataComm
import FiveGLean.TS29518.DataCommValues

/-! # Tests of the clause 6 data type rules -/

namespace FiveGLean.TS29518.Data.Tests

open FiveGLean.TS29518.Data FiveGLean.TS29518.Data.Mbs

private def createReq : Instance :=
  { values := [("mbsSessionId", "tmgi-1"), ("notifyUri", "u"), ("snssai", "1"),
      ("n2MbsSmInfo", "x"), ("mbsServiceArea", "tai")],
    atoms := ["localBroadcast"],
    sources := [("n2MbsSmInfo", "n2SessionManagementInformation"),
      ("notifyUri", "statusNotificationUri")] }

#guard rules_T5_ContextCreateReqData.all (·.ok createReq)
-- A local broadcast session without its service area is rejected.
#guard !rules_T5_ContextCreateReqData.all
  (·.ok { createReq with values := createReq.values.filter (·.1 != "mbsServiceArea") })
#guard !(Aiot.suppFeatRule.ok { values := [("suppFeat", "1")] })

-- Every rule names an attribute of its type.
#guard rules_T5_ContextCreateReqData.all fun r => T5_ContextCreateReqData.any (·.name == r.attr)
#guard rules_T5_ContextUpdateReqData.all fun r => T5_ContextUpdateReqData.any (·.name == r.attr)
#guard rules_T6_MbsN2MessageTransferReqData.all fun r =>
  T6_MbsN2MessageTransferReqData.any (·.name == r.attr)

-- A SeafData for an N2 handover needs the NH.
#guard !(Comm.rules_T1_SeafData.all (·.ok { atoms := ["n2Handover"] }))

open FiveGLean.TS29518.Data.CommValues

#guard (aggregate [("ran1", some [1, 2]), ("ran2", none)]).areas == [1, 2]
#guard (aggregate [("ran1", some [1, 2]), ("ran2", none)]).bcEmptyAreaList == ["ran2"]
#guard triggers.length == 11
#guard contentType .n2Information == "application/vnd.3gpp.ngap"

end FiveGLean.TS29518.Data.Tests
