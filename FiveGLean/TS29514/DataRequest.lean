/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514 clauses 5.6.2.2 to 5.6.2.5: conditions of the application session context types
-/

namespace FiveGLean.TS29514.DataModel.Context

open FiveGLean.Spec FiveGLean.TS29514 FiveGLean.TS29514.DataModel

namespace AppSessionContext

@[req "REQ-29514-5.6.2.2-001"]
def reqData : R := shall "ascReqData" (F "postRequest")
@[req "REQ-29514-5.6.2.2-001" "REQ-29514-5.6.2.2-002"]
def respData : R := permitted "ascRespData" (F "httpResponse")

/-- All rules of this block. -/
def rules : List R :=
  [reqData, respData]
end AppSessionContext

namespace ReqData

@[req "REQ-29514-5.6.2.3-001"]
def chargingId : R := permitted "afChargId" (F "chargingCorrelationWithQosFlow")
@[req "REQ-29514-5.6.2.3-002"]
def afRouting : R := shall "afRoutReq" (F "feature:InfluenceOnTrafficRouting")
@[req "REQ-29514-5.6.2.3-003"]
def aspIdentity : R := shall "aspId" (F "feature:SponsoredConnectivity")
@[req "REQ-29514-5.6.2.3-004"]
def dnnWithRouting : R := shall "dnn" (H "afRoutReq")
@[req "REQ-29514-5.6.2.3-005"]
def mcpttNamespace : R := permitted "mcpttId" (F "mcpttService") ["mcpttNamespace"]
@[req "REQ-29514-5.6.2.3-006"]
def mcVideoNamespace : R := permitted "mcVideoId" (F "mcVideoService") ["mcVideoNamespace"]
@[req "REQ-29514-5.6.2.3-007"]
def sponsorIdentity : R := shall "sponId" (F "feature:SponsoredConnectivity")
@[req "REQ-29514-5.6.2.3-008"]
def featureNegotiation : R := shallNot "suppFeat" (N (F "featureNegotiation"))
@[req "REQ-29514-5.6.2.3-009"]
def tscCorrelation : R := shall "tscNotifCorreId" (H "tscNotifUri")

/-- A sponsored-connectivity request without the sponsor identity is rejected by the rules. -/
theorem sponsor_required :
    sponsorIdentity.ok (ctx ["feature:SponsoredConnectivity"])
      (msg ([] : List (String × String))) = false := rfl

/-- All rules of this block. -/
def rules : List R :=
  [chargingId, afRouting, aspIdentity, dnnWithRouting, mcpttNamespace, mcVideoNamespace,
    sponsorIdentity, featureNegotiation, tscCorrelation]
end ReqData

namespace RespData

@[req "REQ-29514-5.6.2.4-001"]
def directReports : R := shall "directNotifReports"
  (F "servAuthInfo:DIRECT_NOTIF_NOT_POSSIBLE")
@[req "REQ-29514-5.6.2.4-002"]
def featureNegotiation : R := shallNot "suppFeat" (N (F "featureNegotiation"))

/-- All rules of this block. -/
def rules : List R :=
  [directReports, featureNegotiation]
end RespData

namespace UpdateData

@[req "REQ-29514-5.6.2.5-001"]
def mcpttNamespace : R := permitted "mcpttId" (F "mcpttService") ["mcpttNamespace"]
@[req "REQ-29514-5.6.2.5-002"]
def mcVideoNamespace : R := permitted "mcVideoId" (F "mcVideoService") ["mcVideoNamespace"]
@[req "REQ-29514-5.6.2.5-003"]
def tscCorrelation : R := shall "tscNotifCorreId" (H "tscNotifUri")

/-- All rules of this block. -/
def rules : List R :=
  [mcpttNamespace, mcVideoNamespace, tscCorrelation]
end UpdateData

end FiveGLean.TS29514.DataModel.Context

