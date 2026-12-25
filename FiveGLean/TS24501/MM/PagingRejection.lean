import FiveGLean.TS24501.MM.Conn
import FiveGLean.TS24501.MM.SvcRequest

/-!
# Rejection of the RAN paging (TS 24.501 clause 5.3.1.4)

`Conn.lowerThreeGpp` decides that a MUSIM UE rejects the RAN paging. This module
gives the service request that carries the rejection out: case o of clause 5.6.1.1,
whose IEs are those of `Svc.Request`.
-/

namespace FiveGLean.TS24501.MM.PagingRejection

open FiveGLean.Core FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Svc
open FiveGLean.TS24501.IE.Mm3 (PagingRestriction)

/-- The service request that carries out a rejection of the RAN paging: case o, with
the paging restriction preferences of the UE (`preferences`) when the rejection
includes them. `base` gives the other facts of the UE. -/
def requestFor (base : Req) (preferences : PagingRestriction) : Conn.Out → Option Req
  | .rejectRanPaging restrict =>
      some { base with kind := .o,
                       pagingPreference := if restrict then some preferences else none }
  | _ => none

/-- A MUSIM UE in 5GMM-CONNECTED mode with RRC inactive indication that takes the
option to reject the RAN paging initiates the service request of case o: UE request
type "NAS signalling connection release", service type "signalling" (SERVICE
REQUEST) or control plane service type "mobile originating request" (CONTROL PLANE
SERVICE REQUEST), with its paging restriction preferences if it includes them. -/
@[req "REQ-24501-5.3.1.4-044" "REQ-24501-5.3.1.4-045"]
theorem ranPaging_rejection (cfg : Conn.Cfg) (ctx : TCtx Conn.ConnTimer) (s : Conn.St)
    (base : Req) (preferences : PagingRestriction) (hmode : s.m3 = .connectedInactive)
    (hoption : cfg.musimRejectsRanPaging = true) :
    ((Conn.lowerThreeGpp cfg ctx s .ranPaging).2.2.filterMap (requestFor base preferences)).map
        (fun q => (Request.ueRequestType q, Request.serviceTypeOf q, Request.cpServiceTypeOf q,
          Request.pagingRestriction q))
      = [(some .nasSignallingConnectionRelease, .signalling, .mobileOriginating,
          if cfg.includePagingRestriction then some preferences else none)] := by
  simp [Conn.lowerThreeGpp, Conn.ranPagingReject, hmode, hoption, requestFor,
    Request.ueRequestType, Request.serviceTypeOf, Request.cpServiceTypeOf,
    Request.pagingRestriction]

end FiveGLean.TS24501.MM.PagingRejection
