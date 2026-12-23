/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.ServiceAreaProofs

/-!
# Executable runs of the service area restrictions (toy TAIs)
-/

namespace FiveGLean.TS24501.MM.ServiceArea.Tests

open FiveGLean.TS24501.MM

def t1 : Tai := [1]
def t2 : Tai := [2]
def t3 : Tai := [3]

#guard onRegistrationAccept none == Restrictions.none
#guard onRegistrationAccept (some (.allowed [t1])) == Restrictions.allowed [t1]
#guard onConfigurationUpdate (.nonAllowed [t1]) none == Restrictions.nonAllowed [t1]
#guard onConfigurationUpdate (.nonAllowed [t1]) (some .allAllowed) == Restrictions.none
#guard (AreaIe.allowed (List.replicate 17 t1)).valid == false
#guard (AreaIe.nonAllowed (List.replicate 16 t1)).valid == true

-- allowed list
#guard substate false false (.allowed [t1, t2]) t1 true == some .normalService
#guard substate false false (.allowed [t1, t2]) t3 true == some .nonAllowedService
#guard substate false false (.allowed [t1, t2]) t3 false == none
-- non-allowed list
#guard substate false false (.nonAllowed [t3]) t3 true == some .nonAllowedService
#guard substate false false (.nonAllowed [t3]) t1 true == some .normalService
-- high priority exemption
#guard substate true true (.allowed [t1]) t3 true == none
#guard substate true false (.allowed [t1]) t3 true == some .nonAllowedService
#guard applyState (.registered .normalService) (some .nonAllowedService) == .registered .nonAllowedService
#guard applyState (.registered .limitedService) (some .nonAllowedService) == .registered .limitedService
#guard areaStep false false (.allowed [t1]) t1 true (.registered .nonAllowedService) == (.registered .normalService, true)
#guard areaStep false false (.nonAllowed [t3]) t3 true (.registered .normalService) == (.registered .nonAllowedService, false)

def na : UeState := .registered .nonAllowedService
#guard mayInitiate na .allowedList .idle .serviceRequest .other == false
#guard mayInitiate na .allowedList .idle .serviceRequest .paging == true
#guard mayInitiate na .allowedList .idle .serviceRequest .sor == true
#guard mayInitiate na .allowedList .connected .serviceRequest .sor == false
#guard mayInitiate na .allowedList .connected .serviceRequest .emergencyFallback == true
#guard mayInitiate na .allowedList .idle .regFollowOn .uePolicy == true
#guard mayInitiate na .allowedList .idle .regFollowOn .paging == false
#guard mayInitiate na .allowedList .idle .regUplinkData .emergency == true
#guard mayInitiate na .allowedList .connected .regUplinkData .highPriority == false
#guard mayInitiate na .allowedList .connected .fiveGsm .psDataOff == true
#guard mayInitiate na .allowedList .connected .fiveGsm .other == false
#guard mayInitiate na .allowedList .connected (.nasTransport .sms) .other == true
#guard mayInitiate na .allowedList .connected (.nasTransport .gsmUeRequested) .other == false
#guard mayInitiate na .allowedList .connected (.nasTransport .gsmUeRequested) .emergency == true
#guard mayInitiate na .allowedList .connected (.nasTransport .other) .emergency == false
#guard mayInitiate na .allowedList .connected .srUplinkData .highPriority == false
#guard mayInitiate na .nonAllowedList .connected .srUplinkData .highPriority == true
#guard mayInitiate (.registered .normalService) .allowedList .connected .fiveGsm .other == true

def p1 : Pdu := { id := 1, emergency := false }
def p2 : Pdu := { id := 2, emergency := true }
#guard uplinkPending na true [p1, p2] == [p2]
#guard uplinkPending na false [p1, p2] == [p1, p2]
#guard uplinkPending (.registered .normalService) true [p1, p2] == [p1, p2]
#guard includeAllowedPduStatus .idle .paging true == true
#guard includeAllowedPduStatus .idle .paging false == false
#guard includeAllowedPduStatus .idle .other true == false
#guard includeAllowedPduStatus .connected .notificationNon3gpp true == true
#guard includeAllowedPduStatus .idle .notificationNon3gpp true == false
#guard includeAllowedPduStatus .connected .paging true == false
#guard allowedStatus na true (fun n => n == 2) p2 == true
#guard allowedStatus na true (fun n => n == 2) p1 == false
#guard allowedStatus na false (fun _ => true) p2 == false
#guard allowedStatus (.registered .normalService) false (fun _ => true) p2 == true

#guard erase .switchOff (.allowed [t1]) == Restrictions.none
#guard onForbidden t1 (.allowed [t1, t2]) == Restrictions.allowed [t2]
#guard onForbidden t2 (.nonAllowed [t1, t2]) == Restrictions.nonAllowed [t1]

-- wireline
#guard wirelineStart true false (.serviceReject 28) == (true, some .nonAllowedService)
#guard wirelineStart true false (.dlNasTransportN1Sm 28) == (true, some .nonAllowedService)
#guard wirelineStart true false (.regAcceptReactivationError 28) == (true, some .nonAllowedService)
#guard wirelineStart true false (.serviceReject 9) == (false, none)
#guard wirelineStart false false (.serviceReject 28) == (false, none)
#guard permittedWireline na .idle .serviceRequest .emergencyFallback == true
#guard permittedWireline na .connected .serviceRequest .emergencyFallback == false
#guard permittedWireline na .connected .serviceRequest .highPriority == true
#guard permittedWireline na .connected .regUplinkData .emergencyFallback == true
#guard permittedWireline na .idle .regUplinkData .emergencyFallback == false
#guard permittedWireline na .connected .fiveGsm .other == false
#guard permittedWireline (.registered .normalService) .connected .fiveGsm .other == true
#guard wirelineStop .switchOff true == false

end FiveGLean.TS24501.MM.ServiceArea.Tests
