/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegAccept
import FiveGLean.TS24501.MM.RegAbnormal
import FiveGLean.TS24501.MM.UpdCore

/-!
# TS 24.501 clause 5.5.1.3.4: mobility and periodic registration update accepted by the network

Clause 5.5.1.3.4 repeats most of clause 5.5.1.2.4 (initial registration accepted
by the network). This module reuses `Reg.Accept` (`MM/RegAccept.lean`): the
message `RegistrationAccept`, the AMF configuration `AmfConfig`, the facts of the
request `ReqFacts`, the UE configuration `UeConfig` and the rule functions are
the same; the declarations of the first part of this module (`## Rules shared with
the initial registration`) are the functions of `Reg.Accept` that formalize the
same sentence in both clauses, linked to the requirements of 5.5.1.3.4.

What differs for the update is added here:

* The message `UpdAccept`: the `RegistrationAccept` plus the PDU session status,
  PDU session reactivation result (and error cause), EPS bearer context status,
  5GS additional request result (paging restriction), NID and the EUPR bit.
* The AMF side: `UpdFacts` (the facts of the update request: periodic or mobility,
  Uplink data status, PDU session status, Allowed PDU session status, ...),
  `UpdConfig` (the AMF's PDU sessions, SMF results and decisions), the 5G-GUTI
  reallocation, the optional TAI list, MICO mode disabling, the paging restriction
  of a MUSIM UE, the security handling after an inter-system change from S1 mode,
  the PDU session reactivation result and error causes, the PDU session status
  synchronization, the non-3GPP access path switching, the emergency PDU session
  restriction case, the unavailability information, and `build`.
* The UE side: the handling of the PDU session status IE, of the PDU session
  reactivation result error cause #28, of the equivalent PLMNs while an emergency
  PDU session exists, the stored timer values, `ueHandle` and `hook`.

Theorems: `MM/UpdAcceptProofs.lean`. Tests: `MM/UpdAcceptTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Upd.Accept

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg (Kind AcceptView)
open FiveGLean.TS24501.MM.Reg.Accept (RegistrationAccept AmfConfig ReqFacts UeConfig UeAction AmfCtx Gt
  RegistrationResult UnavailabilityConfig MicoIndication NetworkFeatureSupport Caps)

/-! ## Rules shared with the initial registration -/

/-- The rule of `Reg.Accept.storeCapabilityOctets` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-004"]
def storeCapabilityOctets := @Reg.Accept.storeCapabilityOctets

/-- The rule of `Reg.Accept.serviceAreaIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-051"]
def serviceAreaIe := @Reg.Accept.serviceAreaIe

/-- The rule of `Reg.Accept.equivalentPlmnsIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-031" "REQ-24501-5.5.1.3.4-049"]
def equivalentPlmnsIe := @Reg.Accept.equivalentPlmnsIe

/-- The rule of `Reg.Accept.equivalentSnpnsIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-038" "REQ-24501-5.5.1.3.4-039" "REQ-24501-5.5.1.3.4-040"]
def equivalentSnpnsIe := @Reg.Accept.equivalentSnpnsIe

/-- The rule of `Reg.Accept.ladnIes` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-330" "REQ-24501-5.5.1.3.4-332" "REQ-24501-5.5.1.3.4-334"
  "REQ-24501-5.5.1.3.4-335"]
def ladnIes := @Reg.Accept.ladnIes

/-- The rule of `Reg.Accept.lpWusStatusIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-019" "REQ-24501-5.5.1.3.4-020"]
def lpWusStatusIe := @Reg.Accept.lpWusStatusIe

/-- The rule of `Reg.Accept.cagIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-008" "REQ-24501-5.5.1.3.4-009"]
def cagIe := @Reg.Accept.cagIe

/-- The rule of `Reg.Accept.micoIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-053" "REQ-24501-5.5.1.3.4-054" "REQ-24501-5.5.1.3.4-057"]
def micoIe := @Reg.Accept.micoIe

/-- The rule of `Reg.Accept.t3324Ie` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-059"]
def t3324Ie := @Reg.Accept.t3324Ie

/-- The rule of `Reg.Accept.t3512Ie` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-061" "REQ-24501-5.5.1.3.4-062" "REQ-24501-5.5.1.3.4-421"]
def t3512Ie := @Reg.Accept.t3512Ie

/-- The rule of `Reg.Accept.nonThreeGppTimerIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-063"]
def nonThreeGppTimerIe := @Reg.Accept.nonThreeGppTimerIe

/-- The rule of `Reg.Accept.t3447Ie` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-399"]
def t3447Ie := @Reg.Accept.t3447Ie

/-- The rule of `Reg.Accept.t3448Ie` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-075"]
def t3448Ie := @Reg.Accept.t3448Ie

/-- The rule of `Reg.Accept.truncatedIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-077"]
def truncatedIe := @Reg.Accept.truncatedIe

/-- The rule of `Reg.Accept.disasterIes` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-095" "REQ-24501-5.5.1.3.4-096" "REQ-24501-5.5.1.3.4-097"]
def disasterIes := @Reg.Accept.disasterIes

/-- The rule of `Reg.Accept.forbiddenTaiIes` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-098" "REQ-24501-5.5.1.3.4-099" "REQ-24501-5.5.1.3.4-100"
  "REQ-24501-5.5.1.3.4-101"]
def forbiddenTaiIes := @Reg.Accept.forbiddenTaiIes

/-- The rule of `Reg.Accept.ranTimingIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-102"]
def ranTimingIe := @Reg.Accept.ranTimingIe

/-- The rule of `Reg.Accept.featureAuthorizationIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-103" "REQ-24501-5.5.1.3.4-104" "REQ-24501-5.5.1.3.4-387"]
def featureAuthorizationIe := @Reg.Accept.featureAuthorizationIe

/-- The rule of `Reg.Accept.restrictEcFor` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-367" "REQ-24501-5.5.1.3.4-368" "REQ-24501-5.5.1.3.4-369"]
def restrictEcFor := @Reg.Accept.restrictEcFor

/-- The rule of `Reg.Accept.networkFeatures` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-064" "REQ-24501-5.5.1.3.4-065" "REQ-24501-5.5.1.3.4-066"
  "REQ-24501-5.5.1.3.4-067" "REQ-24501-5.5.1.3.4-074" "REQ-24501-5.5.1.3.4-105"
  "REQ-24501-5.5.1.3.4-106" "REQ-24501-5.5.1.3.4-107" "REQ-24501-5.5.1.3.4-345"
  "REQ-24501-5.5.1.3.4-346" "REQ-24501-5.5.1.3.4-347" "REQ-24501-5.5.1.3.4-362"
  "REQ-24501-5.5.1.3.4-363" "REQ-24501-5.5.1.3.4-364" "REQ-24501-5.5.1.3.4-365"
  "REQ-24501-5.5.1.3.4-366" "REQ-24501-5.5.1.3.4-386"]
def networkFeatures := @Reg.Accept.networkFeatures

/-- The rule of `Reg.Accept.drxIes` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-392" "REQ-24501-5.5.1.3.4-394" "REQ-24501-5.5.1.3.4-395"
  "REQ-24501-5.5.1.3.4-396"]
def drxIes := @Reg.Accept.drxIes

/-- The rule of `Reg.Accept.atuIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-501" "REQ-24501-5.5.1.3.4-502"]
def atuIe := @Reg.Accept.atuIe

/-- The rule of `Reg.Accept.operatorCategoriesIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-459"]
def operatorCategoriesIe := @Reg.Accept.operatorCategoriesIe

/-- The rule of `Reg.Accept.inclusionModeIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-452"]
def inclusionModeIe := @Reg.Accept.inclusionModeIe

/-- The rule of `Reg.Accept.cipheringIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-400"]
def cipheringIe := @Reg.Accept.cipheringIe

/-- The rule of `Reg.Accept.slicingIndicationIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-229"]
def slicingIndicationIe := @Reg.Accept.slicingIndicationIe

/-- The rule of `Reg.Accept.radioCapabilityIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-015"]
def radioCapabilityIe := @Reg.Accept.radioCapabilityIe

/-- The rule of `Reg.Accept.disasterResultValue` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-486" "REQ-24501-5.5.1.3.4-487"]
def disasterResultValue := @Reg.Accept.disasterResultValue

/-- The rule of `Reg.Accept.disasterPlmn` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-481" "REQ-24501-5.5.1.3.4-482" "REQ-24501-5.5.1.3.4-483"
  "REQ-24501-5.5.1.3.4-484" "REQ-24501-5.5.1.3.4-485"]
def disasterPlmn := @Reg.Accept.disasterPlmn

/-- The rule of `Reg.Accept.registrationResultIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-156" "REQ-24501-5.5.1.3.4-160" "REQ-24501-5.5.1.3.4-164"]
def registrationResultIe := @Reg.Accept.registrationResultIe

/-- The rule of `Reg.Accept.mayStartOnboardingTimer` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-474" "REQ-24501-5.5.1.3.4-477"]
def mayStartOnboardingTimer := @Reg.Accept.mayStartOnboardingTimer

/-- The rule of `Reg.Accept.allowedList` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-171" "REQ-24501-5.5.1.3.4-172"
  "REQ-24501-5.5.1.3.4-182" "REQ-24501-5.5.1.3.4-183" "REQ-24501-5.5.1.3.4-194"
  "REQ-24501-5.5.1.3.4-195" "REQ-24501-5.5.1.3.4-198" "REQ-24501-5.5.1.3.4-199"
  "REQ-24501-5.5.1.3.4-205" "REQ-24501-5.5.1.3.4-214" "REQ-24501-5.5.1.3.4-244"
  "REQ-24501-5.5.1.3.4-245" "REQ-24501-5.5.1.3.4-246" "REQ-24501-5.5.1.3.4-248"
  "REQ-24501-5.5.1.3.4-249" "REQ-24501-5.5.1.3.4-252" "REQ-24501-5.5.1.3.4-253"
  "REQ-24501-5.5.1.3.4-254" "REQ-24501-5.5.1.3.4-256" "REQ-24501-5.5.1.3.4-258"
  "REQ-24501-5.5.1.3.4-282" "REQ-24501-5.5.1.3.4-285"]
def allowedList := @Reg.Accept.allowedList

/-- The rule of `Reg.Accept.pendingList` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-181" "REQ-24501-5.5.1.3.4-186" "REQ-24501-5.5.1.3.4-189"
  "REQ-24501-5.5.1.3.4-190" "REQ-24501-5.5.1.3.4-193" "REQ-24501-5.5.1.3.4-201"
  "REQ-24501-5.5.1.3.4-257" "REQ-24501-5.5.1.3.4-259"]
def pendingList := @Reg.Accept.pendingList

/-- The rule of `Reg.Accept.rejectedList` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-174" "REQ-24501-5.5.1.3.4-176" "REQ-24501-5.5.1.3.4-179"
  "REQ-24501-5.5.1.3.4-180" "REQ-24501-5.5.1.3.4-184" "REQ-24501-5.5.1.3.4-191"
  "REQ-24501-5.5.1.3.4-196" "REQ-24501-5.5.1.3.4-202" "REQ-24501-5.5.1.3.4-203"
  "REQ-24501-5.5.1.3.4-204" "REQ-24501-5.5.1.3.4-218" "REQ-24501-5.5.1.3.4-247"
  "REQ-24501-5.5.1.3.4-250" "REQ-24501-5.5.1.3.4-251"]
def rejectedList := @Reg.Accept.rejectedList

/-- The rule of `Reg.Accept.configuredTrigger` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-209" "REQ-24501-5.5.1.3.4-210" "REQ-24501-5.5.1.3.4-211"
  "REQ-24501-5.5.1.3.4-212" "REQ-24501-5.5.1.3.4-213" "REQ-24501-5.5.1.3.4-215"]
def configuredTrigger := @Reg.Accept.configuredTrigger

/-- The rule of `Reg.Accept.configuredIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-208" "REQ-24501-5.5.1.3.4-216" "REQ-24501-5.5.1.3.4-217"
  "REQ-24501-5.5.1.3.4-219" "REQ-24501-5.5.1.3.4-222"]
def configuredIe := @Reg.Accept.configuredIe

/-- The rule of `Reg.Accept.alternativeIe` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-283" "REQ-24501-5.5.1.3.4-284"]
def alternativeIe := @Reg.Accept.alternativeIe

/-- The rule of `Reg.Accept.nssaiIes` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-175" "REQ-24501-5.5.1.3.4-177" "REQ-24501-5.5.1.3.4-185"
  "REQ-24501-5.5.1.3.4-187" "REQ-24501-5.5.1.3.4-188" "REQ-24501-5.5.1.3.4-192"
  "REQ-24501-5.5.1.3.4-197" "REQ-24501-5.5.1.3.4-200" "REQ-24501-5.5.1.3.4-206"
  "REQ-24501-5.5.1.3.4-221" "REQ-24501-5.5.1.3.4-223" "REQ-24501-5.5.1.3.4-225"
  "REQ-24501-5.5.1.3.4-227" "REQ-24501-5.5.1.3.4-279" "REQ-24501-5.5.1.3.4-288"]
def nssaiIes := @Reg.Accept.nssaiIes

/-- The rule of `Reg.Accept.amfOnComplete` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-152" "REQ-24501-5.5.1.3.4-153" "REQ-24501-5.5.1.3.4-154"
  "REQ-24501-5.5.1.3.4-155"]
def amfOnComplete := @Reg.Accept.amfOnComplete

/-- The rule of `Reg.Accept.newTaiList` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-024" "REQ-24501-5.5.1.3.4-056"]
def newTaiList := @Reg.Accept.newTaiList

/-- The rule of `Reg.Accept.otherAccessUpdate` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-165" "REQ-24501-5.5.1.3.4-166" "REQ-24501-5.5.1.3.4-167"
  "REQ-24501-5.5.1.3.4-168" "REQ-24501-5.5.1.3.4-169"]
def otherAccessUpdate := @Reg.Accept.otherAccessUpdate

/-- The rule of `Reg.Accept.resetCounters` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-111" "REQ-24501-5.5.1.3.4-112" "REQ-24501-5.5.1.3.4-115"
  "REQ-24501-5.5.1.3.4-116"]
def resetCounters := @Reg.Accept.resetCounters

/-- The rule of `Reg.Accept.counterActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-109" "REQ-24501-5.5.1.3.4-110" "REQ-24501-5.5.1.3.4-113"
  "REQ-24501-5.5.1.3.4-114"]
def counterActions := @Reg.Accept.counterActions

/-- The rule of `Reg.Accept.timerActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-117" "REQ-24501-5.5.1.3.4-119" "REQ-24501-5.5.1.3.4-121"]
def timerActions := @Reg.Accept.timerActions

/-- The rule of `Reg.Accept.gutiActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-125"]
def gutiActions := @Reg.Accept.gutiActions

/-- The rule of `Reg.Accept.areaActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-052" "REQ-24501-5.5.1.3.4-331" "REQ-24501-5.5.1.3.4-333"]
def areaActions := @Reg.Accept.areaActions

/-- The rule of `Reg.Accept.forbiddenActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-050" "REQ-24501-5.5.1.3.4-489"]
def forbiddenActions := @Reg.Accept.forbiddenActions

/-- The rule of `Reg.Accept.maxUesActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-238" "REQ-24501-5.5.1.3.4-239" "REQ-24501-5.5.1.3.4-240"
  "REQ-24501-5.5.1.3.4-241" "REQ-24501-5.5.1.3.4-242"]
def maxUesActions := @Reg.Accept.maxUesActions

/-- The rule of `Reg.Accept.t3526Expiry` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-243"]
def t3526Expiry := @Reg.Accept.t3526Expiry

/-- The rule of `Reg.Accept.rejectedActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-235" "REQ-24501-5.5.1.3.4-236" "REQ-24501-5.5.1.3.4-237"]
def rejectedActions := @Reg.Accept.rejectedActions

/-- The rule of `Reg.Accept.nssaiActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-025" "REQ-24501-5.5.1.3.4-026" "REQ-24501-5.5.1.3.4-027"
  "REQ-24501-5.5.1.3.4-028" "REQ-24501-5.5.1.3.4-029" "REQ-24501-5.5.1.3.4-030"
  "REQ-24501-5.5.1.3.4-178" "REQ-24501-5.5.1.3.4-232" "REQ-24501-5.5.1.3.4-233"
  "REQ-24501-5.5.1.3.4-234" "REQ-24501-5.5.1.3.4-260" "REQ-24501-5.5.1.3.4-261"
  "REQ-24501-5.5.1.3.4-262" "REQ-24501-5.5.1.3.4-269" "REQ-24501-5.5.1.3.4-270"
  "REQ-24501-5.5.1.3.4-271" "REQ-24501-5.5.1.3.4-272" "REQ-24501-5.5.1.3.4-273"
  "REQ-24501-5.5.1.3.4-274" "REQ-24501-5.5.1.3.4-275" "REQ-24501-5.5.1.3.4-276"
  "REQ-24501-5.5.1.3.4-277" "REQ-24501-5.5.1.3.4-278" "REQ-24501-5.5.1.3.4-281"
  "REQ-24501-5.5.1.3.4-287" "REQ-24501-5.5.1.3.4-289" "REQ-24501-5.5.1.3.4-294"
  "REQ-24501-5.5.1.3.4-295"]
def nssaiActions := @Reg.Accept.nssaiActions

/-- The rule of `Reg.Accept.restrictActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-290" "REQ-24501-5.5.1.3.4-291" "REQ-24501-5.5.1.3.4-292"
  "REQ-24501-5.5.1.3.4-293"]
def restrictActions := @Reg.Accept.restrictActions

/-- The rule of `Reg.Accept.accessIdActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-370" "REQ-24501-5.5.1.3.4-371"
  "REQ-24501-5.5.1.3.4-373" "REQ-24501-5.5.1.3.4-374"
  "REQ-24501-5.5.1.3.4-376" "REQ-24501-5.5.1.3.4-377"
  "REQ-24501-5.5.1.3.4-379" "REQ-24501-5.5.1.3.4-380"]
def accessIdActions := @Reg.Accept.accessIdActions

/-- The rule of `Reg.Accept.upperLayerFeatures` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-353" "REQ-24501-5.5.1.3.4-356" "REQ-24501-5.5.1.3.4-357"
  "REQ-24501-5.5.1.3.4-360"]
def upperLayerFeatures := @Reg.Accept.upperLayerFeatures

/-- The rule of `Reg.Accept.featureActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-348" "REQ-24501-5.5.1.3.4-349" "REQ-24501-5.5.1.3.4-350"
  "REQ-24501-5.5.1.3.4-351" "REQ-24501-5.5.1.3.4-352" "REQ-24501-5.5.1.3.4-358"
  "REQ-24501-5.5.1.3.4-361"]
def featureActions := @Reg.Accept.featureActions

/-- The rule of `Reg.Accept.cagActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-129" "REQ-24501-5.5.1.3.4-130" "REQ-24501-5.5.1.3.4-131"]
def cagActions := @Reg.Accept.cagActions

/-- The rule of `Reg.Accept.sorActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-437" "REQ-24501-5.5.1.3.4-438" "REQ-24501-5.5.1.3.4-444"
  "REQ-24501-5.5.1.3.4-445" "REQ-24501-5.5.1.3.4-446" "REQ-24501-5.5.1.3.4-447"
  "REQ-24501-5.5.1.3.4-448" "REQ-24501-5.5.1.3.4-449" "REQ-24501-5.5.1.3.4-450"
  "REQ-24501-5.5.1.3.4-451"]
def sorActions := @Reg.Accept.sorActions

/-- The rule of `Reg.Accept.sorAck` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-441" "REQ-24501-5.5.1.3.4-442" "REQ-24501-5.5.1.3.4-443"]
def sorAck := @Reg.Accept.sorAck

/-- The rule of `Reg.Accept.miscActions` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-144" "REQ-24501-5.5.1.3.4-145" "REQ-24501-5.5.1.3.4-147"
  "REQ-24501-5.5.1.3.4-148" "REQ-24501-5.5.1.3.4-149" "REQ-24501-5.5.1.3.4-150"
  "REQ-24501-5.5.1.3.4-424" "REQ-24501-5.5.1.3.4-425" "REQ-24501-5.5.1.3.4-426"
  "REQ-24501-5.5.1.3.4-427" "REQ-24501-5.5.1.3.4-428" "REQ-24501-5.5.1.3.4-429"
  "REQ-24501-5.5.1.3.4-430" "REQ-24501-5.5.1.3.4-431" "REQ-24501-5.5.1.3.4-465"
  "REQ-24501-5.5.1.3.4-466" "REQ-24501-5.5.1.3.4-467" "REQ-24501-5.5.1.3.4-468"
  "REQ-24501-5.5.1.3.4-469" "REQ-24501-5.5.1.3.4-470" "REQ-24501-5.5.1.3.4-471"
  "REQ-24501-5.5.1.3.4-472" "REQ-24501-5.5.1.3.4-475" "REQ-24501-5.5.1.3.4-476"
  "REQ-24501-5.5.1.3.4-478" "REQ-24501-5.5.1.3.4-479" "REQ-24501-5.5.1.3.4-480"
  "REQ-24501-5.5.1.3.4-494" "REQ-24501-5.5.1.3.4-495" "REQ-24501-5.5.1.3.4-498"
  "REQ-24501-5.5.1.3.4-500" "REQ-24501-5.5.1.3.4-503" "REQ-24501-5.5.1.3.4-504"]
def miscActions := @Reg.Accept.miscActions

/-- The rule of `Reg.Accept.completeNeeded` (clause 5.5.1.2.4), the same in clause 5.5.1.3.4. -/
@[req "REQ-24501-5.5.1.3.4-126" "REQ-24501-5.5.1.3.4-127" "REQ-24501-5.5.1.3.4-141"
  "REQ-24501-5.5.1.3.4-142" "REQ-24501-5.5.1.3.4-143" "REQ-24501-5.5.1.3.4-146"]
def completeNeeded := @Reg.Accept.completeNeeded


/-! ## Rules that differ from the initial registration

Clause 5.5.1.3.4 states these rules differently from clause 5.5.1.2.4; the
declarations of this section replace the aliased `Reg.Accept` functions. -/

/-- The TAI list assigned as registration area: the candidate TAIs of one kind only
(NB-N1 mode or not, according to the UE's mode) in which all S-NSSAIs of the allowed
NSSAI (`allowed`) are available. Clause 5.5.1.3.4 has no single-TAI rule for a request
over non-3GPP access. -/
@[req "REQ-24501-5.5.1.3.4-021" "REQ-24501-5.5.1.3.4-022" "REQ-24501-5.5.1.3.4-255"]
def assignTaiList (c : AmfConfig) (f : ReqFacts) (allowed : List Bytes) : List Bytes :=
  c.candidateTais.filter fun t => c.isNbN1Tai t == f.nbN1Mode && allowed.all (c.taiSupportsSnssai t)

/-- The Service-level-AA container IE, for a UE that included the CAA-level UAV ID,
has a valid aerial UE subscription, and for which the UUAA procedure is to be
performed during the registration procedure according to operator policy: with a
valid successful UUAA result in the context the response is "successful"; without
one the UUAA-MM procedure is initiated and the pending indication is included
(over either access: clause 5.5.1.3.4 has no access restriction). -/
@[req "REQ-24501-5.5.1.3.4-090" "REQ-24501-5.5.1.3.4-093"]
def serviceLevelAaIe (c : AmfConfig) (f : ReqFacts) : Option Reg.Accept.ServiceLevelAa :=
  if f.hasCaaUavId && c.aerialSubscriptionValid && c.uuaaDuringRegistration then
    if c.uuaaValidResult then some { pending := false, response := some [1] }
    else some { pending := true }
  else none

/-- The Discontinuous coverage maximum time offset IE ("may"; for a UE supporting
discontinuous coverage). -/
@[req "REQ-24501-5.5.1.3.4-499"]
def discontinuousOffsetIe (c : AmfConfig) (f : ReqFacts) : Option Nat :=
  if f.caps.discontinuousCoverage then c.discontinuousCoverageOffset else none

/-- The NSSAI inclusion mode: the one in the IE; else the stored one; else the
default of the access (D for 3GPP and trusted non-3GPP access, C for untrusted
non-3GPP access, B for a 5G-RG over wireline access). -/
@[req "REQ-24501-5.5.1.3.4-453" "REQ-24501-5.5.1.3.4-454" "REQ-24501-5.5.1.3.4-455"
  "REQ-24501-5.5.1.3.4-456" "REQ-24501-5.5.1.3.4-457" "REQ-24501-5.5.1.3.4-458"]
def inclusionModeOf (cfg : UeConfig) (m : RegistrationAccept) : Reg.Accept.InclusionMode :=
  match m.nssaiInclusionMode with
  | some x => x
  | none =>
    match cfg.storedInclusionMode with
    | some x => x
    | none =>
      match cfg.accessClass with
      | .threeGpp => .d
      | .trustedNonThreeGpp => .d
      | .untrustedNonThreeGpp => .c
      | .wireline5gRg => .b

/-- The local release of the N1 NAS signalling connection after the REGISTRATION
COMPLETE: when the SOR transparent container fails the integrity check and the UE
attempts service on another PLMN or SNPN; or (a choice) when a valid container is
received over 3GPP access and the UE attempts service on another PLMN or SNPN. No
release when the container is absent. -/
@[req "REQ-24501-5.5.1.3.4-436" "REQ-24501-5.5.1.3.4-439" "REQ-24501-5.5.1.3.4-440"]
def releasesAfterSor (cfg : UeConfig) (m : RegistrationAccept) : Bool :=
  match m.sorTransparentContainer with
  | none => false
  | some _ =>
    if !cfg.sorIntegrityOk then cfg.seeksOtherNet
    else cfg.access = .threeGpp && cfg.seeksOtherNet && cfg.releaseN1OnSor

/-! ## The REGISTRATION ACCEPT of an update -/

/-- The REGISTRATION ACCEPT message of a mobility or periodic registration
update: the IEs of the initial registration (`base`) and the IEs of the PDU
session handling and the others that clause 5.5.1.3.4 adds. -/
structure UpdAccept where
  base : RegistrationAccept
  /-- The PDU session status IE: the PDU session IDs not in 5GSM state PDU
  SESSION INACTIVE in the AMF (for MA PDU sessions: with user plane resources
  being established or established on the access of the message). -/
  pduSessionStatus : Option (List Nat) := none
  /-- The PDU session reactivation result IE: for each PDU session ID, whether
  the user-plane resources were re-established. -/
  reactivationResult : Option (List (Nat × Bool)) := none
  /-- The PDU session reactivation result error cause IE: PDU session ID and
  5GMM cause. -/
  reactivationErrorCause : Option (List (Nat × Nat)) := none
  /-- The EPS bearer context status IE: the active EPS bearer identities. -/
  epsBearerContextStatus : Option (List Nat) := none
  /-- The 5GS additional request result IE: `some true` = "paging restriction is
  accepted", `some false` = "paging restriction is rejected". -/
  pagingRestrictionDecision : Option Bool := none
  /-- The NID of the serving SNPN. -/
  nid : Option Bytes := none
  /-- The EUPR bit of the Unavailability configuration IE: "UE needs to report
  end of unavailability period". -/
  eupr : Option Bool := none
  deriving DecidableEq, Repr

/-- The 5GMM causes of the PDU session reactivation result error cause IE. -/
def causeRestrictedServiceArea : Nat := 28
def causeLadnNotAvailable : Nat := 43
def causeInsufficientSliceResources : Nat := 69
def causeInsufficientUserPlane : Nat := 92

/-- A PDU session in the AMF's context. -/
structure AmfPdu where
  psi : Nat
  /-- Not in 5GSM state PDU SESSION INACTIVE on the AMF side. -/
  active : Bool := true
  /-- An MA PDU session. -/
  ma : Bool := false
  /-- The access a single access PDU session is associated with. -/
  access : Access := .threeGpp
  /-- For an MA PDU session: user plane resources being established or
  established on 3GPP access / on non-3GPP access. -/
  up3gpp : Bool := false
  upNon3gpp : Bool := false
  emergency : Bool := false
  ladn : Bool := false
  /-- The S-NSSAI of the PDU session. -/
  snssai : Option Bytes := none
  /-- The PDU session is associated with an MBS multicast session. -/
  multicast : Bool := false
  /-- The PDU session is in the AMF onboarding configuration data. -/
  onboarding : Bool := false
  deriving DecidableEq, Repr

/-- The result the SMF reports for re-establishing the user-plane resources of a
PDU session. -/
inductive SmfResult where
  | established
  | outOfLadnArea
  | prioritizedServicesOnly
  | upfResourceUnavailable
  | nsacUnavailable
  /-- Not established for another reason, with the cause the AMF may indicate. -/
  | other (cause : Option Nat)
  deriving DecidableEq, Repr

/-- The facts of the REGISTRATION REQUEST of a mobility or periodic registration
update, besides those of `ReqFacts` (`base`; its `kind` is not used). -/
structure UpdFacts where
  base : ReqFacts
  /-- 5GS registration type "periodic registration updating". -/
  periodic : Bool := false
  /-- The UE is in 5GMM-IDLE mode. -/
  idle : Bool := true
  /-- The Uplink data status IE: the PDU session IDs. -/
  uplinkDataStatus : Option (List Nat) := none
  /-- The PDU session status IE: the PDU session IDs the UE considers not in
  5GSM state PDU SESSION INACTIVE (MA PDU session: with user plane resources
  being established or established on the access of the request). -/
  pduSessionStatus : Option (List Nat) := none
  /-- The Allowed PDU session status IE. -/
  allowedPduSessionStatus : Option (List Nat) := none
  /-- Sent for non-3GPP access path switching (trigger d of clause 5.5.1.3.2). -/
  pathSwitch : Bool := false
  /-- The NSONR bit of the Non-3GPP path switching information IE:
  "non-3GPP path switching while using old non-3GPP resources requested". -/
  nsonr : Bool := false
  pagingResponse : Bool := false
  /-- The UE is establishing an emergency PDU session or performing emergency
  services fallback. -/
  emergencyServicesOngoing : Bool := false
  /-- The UE has an emergency PDU session established. -/
  emergencyPduEstablished : Bool := false
  /-- The NG-RAN-RCU bit of the 5GS update type IE: "UE radio capability update
  needed". -/
  ngRanRcu : Bool := false
  /-- The UE is a MUSIM UE and includes the Paging restriction IE. -/
  pagingRestrictionIe : Bool := false
  musim : Bool := false
  /-- The UE requests the release of the NAS signalling connection (UE request
  type "NAS signalling connection release"). -/
  nasReleaseRequested : Bool := false
  /-- The AMF can derive the identity of the UE from the 5G-GUTI. -/
  identityDerivable : Bool := true
  /-- The UE status IE: "UE is in EMM-REGISTERED state". -/
  emmRegistered : Bool := false
  /-- The UE is not allowed to access the TA (regional subscription or access
  restrictions) or the cell (CAG restrictions). -/
  accessRestricted : Bool := false
  /-- The restriction is a CAG restriction. -/
  cagRestricted : Bool := false
  /-- The Unavailability information IE: type "unavailability due to UE
  reasons", duration and start of the unavailability period. `none`: the IE is
  absent. -/
  ueUnavailability : Option (Bool × Option Nat × Option Nat) := none
  /-- The AMF received the request with integrity protection by a current 5G NAS
  security context (ngKSI and 5G-GUTI) after an inter-system change from S1 mode
  to N1 mode in 5GMM-IDLE mode, and the UE included an Additional GUTI IE. -/
  additionalGuti : Bool := false
  /-- The request contains a valid KSIAMF in the Non-current native NAS key set
  identifier IE. -/
  validNonCurrentKsi : Bool := false
  s1ToN1 : Bool := false
  ngKsiCurrent : Bool := false
  deriving DecidableEq, Repr

/-- The AMF's configuration and decisions for an update: the `AmfConfig` of the
initial registration and the PDU session related data and choices. -/
structure UpdConfig where
  base : AmfConfig := {}
  /-- "Should": the 5G-GUTI reallocation is part of the periodic registration
  update. -/
  reallocateGutiOnPeriodic : Bool := false
  /-- "May": include a new TAI list. -/
  includeTaiList : Bool := true
  /-- The AMF's PDU sessions of the UE. -/
  pdus : List AmfPdu := []
  /-- The AMF determines that the UE is in a non-allowed area or not in an
  allowed area. -/
  nonAllowedArea : Bool := false
  /-- The result of the SMF for re-establishing a PDU session. -/
  smf : Nat → SmfResult := fun _ => .established
  /-- "May": the cause for a failure for another reason. -/
  indicateCauseForOther : Bool := true
  /-- "May": the cause #69 when the UE is outside the NS-AoS. -/
  indicateNsAosCause : Bool := true
  /-- The PDU sessions the UE is outside the NS-AoS of the S-NSSAI of. -/
  outsideNsAos : List Nat := []
  /-- "May": the AMF indicates the SMF to re-establish the user-plane resources
  without Uplink data status IE after non-3GPP access path switching. -/
  reestablishOnPathSwitch : Bool := false
  /-- The AMF needs to initiate PDU session status synchronization. -/
  statusSync : Bool := false
  /-- The AMF supports non-3GPP path switching while using old non-3GPP
  resources. -/
  supportsOldNon3gppResources : Bool := false
  /-- EPS bearer context status information generated at the change from S1 mode
  to N1 mode. -/
  epsBearerStatus : Option (List Nat) := none
  /-- The AMF accepts the paging restriction of a MUSIM UE. -/
  acceptPagingRestriction : Bool := false
  /-- The AMF supports the N1 NAS signalling connection release. -/
  supportsN1Release : Bool := false
  /-- "May": accept a request of an UE not allowed to access, with an emergency
  PDU session, locally releasing its non-emergency PDU sessions. -/
  acceptWithEmergencyOnly : Bool := true
  /-- The AMF can retrieve the current 5G NAS security context indicated by the
  ngKSI and 5G-GUTI. -/
  contextRetrievable : Bool := true
  /-- "May": treat the request as failing the integrity check when no Additional
  GUTI IE is included. -/
  failWithoutAdditionalGuti : Bool := false
  /-- The AMF decides to take the native 5G NAS security context into use. -/
  takeNativeIntoUse : Bool := false
  /-- The UE security capabilities received match those the AMF has. -/
  securityCapabilitiesMatch : Bool := true
  /-- The AMF started the periodic registration update timer based on the
  unavailability period (the value is a parameter of `base`). -/
  satelliteUnavailability : Bool := false
  /-- The AMF determines whether the UE must report the end of the unavailability
  period. -/
  requireEndReport : Bool := false
  /-- Timers T3513 and T3565 are running in the AMF. -/
  t3513Running : Bool := false
  t3565Running : Bool := false
  /-- A paging request was sent with access type non-3GPP. -/
  pagedNon3gpp : Bool := false
  /-- "May": include a PDU session status IE indicating all PDU sessions
  inactive when the AMF cannot derive the UE's identity from the 5G-GUTI. -/
  inactiveOnUnknownIdentity : Bool := true
  /-- The S-NSSAIs associated with the active PDN connections of the UE for which
  interworking to 5GS is supported. -/
  pdnSnssais : List Bytes := []
  /-- The serving SNPN changed with this request, and its NID. -/
  servingSnpnChanged : Bool := false
  nid : Bytes := []
  /-- The AMF supports the paging restriction of a MUSIM UE. -/
  supportsPagingRestriction : Bool := true

/-! ## The AMF side -/

/-! ### Timers, 5G-GUTI, TAI list, MICO -/

/-- On receiving the REGISTRATION REQUEST the AMF stops T3565 if it runs, and
T3513 if it runs and a paging request was sent with access type non-3GPP and the
request includes the Allowed PDU session status IE. -/
@[req "REQ-24501-5.5.1.3.4-002" "REQ-24501-5.5.1.3.4-003"]
def timersOnRequest (c : UpdConfig) (f : UpdFacts) : List (TimerCmd AmfTimer) :=
  (if c.t3513Running && c.pagedNon3gpp && f.allowedPduSessionStatus.isSome then [.stop .t3513] else []) ++
  (if c.t3565Running then [.stop .t3565] else [])

/-- The 5G-GUTI of the REGISTRATION ACCEPT: the reallocation is part of the mobility
registration update (the new 5G-GUTI is included unless it was allocated by the
generic UE configuration update procedure) and, as the AMF chooses (`should`), of the
periodic registration update. -/
@[req "REQ-24501-5.5.1.3.4-005" "REQ-24501-5.5.1.3.4-006" "REQ-24501-5.5.1.3.4-007"]
def gutiIe (c : UpdConfig) (f : UpdFacts) : Option Bytes :=
  if c.base.gutiAllocatedByConfigUpdate then none
  else if f.periodic && !c.reallocateGutiOnPeriodic then none
  else c.base.newGuti

/-- The TAI list IE: the AMF may include a new TAI list (`includeTaiList`), never
together with "all PLMN registration area allocated". -/
@[req "REQ-24501-5.5.1.3.4-021" "REQ-24501-5.5.1.3.4-055"]
def taiListIe (c : UpdConfig) (f : UpdFacts) (allowed : List Bytes) (mico : Option MicoIndication) :
    Option (List Bytes) :=
  if c.includeTaiList then
    match mico with
    | some m => if m.allPlmnRegistrationArea then none else some (assignTaiList c.base f.base allowed)
    | none => some (assignTaiList c.base f.base allowed)
  else none

/-- MICO mode is enabled after the procedure iff the REGISTRATION ACCEPT includes
the MICO indication IE: a request without the MICO indication IE disables MICO mode
if it was enabled. -/
@[req "REQ-24501-5.5.1.3.4-060"]
def micoEnabledAfter (c : UpdConfig) (f : UpdFacts) : Bool :=
  (Reg.Accept.micoIe c.base f.base).isSome

/-! ### MUSIM paging restriction, CIoT, unavailability, SMS, radio capability -/

/-- The 5GS additional request result IE: for a MUSIM UE that included the Paging
restriction IE, the decision of the AMF, if it supports the paging restriction. -/
@[req "REQ-24501-5.5.1.3.4-070" "REQ-24501-5.5.1.3.4-072"]
def pagingRestrictionDecision (c : UpdConfig) (f : UpdFacts) : Option Bool :=
  if f.musim && f.pagingRestrictionIe && c.supportsPagingRestriction then some c.acceptPagingRestriction else none

/-- Whether the AMF stores and enforces a paging restriction for the UE after the
procedure: if accepted, the AMF stores it and enforces it; if rejected, it
discards it; a MUSIM UE that does not include the Paging restriction IE has its
stored paging restriction deleted. Other UEs keep their state (`old`). -/
@[req "REQ-24501-5.5.1.3.4-068" "REQ-24501-5.5.1.3.4-071" "REQ-24501-5.5.1.3.4-073"]
def pagingRestrictionStored (c : UpdConfig) (f : UpdFacts) (old : Bool) : Bool :=
  if f.musim then (if f.pagingRestrictionIe then c.supportsPagingRestriction && c.acceptPagingRestriction else false) else old

/-- The AMF initiates the release of the NAS signalling connection after the
completion of the procedure when a MUSIM UE requests it and the AMF supports the
N1 NAS signalling connection release. -/
@[req "REQ-24501-5.5.1.3.4-069"]
def musimReleaseAfterCompletion (c : UpdConfig) (f : UpdFacts) : Bool :=
  f.musim && f.nasReleaseRequested && c.supportsN1Release

/-- The stored control plane data back-off time after the procedure: replaced by
the value of the T3448 value IE; deleted when the AMF deactivates the congestion
control (and then no T3448 value IE is included). -/
@[req "REQ-24501-5.5.1.3.4-076"]
def cpBackoffAfter (c : UpdConfig) (f : UpdFacts) (old : Option Gt) : Option Gt :=
  if f.base.caps.cpCiot then c.base.congestionControlT3448 else old

/-- The result of the AMF's decision on the unavailability information. -/
structure UnavailabilityOutcome where
  /-- The Unavailability configuration IE. -/
  config : Option UnavailabilityConfig := none
  /-- The EUPR bit. -/
  eupr : Option Bool := none
  /-- The values the AMF stores. -/
  storedDuration : Option Nat := none
  storedStart : Option Nat := none
  deriving DecidableEq, Repr

/-- The unavailability information. The AMF supports and accepts the use of the
unavailability period (UN-PER bit). The AMF stores the values of "unavailability
due to UE reasons" and sets the EUPR bit; for "unavailability due to discontinuous coverage" it takes the values
it determines from satellite coverage information (over satellite NG-RAN access),
else those provided by the UE. A request without the Unavailability information IE
deletes the stored values (nothing is stored and no Unavailability configuration IE
is included). For "periodic registration updating" the Unavailability
configuration IE is not included. -/
@[req "REQ-24501-5.5.1.3.4-403" "REQ-24501-5.5.1.3.4-404" "REQ-24501-5.5.1.3.4-405"
  "REQ-24501-5.5.1.3.4-407" "REQ-24501-5.5.1.3.4-408" "REQ-24501-5.5.1.3.4-410"
  "REQ-24501-5.5.1.3.4-411" "REQ-24501-5.5.1.3.4-412" "REQ-24501-5.5.1.3.4-413"
  "REQ-24501-5.5.1.3.4-414" "REQ-24501-5.5.1.3.4-415" "REQ-24501-5.5.1.3.4-416"
  "REQ-24501-5.5.1.3.4-417" "REQ-24501-5.5.1.3.4-418" "REQ-24501-5.5.1.3.4-420"
  "REQ-24501-5.5.1.3.4-422" "REQ-24501-5.5.1.3.4-423"]
def unavailabilityOutcome (c : UpdConfig) (f : UpdFacts) : UnavailabilityOutcome :=
  let gate := f.base.caps.unPer && c.base.unPerAccepted
  let net : Option Nat × Option Nat :=
    if gate && f.base.satellite then (c.base.unavailabilityDuration, c.base.unavailabilityStart) else (none, none)
  let pick (u : Option (Bool × Option Nat × Option Nat)) : Option Nat × Option Nat :=
    match u with
    | some (true, d, s) => (d, s)
    | some (false, d, s) => (net.1.orElse fun _ => d, net.2.orElse fun _ => s)
    | none => (none, none)
  let v := if gate then pick f.ueUnavailability else (none, none)
  let have_ := v.1.isSome || v.2.isSome
  { config := if f.periodic || !have_ then none else some { duration := v.1, start := v.2 },
    eupr := if f.periodic || !have_ then none else some c.requireEndReport,
    storedDuration := v.1, storedStart := v.2 }

/-- When the time of the start of the unavailability period arrives the AMF
considers the UE as unreachable until it registers for normal service. -/
@[req "REQ-24501-5.5.1.3.4-406" "REQ-24501-5.5.1.3.4-419"]
def considerUnreachable (start : Option Nat) (now : Nat) : Bool :=
  match start with
  | some s => s ≤ now
  | none => false

/-- The AMF's context for the SMS over NAS: the UE is available iff the request
asks for SMS over NAS and the SMS allowed bit of the 5GS registration result IE is
set (the AMF then stores the SMSF address and the bit); a request that does not ask
for SMS over NAS marks the UE as not available. -/
@[req "REQ-24501-5.5.1.3.4-157" "REQ-24501-5.5.1.3.4-158" "REQ-24501-5.5.1.3.4-159"
  "REQ-24501-5.5.1.3.4-161" "REQ-24501-5.5.1.3.4-162"]
def smsContextAfter (f : UpdFacts) (r : RegistrationResult) (a : AmfCtx) : AmfCtx :=
  if f.base.smsRequested = some true then { a with smsAvailable := r.smsAllowed }
  else { a with smsAvailable := false }

/-- The stored UE radio capability information (or ID) after the procedure: deleted
if the 5GS update type IE has the NG-RAN-RCU bit set. -/
@[req "REQ-24501-5.5.1.3.4-163"]
def radioCapabilityAfterRcu (f : UpdFacts) (old : Option Bytes) : Option Bytes :=
  if f.ngRanRcu then none else old

/-- The NID of the serving SNPN is indicated when the UE supports equivalent SNPNs
(ESI bit) and the serving SNPN changes. -/
@[req "REQ-24501-5.5.1.3.4-496"]
def nidIe (c : UpdConfig) (f : UpdFacts) (servingSnpnChanged : Bool) (nid : Bytes) : Option Bytes :=
  if c.base.isSnpn && f.base.caps.esi && servingSnpnChanged then some nid else none

/-! ### Security after an inter-system change from S1 mode to N1 mode -/

/-- How the REGISTRATION ACCEPT is protected. -/
inductive SecurityMode where
  /-- With the current 5G NAS security context. -/
  | currentNative
  /-- With the security context based on K'AMF; the mapped 5G NAS security
  context is taken into use. -/
  | mappedKamfPrime
  /-- A security mode control procedure takes the native 5G NAS security context
  into use first. -/
  | nativeViaSmc
  deriving DecidableEq, Repr

structure SecurityOutcome where
  /-- The request fails the integrity check (clause 4.4.4.3 applies). -/
  integrityFails : Bool
  /-- The AMF removes the non-current native 5G NAS security context for any
  5G-GUTI of the UE. -/
  removeNonCurrentNative : Bool
  /-- The AMF verified the received UE security capabilities. -/
  capabilitiesVerified : Bool
  mode : Option SecurityMode
  deriving DecidableEq, Repr

/-- The AMF's security handling of a request after an inter-system change from
S1 mode to N1 mode: in 5GMM-IDLE mode with a current context indicated by the
ngKSI the AMF retrieves it (or, if it cannot, or if the UE included no Additional
GUTI IE and the AMF so chooses, the request fails the integrity check); in
5GMM-CONNECTED mode the check uses K'AMF. After the integrity check the AMF
verifies the UE security capabilities, removes the non-current native context if
the request has no valid KSIAMF in the Non-current native NAS key set identifier IE
(5GMM-CONNECTED mode only), and either (only with a valid KSIAMF) takes the native
context into use by a security mode control procedure, or protects the ACCEPT with
K'AMF and takes the mapped context into use. -/
@[req "REQ-24501-5.5.1.3.4-079" "REQ-24501-5.5.1.3.4-080" "REQ-24501-5.5.1.3.4-081"
  "REQ-24501-5.5.1.3.4-082" "REQ-24501-5.5.1.3.4-083" "REQ-24501-5.5.1.3.4-084"
  "REQ-24501-5.5.1.3.4-085" "REQ-24501-5.5.1.3.4-086" "REQ-24501-5.5.1.3.4-087"
  "REQ-24501-5.5.1.3.4-088" "REQ-24501-5.5.1.3.4-089"]
def securityDecision (c : UpdConfig) (f : UpdFacts) : SecurityOutcome :=
  let idleCurrent := f.s1ToN1 && f.idle && f.ngKsiCurrent
  let fails := idleCurrent && (!c.contextRetrievable || (!f.additionalGuti && c.failWithoutAdditionalGuti))
  { integrityFails := fails,
    removeNonCurrentNative := f.s1ToN1 && !f.idle && !fails && !f.validNonCurrentKsi,
    capabilitiesVerified := !fails && c.securityCapabilitiesMatch,
    mode :=
      if fails then none
      else if !f.s1ToN1 || idleCurrent then some .currentNative
      else if f.validNonCurrentKsi && c.takeNativeIntoUse then some .nativeViaSmc else some .mappedKamfPrime }

/-! ### PDU sessions: uplink data status, reactivation, status synchronization -/

/-- The PDU session is in the AMF's context with the ID. -/
def AmfPdu.onAccess (s : AmfPdu) (a : Access) : Bool :=
  if s.ma then (match a with | .threeGpp => s.up3gpp | .nonThreeGpp => s.upNon3gpp) else s.access == a

/-- Whether the PDU session with the ID is an emergency PDU session. -/
def isEmergencyPsi (c : UpdConfig) (p : Nat) : Bool := c.pdus.any fun s => s.psi == p && s.emergency

/-- The exceptions to ignoring the Uplink data status IE and the Follow-on request
indicator while T3447 runs: a PDU session indicated by the Uplink data status IE is an
emergency PDU session, the UE is configured for high priority access, the request is a
paging response, or the UE is establishing an emergency PDU session or performing
emergency services fallback. -/
@[req "REQ-24501-5.5.1.3.4-461" "REQ-24501-5.5.1.3.4-462" "REQ-24501-5.5.1.3.4-463"
  "REQ-24501-5.5.1.3.4-464"]
def t3447Exempt (c : UpdConfig) (f : UpdFacts) : Bool :=
  (f.uplinkDataStatus.getD []).any (isEmergencyPsi c) || c.base.highPriorityAccess || f.pagingResponse ||
    f.emergencyServicesOngoing

/-- The AMF ignores the Uplink data status IE (proceeds as if it was not received)
while T3447 runs, unless one of the exceptions `t3447Exempt` applies. -/
@[req "REQ-24501-5.5.1.3.4-460"]
def uplinkStatusIgnored (c : UpdConfig) (f : UpdFacts) : Bool :=
  c.base.t3447Running && f.uplinkDataStatus.isSome && !t3447Exempt c f

/-- The Follow-on request indicator as the AMF handles it: ignored while T3447 runs,
unless one of the exceptions `t3447Exempt` applies. -/
@[req "REQ-24501-5.5.1.3.4-460"]
def effectiveFollowOn (c : UpdConfig) (f : UpdFacts) : Bool :=
  if c.base.t3447Running && !t3447Exempt c f then false else f.base.followOnPending

/-- The UE set the Unavailability type to "unavailability due to UE reasons" in the
Unavailability information IE (and the AMF supports and accepts the unavailability
period). -/
def ueReasonsUnavailability (c : UpdConfig) (f : UpdFacts) : Bool :=
  f.base.caps.unPer && c.base.unPerAccepted &&
    (match f.ueUnavailability with | some (true, _, _) => true | _ => false)

/-- Does the AMF immediately release the NAS signalling connection after the
registration procedure? Yes after "unavailability due to UE reasons" (this specific rule
takes precedence over the pending follow-on request, see the notes); otherwise no if the
effective follow-on request is pending or downlink signalling is pending, and (should
not: `keepConnectionForProSe`) if the UE is authorized for V2X, A2X or 5G ProSe. -/
@[req "REQ-24501-5.5.1.3.4-382" "REQ-24501-5.5.1.3.4-383" "REQ-24501-5.5.1.3.4-384"
  "REQ-24501-5.5.1.3.4-385" "REQ-24501-5.5.1.3.4-409"]
def releasesImmediately (c : UpdConfig) (f : UpdFacts) : Bool :=
  ueReasonsUnavailability c f ||
    !(effectiveFollowOn c f || c.base.dlSignallingPending ||
      (c.base.v2xOrA2xOrProSeAuthorized && c.base.keepConnectionForProSe))

/-- The Uplink data status IE as the AMF handles it. -/
def effectiveUplinkStatus (c : UpdConfig) (f : UpdFacts) : Option (List Nat) :=
  if uplinkStatusIgnored c f then none else f.uplinkDataStatus

/-- The 5GMM cause of the PDU session reactivation result error cause IE for an
SMF result: #43 (out of the LADN service area), #28 (only prioritized services),
#92 (resource not available in the UPF), #69 (unavailable due to NSAC); for another
reason the cause the AMF chooses to indicate, if any. -/
@[req "REQ-24501-5.5.1.3.4-321" "REQ-24501-5.5.1.3.4-322" "REQ-24501-5.5.1.3.4-323"
  "REQ-24501-5.5.1.3.4-324" "REQ-24501-5.5.1.3.4-326"]
def errorCauseOf (c : UpdConfig) : SmfResult → Option Nat
  | .established => none
  | .outOfLadnArea => some causeLadnNotAvailable
  | .prioritizedServicesOnly => some causeRestrictedServiceArea
  | .upfResourceUnavailable => some causeInsufficientUserPlane
  | .nsacUnavailable => some causeInsufficientSliceResources
  | .other cause => if c.indicateCauseForOther then cause else none

/-- The outcome of the handling of the Uplink data status IE. -/
structure Reactivation where
  /-- The PDU session IDs for which the AMF indicates the SMF to re-establish the
  user-plane resources. -/
  toSmf : List Nat := []
  /-- The PDU session reactivation result: for each PDU session ID, whether the
  user-plane resources are re-established. -/
  result : List (Nat × Bool) := []
  /-- The error causes (PDU session ID and 5GMM cause). -/
  causes : List (Nat × Nat) := []
  /-- The LADN PDU sessions for which the AMF determines the UE presence in the
  LADN service area and forwards it to the SMF. -/
  ladnPresence : List Nat := []
  deriving DecidableEq, Repr

/-- The handling of one PDU session of the Uplink data status IE: in a non-allowed
area (or not in an allowed area) a non-emergency PDU session, or any PDU session if
the UE is not configured for high priority access, is not re-established, with
cause #28; otherwise the SMF is indicated to re-establish the user-plane resources,
and the result and cause are those the SMF reports; the UE presence in the LADN
service area is forwarded for a LADN PDU session. -/
def reactivateOne (c : UpdConfig) (p : Nat) : Reactivation :=
  let blocked := c.nonAllowedArea && (!isEmergencyPsi c p || !c.base.highPriorityAccess)
  if blocked then
    { result := [(p, false)], causes := [(p, causeRestrictedServiceArea)] }
  else
    let r := c.smf p
    { toSmf := [p], result := [(p, r == .established)],
      causes := match errorCauseOf c r with | some k => [(p, k)] | none => [],
      ladnPresence := if c.pdus.any (fun s => s.psi == p && s.ladn) then [p] else [] }

/-- Combine two outcomes. -/
def Reactivation.append (x y : Reactivation) : Reactivation :=
  { toSmf := x.toSmf ++ y.toSmf, result := x.result ++ y.result, causes := x.causes ++ y.causes,
    ladnPresence := x.ladnPresence ++ y.ladnPresence }

/-- The PDU session IDs in the Uplink data status IE: re-established or refused. -/
@[req "REQ-24501-5.5.1.3.4-296" "REQ-24501-5.5.1.3.4-297" "REQ-24501-5.5.1.3.4-298"
  "REQ-24501-5.5.1.3.4-299" "REQ-24501-5.5.1.3.4-300" "REQ-24501-5.5.1.3.4-301"
  "REQ-24501-5.5.1.3.4-320" "REQ-24501-5.5.1.3.4-325"]
def uplinkReactivation (c : UpdConfig) (f : UpdFacts) : Reactivation :=
  match effectiveUplinkStatus c f with
  | some l => l.foldl (fun acc p => acc.append (reactivateOne c p)) {}
  | none =>
    if f.pathSwitch && c.reestablishOnPathSwitch then
      { toSmf := (c.pdus.filter fun s => s.active).map (·.psi) }
    else {}

/-- The PDU sessions associated with non-3GPP access for which the AMF notifies the
SMF that reactivation of the user-plane resources can (`true`) or cannot (`false`)
be performed: those indicated in the Allowed PDU session status IE can. -/
@[req "REQ-24501-5.5.1.3.4-312" "REQ-24501-5.5.1.3.4-313" "REQ-24501-5.5.1.3.4-314"
  "REQ-24501-5.5.1.3.4-315" "REQ-24501-5.5.1.3.4-316"]
def allowedNotifications (c : UpdConfig) (f : UpdFacts) : List (Nat × Bool) :=
  match f.allowedPduSessionStatus with
  | none => []
  | some l =>
    (c.pdus.filter fun s => s.active && !s.ma && s.access == .nonThreeGpp).map fun s => (s.psi, l.contains s.psi)

/-- The 5GSM messages for PDU sessions associated with non-3GPP access that the
AMF discards (pending downlink signalling and data) when the Allowed PDU session
status IE is included. -/
@[req "REQ-24501-5.5.1.3.4-317"]
def discardedMessages (c : UpdConfig) (f : UpdFacts) (pendingBoth : List Nat) : List Nat :=
  if f.allowedPduSessionStatus.isSome then
    pendingBoth.filter fun p => c.pdus.any fun s => s.psi == p && !s.ma && s.access == .nonThreeGpp
  else []

/-- The reactivation of PDU sessions allowed over 3GPP access: the PDU sessions of
the Allowed PDU session status IE (with a notification "can") are re-established as
the SMF reports. -/
def allowedReactivation (c : UpdConfig) (f : UpdFacts) : Reactivation :=
  (allowedNotifications c f).foldl
    (fun acc n => if n.2 then
        acc.append { result := [(n.1, c.smf n.1 == .established)],
                     causes := match errorCauseOf c (c.smf n.1) with | some k => [(n.1, k)] | none => [] }
      else acc) {}

/-- The PDU session reactivation result and the error cause IEs of the REGISTRATION
ACCEPT: the result of the sessions of the Uplink data status IE and of the allowed
sessions, included if there are any. The error cause IE is included only if there is
a cause. With the NS-AoS exception: a failure because the UE is outside the NS-AoS of
the S-NSSAI of the PDU session may be indicated with cause #69. -/
@[req "REQ-24501-5.5.1.3.4-299" "REQ-24501-5.5.1.3.4-318"]
def reactivationIes (c : UpdConfig) (f : UpdFacts) :
    Option (List (Nat × Bool)) × Option (List (Nat × Nat)) :=
  let r := (uplinkReactivation c f).append (allowedReactivation c f)
  let outside := r.result.filter fun x => !x.2 && c.outsideNsAos.contains x.1 && c.indicateNsAosCause &&
    !r.causes.any fun k => k.1 == x.1
  let causes := r.causes ++ outside.map fun x => (x.1, causeInsufficientSliceResources)
  ((if r.result.isEmpty then none else some r.result), (if causes.isEmpty then none else some causes))

/-- Non-3GPP access path switching: the PDU sessions whose user-plane resources of
the old non-3GPP access the AMF releases (the PDU sessions are not released): the
single access PDU sessions associated with the old non-3GPP access and the MA PDU
sessions not indicated in the Uplink data status IE, unless the UE requests the
use of the old resources and the AMF supports it. -/
@[req "REQ-24501-5.5.1.3.4-302" "REQ-24501-5.5.1.3.4-388" "REQ-24501-5.5.1.3.4-389"]
def pathSwitchRelease (c : UpdConfig) (f : UpdFacts) : List Nat :=
  if !f.pathSwitch || (f.nsonr && c.supportsOldNon3gppResources) then []
  else
    let ul := f.uplinkDataStatus.getD []
    (c.pdus.filter fun s => s.active && (s.ma || s.access == .nonThreeGpp) && s.onAccess .nonThreeGpp && !ul.contains s.psi).map (·.psi)

/-- The outcome of the PDU session status synchronization of the AMF. -/
structure PduSync where
  /-- The PDU sessions the AMF locally releases. -/
  released : List Nat := []
  /-- The MA PDU sessions of which the AMF releases the user plane resources
  associated with the access of the request. -/
  upReleased : List Nat := []
  /-- The PDU sessions for which the SMF considers the UE as removed from the
  associated multicast MBS sessions. -/
  multicastRemoved : List Nat := []
  /-- The PDU session status IE of the ACCEPT. -/
  status : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- The PDU session status synchronization of a request including the PDU session
status IE. Single access PDU sessions of the access that are not inactive in the AMF
but are indicated inactive by the UE are locally released; MA PDU sessions that have
user-plane resources on the access in the AMF but not in the UE are locally released
if the resources are only on that access, and have the user-plane resources of the
access released if they are on both accesses. The ACCEPT's PDU session status IE
indicates the remaining single access PDU sessions of the access and the MA PDU
sessions with user-plane resources on the access. -/
@[req "REQ-24501-5.5.1.3.4-303" "REQ-24501-5.5.1.3.4-304" "REQ-24501-5.5.1.3.4-305"
  "REQ-24501-5.5.1.3.4-306" "REQ-24501-5.5.1.3.4-307" "REQ-24501-5.5.1.3.4-308"
  "REQ-24501-5.5.1.3.4-309" "REQ-24501-5.5.1.3.4-310" "REQ-24501-5.5.1.3.4-311"]
def pduSync (c : UpdConfig) (f : UpdFacts) : PduSync :=
  match f.pduSessionStatus with
  | none => {}
  | some ue =>
    let a := f.base.access
    let single := c.pdus.filter fun s => !s.ma && s.active && s.access == a && !ue.contains s.psi
    let ma := c.pdus.filter fun s => s.ma && s.active && s.onAccess a && !ue.contains s.psi
    let maWhole := ma.filter fun s => !(match a with | .threeGpp => s.upNon3gpp | .nonThreeGpp => s.up3gpp)
    let maUp := ma.filter fun s => (match a with | .threeGpp => s.upNon3gpp | .nonThreeGpp => s.up3gpp)
    let gone := (single ++ maWhole).map (·.psi)
    let remaining := c.pdus.filter fun s => s.active && s.onAccess a && !gone.contains s.psi && !(maUp.any fun x => x.psi == s.psi)
    { released := gone, upReleased := maUp.map (·.psi),
      multicastRemoved := ((single ++ maWhole).filter (·.multicast)).map (·.psi) ++
        (if a == .threeGpp then (maUp.filter (·.multicast)).map (·.psi) else []),
      status := some (remaining.map (·.psi)) }

/-- The PDU session status IE of the ACCEPT: the result of the synchronization if the
request included the IE; the PDU sessions of the access that are not inactive in
the AMF if the AMF initiates the synchronization; all PDU sessions inactive if the
AMF cannot derive the identity of the UE and so chooses. -/
@[req "REQ-24501-5.5.1.3.4-327" "REQ-24501-5.5.1.3.4-328" "REQ-24501-5.5.1.3.4-329"
  "REQ-24501-5.5.1.3.4-397" "REQ-24501-8.2.7.9-001"]
def pduStatusIe (c : UpdConfig) (f : UpdFacts) : Option (List Nat) :=
  if !f.identityDerivable && c.inactiveOnUnknownIdentity then some []
  else
    match f.pduSessionStatus with
    | some _ => (pduSync c f).status
    | none =>
      if c.statusSync then
        some ((c.pdus.filter fun s => s.active && s.onAccess f.base.access).map (·.psi))
      else none

/-- The EPS bearer context status IE: included if the status information is generated
during the change from S1 mode to N1 mode and the AMF supports the N26 interface. -/
@[req "REQ-24501-5.5.1.3.4-319"]
def epsBearerContextStatusIe (c : UpdConfig) : Option (List Nat) :=
  if c.base.supportsN26 then c.epsBearerStatus else none

/-- The PDU sessions the AMF locally releases because their S-NSSAI is not in the
requested NSSAI of the request (except for a PDU session in the AMF onboarding
configuration data). -/
@[req "REQ-24501-5.5.1.3.4-231"]
def releasedForSlice (c : UpdConfig) (f : UpdFacts) : List Nat :=
  match f.base.requestedNssai with
  | none => []
  | some r =>
    (c.pdus.filter fun s => s.active && !s.onboarding &&
      (match s.snssai with | some n => !r.contains n | none => false)).map (·.psi)

/-! ### A UE not allowed to access with an emergency PDU session -/

/-- The outcome of accepting a request of a UE that is not allowed to access the
TA or the cell but has an emergency PDU session. -/
structure EmergencyOnly where
  accepted : Bool
  /-- The PDU sessions the AMF indicates the SMF to release locally. -/
  released : List Nat
  /-- The emergency registered bit of the 5GS registration result IE. -/
  emergencyRegistered : Bool
  deriving DecidableEq, Repr

/-- If due to regional subscription or access restrictions (CAG restrictions: the
cell) the UE is not allowed to access but has an emergency PDU session, the AMF may
accept the request and have all non-emergency PDU sessions (for CAG restrictions
those associated with 3GPP access) locally released; the emergency PDU session is
never released, and the network behaves as if the UE is registered for emergency
services. -/
@[req "REQ-24501-5.5.1.3.4-432" "REQ-24501-5.5.1.3.4-433" "REQ-24501-5.5.1.3.4-434"]
def emergencyRestrictedAccept (c : UpdConfig) (f : UpdFacts) : EmergencyOnly :=
  let acc := f.accessRestricted && f.emergencyPduEstablished && c.acceptWithEmergencyOnly
  { accepted := acc,
    released := if acc then
      (c.pdus.filter fun s => !s.emergency && (!f.cagRestricted || s.onAccess .threeGpp)).map (·.psi) else [],
    emergencyRegistered := acc }

/-- The allowed NSSAI with the S-NSSAIs associated with each of the active PDN
connections for which interworking to 5GS is supported, when the UE included the UE
status IE with the EMM registration status "UE is in EMM-REGISTERED state" and the AMF
supports the N26 interface; otherwise the allowed NSSAI of the initial registration. -/
@[req "REQ-24501-5.5.1.3.4-173" "REQ-24501-5.5.1.3.4-398"]
def allowedWithPdn (c : UpdConfig) (f : UpdFacts) (allowed : Option (List Bytes)) : Option (List Bytes) :=
  if f.emmRegistered && c.base.supportsN26 && !c.pdnSnssais.isEmpty then
    some (allowed.getD [] ++ c.pdnSnssais.filter fun x => x ∉ allowed.getD [])
  else allowed

/-- The negotiated paging assistance information IEs: WUS assistance (not if the UE has
an active emergency PDU session), PEIPS assistance (UE supports NR paging subgrouping)
and LP-WUSPS assistance. -/
@[req "REQ-24501-5.5.1.3.4-012" "REQ-24501-5.5.1.3.4-013" "REQ-24501-5.5.1.3.4-017"
  "REQ-24501-5.5.1.3.4-018" "REQ-24501-5.5.1.3.4-401" "REQ-24501-5.5.1.3.4-402"]
def pagingAssistance (c : UpdConfig) (f : UpdFacts) : Option Bytes × Option Bytes × Option Bytes :=
  let pa := Reg.Accept.pagingAssistance c.base f.base
  ((if f.emergencyPduEstablished then none else pa.1), pa.2)

/-! ### The message and the AMF's timer T3550 -/

/-- The AMF's REGISTRATION ACCEPT for an accepted mobility or periodic
registration update. The IEs of the initial registration are those of
`Reg.Accept.build`, except the 5G-GUTI (reallocation as part of the update), the
TAI list (optional), the Unavailability configuration IE and the emergency
registered bit (a UE not allowed to access with an emergency PDU session); the
PDU session related IEs are added. -/
@[req "REQ-24501-5.5.1.3.4-001"]
def build (c : UpdConfig) (f : UpdFacts) (cellRat : Nat := 0) : UpdAccept :=
  let b := Reg.Accept.build c.base f.base cellRat
  let n := Reg.Accept.nssaiIes c.base f.base
  let allowed := allowedWithPdn c f n.allowed
  let tai := taiListIe c f (allowed.getD []) b.micoIndication
  let pa := pagingAssistance c f
  let un := unavailabilityOutcome c f
  let em := emergencyRestrictedAccept c f
  let pr := reactivationIes c f
  { base := { b with guti := gutiIe c f, taiList := tai, allowedNssai := allowed, negotiatedWusAssistance := pa.1, serviceLevelAa := serviceLevelAaIe c.base f.base, discontinuousCoverageMaxTimeOffset := discontinuousOffsetIe c.base f.base, unavailabilityConfiguration := un.config, registrationResult := { b.registrationResult with emergencyRegistered := b.registrationResult.emergencyRegistered || em.emergencyRegistered } },
    pduSessionStatus := pduStatusIe c f,
    reactivationResult := pr.1,
    reactivationErrorCause := pr.2,
    epsBearerContextStatus := epsBearerContextStatusIe c,
    pagingRestrictionDecision := pagingRestrictionDecision c f,
    eupr := un.eupr,
    nid := nidIe c f c.servingSnpnChanged c.nid }

/-- The REGISTRATION ACCEPT, sent only when the AMF is not waiting for the SMSF's
confirmation of the SMS activation. -/
def acceptWhenReady (c : UpdConfig) (f : UpdFacts) (cellRat : Nat := 0) : Option UpdAccept :=
  if Reg.Accept.readyToSend c.base f.base then some (build c f cellRat) else none

/-- The AMF starts T3550 and enters 5GMM-COMMON-PROCEDURE-INITIATED when the
message contains an IE that must be acknowledged (the same IEs as for the initial
registration). -/
@[req "REQ-24501-5.5.1.3.4-010" "REQ-24501-5.5.1.3.4-011" "REQ-24501-5.5.1.3.4-014"
  "REQ-24501-5.5.1.3.4-016" "REQ-24501-5.5.1.3.4-078" "REQ-24501-5.5.1.3.4-092"
  "REQ-24501-5.5.1.3.4-207" "REQ-24501-5.5.1.3.4-220" "REQ-24501-5.5.1.3.4-224"
  "REQ-24501-5.5.1.3.4-226" "REQ-24501-5.5.1.3.4-228" "REQ-24501-5.5.1.3.4-230"
  "REQ-24501-5.5.1.3.4-280" "REQ-24501-5.5.1.3.4-286"]
def startsT3550 (f : UpdFacts) (m : UpdAccept) : Bool := Reg.Accept.startsT3550 f.base m.base

/-- The AMF after sending the REGISTRATION ACCEPT: as for the initial registration,
with the SMS availability of the update and the unavailability period and start
stored (deleted when the request has no Unavailability information IE). -/
@[req "REQ-24501-5.5.1.3.4-091" "REQ-24501-5.5.1.3.4-094" "REQ-24501-5.5.1.3.4-391"
  "REQ-24501-5.5.1.3.4-393" "REQ-24501-5.5.1.3.4-401"]
def amfAfterSend (c : UpdConfig) (f : UpdFacts) (a : AmfCtx) (m : UpdAccept) :
    AmfCtx × List (TimerCmd AmfTimer) :=
  let x := Reg.Accept.amfAfterSend c.base f.base a m.base
  let un := unavailabilityOutcome c f
  ({ smsContextAfter f m.base.registrationResult x.1 with unavailabilityDuration := un.storedDuration, unavailabilityStart := un.storedStart }, x.2)

/-! ## The UE side -/

/-- The 5GSM state of a PDU session in the UE. -/
inductive UePduState where
  | inactive
  | activePending
  | active
  deriving DecidableEq, Repr

/-- A PDU session in the UE's context. -/
structure UePdu where
  psi : Nat
  state : UePduState := .active
  ma : Bool := false
  access : Access := .threeGpp
  /-- For an MA PDU session: user plane resources being established or
  established on 3GPP access / on non-3GPP access. -/
  up3gpp : Bool := false
  upNon3gpp : Bool := false
  multicast : Bool := false
  emergency : Bool := false
  onboarding : Bool := false
  persistent : Bool := false
  snssai : Option Bytes := none
  /-- The HPLMN S-NSSAI of the PDU session. -/
  hplmnSnssai : Option Bytes := none
  deriving DecidableEq, Repr

/-- The UE's configuration and facts for handling the REGISTRATION ACCEPT of an
update: the `UeConfig` of the initial registration (`base`, with `kind` the kind of
registration of the UE's own request; update requests use `.initial`), its PDU
sessions and the other facts of the update. -/
structure UeUpdConfig where
  base : UeConfig
  pdus : List UePdu := []
  /-- The UE included the PDU session status IE in the REGISTRATION REQUEST. -/
  includedPduStatus : Bool := false
  singleRegistration : Bool := false
  /-- Inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode. -/
  s1ToN1Idle : Bool := false
  /-- The PLMN in N1 mode is the registered PLMN or its equivalent PLMN in S1
  mode. -/
  registeredPlmnEquivalentInS1 : Bool := false
  /-- An emergency PDU session is established. -/
  emergencyPdu : Bool := false
  /-- The UE in 5GMM-IDLE mode initiated the procedure. -/
  idleInitiated : Bool := false
  t3448Running : Bool := false
  t3512Running : Bool := false
  /-- The stored T3512 value and non-3GPP de-registration timer value. -/
  storedT3512 : Option Gt := none
  storedNon3gppTimer : Option Gt := none
  defaultNon3gppTimer : Gt := .ticks 0
  /-- The procedure was triggered for non-3GPP access path switching. -/
  pathSwitchTriggered : Bool := false
  /-- A request of the upper layers to perform emergency services fallback is
  pending. -/
  pendingEsFallback : Bool := false
  /-- "May": locally release a PDU session whose HPLMN S-NSSAI is not in the
  allowed NSSAI. -/
  releaseOnSliceMismatch : Bool := true
  /-- The QoS flows (QFI) and the EPS bearer identity each is associated with. -/
  qosFlows : List (Nat × Nat) := []
  /-- The UE is currently registered for emergency services. -/
  registeredForEmergency : Bool := false
  /-- The RPLMN is a forbidden PLMN (disaster roaming registration result "no
  additional information"). -/
  rplmnForbidden : Bool := false
  /-- An NG-RAN cell selected for camping of the selected PLMN broadcasts the
  disaster related indication or a list of PLMNs with disaster condition that includes
  the UE determined PLMN with disaster condition. -/
  disasterBroadcast : Bool := false
  /-- There are ongoing active PDU sessions that were set up relying on the MPS / MCS
  indicator bit being set to "Access identity 1 / 2 valid". -/
  sessionsRelyOnMps : Bool := false
  sessionsRelyOnMcs : Bool := false
  /-- The USIM contains a valid configuration for access identity 1 / 2 in the RPLMN or
  an equivalent PLMN (SNPN access operation mode: the unified access control
  configuration is valid). -/
  validAccessIdConfigMps : Bool := false
  validAccessIdConfigMcs : Bool := false

/-- Whether the PDU session of the UE has user plane resources being established or
established on the access, or (single access) is associated with it. -/
def UePdu.onAccess (s : UePdu) (a : Access) : Bool :=
  if s.ma then (match a with | .threeGpp => s.up3gpp | .nonThreeGpp => s.upNon3gpp) else s.access == a

/-! ### Equivalent PLMNs and SNPNs, CAG -/

/-- The new list of equivalent PLMNs: as for the initial registration, but the
forbidden PLMNs are removed only if no emergency PDU session is established (they
are removed when the emergency PDU session is released: `onEmergencyPduReleased`). -/
@[req "REQ-24501-5.5.1.3.4-032" "REQ-24501-5.5.1.3.4-033" "REQ-24501-5.5.1.3.4-035"
  "REQ-24501-5.5.1.3.4-036" "REQ-24501-5.5.1.3.4-037" "REQ-24501-5.5.1.3.4-041"
  "REQ-24501-5.5.1.3.4-047" "REQ-24501-5.5.1.3.4-048"]
def newEquivalentPlmns (cfg : UeUpdConfig) (m : RegistrationAccept) : List Bytes :=
  Reg.Accept.newEquivalentPlmns { cfg.base with forbiddenPlmns := if cfg.emergencyPdu then [] else cfg.base.forbiddenPlmns } m

/-- The new list of equivalent SNPNs: as for the initial registration, but the
forbidden SNPNs are removed only if no emergency PDU session is established. -/
@[req "REQ-24501-5.5.1.3.4-042" "REQ-24501-5.5.1.3.4-043" "REQ-24501-5.5.1.3.4-044"
  "REQ-24501-5.5.1.3.4-046" "REQ-24501-5.5.1.3.4-497"]
def newEquivalentSnpns (cfg : UeUpdConfig) (m : RegistrationAccept) : List Bytes :=
  Reg.Accept.newEquivalentSnpns { cfg.base with forbiddenSnpns := if cfg.emergencyPdu then [] else cfg.base.forbiddenSnpns, forbiddenSnpnsLs := if cfg.emergencyPdu then [] else cfg.base.forbiddenSnpnsLs } m

/-- When the emergency PDU session is released, the UE removes from the lists of
equivalent PLMNs or SNPNs the identities present in the forbidden lists (the UE is
not registered for emergency services and not for disaster roaming or onboarding). -/
@[req "REQ-24501-5.5.1.3.4-034" "REQ-24501-5.5.1.3.4-045"]
def onEmergencyPduReleased (cfg : UeUpdConfig) (u : UeMm) : UeMm :=
  if cfg.base.kind == .emergency then u else
  match u.net with
  | .plmn => if cfg.base.kind == .disasterRoaming then u else { u with ePlmns := u.ePlmns.filter (· ∉ cfg.base.forbiddenPlmns) }
  | .snpn _ _ =>
    let bad (s : Bytes) : Bool := if cfg.base.isLsSnpn s then s ∈ cfg.base.forbiddenSnpnsLs else s ∈ cfg.base.forbiddenSnpns
    { u with eSnpns := u.eSnpns.filter fun s => !bad s }

/-- The 5GMM substate entered because of the CAG information list: as for the
initial registration, except that a UE with an emergency PDU session enters
5GMM-REGISTERED.LIMITED-SERVICE instead of PLMN-SEARCH. -/
@[req "REQ-24501-5.5.1.3.4-128" "REQ-24501-5.5.1.3.4-132" "REQ-24501-5.5.1.3.4-133"
  "REQ-24501-5.5.1.3.4-134" "REQ-24501-5.5.1.3.4-135" "REQ-24501-5.5.1.3.4-137"
  "REQ-24501-5.5.1.3.4-138" "REQ-24501-5.5.1.3.4-140"]
def cagOutcome (cfg : UeUpdConfig) (m : RegistrationAccept) : Option RegSub :=
  let r := Reg.Accept.cagOutcome cfg.base m
  if cfg.emergencyPdu && r == some RegSub.plmnSearch then some RegSub.limitedService else r

/-- The PDU sessions the UE locally releases because of the CAG information list:
with an emergency PDU session, all PDU sessions associated with 3GPP access
except the emergency PDU session. -/
@[req "REQ-24501-5.5.1.3.4-136" "REQ-24501-5.5.1.3.4-139"]
def cagLocalRelease (cfg : UeUpdConfig) (m : RegistrationAccept) : List Nat :=
  if cfg.emergencyPdu && Reg.Accept.cagOutcome cfg.base m == some RegSub.plmnSearch then
    (cfg.pdus.filter fun s => !s.emergency && s.onAccess .threeGpp).map (·.psi)
  else []

/-! ### Timers -/

/-- The UE restarts T3512 with the new value if it runs and the value received in
the T3512 value IE differs from the stored one. -/
@[req "REQ-24501-5.5.1.3.4-058"]
def t3512Restart (cfg : UeUpdConfig) (m : RegistrationAccept) : Bool :=
  cfg.t3512Running && (match m.t3512 with | some v => cfg.storedT3512 != some v | none => false)

/-- The periodic registration update timer value in use: the received one, else
the stored one. -/
@[req "REQ-24501-5.5.1.3.4-118"]
def effectiveT3512 (cfg : UeUpdConfig) (m : RegistrationAccept) : Option Gt :=
  m.t3512.orElse fun _ => cfg.storedT3512

/-- The active timer value T3324: the received one; without a value in the message
the UE does not start T3324 until a new value is received (`none`). -/
@[req "REQ-24501-5.5.1.3.4-120"]
def activeTimerValue (m : RegistrationAccept) : Option Gt := m.t3324

/-- The non-3GPP de-registration timer value in use: the received one, else the
stored one, else the default one. -/
@[req "REQ-24501-5.5.1.3.4-122" "REQ-24501-5.5.1.3.4-123"]
def effectiveNon3gppTimer (cfg : UeUpdConfig) (m : RegistrationAccept) : Gt :=
  (m.nonThreeGppDeregistrationTimer.orElse fun _ => cfg.storedNon3gppTimer).getD cfg.defaultNon3gppTimer

/-- A UE in 5GMM-IDLE mode that initiated the procedure stops T3448 if it runs and
the message has no T3448 value IE. -/
@[req "REQ-24501-5.5.1.3.4-151"]
def stopT3448 (cfg : UeUpdConfig) (m : RegistrationAccept) : Bool :=
  cfg.idleInitiated && cfg.t3448Running && m.t3448.isNone

/-! ### PDU sessions -/

/-- The PDU sessions the UE locally releases when the message indicates the
emergency registered bit and the UE was not (yet) registered for emergency services:
all non-emergency PDU sessions. -/
@[req "REQ-24501-5.5.1.3.4-170"]
def releasedForEmergencyRegistration (cfg : UeUpdConfig) (m : RegistrationAccept) : List Nat :=
  if !cfg.registeredForEmergency && m.registrationResult.emergencyRegistered then
    (cfg.pdus.filter fun s => !s.emergency).map (·.psi)
  else []

/-- The UE ignores the PDU session status IE of the ACCEPT when it included the
PDU session status IE in the request, operates in single-registration mode, performs
an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode, received the IWK N26
bit set to "interworking without N26 interface supported", and the PLMN in N1 mode
is the registered PLMN or its equivalent PLMN in S1 mode. -/
@[req "REQ-24501-5.5.1.3.4-343"]
def ueIgnoresPduStatus (cfg : UeUpdConfig) (m : UpdAccept) : Bool :=
  cfg.includedPduStatus && cfg.singleRegistration && cfg.s1ToN1Idle &&
    (m.base.networkFeatureSupport.map (·.iwkN26)).getD false && cfg.registeredPlmnEquivalentInS1

/-- The outcome of the UE's handling of the PDU session status IE. -/
structure UeSync where
  /-- The PDU sessions the UE locally releases. -/
  released : List Nat := []
  /-- The MA PDU sessions of which the UE releases the user plane resources on the
  access of the message. -/
  upReleased : List Nat := []
  /-- The PDU sessions of which the UE locally leaves the multicast MBS sessions. -/
  leftMulticast : List Nat := []
  deriving DecidableEq, Repr

/-- The UE's handling of the PDU session status IE of the ACCEPT (unless ignored):
single access PDU sessions of the access that are active in the UE (neither inactive
nor active pending) but indicated inactive by the AMF are locally released; MA PDU
sessions with user plane resources on the access in the UE but not in the AMF are
locally released if the resources are only on that access, and have the resources
of the access released if on both. The UE leaves the multicast MBS sessions of the
locally released PDU sessions (of the MA PDU sessions with released user plane
resources only over 3GPP access). -/
@[req "REQ-24501-5.5.1.3.4-337" "REQ-24501-5.5.1.3.4-338" "REQ-24501-5.5.1.3.4-339"
  "REQ-24501-5.5.1.3.4-340" "REQ-24501-5.5.1.3.4-341" "REQ-24501-5.5.1.3.4-342"]
def uePduSync (cfg : UeUpdConfig) (m : UpdAccept) : UeSync :=
  match m.pduSessionStatus with
  | none => {}
  | some amf =>
    if ueIgnoresPduStatus cfg m then {} else
    let a := cfg.base.access
    let single := cfg.pdus.filter fun s => !s.ma && s.access == a && s.state == .active && !amf.contains s.psi
    let ma := cfg.pdus.filter fun s => s.ma && s.state != .inactive && s.onAccess a && !amf.contains s.psi
    let other (s : UePdu) : Bool := match a with | .threeGpp => s.upNon3gpp | .nonThreeGpp => s.up3gpp
    let maWhole := ma.filter fun s => !other s
    let maUp := ma.filter other
    { released := (single ++ maWhole).map (·.psi), upReleased := maUp.map (·.psi),
      leftMulticast := ((single ++ maWhole).filter (·.multicast)).map (·.psi) ++
        (if a == .threeGpp then (maUp.filter (·.multicast)).map (·.psi) else []) }

/-- A local release of a persistent PDU session because the network does not
support IMS voice over PS sessions, or of an emergency PDU session with user-plane
resources because it does not support emergency services, is allowed only if the AMF
indicates the PDU session in 5GSM state PDU SESSION INACTIVE via the PDU session
status IE. -/
@[req "REQ-24501-5.5.1.3.4-354" "REQ-24501-5.5.1.3.4-355"]
def releaseOnFeatureLoss (nf : NetworkFeatureSupport) (s : UePdu) (amfInactive : Bool) : Bool :=
  !((s.persistent && !nf.imsVoPs) || (s.emergency && nf.emc == 0 && s.state == .active)) || amfInactive

/-- The MA PDU sessions the UE locally releases when the 5GS network feature
support IE indicates "ATSSS not supported", with the multicast MBS sessions it
leaves. -/
@[req "REQ-24501-5.5.1.3.4-359"]
def atsssRelease (cfg : UeUpdConfig) (m : RegistrationAccept) : List Nat × List Nat :=
  match m.networkFeatureSupport with
  | some nf =>
    if nf.atsss then ([], []) else
    let ma := cfg.pdus.filter (·.ma)
    (ma.map (·.psi), (ma.filter (·.multicast)).map (·.psi))
  | none => ([], [])

/-- The QoS flows the UE locally deletes (with their QoS rules): those associated
with an EPS bearer context that the EPS bearer context status IE indicates inactive. -/
@[req "REQ-24501-5.5.1.3.4-344"]
def qosFlowsDeleted (cfg : UeUpdConfig) (m : UpdAccept) : List Nat :=
  match m.epsBearerContextStatus with
  | some active => (cfg.qosFlows.filter fun q => !active.contains q.2).map (·.1)
  | none => []

/-- What the UE does with a PDU session on receiving the allowed NSSAI. -/
inductive SliceAction where
  | keep
  /-- Locally update the S-NSSAI associated with the PDU session. -/
  | updateSnssai (new : Bytes)
  | localRelease
  deriving DecidableEq, Repr

/-- The allowed NSSAI (S-NSSAI and its HPLMN S-NSSAI) against the HPLMN S-NSSAI of a
PDU session: a match locally updates the S-NSSAI of the PDU session; without a match
the UE may locally release the PDU session, except an emergency PDU session and a
PDU session established while registered for onboarding services in SNPN. (The UE
may also initiate the PDU session release procedure, or the PDU session modification
procedure for the 3GPP PS data off UE status, and the SMF may initiate the release.) -/
@[req "REQ-24501-5.5.1.3.4-263" "REQ-24501-5.5.1.3.4-264" "REQ-24501-5.5.1.3.4-265"
  "REQ-24501-5.5.1.3.4-266" "REQ-24501-5.5.1.3.4-267" "REQ-24501-5.5.1.3.4-268"]
def sliceAction (cfg : UeUpdConfig) (allowed : List (Bytes × Bytes)) (s : UePdu) : SliceAction :=
  match s.hplmnSnssai with
  | none => .keep
  | some h =>
    match allowed.find? (·.2 == h) with
    | some p => .updateSnssai p.1
    | none => if cfg.releaseOnSliceMismatch && !s.emergency && !s.onboarding then .localRelease else .keep

/-- When the procedure was triggered for non-3GPP access path switching and the
message is received over the new non-3GPP access, the UE considers itself as
de-registered over the old non-3GPP access. -/
@[req "REQ-24501-5.5.1.3.4-390"]
def deregisteredOverOldNon3gpp (cfg : UeUpdConfig) : Bool :=
  cfg.pathSwitchTriggered && cfg.base.access == .nonThreeGpp

/-- The UE restarts the service request procedure after the successful completion
of the update if a request for emergency services fallback is pending. -/
@[req "REQ-24501-5.5.1.3.4-473"]
def restartServiceRequest (cfg : UeUpdConfig) : Bool := cfg.pendingEsFallback

/-! ### The UE's context -/

/-- The PDU session reactivation result error cause IE includes the 5GMM cause
#28 "restricted service area". -/
def hasRestrictedAreaCause (m : UpdAccept) : Bool :=
  (m.reactivationErrorCause.getD []).any fun x => x.2 == causeRestrictedServiceArea

/-- The 5GMM substate after the message: that of the CAG information list if any; else
5GMM-REGISTERED.NON-ALLOWED-SERVICE if the PDU session reactivation result error
cause IE has the 5GMM cause #28 (the UE then behaves as specified in clause 5.3.5);
else NORMAL-SERVICE. -/
def substateAfter (cfg : UeUpdConfig) (m : UpdAccept) : RegSub :=
  match cagOutcome cfg m.base with
  | some s => s
  | none => if hasRestrictedAreaCause m then RegSub.nonAllowedService else RegSub.normalService

/-- The UE's 5GMM context after the REGISTRATION ACCEPT: as for the initial
registration (counters reset, lists replaced, 5G-GUTI and TAI list stored, SUCI
deleted, 5U1 UPDATED, 5GMM-REGISTERED), and the service request attempt counter
reset. -/
@[req "REQ-24501-5.5.1.3.4-023" "REQ-24501-5.5.1.3.4-108" "REQ-24501-5.5.1.3.4-124"
  "REQ-24501-5.5.1.3.4-435"]
def ueState (cfg : UeUpdConfig) (u : UeMm) (m : UpdAccept) : UeMm :=
  let u1 := Reg.Accept.ueState cfg.base u m.base
  let u2 : UeMm :=
    match u.net with
    | .plmn => { u1 with ePlmns := newEquivalentPlmns cfg m.base }
    | .snpn _ _ => { u1 with eSnpns := newEquivalentSnpns cfg m.base }
  let u3 := u2.modAcc cfg.base.access fun d => { d with state := .registered (substateAfter cfg m) }
  { u3 with serviceRequestAttempts := 0 }

/-- The accesses the UE considers itself registered to (case o of clause
5.5.1.3.7): when the 5GS registration result is "3GPP access and non-3GPP access"
but the UE is not registered to the other access, only the access where the message
was received. -/
@[req "REQ-24501-5.5.1.3.7-054"]
def registeredAccesses (u : UeMm) (a : Access) (m : UpdAccept) : List Access :=
  Reg.Abnormal.registeredAccesses u a (m.base.registrationResult.access == .both)

/-! ### The UE's actions -/

/-- The actions of the UE, beyond the context: those of the initial registration
(`Reg.Accept.UeAction`) and the update specific ones. -/
inductive UpdUeAction where
  | base (a : UeAction)
  | restartT3512 (v : Gt)
  | stopT3448
  | localReleasePdu (psis : List Nat)
  | releaseUserPlane (psis : List Nat)
  | leaveMulticast (psis : List Nat)
  | deleteQosFlows (qfis : List Nat)
  | considerDeregisteredOverOldNon3gpp
  | restartServiceRequest
  /-- Delete the stored LADN information / extended LADN information. -/
  | deleteLadnInformation
  | deleteExtendedLadn
  /-- No longer act as a UE with access identity 1 (MPS) or 2 (MCS); `snpn`: in SNPN
  access operation mode (clause 4.5.2A instead of 4.5.2). -/
  | stopActingAsAccessIdentity (id : Nat) (snpn : Bool)
  deriving DecidableEq, Repr

/-- The disaster roaming registration result handling of a UE that indicated
"disaster roaming mobility registration updating": "accepted as registration not for
disaster roaming service" means registered for normal service (and, if the UE supports
S1 mode, a new mobility registration with the S1 mode indication); "no additional
information" means registered for disaster roaming if the RPLMN is a forbidden PLMN or
the cell broadcasts the disaster indication or list, else registered for normal
services. -/
@[req "REQ-24501-5.5.1.3.4-488" "REQ-24501-5.5.1.3.4-490" "REQ-24501-5.5.1.3.4-491"
  "REQ-24501-5.5.1.3.4-492" "REQ-24501-5.5.1.3.4-493"]
def resultActions (cfg : UeUpdConfig) (m : RegistrationAccept) : List UeAction :=
  [.registeredOver m.registrationResult.access, .smsAllowedForBothAccesses m.registrationResult.smsAllowed] ++
  (if cfg.base.kind = .disasterRoaming then
    match m.registrationResult.disaster with
    | some .acceptedAsNormalRegistration =>
      .considerRegisteredForNormalService :: (if cfg.base.caps.s1Mode then [.initiateMobilityRegistrationS1] else [])
    | some .noAdditionalInformation =>
      if cfg.rplmnForbidden || cfg.disasterBroadcast then [.considerRegisteredForDisasterRoaming]
      else [.considerRegisteredForNormalService]
    | none => []
  else [])

/-- The UE deletes its old LADN information (extended LADN information) when the
REGISTRATION ACCEPT of a mobility or periodic registration update has no LADN
information IE (no Extended LADN information IE in the Registration accept type 6
IE container IE). -/
@[req "REQ-24501-5.5.1.3.4-336"]
def ladnDeletions (m : RegistrationAccept) : List UpdUeAction :=
  (if m.ladnInformation.isNone then [.deleteLadnInformation] else []) ++
  (if (m.type6.bind (·.extendedLadn)).isNone then [.deleteExtendedLadn] else [])

/-- The UE stops acting with access identity 1 (MPS) or 2 (MCS) when the network
indicates in the 5GS network feature support IE that the MPS (MCS) indicator bit is reset
to "not valid" while ongoing active PDU sessions were set up relying on it, unless the
USIM (or unified access control configuration) holds a valid configuration. -/
@[req "REQ-24501-5.5.1.3.4-372" "REQ-24501-5.5.1.3.4-375" "REQ-24501-5.5.1.3.4-378"
  "REQ-24501-5.5.1.3.4-381"]
def accessIdResets (cfg : UeUpdConfig) (m : RegistrationAccept) : List UpdUeAction :=
  match m.networkFeatureSupport with
  | none => []
  | some n =>
    (if !n.mpsi && cfg.sessionsRelyOnMps && !cfg.validAccessIdConfigMps then
      [.stopActingAsAccessIdentity 1 cfg.base.snpnAccessMode] else []) ++
    (if !n.mcsi && cfg.sessionsRelyOnMcs && !cfg.validAccessIdConfigMcs then
      [.stopActingAsAccessIdentity 2 cfg.base.snpnAccessMode] else [])

/-- The actions of the update specific rules. -/
def extraActions (cfg : UeUpdConfig) (m : UpdAccept) : List UpdUeAction :=
  let sync := uePduSync cfg m
  let em := releasedForEmergencyRegistration cfg m.base
  let cag := cagLocalRelease cfg m.base
  let atsss := atsssRelease cfg m.base
  (match m.base.t3512 with | some v => if t3512Restart cfg m.base then [.restartT3512 v] else [] | none => []) ++
  (if stopT3448 cfg m.base then [.stopT3448] else []) ++
  (if (sync.released ++ em ++ cag ++ atsss.1).isEmpty then [] else [.localReleasePdu (sync.released ++ em ++ cag ++ atsss.1)]) ++
  (if sync.upReleased.isEmpty then [] else [.releaseUserPlane sync.upReleased]) ++
  (if (sync.leftMulticast ++ atsss.2).isEmpty then [] else [.leaveMulticast (sync.leftMulticast ++ atsss.2)]) ++
  (let q := qosFlowsDeleted cfg m
   if q.isEmpty then [] else [.deleteQosFlows q]) ++
  (if deregisteredOverOldNon3gpp cfg then [.considerDeregisteredOverOldNon3gpp] else []) ++
  (if restartServiceRequest cfg then [.restartServiceRequest] else []) ++
  ladnDeletions m.base ++ accessIdResets cfg m.base

/-- The actions of the initial registration (`Reg.Accept.ueActions`) with the update
specific versions of the rules that differ (disaster roaming result, NSSAI inclusion
mode, local release after the SOR container). -/
def baseActions (cfg : UeUpdConfig) (u : UeMm) (m : RegistrationAccept) : List UeAction :=
  let b := cfg.base
  (if completeNeeded b m then [.sendRegistrationComplete (sorAck b m)] else []) ++
  counterActions b u.net ++ timerActions m ++ gutiActions b m ++ areaActions m ++ Reg.Accept.micoActions m ++
  forbiddenActions b u.net m ++ resultActions cfg m ++ nssaiActions b m ++ rejectedActions b m ++
  restrictActions m ++ [.setNssaiInclusionMode (inclusionModeOf b m)] ++ featureActions b m ++
  cagActions b m ++ sorActions b m ++ miscActions b m ++
  (if releasesAfterSor b m then [.releaseN1Locally] else [])

/-- All actions of the UE for the REGISTRATION ACCEPT. -/
def ueActions (cfg : UeUpdConfig) (u : UeMm) (m : UpdAccept) : List UpdUeAction :=
  (baseActions cfg u m.base).map UpdUeAction.base ++ extraActions cfg m

/-- The UE's handling of the REGISTRATION ACCEPT: the new 5GMM context and the
actions. -/
def ueHandle (cfg : UeUpdConfig) (u : UeMm) (m : UpdAccept) : UeMm × List UpdUeAction :=
  (ueState cfg u m, ueActions cfg u m)

/-- What the procedure core needs of the message: the T3502 value in ticks and
whether a REGISTRATION COMPLETE is needed. -/
def view (cfg : UeUpdConfig) (m : UpdAccept) : AcceptView := Reg.Accept.view cfg.base m.base

/-- The `Upd.Hooks.accept` hook, given a decoder for the IEs: build the hooks with
`{ request := .., accept := Upd.Accept.hook cfg decode, reject := .., identity := .. }`.
A message that cannot be decoded leaves the context unchanged. -/
def hook (cfg : UeUpdConfig) (decode : Bytes → Option UpdAccept) :
    UeMm → AcceptView → Bytes → UeMm :=
  fun u _ ies =>
    match decode ies with
    | some m => (ueHandle cfg u m).1
    | none => u

end FiveGLean.TS24501.MM.Upd.Accept
