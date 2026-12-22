/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Features
import FiveGLean.TS29531.Requests

/-!
# Executable checks of the NSSF model

A small NSSF with two tracking areas drives the five selection procedures, then an
AMF updates its availability and a subscriber is notified.
-/

namespace FiveGLean.TS29531.Tests

open FiveGLean.TS29531
open FiveGLean.TS29571.Part2 (ExtSnssai)
open FiveGLean.TS29571.Part2.Sub2Deps (Snssai PlmnId Tai)

def home : PlmnId := { mcc := "208", mnc := "93" }

def visited : PlmnId := { mcc := "001", mnc := "01" }

def tai1 : Tai := { plmnId := home, tac := "000001" }

def tai2 : Tai := { plmnId := home, tac := "000002" }

def embb : Snssai := { sst := 1 }

def urllc : Snssai := { sst := 2 }

def miot : Snssai := { sst := 3 }

def nssf : Nssf :=
  { servingPlmn := home, plmnSupported := [embb, urllc, miot],
    taSupported := [(tai1, [embb, urllc]), (tai2, [miot])],
    instances := [(embb, nsiInfoOf "https://nrf1.example" (some "nsi-1"))],
    configuredAmfSet := some "208-93-01-001" }

def subscribed : List SubscribedSnssai :=
  [subscribedOf embb ["a"] true, subscribedOf urllc ["a"], subscribedOf miot ["b"]]

def ue : UeContext :=
  { homePlmnId := home, servingPlmnId := home, tai := tai1, subscribed,
    requested := [embb, miot, { sst := 9 }], supports := [.targetNssai] }

def registration : Option AuthorizedNetworkSliceInfo :=
  match get nssf (registrationQuery "amf-1" ue) with
  | .ok i => some i
  | _ => none

-- eMBB is allowed; MIoT is rejected in this TA and becomes the Target NSSAI;
-- the unknown S-NSSAI is rejected in the PLMN and asks for the Configured NSSAI
#guard registration.map (fun i => i.allowedNssaiList.flatMap (·.allowedSnssaiList.map
  (·.allowedSnssai))) = some [embb]
#guard registration.map (·.rejectedNssaiInPlmn) = some [{ sst := 9 }]
#guard registration.map (·.rejectedNssaiInTa) = some [miot]
#guard registration.map (·.targetNssai) = some [miot]
#guard registration.map (·.targetAmfSet) = some none
#guard registration.map (·.configuredNssai.length) = some 3

-- without a Target NSSAI the AMF set is returned
#guard (match get nssf (registrationQuery "amf-1" { ue with requested := [urllc] }) with
  | .ok i => i.targetAmfSet == some "208-93-01-001" && i.candidateAmfList.isEmpty &&
      i.configuredNssai.isEmpty
  | _ => false)

-- a UE without NSSRG support gets only the S-NSSAIs compatible with its default
#guard configuredSnssais nssf subscribed (some false) none = [embb, urllc]
#guard configuredSnssais nssf subscribed (some false) (some true) = [embb, urllc, miot]
-- with two default groups an S-NSSAI must share both of them
#guard configuredSnssais nssf [subscribedOf embb ["a", "b"] true, subscribedOf urllc ["a"],
  subscribedOf miot ["a", "b", "c"]] (some false) none = [embb, miot]

-- PDU session: the NRF of the slice instance; none for URLLC
#guard (match get nssf (pduSessionQuery "AMF" "amf-1" ue embb none .nonRoaming false) with
  | .ok i => (i.nsiInformation.map (·.nrfId)) == some "https://nrf1.example"
  | _ => false)
#guard get nssf (pduSessionQuery "AMF" "amf-1" ue urllc none .nonRoaming false) = notSupported

-- PDN connection from a roaming UE, and NSI identifiers for the NWDAF
def roamingNssf : Nssf :=
  { nssf with servingPlmn := visited, plmnSupported := [urllc],
              homeMappings := [(home, mappingOf urllc embb)] }

#guard (match get roamingNssf (pdnQuery "smf-1" home [embb]) with
  | .ok i => i.mappingOfNssai == [mappingOf urllc embb]
  | _ => false)
#guard (match get nssf (otherPurposeQuery "nwdaf-1" [embb]) with
  | .ok i => i.snssaiInfoRspData == [(embb, ["nsi-1"])]
  | _ => false)

/-! ## Availability and notifications -/

def ext (s : Snssai) : ExtSnssai := { snssai := s, extension := {} }

def info : AvailabilityInfo := { data := [{ tai := tai1, supportedSnssaiList := [ext embb] }] }

def av : AvState := { plmnSupported := [embb, urllc] }

#guard (avPut av "amf-1" info).2.status = 200
#guard (avPut av "amf-1" { data := [{ tai := tai1, supportedSnssaiList := [ext miot] }] }).2
  = .problem 403 "SNSSAI_NOT_SUPPORTED"

def stored : AvState := (avPut av "amf-1" info).1

-- removing the only S-NSSAI empties the authorized availability
#guard (avPatch stored "amf-1" [.removeSnssai tai1 (ext embb)]).2 = .noContent
#guard (avDelete stored "amf-1").2 = .noContent
#guard (avDelete av "amf-1").2 = .problem 404 "RESOURCE_NOT_FOUND"

def subData : SubscriptionData :=
  { nfNssaiAvailabilityUri := "https://amf2.example/n", taiList := some [tai1],
    event := .statusChange, amfId := some "amf-2" }

def subscribedState : SubState := (subscribe { av := stored } 100 subData).1

#guard (match (subscribe { av := stored } 100 subData).2 with
  | .created _ d => d.subscriptionId == "0" && d.expiry == some 86500 &&
      d.authorizedNssaiAvailabilityData.length == 1
  | _ => false)

#guard (statusNotifications subscribedState 200 (some "amf-1")).length = 1
#guard statusNotifications subscribedState 200 (some "amf-2") = []
-- expired: nothing is sent
#guard statusNotifications subscribedState 90000 (some "amf-1") = []
#guard (unsubscribe subscribedState 0).2 = .noContent
#guard (unsubscribe subscribedState 7).2 = .problem 404 "SUBSCRIPTION_NOT_FOUND"

end FiveGLean.TS29531.Tests
