/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29509.SorUpu

/-!
# Executable checks of the AUSF model

A toy UDM and EAP format drive complete 5G AKA and EAP-AKA' runs, including the
error paths and the removal operations.
-/

namespace FiveGLean.TS29509.Tests

open FiveGLean.TS29509 FiveGLean.TS33501 FiveGLean.Crypto.Kdf FiveGLean.Crypto

def env : Env :=
  { apiRoot := "https://ausf.example", keys := ⟨fun c i _ _ => (c, i), fun c i => c ++ i⟩,
    eapChallenge := fun av => av.rand, eapRes := some, eapSuccess := [3], eapFailure := [4],
    eapNotification := [12], msk := fun c i => c ++ i }

def snn : String := "5G:mnc001.mcc001.3gppnetwork.org"

def info : AuthenticationInfo := { supiOrSuci := "suci-0-001-01-0-0-0-1", servingNetworkName := snn }

def autn : Octets := [0, 0, 0, 0, 0, 0, 0x80, 0, 1, 2, 3, 4, 5, 6, 7, 8]

def he : HeAv := udmHeAv [1, 2] autn [3, 4] [5] [6] (utf8 snn)

def udmAka : Except UdmError UdmData := .ok { supi := [1], vector := .aka he }

def start := authenticate env info true udmAka {}

#guard match start.2 with
  | .ok 201 (some l) b => l == "https://ausf.example/nausf-auth/v1/ue-authentications/0" &&
      b.link.href == l ++ "/5g-aka-confirmation"
  | _ => false

-- the right RES* succeeds and returns K_SEAF and the SUPI
#guard match (confirm false [] 0 (some he.xresStar) start.1).2.1 with
  | .ok 200 _ b => b.authResult == .success && b.kseaf == some (kseaf he.kausf (utf8 snn)) &&
      b.supi == some [1]
  | _ => false

-- a null RES* fails, without keys
#guard match (confirm false [] 0 none start.1).2.1 with
  | .ok 200 _ b => b.authResult == .failure && b.kseaf == none
  | _ => false

-- an unknown context, then removal of the result after success
#guard (confirm false [] 7 none start.1).2.1.status == 404
#guard (deleteAkaResult 0 start.1).2.1.status == 404
#guard (deleteAkaResult 0 (confirm false [] 0 (some he.xresStar) start.1).1).2.2 ==
  [.deleteAuthResult [1]]
#guard (deregister [1] start.1).2.status == 204
#guard (deregister [2] start.1).2.status == 404

-- UDM failures map to their statuses
#guard (authenticate env info true (.error .servingNetworkNotAuthorized) {}).2.status == 403
#guard (authenticate env info true (.error .unsupportedScheme) {}).2.status == 501

def av : AvPrime := { rand := [1], autn := autn, xres := [9], ck' := [5], ik' := [6] }

def eapStart (notify : Bool) :=
  authenticate env info true (.ok { supi := [1], vector := .eap av, notify }) {}

def result (notify : Bool) (reqs : List EapRequest) : Option AuthResult :=
  let step (acc : Ausf × Option AuthResult) (r : EapRequest) :=
    match eapSession env [] 0 r acc.1 with
    | (s', .ok _ _ b, _) => (s', b.authResult)
    | (s', _, _) => (s', none)
  (reqs.foldl step ((eapStart notify).1, none)).2

#guard result false [{ payload := some [9] }] == some .success
#guard result false [{ payload := some [8] }] == some .failure
#guard result true [{ payload := some [9] }] == some .ongoing
#guard result true [{ payload := some [9] }, { payload := some [2], isNotificationResponse := true }]
  == some .success
-- a notification response cannot replace the RES
#guard result true [{ payload := some [2], isNotificationResponse := true }] == some .failure
#guard result false [{ payload := some [2], isNotificationResponse := true }] == some .failure

#guard resStarOk "0123456789abcdef0123456789ABCDEF"
#guard !resStarOk "xyz"

/-! ## SoR and UPU protection -/

def home : HomeState := HomeState.onNewKausf [] [1] he.kausf

def sorEnv : SorEnv := ⟨fun _ => [0x04], fun _ => [1, 2, 3]⟩

def sorInfo : SorInfo := { ackInd := true }

def sorTwice := (ueSor sorEnv [1] sorInfo (ueSor sorEnv [1] sorInfo home).1).2

#guard match sorTwice with
  | .ok 200 _ b => b.counterSor == [0, 2] && b.sorXmacIue.isSome && b.sorMacIausf.length == 16
  | _ => false
#guard (ueSor sorEnv [2] sorInfo home).2.status == 404

-- the counter is about to wrap around
#guard (ueSor sorEnv [1] sorInfo (home.set [1] { kausf := he.kausf, sor := ⟨none⟩ })).2.status == 503

#guard match (ueUpu (fun _ _ => [7]) [1] { upuDataList := [{}], upuAckInd := false } home).2 with
  | .ok 200 _ b => b.counterUpu == [0, 1] && b.upuXmacIue == none
  | _ => false

end FiveGLean.TS29509.Tests
