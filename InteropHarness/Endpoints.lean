/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Interop.Nas
import FiveGLean.TS24501.MM.Aka
import FiveGLean.TS24501.Security.Smc

/-!
# The NAS machines of the model as the UE and the AMF of a capture

The model UE receives the downlink NAS octets of the capture and the model AMF the uplink ones.
Both apply the acceptance rules of TS 24.501 clause 4.4.4 (`Security.ueReceive`,
`Security.amfReceive`), run 5G AKA (`MM.Aka`) and security mode control (`Security.Smc`) with
the real MILENAGE, key derivations, 128-NIA2 and 128-NEA2, and their messages are compared with
those of the other implementation:

* the model UE must send the same RES* or the same AUTHENTICATION FAILURE cause, and the same
  SECURITY MODE COMPLETE, octet for octet;
* the model AMF must accept the RES* and the SECURITY MODE COMPLETE, and its SECURITY MODE
  COMMAND must carry the same header type, MAC and sequence number.

What cannot be derived from the specification is taken from the capture: the initial NAS
message that the UE puts in the container, the IMEISV, and the plain SECURITY MODE COMMAND that
the AMF chooses.
-/

namespace InteropCheck.Endpoints

open FiveGLean.Core FiveGLean.Crypto FiveGLean.TS24007 FiveGLean.TS24501
open FiveGLean.TS24501.Msg FiveGLean.TS24501.Security FiveGLean.Interop
open FiveGLean.TS24501.MM (UeMm AccessData)
open FiveGLean.TS24501.MM.Aka (Challenge UsimResult Vector)

/-- One NAS message of the capture. `newConnection` marks the initial NAS message of a NAS
signalling connection. -/
structure NasOctets where
  packet : Nat
  dir : Security.Direction
  bytes : List UInt8
  newConnection : Bool

/-! ## Reading the captured messages -/

def plainOf (b : Bytes) : Option (MsgSpec × Body) :=
  match NasPdu.decode b with
  | .ok (.plain spec _ _ body) =>
    if spec.proto == L3Protocol.fiveGMM then some (spec, body) else none
  | _ => none

def shtOf : Nat → Sht
  | 1 => .integrity
  | 2 => .integrityCiphered
  | 3 => .integrityNew
  | 4 => .integrityCipheredNew
  | _ => .plain

def pduOf (b : Bytes) : Option Pdu :=
  match NasPdu.decode b with
  | .ok (.plain ..) => some (.plain b)
  | .ok (.secured sht mac sqn inner) =>
    some (.sealed ⟨shtOf sht.val, macOfBytes mac, ⟨sqn.toNat, sqn.toNat_lt⟩, inner⟩)
  | _ => none

/-- What the acceptance rules of clause 4.4.4 need to know about a plain 5GMM message
(message types of clause 9.7). -/
def classify (b : Bytes) : MsgView :=
  match plainOf b with
  | none => { kind := .other }
  | some (spec, body) =>
    let cause := (Nas.impOctets body 0).bind fun v => v.head?.map (·.toNat)
    match spec.messageType with
    | 0x41 => { kind := .registrationRequest }
    | 0x44 => { kind := .registrationReject, cause }
    | 0x45 => { kind := .deregistrationRequest }
    | 0x46 => { kind := .deregistrationAccept }
    | 0x4C => { kind := .serviceRequest }
    | 0x4D => { kind := .serviceReject, cause }
    | 0x4F => { kind := .controlPlaneServiceRequest }
    | 0x56 => { kind := .authenticationRequest }
    | 0x57 => { kind := .authenticationResponse }
    | 0x58 => { kind := .authenticationReject }
    | 0x59 => { kind := .authenticationFailure }
    | 0x5A => { kind := .authenticationResult }
    | 0x5B => { kind := .identityRequest }
    | 0x5C => { kind := .identityResponse }
    | 0x5D => { kind := .securityModeCommand }
    | 0x5E => { kind := .securityModeComplete }
    | 0x5F => { kind := .securityModeReject }
    | _ => { kind := .other }

def algsOf (octet : UInt8) : Algs :=
  { integrity := ⟨octet.toNat % 8, Nat.mod_lt _ (by decide)⟩
    ciphering := ⟨octet.toNat / 16 % 8, Nat.mod_lt _ (by decide)⟩ }

def ksiOf (half : Fin 16) : Ksi :=
  { tsc := if half.val < 8 then .native else .mapped
    value := ⟨half.val % 8 % 7, Nat.mod_lt _ (by decide)⟩ }

/-- The content of a SECURITY MODE COMMAND (clause 8.2.25). -/
def commandOf (b : Body) : Option Smc.Command :=
  match Nas.impOctets b 0, Nas.impHalf b 1, Nas.impOctets b 3 with
  | some [algs], some ksi, some caps =>
    some
      { ksi := ksiOf ksi
        algs := algsOf algs
        replayedCaps := caps
        rinmr := ((getT4 0x36 b.ies).bind (·.head?)).any (fun v => v &&& 0x02 != 0)
        imeisvRequested := getT1 0xE b.ies == some 1 }
  | _, _, _ => none

def tlve (iei : UInt8) (v : Bytes) : Bytes :=
  iei :: UInt8.ofNat (v.length / 256) :: UInt8.ofNat (v.length % 256) :: v

/-- The security mode messages as octets. The encoding of the command is the captured plain
message: the content of the command is the choice of the AMF. -/
def codec (captured : Option (Smc.Command × Bytes)) : Smc.Codec where
  enc
    | .command c => match captured with
      | some (c', b) => if c = c' then b else []
      | none => []
    | .complete container imeisv =>
      [0x7E, 0x00, 0x5E] ++ (imeisv.map (tlve 0x77)).getD [] ++
        (container.map (tlve 0x71)).getD []
    | .reject cause => [0x7E, 0x00, 0x5F, UInt8.ofNat cause]
  dec b :=
    match plainOf b with
    | none => none
    | some (spec, body) =>
      match spec.messageType with
      | 0x5D => (commandOf body).map .command
      | 0x5E => some (.complete (getT6 0x71 body.ies) (getT6 0x77 body.ies))
      | 0x5F => (Nas.impOctets body 0).bind fun v => v.head?.map fun c => .reject c.toNat
      | _ => none

def checkParams : CheckParams := { bearer := Nas.bearer3gpp }

def smcConfig (captured : Option (Smc.Command × Bytes)) : Smc.Config :=
  { A := nasAlgorithms, codec := codec captured, bearer := Nas.bearer3gpp, t3560 := 6
    localKamf := [], amfCheck := checkParams, ueCheck := checkParams }

/-! ## The model UE and the model AMF -/

/-- A sequence number as a number. -/
def sqnValue (sqn : List UInt8) : Nat := sqn.foldl (fun n b => 256 * n + b.toNat) 0

/-- The USIM and the ME of the subscriber: MILENAGE and the key derivations of TS 33.501 with
the ABBA of this release. A sequence number is in range when it exceeds SQN_MS, if the capture
fixes one (the simplest of the schemes of TS 33.102 annex C). -/
def usim (sub : Subscriber) : MM.Aka.Usim := fun rand autn _ =>
  let a := Aka.compute sub rand autn MM.Aka.abbaThisRelease
  if !a.macOk then .macFailure
  else match sub.sqnMs.filter (sqnValue a.sqn ≤ sqnValue ·) with
    | some sqnMs => .synchFailure (autsOf sub rand sqnMs)
    | none => if !a.separationBit then .non5g else .ok a.resStar a.kamf

def akaConfig (sub : Subscriber) : MM.Aka.UeConfig :=
  { usim := usim sub, timers := fun _ => 10, access := .threeGpp, emergency := false
    trigger := .registration
    mobility := .sinceConnected (Kdf.utf8 sub.servingNetwork)
    t3245Configured := false, singleRegistration := true, t3247 := 100 }

/-- A UE that has never been registered. -/
def ueMm0 : UeMm :=
  let access : AccessData :=
    { state := .deregistered .normalService, updateStatus := .notUpdated, guti := none
      taiList := [], lastVisitedTai := none, store := Store.empty }
  { tg := access, ntg := access, net := .plmn, ePlmns := [], eSnpns := []
    usimValid3gpp := true, usimValidNon3gpp := true, usimValidNonEps := true
    entryValid3gpp := true, entryValidNon3gpp := true, counters := {}, counterMax := 3
    registrationAttempts := 0, serviceRequestAttempts := 0, suci := none
    forbiddenOnboarding := [], servingNet := [] }

def noTimers {τ : Type} : TCtx τ := { timers := Timers.empty, now := 0 }

structure Ue where
  aka : UeMm × MM.Aka.UeAka := (ueMm0, ⟨none, 0, []⟩)
  rx : RxSide := ⟨Store.empty, false⟩
  /-- The UE security capability of the last REGISTRATION REQUEST. -/
  caps : Bytes := []

structure Amf where
  aka : MM.Aka.AmfAka := ⟨Store.empty, none, none⟩
  rx : RxSide := ⟨Store.empty, false⟩
  smc : Option Smc.AmfState := none

structure St where
  ue : Ue := {}
  amf : Amf := {}
  checks : Array Check := #[]

def St.check (s : St) (rule : String) (packet : Nat) (ok : Bool) (detail : String := "") : St :=
  { s with checks := s.checks.push ⟨rule, packet, ok, if ok then "" else detail⟩ }

/-- The next message of the capture in direction `dir`. -/
def nextIn (dir : Security.Direction) (l : List NasOctets) : Option NasOctets :=
  l.find? (·.dir == dir)

/-- The plain message of a processed PDU must be one that the codec reads: a receiver that
"processes" octets that are not a message has accepted garbage. -/
def processed (s : St) (rule : String) (packet : Nat) : Verdict → St × Option (MsgSpec × Body)
  | .process m _ =>
    let r := plainOf m
    (s.check rule packet r.isSome s!"processes octets that are no 5GMM message: {toHex m}", r)
  | .newContext _ => (s.check rule packet false "unexpected new security context", none)
  | .discard => (s.check rule packet false "discards a message of the other implementation", none)

/-! ### Downlink: the model UE -/

/-- AUTHENTICATION REQUEST: run 5G AKA and compare the answer. -/
def ueAuthenticate (sub : Subscriber) (s : St) (packet : Nat) (body : Body)
    (answer : Option NasOctets) : St :=
  match Nas.impHalf body 0, Nas.impOctets body 2, getT3 0x21 body.ies, getT4 0x20 body.ies with
  | some ksi, some abba, some rand, some autn =>
    let c : Challenge := ⟨ksiOf ksi, abba, rand, autn⟩
    let r := MM.Aka.ueHandle (akaConfig sub) noTimers s.ue.aka (.input (.inl (.request c)))
    let store := (r.1.1.tg).store
    let s := { s with ue := { s.ue with aka := r.1, rx := { s.ue.rx with store } } }
    let sent := (answer.bind fun a => plainOf a.bytes).bind fun (spec, b) =>
      match spec.messageType with
      | 0x57 => (getT4 0x2D b.ies).map MM.Aka.Ul.response
      | 0x59 => (Nas.impOctets b 0).bind fun v => v.head?.map fun c =>
          MM.Aka.Ul.failure c.toNat (getT4 0x30 b.ies)
      | _ => none
    match r.2.2, sent with
    | [.inl m], some m' =>
      s.check "model.ue-aka" ((answer.map (·.packet)).getD packet) (m == m')
        s!"the model UE answers {reprStr m}, the captured UE {reprStr m'}"
    | _, _ => s.check "model.ue-aka" packet false "no answer to compare"
  | _, _, _, _ => s.check "model.ue-aka" packet false "no ngKSI, ABBA, RAND and AUTN"

/-- SECURITY MODE COMMAND with a new context: the model UE must send the captured SECURITY MODE
COMPLETE. -/
def ueSecurityMode (s : St) (packet : Nat) (sealed : Sealed) (answer : Option NasOctets) : St :=
  let sent := answer.bind fun a => pduOf a.bytes
  -- the initial message and the IMEISV that the captured UE puts in its answer
  let inContainer : Option Smc.SmcMsg := match sent with
    | some (.sealed m) =>
      match s.amf.smc with
      | some amf =>
        match amf.pending with
        | some p =>
          match Security.check nasAlgorithms p.ctx Nas.bearer3gpp .uplink false .higher m with
          | .ok plain _ _ => (codec none).dec plain
          | .fail => none
        | none => none
      | none => none
    | _ => none
  let (container, imeisv) := match inContainer with
    | some (.complete c i) => (c, i)
    | _ => (none, none)
  let u : Smc.UeState :=
    { store := s.ue.rx.store, established := s.ue.rx.established, caps := s.ue.caps
      nullAllowed := false, initialMsg := container.map (·, true), imeisv := imeisv.getD []
      accepted := none }
  let captured := (plainOf sealed.body).bind fun (_, b) => (commandOf b).map (·, sealed.body)
  let r := (Smc.ue (smcConfig captured) u).step u (.inl (.sealed sealed))
  let s := { s with ue := { s.ue with rx := ⟨r.1.store, r.1.established⟩ } }
  match r.2, sent with
  | .inl m :: _, some m' =>
    let s := s.check "model.ue-smc" packet r.1.accepted.isSome "the model UE rejects the command"
    s.check "model.ue-smc" ((answer.map (·.packet)).getD packet) (m == m')
      s!"the model UE sends {reprStr m}, the captured UE {reprStr m'}"
  | _, _ => s.check "model.ue-smc" packet false "no SECURITY MODE COMPLETE to compare"

def onDownlink (sub : Subscriber) (s : St) (m : NasOctets) (rest : List NasOctets) : St :=
  match pduOf m.bytes with
  | none => s.check "model.ue-accepts" m.packet false "not a NAS PDU"
  | some (.sealed sealed) =>
    -- the AMF protects its answers: the secure exchange is established on its side
    let s := { s with amf := { s.amf with rx := { s.amf.rx with established := true } } }
    if sealed.sht = .integrityNew then
      ueSecurityMode s m.packet sealed (nextIn .uplink rest)
    else
      let (v, rx) := ueReceive nasAlgorithms classify checkParams s.ue.rx (.sealed sealed)
      (processed { s with ue := { s.ue with rx } } "model.ue-accepts" m.packet v).1
  | some (.plain b) =>
    let (v, rx) := ueReceive nasAlgorithms classify checkParams s.ue.rx (.plain b)
    let (s, p) := processed { s with ue := { s.ue with rx } } "model.ue-accepts" m.packet v
    match p with
    | some (spec, body) =>
      if spec.messageType == 0x56 then ueAuthenticate sub s m.packet body (nextIn .uplink rest)
      else s
    | none => s

/-! ### Uplink: the model AMF -/

/-- The AMF's side of the SECURITY MODE COMMAND that follows: start the procedure with the
captured command and compare what the model AMF sends. -/
def amfStartSecurityMode (s : St) (rest : List NasOctets) : St :=
  let next := nextIn .downlink rest
  match next, next.bind fun m => pduOf m.bytes with
  | some m, some (.sealed sealed) =>
    if sealed.sht != .integrityNew then s
    else
      match (plainOf sealed.body).bind fun (_, b) => (commandOf b).map (·, sealed.body) with
      | none => s.check "model.amf-smc" m.packet false "unreadable SECURITY MODE COMMAND"
      | some (c, plain) =>
        let cfg := smcConfig (some (c, plain))
        let st0 : Smc.AmfState := ⟨s.amf.aka.store, false, none, none, false⟩
        let r := Smc.amfHandle cfg noTimers st0 (.input (.inr (.start c)))
        let s := { s with amf := { s.amf with smc := some r.1 } }
        match r.2.2 with
        | [.inl (.sealed out)] =>
          s.check "model.amf-smc" m.packet (out == sealed)
            s!"the model AMF sends {reprStr out}, the captured AMF {reprStr sealed}"
        | _ => s.check "model.amf-smc" m.packet false "the model AMF sends no command"
  | _, _ => s

/-- AUTHENTICATION RESPONSE and FAILURE: the model AMF holds the vector of the UDM and the
challenge that was sent. -/
def amfAuthenticate (sub : Subscriber) (s : St) (packet : Nat) (msg : MM.Aka.Ul)
    (challenge : Option Challenge) (rest : List NasOctets) : St :=
  match challenge with
  | none => s.check "model.amf-aka" packet false "no challenge before the answer"
  | some c =>
    let a := Aka.compute sub c.rand c.autn c.abba
    let v : Vector := ⟨c.rand, c.autn, a.resStar, a.kamf⟩
    let st0 : MM.Aka.AmfAka := ⟨Store.empty, none, none⟩
    let r0 := MM.Aka.amfHandle 6 noTimers st0 (.input (.inr (.start c.ksi v)))
    let s := s.check "model.amf-aka" packet (r0.2.2 == [.inl (.request c)])
      "the challenge of the capture is not the one of the model AMF"
    let r := MM.Aka.amfHandle 6 noTimers r0.1 (.input (.inl msg))
    let s := { s with amf := { s.amf with aka := r.1 } }
    match msg with
    | .response _ =>
      let s := s.check "model.amf-aka" packet (r.2.2 == [.inr (.success c.ksi), .inr .initiateSecurityModeControl])
        "the model AMF does not accept the RES*"
      amfStartSecurityMode s rest
    | .failure cause auts =>
      s.check "model.amf-aka" packet (r.2.2 == [.inr (.failed cause auts)])
        "the model AMF does not report the failure"

/-- The last challenge among the messages `seen`, the latest first. -/
def lastChallenge (seen : List NasOctets) : Option Challenge :=
  seen.findSome? fun m =>
    match plainOf m.bytes with
    | some (spec, b) =>
      if spec.messageType != 0x56 then none
      else match Nas.impHalf b 0, Nas.impOctets b 2, getT3 0x21 b.ies, getT4 0x20 b.ies with
        | some ksi, some abba, some rand, some autn => some ⟨ksiOf ksi, abba, rand, autn⟩
        | _, _, _, _ => none
    | none => none

def onUplink (sub : Subscriber) (s : St) (m : NasOctets) (seen rest : List NasOctets) : St :=
  match pduOf m.bytes with
  | none => s.check "model.amf-accepts" m.packet false "not a NAS PDU"
  | some pdu =>
    let isComplete : Bool := match pdu with
      | .sealed sealed => decide (sealed.sht = .integrityCipheredNew)
      | .plain _ => false
    if isComplete then
      match s.amf.smc with
      | none => s.check "model.amf-smc" m.packet false "SECURITY MODE COMPLETE without a command"
      | some st =>
        let r := Smc.amfHandle (smcConfig none) noTimers st (.input (.inl pdu))
        let s := { s with amf := { s.amf with smc := some r.1, rx := ⟨r.1.store, r.1.established⟩ } }
        s.check "model.amf-smc" m.packet
          (r.2.2.any fun | .inr (.completed _) => true | _ => false)
          "the model AMF does not complete the procedure"
    else
      let (v, rx) := amfReceive nasAlgorithms classify checkParams s.amf.rx pdu
      let (s, p) := processed { s with amf := { s.amf with rx } } "model.amf-accepts" m.packet v
      match p with
      | some (spec, body) =>
        match spec.messageType with
        | 0x41 =>
          -- ngKSI 7 says that the UE holds no security context: the model UE starts afresh
          let s := if (Nas.impHalf body 1).map (·.val % 8) == some 7 then
              { s with ue := {} }
            else s
          match getT4 0x2E body.ies with
          | some caps => { s with ue := { s.ue with caps } }
          | none => s
        | 0x57 =>
          match getT4 0x2D body.ies with
          | some res => amfAuthenticate sub s m.packet (.response res) (lastChallenge seen) rest
          | none => s.check "model.amf-aka" m.packet false "no RES*"
        | 0x59 =>
          match (Nas.impOctets body 0).bind fun v => v.head? with
          | some c =>
            amfAuthenticate sub s m.packet (.failure c.toNat (getT4 0x30 body.ies))
              (lastChallenge seen) rest
          | none => s.check "model.amf-aka" m.packet false "no cause"
        | _ => s
      | none => s

/-- Replay `msgs` with `sub` as the subscriber data of the network and `ueSub` as that of the
USIM. -/
def run (sub ueSub : Subscriber) (msgs : List NasOctets) : Array Check :=
  go {} [] msgs
where
  go (s : St) (seen : List NasOctets) : List NasOctets → Array Check
    | [] => s.checks
    | m :: rest =>
      -- a new NAS signalling connection starts without secure exchange
      let s := if m.newConnection then
          { s with ue := { s.ue with rx := { s.ue.rx with established := false } }
                   amf := { s.amf with rx := { s.amf.rx with established := false } } }
        else s
      let s := match m.dir with
        | .uplink => onUplink sub s m seen rest
        | .downlink => onDownlink ueSub s m rest
      go s (m :: seen) rest

end InteropCheck.Endpoints
