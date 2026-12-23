/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Ngap
import FiveGLean.Gen.ASN1.TS36413
import FiveGLean.Interop.Aka
import FiveGLean.Interop.N3
import FiveGLean.Interop.N4
import FiveGLean.Crypto.KdfEps
import FiveGLean.Crypto.Nea2
import FiveGLean.TS29272.AvpTable
import FiveGLean.TS29274.Receive
import FiveGLean.TS29274.Msg.GenOther
import FiveGLean.TS24301.Codec.Message

/-!
# The captures of the EPS lab: S1AP, NAS security, S6a and the user plane

One UE is followed through a capture of an EPC and an eNB with its UE:

* S1AP (TS 36.413): every PDU and IE is decoded and written back to the same octets, and every
  message follows the object set of its ASN.1 (`s1ap.*`).
* S6a (TS 29.272): the AVPs have the code and M flag of table 7.3.1/1, and the authentication
  vector of the HSS is the one that MILENAGE and the K_ASME derivation of TS 33.401 A.2 give
  (`s6a.*`).
* EPS AKA and NAS security (TS 33.401, TS 24.301 clauses 4.4 and 9): the challenge and the
  response of the UE agree with the vector; every protected NAS message has a right MAC and the
  next NAS COUNT of its direction, and deciphers to a NAS message (`eps.*`).
* The keys and capabilities that the MME gives the eNB are those of the UE (`eps.kenb`,
  `eps.capability`).
* GTPv2-C (TS 29.274): every message is decoded and written back to the same octets, has the IEs
  of its table and only those, answers a request with its sequence number and goes to the TEID
  that its receiver allocated (`gtpv2.*`).
* PFCP and GTP-U are decoded and written back, and the tunnels and the UE address are the same
  in GTPv2-C, S1AP, PFCP and the user plane (`eps.tunnel`, `eps.ue-ip`).

Every plain NAS message, those of the ESM message containers included, is decoded with the
tables of TS 24.301 and written back to the same octets (`eps.nas-*`). The bearer identity, the
APN, the UE address and the GUTI that they carry are those of GTPv2-C and S1AP (`eps.apn`,
`eps.bearer-id`, `eps.ue-ip`, `eps.guti`).
-/

namespace InteropCheck.Eps

open FiveGLean.ASN1 FiveGLean.Interop FiveGLean.Crypto FiveGLean.Crypto.Kdf
open FiveGLean.TS24007 (RawIE IEShape ImpValue)
open FiveGLean.TS24301

def s1Ap : Ap :=
  { env := FiveGLean.Gen.ASN1.TS36413.env, openRows := FiveGLean.Gen.ASN1.TS36413.openRows
    ieRows := FiveGLean.Gen.ASN1.TS36413.ieRows, tag := "s1ap", pdu := "S1AP-PDU" }

/-- An authentication vector of the HSS. -/
structure Vector where
  rand : List UInt8
  xres : List UInt8
  autn : List UInt8
  kasme : List UInt8

/-- A tunnel endpoint: TEID and IPv4 address. -/
abbrev Tunnel := Nat × List UInt8

structure State where
  sub : Subscriber
  ueSub : Subscriber
  /-- The serving network identity of the last Authentication-Information-Request. -/
  plmn : List UInt8 := []
  vector : Option Vector := none
  /-- The NAS keys (integrity, ciphering), from the SECURITY MODE COMMAND on. -/
  keys : Option (List UInt8 × List UInt8) := none
  /-- The highest NAS COUNT of each direction. -/
  ulCount : Option Nat := none
  dlCount : Option Nat := none
  /-- The uplink NAS COUNT from which K_eNB is derived: that of the last SECURITY MODE COMPLETE
  or of the SERVICE REQUEST that started the connection (TS 33.401 clause 7.2.6.2). -/
  freshness : Option Nat := none
  /-- The UE network capability of the ATTACH REQUEST: EEA and EIA octets. -/
  capability : Option (List UInt8) := none
  /-- The last F-TEID of each interface type of TS 29.274 table 8.22-1. -/
  fteids : List (Nat × Tunnel) := []
  /-- The downlink S1-U tunnels of the eNB, as S1AP gives them, the last first. -/
  enbTunnels : List Tunnel := []
  /-- The IPv4 address of the UE, from the PDN Address Allocation. -/
  ueIp : Option (List UInt8) := none
  /-- The GTPv2-C requests without an answer: sender, receiver, message type and sequence. -/
  requests : List (String × String × Nat × Nat) := []
  /-- The APN and the EPS bearer identity of the Create Session Request. -/
  apn : Option (List UInt8) := none
  /-- The APN that the UE asked for, from its ESM INFORMATION RESPONSE. -/
  ueApn : Option (List UInt8) := none
  bearer : Option Nat := none
  /-- The MME code and M-TMSI of the GUTI of the ATTACH ACCEPT. -/
  sTmsi : Option (List UInt8 × List UInt8) := none
  checks : Array Check := #[]

def State.check (s : State) (rule : String) (packet : Nat) (ok : Bool) (detail : String := "") :
    State :=
  { s with checks := s.checks.push ⟨rule, packet, ok, if ok then "" else detail⟩ }

/-! ## NAS -/

def nasCountValue (sqn : Nat) (last : Option Nat) : Nat :=
  match last with
  | none => sqn
  | some c => if c % 256 < sqn then c / 256 * 256 + sqn else (c / 256 + 1) * 256 + sqn

/-- The value of a mandatory information element of format V, LV or LV-E. -/
def mandatory (m : Codec.Message) (name : String) : Option (List UInt8) :=
  (m.spec.imperative.zip m.body.imp).findSome? fun (ie, v) =>
    match ie.name == name, v with
    | true, .octets b => some b
    | _, _ => none

/-- The value of an optional TLV information element. -/
def optional (m : Codec.Message) (iei : UInt8) : Option (List UInt8) :=
  m.body.ies.findSome? fun
    | .t4 i v => if i == iei then some v else none
    | _ => none

/-- Whether the description of the message has this optional IE. -/
def described (shapes : List IEShape) : RawIE → Bool
  | .t1 i _ => shapes.contains (.tv1 i)
  | .t2 i => shapes.contains (.t2 i)
  | .t3 i v => shapes.contains (.tv3 i v.length)
  | .t4 i _ => shapes.contains (.tlv i)
  | .t6 i _ => shapes.contains (.tlve i)
  | .oneOctet _ => false

/-- What a plain message says, against the other interfaces. -/
def content (s : State) (packet : Nat) (m : Codec.Message) : State :=
  match m.spec.name with
  | "ATTACH REQUEST" =>
    { s with capability := (mandatory m "UE network capability").map (·.take 2) }
  | "AUTHENTICATION REQUEST" =>
    match s.vector with
    | some v => s.check "eps.challenge" packet
        (mandatory m "Authentication parameter RAND (EPS challenge)" == some v.rand &&
          mandatory m "Authentication parameter AUTN (EPS challenge)" == some v.autn)
        "not the vector of the HSS"
    | none => s.check "eps.challenge" packet false "no vector"
  | "AUTHENTICATION RESPONSE" =>
    match s.vector with
    | some v => s.check "eps.res" packet
        (mandatory m "Authentication response parameter" == some v.xres) "RES is not XRES"
    | none => s.check "eps.res" packet false "no vector"
  | "AUTHENTICATION FAILURE" =>
    -- EMM cause #20 only if the USIM's MAC check fails
    match s.vector, mandatory m "EMM cause" with
    | some v, some [cause] =>
      let macOk := (Aka.compute s.ueSub v.rand v.autn [0, 0]).macOk
      s.check "eps.failure-cause" packet (cause == 20 && !macOk) s!"cause {cause.toNat}"
    | _, _ => s.check "eps.failure-cause" packet false "no vector or no cause"
  | "ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST" =>
    let s := s.check "eps.apn" packet
      (s.apn.isSome && mandatory m "Access point name" == s.apn) "another APN than on S11"
    let s := match m.header with
      | .esm bearer _ => s.check "eps.bearer-id" packet (s.bearer == some bearer.val)
          s!"EPS bearer identity {bearer.val}"
      | .emm => s
    match mandatory m "PDN address" with
    | some (kind :: a) => s.check "eps.ue-ip" packet (kind == 1 && s.ueIp == some a) (toHex a)
    | _ => s.check "eps.ue-ip" packet false "no PDN address"
  | "ESM INFORMATION RESPONSE" => { s with ueApn := optional m 0x28 }
  | "ATTACH ACCEPT" =>
    -- GUTI (clause 9.9.3.12): type of identity 6, PLMN, MME group, MME code, M-TMSI
    match optional m 0x50 with
    | some (kind :: g) => if kind.toNat % 8 == 6 && g.length == 10 then
        { s with sTmsi := some ((g.drop 5).take 1, g.drop 6) }
      else s.check "eps.guti" packet false "not a GUTI"
    | _ => s
  | _ => s

/-- A plain NAS message, after security, with the message of its ESM message container. -/
def plain (s : State) (packet : Nat) (uplink : Bool) : Nat → List UInt8 → State
  | 0, _ => s
  | depth + 1, octets =>
    match Codec.decodePlain uplink octets with
    | .error e => s.check "eps.nas-decode" packet false s!"{repr e}"
    | .ok m =>
      let s := s.check "eps.nas-decode" packet true
      let s := s.check "eps.nas-reencode" packet (m.encode == octets) m.spec.name
      let unknown := m.body.ies.filter fun ie => !described m.spec.knownShapes ie
      let s := s.check "eps.nas-ie-known" packet unknown.isEmpty
        s!"{m.spec.name}: IEI {unknown.map (·.firstOctet.toNat)}"
      let s := content s packet m
      match mandatory m "ESM message container" with
      | some inner => plain s packet uplink depth inner
      | none => s

/-- SECURITY MODE COMMAND: the selected algorithms give the keys (TS 33.401 A.7). -/
def securityMode (s : State) (m : List UInt8) : State :=
  match m, s.vector with
  | 0x07 :: 0x5D :: algs :: _, some v =>
    let eea := UInt8.ofNat (algs.toNat / 16 % 8)
    let eia := UInt8.ofNat (algs.toNat % 8)
    { s with keys := some (KdfEps.epsAlgKey v.kasme .nasInt eia 128,
                           KdfEps.epsAlgKey v.kasme .nasEnc eea 128)
             ulCount := none, dlCount := none }
  | _, _ => s

/-- A security protected NAS message: MAC, NAS COUNT and, once deciphered, the plain message. -/
def secured (s : State) (packet : Nat) (uplink : Bool) (p : Codec.Protected) : State :=
  let sht := p.headerType.val
  -- a SECURITY MODE COMMAND with a new context is read before its MAC is checked
  let s := if sht == 3 then securityMode s p.nas else s
  match s.keys with
  | some (kInt, kEnc) =>
    let last := if uplink then s.ulCount else s.dlCount
    let count := nasCountValue p.sqn.toNat last
    let s := s.check "eps.mac" packet
      (Nea2.nia2 kInt (UInt32.ofNat count) 0 (!uplink) (p.sqn :: p.nas) == p.mac) s!"COUNT {count}"
    -- the sender increments its NAS COUNT for every message (TS 24.301 clause 4.4.3.1)
    let s := s.check "eps.count" packet (count == (last.map (· + 1)).getD 0)
      s!"COUNT {count} after {last}"
    let s := if uplink then { s with ulCount := some count } else { s with dlCount := some count }
    let clear := if sht == 2 || sht == 4 then
        Nea2.nea2 kEnc (UInt32.ofNat count) 0 (!uplink) (8 * p.nas.length) p.nas
      else p.nas
    let s := if uplink && clear.take 2 == [0x07, 0x5E] then { s with freshness := some count }
      else s
    plain s packet uplink 2 clear
  | none =>
    -- before security mode control the message is in clear (clause 4.4.4)
    if sht == 1 then plain s packet uplink 2 p.nas
    else s.check "eps.mac" packet false "no security context"

/-- A NAS message as S1AP carries it (TS 24.301 clause 9.1). -/
def nas (s : State) (packet : Nat) (uplink : Bool) (m : List UInt8) : State :=
  match Codec.decodePdu uplink m with
  | .error e => s.check "eps.nas-decode" packet false s!"{repr e}"
  | .ok (.plain _) => plain s packet uplink 2 m
  | .ok (.secured p) => secured s packet uplink p
  | .ok (.serviceRequest r) =>
    -- key set and 5 bits of the sequence number, short MAC (clause 9.9.3.28)
    match s.keys with
    | some (kInt, _) =>
      let sqn := r.ksiSqn.toNat % 32
      let last := s.ulCount.getD 0
      let count := if last % 32 < sqn then last / 32 * 32 + sqn else (last / 32 + 1) * 32 + sqn
      let mac := Nea2.nia2 kInt (UInt32.ofNat count) 0 false [r.first, r.ksiSqn]
      let s := s.check "eps.short-mac" packet (mac.drop 2 == [r.mac0, r.mac1]) "NIA2 short MAC"
      let s := s.check "eps.count" packet (count == (s.ulCount.map (· + 1)).getD 0)
        s!"COUNT {count} after {s.ulCount}"
      { s with ulCount := some count, freshness := some count }
    | none => s.check "eps.short-mac" packet false "no key"

/-! ## S1AP -/

def bitsValue : Val → Option (List Bool)
  | .bits bs => some bs
  | _ => none

/-- The items of a list IE of single containers, decoded as `item`. -/
def listOf (item : String) (v : Val) : List Val × List Bool :=
  let decoded := (items v).map fun c =>
    match (field c 2 >>= octetsOf), s1Ap.typeIndex item with
    | some os, some t =>
      match s1Ap.decodeAt t os with
      | some w => (some w, s1Ap.reencodes t w os)
      | none => (none, false)
    | _, _ => (none, false)
  (decoded.filterMap (·.1), decoded.map (·.2))

def beNat (bs : List UInt8) : Nat := bs.foldl (fun n b => 256 * n + b.toNat) 0

def bitsToOctets (bs : List Bool) : List UInt8 :=
  (List.range (bs.length / 8)).map fun i =>
    UInt8.ofNat (((bs.drop (8 * i)).take 8).foldl (fun n b => 2 * n + b.toNat) 0)

def s1ap (s : State) (packet : Nat) (uplink : Bool) (os : List UInt8) : State :=
  match s1Ap.decodePdu packet os with
  | .error c => { s with checks := s.checks.push c }
  | .ok p =>
    let s := { s with checks := s.checks ++ p.checks.toArray }
    let errors := s1Ap.ieErrors p.name (p.ies.map fun ie => (ie.id, ie.crit))
    let s := s.check "s1ap.ie-structure" packet errors.isEmpty ("; ".intercalate errors)
    let ie (id : Nat) := (p.ies.find? (·.id == id)).map (·.val)
    -- the lists of bearers: the item type of each
    let bearers (id : Nat) (item : String) (s : State) : List Val × State :=
      match ie id with
      | some v =>
        let (vs, same) := listOf item v
        (vs, same.foldl (fun s ok => s.check "s1ap.item-reencode" packet ok item) s)
      | none => ([], s)
    let (setup, s) := bearers 24 "E-RABToBeSetupItemCtxtSUReq" s
    let (done, s) := bearers 51 "E-RABSetupItemCtxtSURes" s
    -- the S1-U tunnels: the SGW one of GTPv2-C, then the one of the eNB
    let tunnel (address teid : Nat) (item : Val) : Option Tunnel :=
      match field item address >>= bitsValue, field item teid >>= octetsOf with
      | some a, some t => some (beNat t, bitsToOctets a)
      | _, _ => none
    let s := (setup.filterMap (tunnel 2 3)).foldl (fun s t =>
      s.check "eps.tunnel" packet (s.fteids.lookup 1 == some t)
        "S1AP gives the eNB another SGW tunnel than S11") s
    let s := setup.foldl (fun s item =>
      s.check "eps.bearer-id" packet ((field item 0 >>= natOf) == s.bearer)
        "E-RAB ID is not the EPS bearer identity") s
    let s := { s with enbTunnels := done.filterMap (tunnel 1 2) ++ s.enbTunnels }
    -- paging (UE paging identity, clause 9.2.3.13) and the initial UE message name the UE
    let tmsiOf (v : Val) : Option (List UInt8 × List UInt8) :=
      match field v 0 >>= octetsOf, field v 1 >>= octetsOf with
      | some code, some tmsi => some (code, tmsi)
      | _, _ => none
    let named := match ie 43 with
      | some (.choice 0 v) => tmsiOf v
      | _ => (ie 96).bind tmsiOf
    let s := match named with
      | some t => s.check "eps.guti" packet (s.sTmsi == some t) "not the S-TMSI of the GUTI"
      | none => s
    -- NAS, as an IE of the message or of a bearer
    let pdus := ((ie 26).bind octetsOf).toList ++ setup.filterMap (field · 4 >>= octetsOf)
    let s := pdus.foldl (fun s m => nas s packet uplink m) s
    -- the key and the capabilities of the UE context (clause 9.2.1.41 and 9.2.1.40)
    let s := match ie 73, s.vector, s.freshness with
      | some (.bits key), some v, some count =>
        s.check "eps.kenb" packet
          (bitsToOctets key == KdfEps.keNB v.kasme (UInt32.ofNat count)) s!"COUNT {count}"
      | some _, _, _ => s.check "eps.kenb" packet false "no key to derive from"
      | none, _, _ => s
    match ie 107, s.capability with
    | some c, some (eea :: eia :: _) =>
      -- the first bit of each string is algorithm 1: the NAS octets start with algorithm 0
      let want (o : UInt8) := (List.range 7).map fun i => o.toNat / 2 ^ (6 - i) % 2 == 1
      let got (i : Nat) := (field c i >>= bitsValue).map (·.take 7)
      s.check "eps.capability" packet (got 0 == some (want eea) && got 1 == some (want eia))
        "not the UE network capability"
    | _, _ => s
/-! ## S6a -/

/-- An AVP: code, flags, vendor and data. -/
structure Avp where
  code : Nat
  flags : Nat
  vendor : Nat
  data : List UInt8

def avps : Nat → List UInt8 → Option (List Avp)
  | 0, rest => if rest.isEmpty then some [] else none
  | fuel + 1, bs =>
    if bs.isEmpty then some []
    else
      let code := beNat (bs.take 4)
      let flags := beNat ((bs.drop 4).take 1)
      let len := beNat ((bs.drop 5).take 3)
      let head := if flags ≥ 128 then 12 else 8
      if len < head || bs.length < len then none
      else
        let vendor := if flags ≥ 128 then beNat ((bs.drop 8).take 4) else 0
        let a : Avp := { code, flags, vendor, data := (bs.take len).drop head }
        (avps fuel (bs.drop ((len + 3) / 4 * 4))).map (a :: ·)

def vendor3gpp : Nat := 10415

/-- The AVPs of 3GPP in a list, with those inside the grouped ones of table 7.3.1/1. -/
def known : Nat → List Avp → List Avp
  | 0, l => l
  | fuel + 1, l => l.flatMap fun a =>
    let grouped := a.vendor == vendor3gpp &&
      FiveGLean.TS29272.avpTable.any fun r => r.code == a.code && r.type == "Grouped"
    a :: (if grouped then known fuel ((avps 64 a.data).getD []) else [])

def diameter (s : State) (packet : Nat) (os : List UInt8) : State :=
  let command := beNat ((os.drop 5).take 3)
  let application := beNat ((os.drop 8).take 4)
  -- S6a
  if application != 16777251 then s
  else
    match avps 64 (os.drop 20) with
    | none => s.check "s6a.decode" packet false "AVP lengths"
    | some top =>
      let all := known 4 top
      let s := s.check "s6a.decode" packet (beNat ((os.drop 1).take 3) == os.length)
        "message length"
      let s := all.foldl (fun s a =>
        if a.vendor != vendor3gpp || a.code < 1400 then s
        else match FiveGLean.TS29272.avpTable.find? (·.code == a.code) with
          | some r => s.check "s6a.avp-flags" packet ((a.flags / 64 % 2 == 1) == r.mandatory) r.name
          | none => s.check "s6a.avp-flags" packet false s!"AVP {a.code} is not in the table") s
      let avp (code : Nat) := (all.find? fun a => a.code == code && a.vendor == vendor3gpp).map
        (·.data)
      let request := (os.drop 4).headD 0 ≥ 128
      -- Authentication-Information (318): the serving network, then the vector
      if command != 318 then s
      else if request then { s with plmn := (avp 1407).getD [] }
      else match avp 1447, avp 1448, avp 1449, avp 1450 with
        | some rand, some xres, some autn, some kasme =>
          let opc := Milenage.opc s.sub.k s.sub.op
          let a := Aka.compute s.sub rand autn [0, 0]
          let s := s.check "s6a.autn" packet (a.macOk && a.separationBit) "MAC-A or AMF"
          let s := s.check "s6a.xres" packet (xres == Milenage.f2 s.sub.k opc rand) "XRES"
          let s := s.check "s6a.kasme" packet
            (kasme == KdfEps.kasmeAka (Milenage.f3 s.sub.k opc rand)
              (Milenage.f4 s.sub.k opc rand) s.plmn (autn.take 6)) "K_ASME of TS 33.401 A.2"
          { s with vector := some ⟨rand, xres, autn, kasme⟩ }
        | _, _, _, _ => s

/-! ## GTPv2-C -/

open FiveGLean.TS29274 in
/-- The table of a message type and the tables of its grouped IEs. -/
def gtpTable : Nat → Option (Table × List GroupRule)
  | 32 => some (Msg.createSessionRequest.table, createSessionRequestGroups)
  | 33 => some (Msg.createSessionResponse.table,
      [⟨93, 0, Msg.bearerContextCreatedWithinCreateSessionResponse.table, fun _ => false⟩])
  | 34 => some (Msg.modifyBearerRequest.table, modifyBearerRequestGroups)
  | 35 => some (Msg.modifyBearerResponse.table,
      [⟨93, 0, Msg.bearerContextModifiedWithinModifyBearerResponse.table, fun _ => false⟩])
  | 36 => some (Msg.deleteSessionRequest.table, [])
  | 37 => some (Msg.deleteSessionResponse.table, [])
  | 170 => some (Msg.releaseAccessBearersRequest.table, [])
  | 171 => some (Msg.releaseAccessBearersResponse.table, [])
  | 176 => some (Msg.downlinkDataNotification.table, [])
  | 177 => some (Msg.downlinkDataNotificationAcknowledge.table, [])
  | _ => none

/-- An F-TEID with an IPv4 address: its interface type and its tunnel (clause 8.22). -/
def fteidOf (content : List UInt8) : Option (Nat × Tunnel) :=
  match content with
  | flags :: rest =>
    if flags.toNat / 128 == 1 && 8 ≤ rest.length then
      some (flags.toNat % 64, (beNat (rest.take 4), (rest.drop 4).take 4))
    else none
  | [] => none

/-- The TEID that `dst` allocated for the control messages of `src`: the interface type of its
F-TEID (table 8.22-1). -/
def controlInterface : String → String → Option Nat
  | "mme", "sgwc" => some 11
  | "sgwc", "mme" => some 10
  | "sgwc", "pgwc" => some 7
  | "pgwc", "sgwc" => some 6
  | _, _ => none

open FiveGLean.TS29274 in
/-- The type and instance of the IEs that the table of the message, or of their group, does not
have. -/
def unknownIes (table : Table) (groups : List GroupRule) (ies : List Ie) : List (Nat × Nat) :=
  let here := ies.filter fun ie => !table.expects ie
  let inside := ies.map fun ie =>
    match groups.find? fun g => ie.type == g.ieType && ie.inst == g.inst with
    | some g => (ie.members.getD []).filter fun i => !g.members.expects i
    | none => []
  (here ++ inside.flatten).map fun ie => (ie.type, ie.inst)

open FiveGLean.TS29274 in
def gtpv2 (s : State) (packet : Nat) (src dst : String) (os : List UInt8) : State :=
  match FiveGLean.TS29274.Message.decode os with
  | .error _ => s.check "gtpv2.decode" packet false "header or IE lengths"
  | .ok (m, rest) =>
    let kind := m.header.msgType
    let s := s.check "gtpv2.decode" packet rest.isEmpty "octets after the message"
    let s := s.check "gtpv2.reencode" packet (m.encode == os) s!"message type {kind}"
    let grouped := m.ies.flatMap fun ie => if ie.type == 93 then (ie.members.getD []) else []
    let s := match (gtpTable kind : Option (Table × List GroupRule)) with
      | some (table, groups) =>
        let error := table.checkDeep {} groups kind m.ies
        let s := s.check "gtpv2.ie-presence" packet error.isNone
          s!"message type {kind}: {error.map fun (c : FiveGLean.TS29274.Cause) => (c.value, c.offending)}"
        -- an IE that the tables do not have is ignored by the receiver: report it
        let unknown := unknownIes table groups m.ies
        s.check "gtpv2.ie-known" packet unknown.isEmpty s!"message type {kind}: {unknown}"
      | none => s.check "gtpv2.ie-presence" packet false s!"no table for message type {kind}"
    -- requests and responses: an even type answers nobody, the response has the next type
    let request := [32, 34, 36, 170, 176].contains kind
    let s := if request then
        { s with requests := (src, dst, kind, m.header.seq) :: s.requests }
      else
        let want := (dst, src, kind - 1, m.header.seq)
        { s.check "gtpv2.sequence" packet (s.requests.contains want)
            s!"no request of type {kind - 1} with sequence {m.header.seq}" with
          requests := s.requests.erase want }
    let s := match m.header.teid with
      | some teid =>
        if teid == 0 && kind == 32 then s
        else
          let want := (controlInterface src dst).bind fun i => s.fteids.lookup i
          s.check "gtpv2.teid" packet (want.map (fun (t : Tunnel) => t.1) == some teid) s!"TEID {teid}"
      | none => s.check "gtpv2.teid" packet false "no TEID field"
    -- the tunnels and the address that the message announces
    let tunnels := (m.ies ++ grouped).filterMap fun ie =>
      if ie.type == 87 then fteidOf ie.content else none
    -- the Modify Bearer Request gives the SGW the tunnel that S1AP gave the MME
    let s := (tunnels.filter (·.1 == 0)).foldl (fun s t =>
      s.check "eps.tunnel" packet (s.enbTunnels.head? == some t.2)
        "S11 gives the SGW another eNB tunnel than S1AP") s
    let paa := m.ies.findSome? fun ie =>
      match ie.type == 79, ie.content with
      -- 0.0.0.0 in a request asks for a dynamic address (clause 8.14)
      | true, t :: a => if t.toNat % 8 == 1 && a.any (· != 0) then some (a.take 4) else none
      | _, _ => none
    let s := match paa, s.ueIp with
      | some a, some b => s.check "eps.ue-ip" packet (a == b) "another address than before"
      | _, _ => s
    let s := if kind == 32 then
        let apn := (m.ies.find? fun ie => ie.type == 71).map (·.content)
        -- the MME asks the gateway for the APN that the UE asked for
        let s := match s.ueApn with
          | some a => s.check "eps.apn" packet (apn == some a) "not the APN of the UE"
          | none => s
        { s with
          apn
          bearer := (grouped.find? fun ie => ie.type == 73).bind fun ie =>
            ie.content.head?.map (·.toNat % 16) }
      else s
    { s with fteids := tunnels ++ s.fteids, ueIp := paa <|> s.ueIp }

/-! ## PFCP and the user plane -/

open FiveGLean.TS29244 in
/-- The Outer Header Creation IEs of the forwarding parameters that send to another node: those
whose Destination Interface is not the control plane function (3), which allocates its own. -/
def farTunnels : NestedIE → List IE
  | .leaf .. => []
  | .group kind _ children =>
    if kind == 4 || kind == 11 then
      let ls := (children.flatMap (N4.leaves [])).map (·.ie)
      if ls.any fun ie => ie.kind == 42 && ie.content.head?.map (·.toNat % 16) == some 3 then []
      else ls.filter (·.kind == 84)
    else farList children
where
  farList : List NestedIE → List IE
    | [] => []
    | c :: cs => farTunnels c ++ farList cs

def pfcp (s : State) (packet : Nat) (os : List UInt8) : State :=
  let (m, cs) := N4.decode packet os
  let s := { s with checks := s.checks ++ cs.toArray }
  match m with
  | some m =>
    let s := (m.under 2 93).filterMap N4.ueIpOf |>.foldl (fun s a =>
      { s.check "eps.ue-ip" packet (s.ueIp.all (· == a)) "PFCP has another UE address" with
        ueIp := s.ueIp <|> some a }) s
    -- every tunnel that a rule sends to was announced on GTPv2-C or S1AP
    let nested := (FiveGLean.TS29244.decodeRawMessage os).bind fun (raw, _) =>
      FiveGLean.TS29244.decodeNestedIEs N4.isGrouped raw.body
    (((nested.getD []).flatMap farTunnels).filterMap N4.outerHeaderOf).foldl (fun s t =>
      s.check "eps.tunnel" packet (s.fteids.any (·.2 == t) || s.enbTunnels.contains t)
        s!"PFCP sends to TEID {t.1}, which no signalling announced") s
  | none => s

/-- The tunnel of a G-PDU from `src` to `dst`: the one that `dst` announced for that
interface. -/
def userTunnel (s : State) : String → String → Option Tunnel
  | "enb", "sgwu" => s.fteids.lookup 1
  | "sgwu", "enb" => s.enbTunnels.head?
  | "sgwu", "pgwu" => s.fteids.lookup 5
  | "pgwu", "sgwu" => s.fteids.lookup 4
  | _, _ => none

def gtpu (s : State) (packet : Nat) (src dst : String) (os : List UInt8) : State :=
  let (p, cs) := N3.decode packet os
  let s := { s with checks := s.checks ++ cs.toArray }
  match p with
  | some p =>
    if p.msgType != 255 then s
    else
      let s := s.check "eps.tunnel" packet ((userTunnel s src dst).map (·.1) == some p.teid)
        s!"G-PDU {src} to {dst} with TEID {p.teid}"
      match N3.ipv4Addresses p.payload with
      | some (from_, to_) =>
        let ue := if src == "enb" || dst == "pgwu" then from_ else to_
        s.check "eps.ue-ip" packet (s.ueIp == some ue) (toHex ue)
      | none => s
  | none => s

/-! ## The capture -/

def line (s : State) (l : String) : State :=
  match l.splitOn "\t" with
  | [p, proto, src, dst, data] =>
    let packet := p.toNat!
    if proto == "s1ap" then s1ap s packet (src == "enb") (hex data)
    else if proto == "diam" then diameter s packet (hex data)
    else if proto == "gtpv2" then gtpv2 s packet src dst (hex data)
    else if proto == "pfcp" then pfcp s packet (hex data)
    else if proto == "gtpu" then gtpu s packet src dst (hex data)
    else s.check "fixture" packet false s!"unknown protocol {proto}"
  | _ => s

/-- Replay a capture of the EPS lab for the subscriber `sub` of the network, whose UE holds
`ueSub`. -/
def replay (sub ueSub : Subscriber) (text : String) : Array Check :=
  ((text.splitOn "\n").foldl line { sub, ueSub }).checks

end InteropCheck.Eps
