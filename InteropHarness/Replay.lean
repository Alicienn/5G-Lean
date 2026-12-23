/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Ngap
import InteropHarness.Machines
import InteropHarness.Endpoints
import InteropHarness.Lifecycle
import InteropHarness.PduSessions
import InteropHarness.Network
import InteropHarness.Handover
import InteropHarness.Paging
import FiveGLean.Interop.Nas
import FiveGLean.Interop.N3
import FiveGLean.Interop.N4
import FiveGLean.Interop.Sbi

/-!
# Replaying one capture across all its interfaces

`Replay.step` takes the messages of a capture in order. Each one is decoded by the model of
its protocol and encoded again, and the values that two interfaces must agree on are compared:
the 5G AKA values between the SBI and NAS, the keys given to the radio node, the tunnel
endpoints between NGAP, PFCP and GTP-U, the UE address between NAS, PFCP and the user packets,
and the containers that the AMF and SMF hand to each other.

Every expected value comes from the specification or from another node of the capture.
-/

namespace InteropCheck

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Crypto FiveGLean.Interop
open FiveGLean.TS24501 FiveGLean.TS24501.Msg FiveGLean.TS24501.Security

/-- What has been seen so far. -/
structure Replay where
  nas : Nas.State
  /-- The NAS messages of the NGAP PDUs, for the model UE and AMF. -/
  nasOctets : Array Endpoints.NasOctets := #[]
  checks : Array Check := #[]
  /-- The NGAP messages, for the PDU session machine. -/
  ngapSeen : Array (Nat × Ngap) := #[]
  /-- Number of entries of `nas.opened` already handled. -/
  opened : Nat := 0
  /-- The 5G AKA values of the challenge that the UDM issued. -/
  sbiAka : Option Aka := none
  /-- The uplink NAS COUNT from which KgNB is derived: that of the message that initiated the
  connection, or of the last SECURITY MODE COMPLETE (TS 33.501 6.8.1.2.2). -/
  freshness : Option NasCount := none
  /-- The AUTS of the last AUTHENTICATION FAILURE. -/
  auts : Option (List UInt8) := none
  /-- The UE security capability of the last REGISTRATION REQUEST. -/
  capability : Option (List UInt8) := none
  /-- The 5G-S-TMSI part of the 5G-GUTI that the network assigned. -/
  sTmsi : Option (List UInt8) := none
  /-- UE addresses: assigned in NAS, and in the PFCP rules. -/
  nasUeIps : List (List UInt8) := []
  n4UeIps : List (List UInt8) := []
  /-- Tunnel endpoints allocated by the UPF (PFCP) and given to the RAN (NGAP). -/
  upfTeids : List (Nat × List UInt8) := []
  ranUlTeids : List (Nat × List UInt8) := []
  /-- Tunnel endpoints allocated by the RAN (NGAP) and given to the UPF (PFCP). -/
  ranDlTeids : List (Nat × List UInt8) := []
  upfDlTeids : List (Nat × List UInt8) := []
  qfis : List Nat := []
  /-- The NAS and NGAP containers that the SMF gave to the AMF, and back. -/
  sbiN1 : List (List UInt8) := []
  sbiN2 : List (List UInt8) := []
  ngapTransfersUp : List (List UInt8) := []
  nasPayloadsUp : List (List UInt8) := []
  /-- The NG-RAN node machines, one per UE. -/
  ran : Ran := []
  /-- The handover across the NG-RAN nodes. -/
  handover : Handover.State := {}
  /-- The paging of the UE. -/
  paging : Paging.State := {}

def Replay.check (r : Replay) (rule : String) (packet : Nat) (ok : Bool) (detail : String := "") :
    Replay :=
  { r with checks := r.checks.push ⟨rule, packet, ok, if ok then "" else detail⟩ }

def Replay.add (r : Replay) (cs : List Check) : Replay :=
  { r with checks := r.checks ++ cs.toArray }

/-! ## NAS facts -/

def onNasMessage (r : Replay) (packet : Nat) (msg : NasPdu) : Replay :=
  match msg with
  | .plain spec _ _ b =>
    let t := spec.messageType
    if spec.proto == FiveGLean.TS24007.L3Protocol.fiveGMM then
      if t == 0x41 then
        match getT4 0x2E b.ies with
        | some c => { r with capability := some c }
        | none => r
      else if t == 0x5E then { r with freshness := r.nas.ulCount }
      else if t == 0x42 || t == 0x54 then
        -- REGISTRATION ACCEPT and CONFIGURATION UPDATE COMMAND may assign a 5G-GUTI
        -- 5G-GUTI: identity type, PLMN (3), region, set and pointer (2), 5G-TMSI (4)
        match getT6 0x77 b.ies with
        | some g => { r with sTmsi := some (g.drop 5) }
        | none => r
      else if t == 0x4C then
        let r := r.add (Paging.serviceRequest r.paging packet (Nas.impHalf b 1))
        -- 5G-S-TMSI: identity type, set and pointer (2), 5G-TMSI (4)
        match Nas.impOctets b 2, r.sTmsi with
        | some v, some s => r.check "nas.s-tmsi" packet (v.drop 1 == s) (toHex v)
        | _, _ => r
      else if t == 0x56 then
        match getT3 0x21 b.ies, getT4 0x20 b.ies, r.sbiAka with
        | some rand, some autn, some a =>
          r.check "nas.same-challenge" packet (rand == a.rand && autn == a.autn)
            "not the challenge of the UDM"
        | _, _, _ => r
      else if t == 0x59 then { r with auts := getT4 0x30 b.ies }
      else r
    else
      if t == 0xC2 then
        -- PDU address: PDU session type, address
        match getT4 0x29 b.ies with
        | some (kind :: a) =>
          if kind == 1 then
            let r := { r with nasUeIps := a :: r.nasUeIps }
            r.check "ue-ip.nas-pfcp" packet (r.n4UeIps.contains a) (toHex a)
          else r
        | _ => r
      else r
  | _ => r

/-- Handle the NAS messages that the NAS replay opened since the last call. -/
def Replay.takeNas (r : Replay) : Replay :=
  let fresh := r.nas.opened.toList.drop r.opened
  let r := { r with opened := r.nas.opened.size }
  fresh.foldl (fun r (packet, _, msg) => onNasMessage r packet msg) r

/-! ## NGAP -/

def bitsToOctets : Nat → List Bool → List UInt8
  | 0, _ => []
  | fuel + 1, bs =>
    if bs.isEmpty then []
    else (bs.take 8).foldl (fun a b => a * 2 + (if b then 1 else 0)) (0 : UInt8)
      :: bitsToOctets fuel (bs.drop 8)

def bitsOf : Val → List Bool
  | .bits bs => bs
  | _ => []

/-- `(TEID, address)` of a UPTransportLayerInformation holding a gTPTunnel. -/
def tunnelOf : Val → Option (Nat × List UInt8)
  | .choice 0 t =>
    match field t 0, field t 1 >>= octetsOf with
    | some addr, some teid =>
      some (teid.foldl (fun a x => a * 256 + x.toNat) 0, bitsToOctets 16 (bitsOf addr))
    | _, _ => none
  | _ => none

/-- The 5G-S-TMSI of a FiveG-S-TMSI value, as in the NAS identity. -/
def sTmsiOf (v : Val) : Option (List UInt8) :=
  match field v 0, field v 1, field v 2 >>= octetsOf with
  | some set, some ptr, some tmsi => some (bitsToOctets 2 (bitsOf set ++ bitsOf ptr) ++ tmsi)
  | _, _, _ => none

/-- UE security capabilities: NGAP lists the algorithms 1 to 3 in bits 1 to 3, NAS the
algorithms 0 to 7 from the most significant bit (TS 38.413 9.3.1.86, TS 24.501 9.11.3.54). -/
def capabilityAgrees (ngap : Val) (nas : List UInt8) : Bool :=
  let agrees (ngapField : Nat) (octet : UInt8) :=
    (bitsOf ((field ngap ngapField).getD .null)).take 3 ==
      [octet.toNat.testBit 6, octet.toNat.testBit 5, octet.toNat.testBit 4]
  match nas with
  | ea :: ia :: rest =>
    agrees 0 ea && agrees 1 ia &&
      (match rest with
       | eea :: eia :: _ => agrees 2 eea && agrees 3 eia
       | _ => true)
  | _ => false

def onSetupItem (r : Replay) (packet : Nat) (transfer : List UInt8) (request : Bool) : Replay :=
  if request then
    let (v, cs) := decodeTransfer packet "PDUSessionResourceSetupRequestTransfer" transfer
    let r := r.add cs
    let r := if r.sbiN2.isEmpty then r
      else r.check "sbi.n2-delivered" packet (r.sbiN2.contains transfer)
        "not the NGAP container of the SMF"
    match v with
    | none => r
    | some v =>
      let (ies, cs) := decodeIes packet "PDUSessionResourceSetupRequestTransfer" v
      let r := r.add cs
      let ie (id : Nat) := (ies.find? (·.id == id)).map (·.val)
      let r := { r with
        qfis := ((ie 136).map items |>.getD []).filterMap (fun q => field q 0 >>= natOf) ++ r.qfis }
      match ie 139 >>= tunnelOf with
      | some t =>
        let r := { r with ranUlTeids := t :: r.ranUlTeids }
        r.check "n3.upf-teid" packet (r.upfTeids.contains t)
          s!"TEID {t.1} is not one that the UPF allocated"
      | none => r.check "n3.upf-teid" packet false "no UL tunnel"
  else
    let (v, cs) := decodeTransfer packet "PDUSessionResourceSetupResponseTransfer" transfer
    let r := r.add cs
    let r := { r with ngapTransfersUp := transfer :: r.ngapTransfersUp }
    match v.bind (field · 0) >>= (field · 0) >>= tunnelOf with
    | some t => { r with ranDlTeids := t :: r.ranDlTeids }
    | none => r.check "n3.gnb-teid" packet false "no DL tunnel"

/-- The lists of PDU sessions whose transfers, component 1 of each item, go from the SMF to the
NG-RAN node: IE id and type of the transfer. -/
def transfersDown : List (Nat × String) :=
  [(59, "HandoverCommandTransfer"), (77, "PathSwitchRequestAcknowledgeTransfer"),
   (79, "PDUSessionResourceReleaseCommandTransfer")]

/-- The same from the NG-RAN node to the SMF. -/
def transfersUp : List (Nat × String) :=
  [(61, "HandoverRequiredTransfer"), (53, "HandoverRequestAcknowledgeTransfer"),
   (76, "PathSwitchRequestTransfer"), (70, "PDUSessionResourceReleaseResponseTransfer")]

/-- A transfer of one of these lists: decoded and encoded again, compared with what the SMF gave
or kept to compare with what it receives. -/
def onTransfer (r : Replay) (packet : Nat) (down : Bool) (name : String) (transfer : List UInt8) :
    Replay :=
  let (v, cs) := decodeTransfer packet name transfer
  let r := r.add cs
  if down then
    if r.sbiN2.isEmpty then r
    else r.check "sbi.n2-delivered" packet (r.sbiN2.contains transfer)
      "not the NGAP container of the SMF"
  else
    let r := { r with ngapTransfersUp := transfer :: r.ngapTransfersUp }
    -- these two name the downlink tunnel of the node that takes the UE
    if name != "HandoverRequestAcknowledgeTransfer" && name != "PathSwitchRequestTransfer" then r
    else match v.bind (field · 0) >>= tunnelOf with
      | some t => { r with ranDlTeids := t :: r.ranDlTeids }
      | none => r.check "n3.gnb-teid" packet false "no DL tunnel"

def onNgap (r : Replay) (packet : Nat) (m : Ngap) : Replay :=
  let ie (id : Nat) := (m.msg.ies.find? (·.id == id)).map (·.val)
  -- NAS first: the messages of this PDU
  let dir := if m.name == "InitialUEMessage" || m.name == "UplinkNASTransport" then
      FiveGLean.TS24501.Security.Direction.uplink else .downlink
  let listItems (ids : List Nat) : List Val :=
    ids.flatMap fun id => ((ie id).map items).getD []
  let nasPdus := ((ie 38).bind octetsOf).toList ++
    (listItems [74, 71, 64]).filterMap (fun item => field item 1 >>= octetsOf)
  let r := { r with nasOctets := r.nasOctets ++ (nasPdus.map fun pdu =>
    ({ packet, dir, bytes := pdu, newConnection := m.name == "InitialUEMessage" } : Endpoints.NasOctets)).toArray }
  let before := r.nas.ulCount
  let r := nasPdus.foldl (fun r pdu => ({ r with nas := Nas.step r.nas packet dir pdu }).takeNas) r
  -- a SERVICE REQUEST or mobility REGISTRATION REQUEST protected with the current context
  let r := if m.name == "InitialUEMessage" && r.nas.ulCount != before then
      { r with freshness := r.nas.ulCount }
    else r
  -- the key given to the radio node
  let r := match ie 94, r.nas.aka, r.freshness with
    | some key, some aka, some count =>
      r.check "ngap.kgnb" packet
        (bitsToOctets 32 (bitsOf key) == Kdf.kgnb aka.kamf (UInt32.ofNat count.toNat) .threeGpp)
        "not KgNB of TS 33.501 A.9"
    | some _, _, _ => r.check "ngap.kgnb" packet false "no key to derive from"
    | none, _, _ => r
  let r := match ie 119, r.capability with
    | some c, some nas =>
      r.check "ngap.security-capability" packet (capabilityAgrees c nas) (toHex nas)
    | _, _ => r
  let paging := match ie 115 with
    | some (.choice 0 v) => some v
    | _ => none
  let r := match paging.orElse (fun _ => ie 26), r.sTmsi with
    | some v, some s =>
      r.check "ngap.s-tmsi" packet (sTmsiOf v == some s) "not the 5G-S-TMSI of the 5G-GUTI"
    | _, _ => r
  -- the PDU session resources
  let transferAt (i : Nat) (item : Val) := field item i >>= octetsOf
  let request := (listItems [74, 71]).filterMap (transferAt 3)
  let response := if m.name == "InitialContextSetupRequest" ||
      m.name == "PDUSessionResourceSetupRequest" then []
    else (listItems [75, 72]).filterMap (transferAt 1)
  -- the setup list of a handover: identifier, S-NSSAI, transfer
  let request := request ++ (listItems [73]).filterMap (transferAt 2)
  let r := request.foldl (fun r t => onSetupItem r packet t true) r
  let r := response.foldl (fun r t => onSetupItem r packet t false) r
  let others (down : Bool) (table : List (Nat × String)) (r : Replay) : Replay :=
    table.foldl (fun r (id, name) =>
      ((listItems [id]).filterMap (transferAt 1)).foldl (fun r t =>
        onTransfer r packet down name t) r) r
  others false transfersUp (others true transfersDown r)

/-! ## PFCP and GTP-U -/

def onN4 (r : Replay) (packet : Nat) (m : N4.Message) : Replay :=
  -- the UPF tunnels: allocated by the SMF, in the PDI of the request (50, 52), or by the UPF,
  -- in the Created PDR of the response (TS 29.244 clause 5.5)
  let r := if m.msgType == 50 || m.msgType == 52 then
    { r with upfTeids := (m.under 2 21).filterMap N4.fTeidOf ++ r.upfTeids } else r
  if m.msgType == 50 then
    { r with n4UeIps := (m.under 2 93).filterMap N4.ueIpOf ++ r.n4UeIps }
  else if m.msgType == 51 then
    { r with upfTeids := (m.under 8 21).filterMap N4.fTeidOf ++ r.upfTeids }
  else if m.msgType == 52 then
    ((m.under 11 84).filterMap N4.outerHeaderOf).foldl (fun r t =>
      let r := { r with upfDlTeids := t :: r.upfDlTeids }
      r.check "n3.gnb-teid" packet (r.ranDlTeids.contains t)
        s!"TEID {t.1} is not one that the RAN allocated") r
  else r

def onGtpu (r : Replay) (packet : Nat) (uplink : Bool) (p : N3.Packet) : Replay :=
  if p.msgType != 255 then r
  else
    let tunnels := if uplink then r.upfTeids else r.upfDlTeids
    let r := r.check "n3.teid" packet (tunnels.any (·.1 == p.teid)) s!"TEID {p.teid}"
    let r := match p.container with
      | some (kind, qfi) =>
        r.check "n3.qfi" packet (kind == (if uplink then 1 else 0) && r.qfis.contains qfi)
          s!"PDU type {kind}, QFI {qfi}"
      | none => r.check "n3.qfi" packet false "no PDU Session Container"
    match N3.ipv4Addresses p.payload with
    | some (src, dst) =>
      let ue := if uplink then src else dst
      r.check "ue-ip.user-packet" packet (r.nasUeIps.contains ue) (toHex ue)
    | none => r

/-! ## SBI -/

def onSbi (r : Replay) (packet : Nat) (src : String) (m : Sbi.Message) : Replay :=
  match m.json with
  | none => r
  | some j =>
    let s := r.nas.sub
    let r := match (Sbi.get j ["cause"]).bind fun v => (v.getStr?).toOption with
      | some cause =>
        let (paging, cs) := Paging.notPaged r.paging packet cause
        { r with paging := paging }.add cs
      | none => r
    let r := match Sbi.getHex j ["authenticationVector", "rand"],
        Sbi.getHex j ["authenticationVector", "autn"] with
      | some rand, some autn =>
        let a := Aka.compute s rand autn [0, 0]
        let r := { r with sbiAka := some a }
        let r := r.check "sbi.aka.autn-mac" packet a.macOk "MAC-A"
        let r := r.check "sbi.aka.xres-star" packet
          (Sbi.getHex j ["authenticationVector", "xresStar"] == some a.resStar) "XRES*"
        r.check "sbi.aka.kausf" packet
          (Sbi.getHex j ["authenticationVector", "kausf"] == some a.kausf) "KAUSF"
      | _, _ => r
    let r := match Sbi.getHex j ["5gAuthData", "hxresStar"], r.sbiAka with
      | some h, some a =>
        r.check "sbi.aka.hxres-star" packet (h == a.hresStar) (toHex h)
      | _, _ => r
    let r := match Sbi.getHex j ["resStar"], r.sbiAka with
      | some v, some a => r.check "sbi.aka.res-star" packet (v == a.resStar) (toHex v)
      | _, _ => r
    let r := match Sbi.getHex j ["kseaf"], r.sbiAka with
      | some v, some a => r.check "sbi.aka.kseaf" packet (v == a.kseaf) (toHex v)
      | _, _ => r
    let r := match Sbi.getHex j ["resynchronizationInfo", "auts"], r.auts with
      | some v, some a => r.check "sbi.aka.auts" packet (v == a) (toHex v)
      | _, _ => r
    let r := match Sbi.getHex j ["encPermanentKey"], Sbi.getHex j ["encOpcKey"] with
      | some k, some opc =>
        r.check "sbi.subscription" packet (k == s.k && opc == Milenage.opc s.k s.op) "K or OPc"
      | _, _ => r
    let n1 := m.part "application/vnd.3gpp.5gnas"
    let n2 := m.part "application/vnd.3gpp.ngap"
    -- the SMF hands containers to the AMF in requests and in responses
    if src == "smf" then
      { r with sbiN1 := n1.toList ++ r.sbiN1, sbiN2 := n2.toList ++ r.sbiN2 }
    else if (m.path.splitOn "sm-contexts").length > 1 then
      let r := match n2 with
        | some t => r.check "sbi.n2-forwarded" packet (r.ngapTransfersUp.contains t)
            "not the NGAP container of the RAN"
        | none => r
      match n1 with
      | some t => r.check "sbi.n1-forwarded" packet (r.nasPayloadsUp.contains t)
          "not the 5GSM message of the UE"
      | none => r
    else r

/-! ## The capture -/

/-- The 5GSM messages carried by the NAS transport messages of the last NGAP PDU: what the UE
sent must be what the AMF forwards to the SMF, and what the SMF gave must reach the UE. -/
def Replay.payloads (r : Replay) (packet : Nat) (from_ : Nat) : Replay :=
  (r.nas.opened.toList.drop from_).foldl (fun r (_, bytes, msg) =>
    match msg with
    | .plain spec _ _ _ =>
      if spec.proto == FiveGLean.TS24007.L3Protocol.fiveGMM then r
      else if spec.messageType == 0xC1 || spec.messageType == 0xC4 || spec.messageType == 0xC9 ||
          spec.messageType == 0xD1 || spec.messageType == 0xD4 then
        { r with nasPayloadsUp := bytes :: r.nasPayloadsUp }
      else if r.sbiN1.isEmpty then r
      else r.check "sbi.n1-delivered" packet (r.sbiN1.contains bytes)
        "not the NAS container of the SMF"
    | _ => r) r

/-- One line of a fixture: packet number, protocol, source, destination and content. -/
def Replay.line (r : Replay) (line : String) : Replay :=
  match line.splitOn "\t" with
  | [p, proto, src, dst, data] =>
    let packet := p.toNat!
    if proto == "ngap" then
      let (m, cs) := decodeNgap packet (hex data)
      let r := r.add cs
      match m with
      | some m =>
        let before := r.nas.opened.size
        -- the NG-RAN node of the association
        let node := if src == "amf" then dst else src
        let (ran, cs) := ranStep r.ran node packet m
        let r := { r with ngapSeen := r.ngapSeen.push (packet, m) }
        let r := ({ onNgap r packet m with ran := ran }.payloads packet before).add cs
        let kgnb := match r.nas.aka, r.freshness with
          | some aka, some count =>
            some (Kdf.kgnb aka.kamf (UInt32.ofNat count.toNat) .threeGpp)
          | _, _ => none
        let (handover, cs) :=
          Handover.step r.handover node packet m.name m.msg (r.nas.aka.map (·.kamf)) kgnb
        let r := { r with handover := handover }.add cs
        let (paging, cs) := Paging.ngap r.paging node packet m.name
          fun id => (m.msg.ies.find? (·.id == id)).map (·.val)
        { r with paging := paging }.add cs
      | none => r
    else if proto == "pfcp" then
      let (m, cs) := N4.decode packet (hex data)
      let r := r.add cs
      match m with
      | some m => onN4 r packet m
      | none => r
    else if proto == "gtpu" then
      let (m, cs) := N3.decode packet (hex data)
      let r := r.add cs
      match m with
      | some m => onGtpu r packet (dst == "upf" && src != "upf") m
      | none => r
    else if proto == "sbi" then
      match Sbi.parse data with
      | some m => onSbi r packet src m
      | none => r.check "sbi.parse" packet false "not JSON"
    else r.check "fixture" packet false s!"unknown protocol {proto}"
  | _ => r

/-- Replay a fixture for the subscriber `sub` of the network, whose UE holds the USIM data
`ueSub`; the checks of the NAS replay and of the model UE and AMF come with the others. -/
def replay (sub ueSub : Subscriber) (text : String) : Array Check :=
  let r := (text.splitOn "\n").foldl Replay.line { nas := { sub, ueSub := some ueSub } }
  r.nas.checks ++ r.checks ++ (Handover.finish r.handover).toArray ++ (Paging.finish r.paging).toArray ++ Endpoints.run sub ueSub r.nasOctets.toList ++
    Sessions.checksOf r.nas.opened.toList ++
    Lifecycle.checksOf r.nas.opened.toList r.nasOctets.toList ++
    PduSessions.checksOf r.ngapSeen.toList ++
    Network.checksOf r.nas.opened.toList

end InteropCheck
