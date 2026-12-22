/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Correlation
import FiveGLean.TS29573.Telescopic

/-!
# TS 29.573: executable test vectors
-/

namespace FiveGLean.TS29573

/-! ## Identifiers and collision rule -/

#guard encodeId64 0x0600AD1855BD6007 = "0600AD1855BD6007"
#guard decodeId64 "0600ad1855bd6007" = some 0x0600AD1855BD6007
#guard decodeId64 "600AD1855BD6007" = none

-- The example of clause 5.2.2: SEPP A precedes SEPP B and goes on with its own procedure.
#guard rejectsIncoming "sepp.5gc.mnc345.mcc012.3gppnetwork.org"
  "sepp.5gc.mnc346.mcc012.3gppnetwork.org"
#guard !rejectsIncoming "sepp.5gc.mnc346.mcc012.3gppnetwork.org"
  "sepp.5gc.mnc345.mcc012.3gppnetwork.org"

/-! ## Capability negotiation -/

private def seppA : SeppConfig :=
  { fqdn := "sepp.a.org", plmns := [[⟨"001", "01"⟩]], priority := [.tls, .prins],
    purposeAllowed := fun p => p == .roaming, handshakeId := some 1 }

private def seppB : SeppConfig :=
  { fqdn := "sepp.b.org", plmns := [[⟨"208", "93"⟩]], priority := [.prins, .tls],
    purposeAllowed := fun p => p == .roaming, handshakeId := some 2 }

private def requestToB : SecNegotiateReqData := initiate seppA ⟨"208", "93"⟩ [.tls, .prins] []

#guard requestToB.n32HandshakeId = some "0000000000000001"

#guard match respondNegotiation seppB true false requestToB with
  | .ok r _ => r.selectedSecCapability == .prins && r.n32HandshakeId == some "0000000000000002"
  | .error _ _ => false

#guard match respondNegotiation seppB false false requestToB with
  | .error 400 _ => true
  | _ => false

/-! ## Reformatting and reconstruction -/

private def secret : Policy := fun _ name => name == "supi"

private def exampleLine : RequestLine String where
  method := .post
  authority := "nf.example"
  path := [.literal "nudm-sdm", .variable "supi" "imsi-001010000000001"]

private def example1 : Message String :=
  { start := .request exampleLine
    headers := [("authorization", "Bearer token")]
    body := [(.body, "/supi", "imsi-001010000000001")] }

#guard reconstruct (reformat secret none example1) = some example1
#guard (reformat secret none example1).ciphered.length > 0

/-! ## Correlation of N32-f TLS connections -/

private def roamingContext : TlsContext :=
  { peerFqdns := ["sepp.b.org"], sentId := some "1", receivedId := some "2",
    purposes := [.roaming] }

private def smsContext : TlsContext :=
  { peerFqdns := ["sepp.b.org"], sentId := some "3", receivedId := some "4",
    purposes := [.smsInterconnect] }

#guard correlate [roamingContext, smsContext]
  { certificateFqdns := ["sepp.b.org"], handshakeId := some "3" } = some smsContext
#guard correlate [roamingContext, smsContext]
  { certificateFqdns := ["sepp.c.org"], handshakeId := some "3" } = none

/-! ## Telescopic FQDN -/

private def mappingSepp : MappingService :=
  { seppDomain := "sepp.a.org".toList, plmn := ⟨"001", "01"⟩ }

private def label : List Char → List Char := fun _ => "nrf-208-93".toList

#guard match getMapping label [] ⟨"001", "01"⟩ mappingSepp
    { foreignFqdn := some "nrf.b.org".toList } with
  | .ok (s, m) =>
    m.telescopicLabel == some "nrf-208-93".toList &&
      resolveHost s "nrf-208-93.sepp.a.org".toList == some "nrf.b.org".toList
  | .error _ => false

#guard match getMapping label [] ⟨"208", "93"⟩ mappingSepp
    { foreignFqdn := some "nrf.b.org".toList } with
  | .error 403 => true
  | _ => false

end FiveGLean.TS29573
