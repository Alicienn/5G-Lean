/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Wire
import FiveGLean.Gen.ASN1.TS37355

/-!
# The LPP message model against the generated ASN.1 schema

`Msg.toVal` is written by hand. This library checks it against the schema generated from TS 37.355:
the octets of sample messages equal those computed by pycrate, and decode back. It is built after
the schemas are generated (CI job "ASN.1 schemas and differential tests").
-/

open FiveGLean FiveGLean.ASN1 FiveGLean.TS37355

private def lppMessage : Ty :=
  .ref (Gen.ASN1.TS37355.env.names.idxOf "LPP-Message")

private def request : Msg :=
  { transaction := some ⟨.locationServer, 1⟩, sequenceNumber := some 5,
    ack := some ⟨true, none⟩,
    body := some ⟨.requestCapabilities,
      .seq [some (.choice 0 (.choice 0 (.seq [none, none, none, none, none] [])))] []⟩ }

private def acknowledgement : Msg := { ack := some ⟨false, some 5⟩ }

private def abort : Msg :=
  { transaction := some ⟨.targetDevice, 255⟩, endTransaction := true,
    body := some ⟨.abort, .seq [some (.choice 0 (.choice 0 (.seq [none] [])))] []⟩ }

private def encodes (m : Msg) (hex : List UInt8) : Bool :=
  PER.uperEncode Gen.ASN1.TS37355.env lppMessage m.toVal == some hex &&
    ((PER.uperDecode Gen.ASN1.TS37355.env lppMessage hex).bind Msg.ofVal).map
      (fun d => (d.transaction, d.sequenceNumber, d.ack, d.endTransaction)) ==
      some (m.transaction, m.sequenceNumber, m.ack, m.endTransaction)

#guard encodes request [0xf0, 0x02, 0x05, 0x40, 0x00]
#guard encodes acknowledgement [0x24, 0x0a]
#guard encodes abort [0x93, 0xff, 0x30, 0x00]
