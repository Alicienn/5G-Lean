/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Access
import FiveGLean.TS24502.N3anSpecial
import FiveGLean.TS24502.Selection

/-!
# TS 24.502 executable checks
-/

namespace FiveGLean.TS24502.Tests

open FiveGLean.TS24502

/- A 5G_QOS_INFO payload: PDU session 5, QFIs 1 and 9, DSCP 46, default child SA. -/
#guard (QosInfo.mk 5 [1, 9] (some 46) true none).encode = [6, 5, 2, 1, 9, 3, 46]
#guard QosInfo.decode [6, 5, 2, 1, 9, 3, 46] = some ⟨5, [1, 9], some 46, true, none⟩

/- EAP-Request/5G-Start: code 1, length 14, type 254, Vendor-Id 10415, Vendor-Type 3. -/
#guard Eap5g.encode ⟨7, .start⟩ = [1, 7, 0, 14, 254, 0, 0x28, 0xAF, 0, 0, 0, 3, 1, 0]
#guard Eap5g.decode (Eap5g.encode ⟨9, .responseNas [⟨4, [3]⟩] [0x7e, 0, 0x41] []⟩) =
  some ⟨9, .responseNas [⟨4, [3]⟩] [0x7e, 0, 0x41] []⟩

/- GRE with QFI 9 and RQI, and the NAS message envelope. -/
#guard (GrePacket.mk 9 true [0x45]).encode = [0x20, 0, 0, 0, 9, 0, 0, 0x80, 0x45]
#guard envelope [1, 2, 3] = [0, 3, 1, 2, 3]

/- Notify payload round trip and the status type of NAS_TCP_PORT. -/
#guard (nasTcpPortNotify 20000).encode = [0, 0, 0xD8, 0xD2, 0x4E, 0x20]
#guard Notify.decode (nasTcpPortNotify 20000).encode = some (nasTcpPortNotify 20000)

/- A GRE packet without the key bit is rejected; envelope deframing keeps the rest. -/
#guard GrePacket.decode [0, 0, 0, 0, 9, 0, 0, 0, 0x45] = none
#guard deframe [0, 3, 1, 2, 3, 9] = some ([1, 2, 3], [9])

/- A spare establishment cause is read as mo-Data. -/
#guard EstablishmentCause.decode [0x07] = some .moData

private def home : FiveGLean.TS23003.PlmnId :=
  ⟨⟨2, 0, 8⟩, .two 0 1⟩

private def ue : N3an.Ue :=
  { hplmn := home, config := none, requested := [], localIsV4 := true, registeredVplmn := none,
    forbidden := [], inCountry := fun _ => true }

/- An unprovisioned UE at home uses the Operator Identifier FQDN of its HPLMN and takes the
address of its own IP version. -/
#guard N3an.select .n3iwfOnly .home ue
    (fun _ => .records [.v4 ⟨#[192, 0, 2, 1], rfl⟩]) none false (fun l => l.head?) =
  .connect .n3iwf (.v4 ⟨#[192, 0, 2, 1], rfl⟩) (some home)
/- No DNS answer terminates the selection. -/
#guard N3an.select .n3iwfOnly .home ue (fun _ => .noResponse) none false (fun l => l.head?) =
  .terminate

end FiveGLean.TS24502.Tests
