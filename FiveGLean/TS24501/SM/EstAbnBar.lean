/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstAbnMax

/-!
# TS 24.501 clause 6.4.1.4.3: bars after #50, #51, #57, #58, #61 and #68

After these causes the UE ignores the Back-off timer value IE but must not send another request
for the same DNN and S-NSSAI, to obtain a PDU session type different from the allowed one (#50 to
#61) or with the same SSC mode or one that was not allowed (#68), until it registers to a new network (with a condition on the
equivalent network list and the Re-attempt indicator for #50 to #61), is switched off, the USIM is
removed, the SNPN subscriber entry is updated, or the SSC mode is changed to an allowed one (#68). Also
the LADN bar of #46.
-/

namespace FiveGLean.TS24501.SM.EstAbn

open FiveGLean.Spec FiveGLean.TS24501.IE.Sm

/-- What a bar protects. -/
inductive BarKind where
  /-- #50, #51, #57, #58, #61: no request for a PDU session type different from the allowed one. -/
  | otherType
  /-- #68: no request with the SSC mode that was rejected, or with one that is not in the Allowed
  SSC mode IE. -/
  | sscMode
  deriving DecidableEq, Repr

/-- A bar on requests. -/
structure Bar where
  kind : BarKind
  net : Net
  /-- The list of equivalent networks at the time of the reject. -/
  eqAtReject : List Net := []
  /-- The Re-attempt indicator allows a re-attempt in an equivalent network (absent, or EPLMNC
  not set). -/
  eplmnAllowed : Bool := true
  dnn : Option Nat := none
  snssai : Option Nat := none
  /-- #68: the SSC mode of the rejected request (`none`: none requested). -/
  rejectedSsc : Option SscMode := none
  /-- #68: the modes of the Allowed SSC mode IE. -/
  allowedSsc : List SscMode := []
  deriving DecidableEq, Repr

/-- The bar created by a reject, for the cause (`none` for the other causes); `eplmnc` is the
EPLMNC bit of the Re-attempt indicator IE if present. The RATC bit is ignored for #50 to #61. -/
def Bar.ofReject (cs : Cause5GSM) (net : Net) (eq : List Net) (eplmnc : Option Bool)
    (dnn snssai : Option Nat)
    (rejected : Option SscMode := none) (allowed : List SscMode := []) : Option Bar :=
  if typeOnlyCauses.contains cs.num then
    some { kind := .otherType, net, eqAtReject := eq, eplmnAllowed := !(eplmnc.getD false), dnn, snssai }
  else if cs.num == 68 then
    some { kind := .sscMode, net, eqAtReject := eq, dnn, snssai,
           rejectedSsc := rejected, allowedSsc := allowed }
  else none

/-- Events that may lift a bar. -/
inductive BarEv where
  | register (n : Net)
  | switchOff
  | usimRemoved
  | snpnEntryUpdated (id sub : Nat)
  /-- The UE changes the SSC mode used for the DNN and S-NSSAI and requests `new` (`none`: no SSC
  mode). -/
  | sscChanged (dnn snssai : Option Nat) (new : Option SscMode)
  deriving DecidableEq, Repr

/-- The same PLMN or SNPN, whatever the selected entry of the "list of subscriber data". -/
def Net.sameNetwork : Net → Net → Bool
  | .plmn a, .plmn b => a == b
  | .snpn a _, .snpn b _ => a == b
  | _, _ => false

/-- Is the bar lifted by the event? -/
@[req "REQ-24501-6.4.1.4.3-081" "REQ-24501-6.4.1.4.3-082" "REQ-24501-6.4.1.4.3-083"
  "REQ-24501-6.4.1.4.3-084" "REQ-24501-6.4.1.4.3-085" "REQ-24501-6.4.1.4.3-086"
  "REQ-24501-6.4.1.4.3-087" "REQ-24501-6.4.1.4.3-088" "REQ-24501-6.4.1.4.3-089"
  "REQ-24501-6.4.1.4.3-099" "REQ-24501-6.4.1.4.3-100" "REQ-24501-6.4.1.4.3-101"
  "REQ-24501-6.4.1.4.3-102" "REQ-24501-6.4.1.4.3-103" "REQ-24501-6.4.1.4.3-104"
  "REQ-24501-6.4.1.4.3-105" "REQ-24501-6.4.1.4.3-106" "REQ-24501-6.4.1.4.3-107"]
def Bar.lifted (b : Bar) : BarEv → Bool
  | .register n =>
    !n.sameNetwork b.net &&
      (!b.eqAtReject.any n.sameNetwork || (b.kind == .otherType && b.eplmnAllowed))
  | .switchOff | .usimRemoved => true
  | .snpnEntryUpdated id sub => b.net == Net.snpn id sub
  | .sscChanged d s new =>
    b.kind == .sscMode && d == b.dnn && s == b.snssai && new.all (b.allowedSsc.contains ·)

/-- The bars remaining after an event. -/
def Bar.step (bars : List Bar) (ev : BarEv) : List Bar := bars.filter (fun b => !b.lifted ev)

/-- A request, as far as the bars are concerned. -/
structure BarReq where
  net : Net
  dnn : Option Nat := none
  snssai : Option Nat := none
  /-- The request is for a PDU session type different from the one the network allowed. -/
  differentType : Bool := false
  /-- The requested SSC mode (`none`: none requested). -/
  ssc : Option SscMode := none

/-- Does the bar forbid the request? -/
def Bar.blocks (b : Bar) (r : BarReq) : Bool :=
  (r.net == b.net || decide (r.net ∈ b.eqAtReject)) && r.dnn == b.dnn && r.snssai == b.snssai &&
    (match b.kind with
     | .otherType => r.differentType
     | .sscMode => r.ssc == b.rejectedSsc || r.ssc.any (!b.allowedSsc.contains ·))

/-- The UE not inside the LADN service area sends no establishment or modification request for the
LADN DNN, and does not indicate its sessions in the Uplink data status IE, until the LADN
information is updated. -/
def ladnBlocked (outsideArea ladnInfoUpdated : Bool) : Bool := outsideArea && !ladnInfoUpdated

/-- After the local release of a session in a handover reject, the UE may initiate a new request
with request type "initial request" for the same DNN and S-NSSAI (in the same PLMN or SNPN). -/
@[req "REQ-24501-6.4.1.4.3-093" "REQ-24501-6.4.1.4.3-094"]
def reinitiateAfterHandoverReject (dnn snssai : Option Nat) : ReqType × Option Nat × Option Nat :=
  (.initialRequest, dnn, snssai)

end FiveGLean.TS24501.SM.EstAbn
