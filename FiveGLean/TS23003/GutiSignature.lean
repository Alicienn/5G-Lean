/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Guti
import FiveGLean.TS33401.UtranMobility

/-!
# TS 23.003 clause 2.8.2.1.2: the octets of the P-TMSI signature that the UE fills
-/

namespace FiveGLean.TS23003.Guti

open FiveGLean.Spec

/-- The P-TMSI signature the UE sends: the eight bits mapped from the GUTI, then the two
remaining octets filled with the truncated NAS-token (TS 33.401 clause 9.1.1). -/
@[req "REQ-23003-2.8.2.1.2-002"]
def ueUtranSignature (u : UtranIdentity) (truncatedToken : TS33401.Octets) : PtmsiSignature :=
  utranSignature u
    (Fin.ofNat (2 ^ 16) ((TS33401.pTmsiSignatureLow16 truncatedToken).foldl
      (fun a b => a * 256 + b.toNat) 0))

end FiveGLean.TS23003.Guti
