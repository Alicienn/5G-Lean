/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Features
import FiveGLean.TS23501.Slicing.Nsac

/-!
# Tests for TS 23.501 network slicing (clause 5.15)
-/

namespace FiveGLean.TS23501.Slicing

open FiveGLean.TS23003.Slicing (Snssai)

private def embb : Snssai := ⟨1, none⟩
private def urllc : Snssai := ⟨2, none⟩
private def priv : Snssai := ⟨200, none⟩

private def ctx : SelectionContext :=
  { subscribed := [{ snssai := embb, isDefault := true, nssrg := [1] },
      { snssai := urllc, nssrg := [2] }, { snssai := priv, nssrg := [1] }]
    available := fun s => s != priv
    defaults := [embb] }

/-! The NSSRG restriction keeps the first of two incompatible slices, and an
unavailable slice is never allowed. -/
#guard ctx.allowed [embb, urllc] == [embb]
#guard ctx.allowed [urllc] == [urllc]
/-! With nothing permitted in the request, the subscribed default is used. -/
#guard ctx.allowed [priv] == [embb]
#guard ctx.allowed [] == [embb]

#guard registrationAnswer [embb, urllc] [] (· == urllc) (fun _ => .notStarted) ==
  .accept [embb] [urllc] [] false
#guard registrationAnswer [urllc] [] (· == urllc) (fun _ => .notStarted) ==
  .accept [] [urllc] [] true

#guard (applyNssaaFailure [urllc] [embb] (· == urllc) [⟨5, urllc⟩]) ==
  { allowed := [embb], releaseSessions := [5], deregister := false }

#guard asNssai .b (.serviceRequest [urllc]) [embb, urllc] [] == some [urllc]
#guard effectiveMode none false true .untrustedNon3gpp == .b

private def stored : UeSliceStore :=
  { rejected := [{ snssai := urllc, scope := .partiallyInRa [7] }] }

#guard !stored.mayRequest urllc 7
#guard stored.mayRequest urllc 8
#guard stored.leaveRegistrationArea.mayRequest urllc 7

end FiveGLean.TS23501.Slicing

namespace FiveGLean.TS23501.Slicing

open FiveGLean.TS23003.Slicing (Snssai)

/-! A second UE is refused when the maximum is one; the same UE on the other
access is not counted twice. -/
#guard (({ } : Nsac.UeCounter).register 1 7 .threeGpp |>.bind (·.register 1 8 .threeGpp)).isNone
#guard (({ } : Nsac.UeCounter).register 1 7 .threeGpp |>.bind (·.register 1 7 .non3Gpp)).map
  (·.count) == some 1

#guard Nsac.redistribute 10 [1, 2, 3] == [(1, 3), (2, 3), (3, 3)]
#guard placement .partialSupport true false false true == .rejectedPartially
#guard (enforceArea [⟨2, none⟩] ⟨2, none⟩ (some ⟨1, none⟩) false).allowed == [⟨1, none⟩]

end FiveGLean.TS23501.Slicing
