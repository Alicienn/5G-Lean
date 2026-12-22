/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Nssaa

/-!
# Tests for TS 23.501 network slicing (clauses 5.15.1 to 5.15.10)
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
