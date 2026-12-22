/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26114.Speech
import FiveGLean.TS26114.VideoText
import FiveGLean.TS26114.Profile

/-!
# Executable checks for the TS 26.114 models
-/

namespace FiveGLean.TS26114

private def normalTerminal : SpeechCaps :=
  { cls := .normal, bandwidths := [.nb, .wb, .swb], codecs := [.amr, .amrWb, .evs],
    amrModes := 8, amrWbModes := 9 }

#guard normalTerminal.conforms
#guard !({ normalTerminal with codecs := [.amr, .amrWb] } : SpeechCaps).conforms
#guard !({ normalTerminal with amrModes := 7 } : SpeechCaps).conforms

#guard nextPosition ⟨[0, 2, 4, 7], 2, true⟩ 1 0 3 = 0
#guard nextPosition ⟨[0, 2, 4, 7], 2, true⟩ 2 0 3 = 1
#guard nextPosition ⟨[0, 2, 4, 7], 1, false⟩ 1 0 3 = 3

private def amrNb : SpeechFormat := { codec := .amr, bw := .nb, channels := 1 }
private def amrWbF : SpeechFormat := { codec := .amrWb, bw := .wb, channels := 1 }
private def evsSwb : SpeechFormat := { codec := .evs, bw := .swb, channels := 1 }
private def evsNb : SpeechFormat := { codec := .evs, bw := .nb, channels := 1 }
private def ivasSwb : SpeechFormat :=
  { codec := .ivas, bw := .swb, channels := 2, immersive := true }

#guard orderPayloads false [amrNb, amrWbF, evsSwb, evsNb, ivasSwb] =
  [ivasSwb, evsSwb, amrWbF, evsNb, amrNb]
#guard immersiveHasMono [ivasSwb, evsSwb]
#guard !immersiveHasMono [ivasSwb, amrNb]

#guard videoConforms { constrained := false, cbp := some 31, chp := none, hevc := some 31 }
#guard !videoConforms { constrained := false, cbp := some 12, chp := none, hevc := none }
#guard videoConforms { constrained := true, cbp := some 12, chp := none, hevc := none }

#guard repeatedAtStart
  [⟨0, 1, 5, 1⟩, ⟨400, 1, 5, 1⟩, ⟨900, 1, 5, 1⟩] 1 5
#guard !repeatedAtStart [⟨0, 1, 5, 1⟩, ⟨600, 1, 5, 1⟩, ⟨900, 1, 5, 1⟩] 1 5

#guard answerProfile ⟨true, true⟩ (profileOffer .audio .unknown false) = some ⟨.avpf, true⟩
#guard answerProfile ⟨true, false⟩ (profileOffer .audio .unknown false) = some ⟨.avp, false⟩
#guard answerProfile ⟨false, false⟩ (profileOffer .video .unknown false) = none
#guard speechOfferValid (buildSpeechOffer false true 2000)
#guard answerEcn ⟨.amr, true, true⟩ (ecnOfferAttr true true) true true = none

end FiveGLean.TS26114
