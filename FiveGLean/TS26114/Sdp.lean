/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# A minimal SDP model for TS 26.114

Only the parts of a session description that the MTSI offer/answer rules talk about: the media
line, its RTP profile and formats, the attributes and the bandwidth modifiers. No wire syntax.
-/

namespace FiveGLean.TS26114

/-- The media type of an `m=` line. -/
inductive MediaKind where
  | audio | video | text | application
  deriving DecidableEq, Repr

/-- RTP profiles. -/
inductive RtpProfile where
  | avp | avpf
  deriving DecidableEq, Repr

/-- The media formats that the codec rules distinguish. -/
inductive Codec where
  | amr | amrWb | evs | ivas
  | h264Cbp | h264Chp | h265Main
  | t140
  deriving DecidableEq, Repr

/-- One media description. -/
structure Media where
  kind : MediaKind
  port : Nat
  /-- Profile on the `m=` line. -/
  profile : RtpProfile
  /-- Profiles offered as potential configurations (`a=pcfg`, SDPCapNeg). -/
  pcfg : List RtpProfile := []
  /-- `a=` attributes, name and value. -/
  attrs : List (String × String) := []
  /-- `b=AS`, `b=RS` and `b=RR`. -/
  bwAS : Option Nat := none
  bwRS : Option Nat := none
  bwRR : Option Nat := none
  deriving DecidableEq, Repr

/-- The value of the first attribute with a given name. -/
def Media.attr (m : Media) (name : String) : Option String :=
  (m.attrs.find? (·.1 == name)).map (·.2)

/-- Every profile the offer makes available, the `m=` line first. -/
def Media.profiles (m : Media) : List RtpProfile :=
  m.profile :: m.pcfg

end FiveGLean.TS26114
