/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29281.Gtpu
import FiveGLean.TS38415.Dl
import FiveGLean.TS38415.Ul
import FiveGLean.TS38415.Set
import FiveGLean.TS38425.Frames

/-!
# TS 29.281 clauses 5.2.2.6 to 5.2.2.8: typed container extension headers

The content of the PDU Session Container, PDU Set Information Container and NR
RAN Container extension headers is specified by TS 38.415 and TS 38.425. This
module carries the frames formalized there inside GTP-U extension headers, and
proves that a receiver gets the frame back.
-/

namespace FiveGLean.TS29281

open FiveGLean.Core FiveGLean.Spec

/-- A frame of length `4n - 2` fills an extension header exactly. Frames longer
than an extension header can carry are excluded by the length bound. -/
theorem GtpuExtHeader.wf_of_frame (t : Nat) (c : Bytes) (ht : 0 < t ∧ t < 256)
    (hm : c.length % 4 = 2) (hl : c.length ≤ 1018) :
    GtpuExtHeader.wf { extType := t, content := c } := by
  unfold GtpuExtHeader.wf GtpuExtHeader.lengthUnits
  refine ⟨ht.1, ht.2, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- PDU Session Container carrying DL PDU SESSION INFORMATION. -/
def gtpuDlPscExt (x : FiveGLean.TS38415.DlInfo) : GtpuExtHeader :=
  { extType := GtpuExtType.pduSessionContainer, content := x.encode }

/-- PDU Session Container carrying UL PDU SESSION INFORMATION. -/
def gtpuUlPscExt (x : FiveGLean.TS38415.UlInfo) : GtpuExtHeader :=
  { extType := GtpuExtType.pduSessionContainer, content := x.encode }

/-- PDU Set Information Container carrying DL PDU SET INFORMATION. -/
def gtpuPduSetExt (x : FiveGLean.TS38415.SetInfo) : GtpuExtHeader :=
  { extType := GtpuExtType.pduSetInfoNew, content := x.encode }

/-- NR RAN Container carrying an NR user plane protocol frame. -/
def gtpuNrRanExt (f : FiveGLean.TS38425.Frame) : GtpuExtHeader :=
  { extType := GtpuExtType.nrRanContainer, content := f.encode }

theorem gtpuDlPscExt_roundtrip (x : FiveGLean.TS38415.DlInfo) (hx : x.wf) :
    FiveGLean.TS38415.DlInfo.decode (gtpuDlPscExt x).content = .ok (x, []) := by
  simpa [gtpuDlPscExt] using FiveGLean.TS38415.DlInfo.decode_encode x hx []

theorem gtpuUlPscExt_roundtrip (x : FiveGLean.TS38415.UlInfo) (hx : x.wf) :
    FiveGLean.TS38415.UlInfo.decode (gtpuUlPscExt x).content = .ok (x, []) := by
  simpa [gtpuUlPscExt] using FiveGLean.TS38415.UlInfo.decode_encode x hx []

theorem gtpuPduSetExt_roundtrip (x : FiveGLean.TS38415.SetInfo) (hx : x.wf) :
    FiveGLean.TS38415.SetInfo.decode (gtpuPduSetExt x).content = .ok (x, []) := by
  simpa [gtpuPduSetExt] using FiveGLean.TS38415.SetInfo.decode_encode x hx []

theorem gtpuNrRanExt_roundtrip (f : FiveGLean.TS38425.Frame) (hf : f.wf) :
    FiveGLean.TS38425.Frame.decode (gtpuNrRanExt f).content = .ok f :=
  FiveGLean.TS38425.Frame.decode_encode f hf

/-- The DL container is a well-formed extension header. -/
theorem gtpuDlPscExt_wf (x : FiveGLean.TS38415.DlInfo) (hl : x.encode.length ≤ 1018) :
    (gtpuDlPscExt x).wf :=
  GtpuExtHeader.wf_of_frame _ _ (by decide)
    (FiveGLean.TS38415.DlInfo.length_encodeExt x []) hl

theorem gtpuUlPscExt_wf (x : FiveGLean.TS38415.UlInfo) (hl : x.encode.length ≤ 1018) :
    (gtpuUlPscExt x).wf :=
  GtpuExtHeader.wf_of_frame _ _ (by decide)
    (FiveGLean.TS38415.UlInfo.length_encodeExt x []) hl

theorem gtpuPduSetExt_wf (x : FiveGLean.TS38415.SetInfo) (hl : x.encode.length ≤ 1018) :
    (gtpuPduSetExt x).wf :=
  GtpuExtHeader.wf_of_frame _ _ (by decide)
    (FiveGLean.TS38415.SetInfo.length_encodeExt x []) hl

end FiveGLean.TS29281
