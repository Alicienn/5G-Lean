/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.General
import FiveGLean.TS38305.Methods
import FiveGLean.TS38305.Architecture
import FiveGLean.TS38305.Transport
import FiveGLean.TS38305.Transactions
import FiveGLean.TS38305.Services
import FiveGLean.TS38305.Broadcast
import FiveGLean.TS38305.RrcControl
import FiveGLean.TS38305.SidelinkOnly
import FiveGLean.TS38305.Integrity
import FiveGLean.TS38305.SrsArea
import FiveGLean.TS38305.Gnss
import FiveGLean.TS38305.AssistanceTransfer
import FiveGLean.TS38305.Measurements
import FiveGLean.TS38305.NrppaProcedures
import FiveGLean.TS38305.RatIndependent
import FiveGLean.TS38305.NrMethods
import FiveGLean.TS38305.Sidelink

/-!
# TS 38.305: NG Radio Access Network, stage 2 functional specification of UE positioning

Aggregates the modules of `FiveGLean.TS38305`. See `docs/TS38305.md` for the scope and the known
weak points.
-/
