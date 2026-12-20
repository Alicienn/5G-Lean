/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Http
import FiveGLean.TS29500.StatusCodes
import FiveGLean.TS29500.Tests
import FiveGLean.TS29500.ReqHeaders
import FiveGLean.TS29500.ReqHeadersTests

/-!
# TS 29.500: 5G System; Technical Realization of Service Based Architecture

Umbrella module for clauses 5.2.1, 5.2.2, and 5.2.7:

* `FiveGLean.TS29500.Http`: HTTP/2 usage (5.2.1), mandatory-to-support standard headers
  (5.2.2.1, 5.2.2.2), message records, and request/response checkers;
* `FiveGLean.TS29500.StatusCodes`: HTTP status code tables (5.2.7.1), server/client and
  SCP/SEPP error and redirect tables (5.2.7.2-5.2.7.4), and consistency proofs;
* `FiveGLean.TS29500.Tests`: executable `#guard` and `decide` tests.

Waivers and abstractions: `FiveGLean/TS29500/Waivers.md`.
-/
