/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Generic
import FiveGLean.TS29571.Tests
import FiveGLean.TS29571.Subscription
import FiveGLean.TS29571.SubscriptionTests
import FiveGLean.TS29571.Subscription2
import FiveGLean.TS29571.Subscription2Tests
import FiveGLean.TS29571.Identifiers
import FiveGLean.TS29571.Qos
import FiveGLean.TS29571.Trace

/-!
# TS 29.571: 5G System; Common Data Types for Service Based Interfaces

Umbrella of the TS 29.571 formalization:

* clause 5.2: `FiveGLean/TS29571/Generic.lean`, waivers in `FiveGLean/TS29571/Waivers.md`;
* clause 5.3: `FiveGLean/TS29571/Identifiers.lean`;
* clause 5.4, first half: `FiveGLean/TS29571/Subscription.lean`, waivers in
  `FiveGLean/TS29571/WaiversSubscription.md`;
* clause 5.4, second half (namespace `FiveGLean.TS29571.Part2`):
  `FiveGLean/TS29571/Subscription2.lean`, waivers in `FiveGLean/TS29571/WaiversSubscription2.md`;
* clause 5.5: `FiveGLean/TS29571/Qos.lean`;
* clause 5.6: `FiveGLean/TS29571/Trace.lean`.

Service specifications (TS 29.5xx) should import these definitions instead of
redeclaring the common types.
-/
