/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Subscription
import FiveGLean.TS29571.Subscription2

/-!
# TS 29.571: buffering limits of muted notifications (clause 5.4.4.84)

`MutingNotificationsSettings` bounds the notifications buffered while muted; past a bound the
buffer is handled as `BufferedNotificationsAction` (clause 5.4.3.41) says.
-/

namespace FiveGLean.TS29571

/-- Buffers a new notification while muted and, when the maximum number is exceeded or the
maximum duration has passed, handles the buffer as `BufferedNotificationsAction` says. Returns
the new buffer and the notifications sent. -/
@[req "REQ-29571-5.4.4.84-001" "REQ-29571-5.4.4.84-002"]
def handleMutedBuffer {α : Type} (s : Part2.MutingNotificationsSettings)
    (action : BufferedNotificationsAction) (buffered : List α) (incoming : α)
    (elapsedSec : DurationSec) : List α × List α :=
  if s.shouldApplyBufferedAction (buffered.length + 1) elapsedSec then
    let capacity := min ((s.maxNoOfNotif.map Int.toNat).getD buffered.length) buffered.length
    action.apply buffered (some incoming) capacity
  else (buffered ++ [incoming], [])

#guard handleMutedBuffer { maxNoOfNotif := some 2 } .sendAll [1, 2] 3 0 == ([], [1, 2, 3])
#guard handleMutedBuffer { maxNoOfNotif := some 2 } .dropOld [1, 2] 3 0 == ([2, 3], [])
#guard handleMutedBuffer { durationBufferedNotif := some 30 } .discardAll [1] 2 31 == ([], [])
#guard handleMutedBuffer { maxNoOfNotif := some 5 } .discardAll [1] 2 31 == ([1, 2], [])

end FiveGLean.TS29571
