/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Replay
import InteropHarness.Eps
import InteropHarness.Tables
import InteropHarness.Builders

/-!
# Command line: replay the committed captures

`lake exe interop <traces directory>` replays every `*.tsv` capture of the directory and
compares the result with `expected.txt`:

* `fail <capture> <packet> <rule>`: a deviation of the other implementation that is known and
  documented. It must be reported: a check that stops reporting it has lost its teeth.
* `require <capture> <rule>`: a rule that the capture exercises. At least one check of that
  rule must pass, so that a rule cannot silently stop being checked.

Any other failed check, a missing expected failure, an unexercised rule or a rule that passes
without being required (so that it could later stop running unnoticed) fails the run.
-/

open InteropCheck FiveGLean.Interop FiveGLean.Crypto

/-- The test subscriber of the lab: TS 35.207 test set 1 keys, IMSI 999700000000001. -/
def labSubscriber : Subscriber :=
  { imsi := "999700000000001"
    k := hex "465b5ce8b199b49faa5f0a2ee238a6bc"
    op := hex "cdc202d5123e20f62b6d676ac72cb318"
    servingNetwork := "5G:mnc070.mcc999.3gppnetwork.org" }

/-- The subscriber of the roaming lab: of the home network 001/01, served by 999/70. -/
def homeSubscriber : Subscriber := { labSubscriber with imsi := "001010000000001" }

/-- The subscriber data in the USIM of the UE of a capture: the lab gives the UE of
`wrong_key` and `auth_mac_failure` a key that differs in the last bit from the one of the
network, and the one of `auth_resync` a sequence number ahead of the network. -/
def ueSubscriber (capture : String) : Subscriber :=
  if capture == "wrong_key" || capture == "auth_mac_failure" || capture == "eps_wrong_key" then
    { labSubscriber with k := hex "465b5ce8b199b49faa5f0a2ee238a6bd" }
  else if capture == "roam_wrong_key" then
    { homeSubscriber with k := hex "465b5ce8b199b49faa5f0a2ee238a6bd" }
  else if capture == "auth_resync" then
    { labSubscriber with sqnMs := some (hex "000000100000") }
  else if capture.startsWith "roam_" then homeSubscriber
  else labSubscriber

/-- The captures of the EPS lab start with `eps_`. -/
def replayCapture (name text : String) : Array Check :=
  if name.startsWith "eps_" then Eps.replay labSubscriber (ueSubscriber name) text
  else if name.startsWith "roam_" then replay homeSubscriber (ueSubscriber name) text
  else replay labSubscriber (ueSubscriber name) text

def words (l : String) : List String := (l.splitOn " ").filter (· != "")

/-- The content of a fixture line: its last field. -/
def withData (line : String) (f : String → String) : String :=
  match line.splitOn "\t" with
  | [p, proto, src, dst, data] => "\t".intercalate [p, proto, src, dst, f data]
  | _ => line

def isPacket (p : String) (line : String) : Bool := (line.splitOn "\t").head? == some p

/-- Apply one line of `mutations.txt` to the lines of a capture, or say why it cannot apply. -/
def mutate (lines : List String) (kind packet : String) (args : List String) :
    Except String (List String) := do
  let some target := lines.find? (isPacket packet) | throw s!"no packet {packet}"
  let at_ (f : String → List String) :=
    lines.flatMap fun l => if isPacket packet l then f l else [l]
  match kind, args with
  | "replace", [old, new] =>
    let data := (target.splitOn "\t").getLast!
    if (data.splitOn old).length != 2 then throw s!"{old} does not occur exactly once"
    pure (at_ fun l => [withData l (·.replace old new)])
  | "drop", [] => pure (at_ fun _ => [])
  | "duplicate", [] => pure (at_ fun l => [l, l])
  | "truncate", [] => pure (at_ fun l => [withData l fun d => (d.dropEnd 2).toString])
  | "swap", [other] =>
    let some second := lines.find? (isPacket other) | throw s!"no packet {other}"
    pure (lines.map fun l =>
      if isPacket packet l then second else if isPacket other l then target else l)
  | _, _ => throw "unknown mutation"

def failuresOf (capture rule : String) (lines : List String) : Nat :=
  ((replayCapture capture ("\n".intercalate lines)).filter fun c => !c.ok && c.rule == rule).size

/-- Every mutation must add a failure of its rule. -/
def checkMutations (dir : String) : IO Nat := do
  let mut problems := 0
  let mut total := 0
  for l in (← IO.FS.readFile s!"{dir}/mutations.txt").splitOn "\n" do
    if l.startsWith "#" then continue
    match words l with
    | kind :: capture :: packet :: rule :: args =>
      total := total + 1
      let lines := (← IO.FS.readFile s!"{dir}/{capture}.tsv").splitOn "\n"
      match mutate lines kind packet args with
      | .error e =>
        IO.println s!"mutation `{l}`: {e}"
        problems := problems + 1
      | .ok mutated =>
        if failuresOf capture rule mutated ≤ failuresOf capture rule lines then
          IO.println s!"mutation `{l}`: not detected by {rule}"
          problems := problems + 1
    | _ => pure ()
  IO.println s!"mutations: {total - problems}/{total} detected"
  return problems

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "tools/interop/traces"
  let expected := (← IO.FS.readFile s!"{dir}/expected.txt").splitOn "\n" |>.map words
  let captures := expected.filterMap (fun
    | ["fail", c, _, _] => some c
    | ["require", c, _] => some c
    | _ => none) |>.eraseDups
  let mut problems := 0
  for name in captures do
    let checks := replayCapture name (← IO.FS.readFile s!"{dir}/{name}.tsv")
    let failures := checks.filter (!·.ok)
    let known := expected.filterMap fun
      | ["fail", c, p, rule] => if c == name then some (p.toNat!, rule) else none
      | _ => none
    for c in failures do
      if !known.contains (c.packet, c.rule) then
        IO.println s!"{name}: packet {c.packet}: {c.rule} FAILED {c.detail}"
        problems := problems + 1
    for (p, rule) in known do
      if !failures.any (fun c => c.packet == p && c.rule == rule) then
        IO.println s!"{name}: packet {p}: the known deviation {rule} is not reported any more"
        problems := problems + 1
    for l in expected do
      match l with
      | ["require", c, rule] =>
        if c == name && !checks.any (fun k => k.rule == rule && k.ok) then
          IO.println s!"{name}: rule {rule} was never checked"
          problems := problems + 1
      | _ => pure ()
    for rule in ((checks.filter (·.ok)).map (·.rule)).toList.eraseDups do
      if !expected.contains ["require", name, rule] then
        IO.println s!"{name}: rule {rule} passes but expected.txt does not require it"
        problems := problems + 1
    let passed := (checks.filter (·.ok)).size
    IO.println s!"{name}: {passed}/{checks.size} checks passed, {known.length} known deviations"
    if args.contains "--stats" then
      for rule in (checks.map (·.rule)).toList.eraseDups do
        let of := checks.filter (·.rule == rule)
        IO.println s!"    {rule}: {(of.filter (·.ok)).size}/{of.size}"
  problems := problems + (← checkMutations dir)
  if problems == 0 then
    IO.println "interop: all captures agree with the specification checks"
    return 0
  IO.println s!"interop: {problems} problem(s)"
  return 1
