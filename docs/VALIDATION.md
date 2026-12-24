# Validation of the requirement links

## The rule

A `@[req]` link says that a Lean declaration formalizes a sentence of a specification. The goal is
**no wrong link**: a link counts as validated only after it was read, and a known wrong or hollow
link is never left in place. Sampling is not a way to tolerate errors. It only detects an audit
that was done badly.

1. **Every link is read**, not a sample, against the whole sentence, by a reviewer who did not
   write the code.
2. **No known wrong or hollow link.** A doubtful link is fixed or removed in the same pull request.
3. **Counter-check.** A second reviewer reads 75 random links of each audited batch, which holds at
   most 100. One defect and the whole batch is audited again, and the same kind of defect is looked for
   in the other batches of the first reviewer.
4. **Behaviour too.** The procedures are compared with the full text, the theorems are read, and
   everything written from memory ([FROM_MEMORY.md](FROM_MEMORY.md)) is checked again.
5. **Exercised end to end.** A specification that describes observable behaviour is covered by
   end-to-end scenarios ([E2E_PLAN.md](E2E_PLAN.md)), or has a written waiver.

No zero can be proved for the errors nobody found yet. What this process guarantees is that every
validated link was read twice or belongs to a batch whose sample had no defect, and that a known
defect cannot stay or come back. Some links are compared by a committed script instead of being read
(below); they are counted apart.

Audits made before this registry existed (samples, [LINK_ALIGNMENT.md](LINK_ALIGNMENT.md)) validate
nothing: every link starts as `coded`.

## States

| State | A link | A specification (TS) |
|---|---|---|
| `coded` | no verdict, or the verdict lapsed | some link is not audited |
| `audited` | a reviewer judged it `ok` and nothing changed since | every link is audited |
| `validated` | audited, in a batch that passed its counter-check | every link is validated, the behaviour review is current, and a scenario or a waiver is recorded |

The dashboard shows **requirements linked** and **requirements validated** (every link of the
requirement is validated). A validated specification can still have requirements that are not
linked: completeness is the first number, correctness the second.

## The registry

One file per specification, `validation/<ts without dot>.tsv`, tab separated, written by
`tools/validation.py` and only appended to. `validation/carried/` holds, in the same format, the
verdicts that `migrate` bound to newer fingerprints. Sentences are never stored (copyright).

| Row | Fields |
|---|---|
| `batch` | batch id, auditor, date |
| `link` | batch, verdict, requirement id, declaration, sentence hash, `own`, `deps`, evidence or note |
| `script` | batch, comparison script that judged it |
| `check` | batch, counter-checker, date, digest of the batch at the time of the draw |
| `probe` | same fields as `link`: one verdict of the counter-checker |
| `skip` | batch, requirement id, declaration: a sampled link that had already lapsed |
| `shown` | batch, counter-checker: its probes carried the check codes of the display |
| `unchecked` | batch or draw taken back, date, reason (in `validation/withdrawn/`) |
| `behaviour` | reviewer, date, digest of the links of the TS, file of the repository reporting the review |
| `scenario` | scenario id, theorem or `test:<name>`, reviewer, date |
| `waiver` | reviewer, date, reason why no scenario applies |

Auditor ids are random (`aud-1a2b3c4d`) and carry no name. A **batch** is the unit that is
counter-checked: at most 100 links that one auditor records for one TS, from neighbouring clauses,
with its own sample and its own result. `next` opens a new batch when the current one is full, or half
full and too small for the next clause.

### What makes a verdict lapse

A verdict is bound to three hashes. When one changes, the link is `coded` again. Nothing has to be
edited and CI does not fail: the validated figure just drops.

* **The sentence** (`sha256` of the requirement list of CI).
* **`own`**: the elaborated declaration itself (name, type, body; for a theorem its statement; for a
  type its constructors, field names and field defaults).
* **`deps`**: `own` plus everything of this library the declaration depends on, transitively. A
  function reads differently when a helper, a table or a state type changes under it, so this is
  covered too.

`lake exe audit` computes `own` and `deps` from the compiled terms
(`FiveGLean/Core/Fingerprint.lean`). Comments, docstrings, formatting, proofs and the names of bound
variables do not change them. The names of the declaration, of its explicit parameters, of its fields
and of its constructors do.

Verdicts recorded before 2026-12-23 did not cover parameter names. To carry over those that are still
valid, on a branch up to date with `main`:

    python3 -I tools/validation.py fetch          # requirements.json; links.json is rebuilt next
    lake build && lake exe audit build/links.json
    python3 -I tools/validation.py migrate --ts 24.501    # your specification only

A verdict is carried over only when the code is the one reviewed and the source of the declaration,
and of the library declarations it mentions, reads the same as when the verdict was committed. The
others are due for a new reading. A started counter-check of a migrated batch is removed. If two
branches conflict in `validation/carried/`, keep the lines of both.

Limits:

* `deps` is deliberately broad. Adding a constructor to a shared message type lapses every link
  whose declaration mentions that type, even when its meaning did not move. Stabilise shared types
  before auditing the specifications built on them.
* Constants of Lean and Mathlib are compared by name only. They are pinned by `lean-toolchain` and
  `lake-manifest.json`.
* A toolchain upgrade can change the elaborated terms and lapse every verdict.
* Renaming a declaration makes a new link. Moving it to another file changes nothing.
* The hashes are 64-bit change detectors, not a protection against a forger.
* The registry is a file of the repository: CI checks that it is coherent, not that a reviewer
  really read.

## Auditor procedure

1. **Prepare.** `lake` is only needed once you change code.

       python3 -I tools/validation.py fetch          # links.json and requirements.json from CI
       python3 -I tools/validation.py new-auditor    # once per auditor session

   Convert the specification **as CI does** (see `tools/README.md`), otherwise some sentences are
   not found:

       python3 -I tools/fetch_specs.py --ts 24.501
       python3 -I tools/convert_specs.py --ts 24.501

2. **Read.** `next` prints up to 25 links, clause by clause: the lines of the clause that govern
   the sentences, then each declaration with its sentences, its code and where the library
   declarations it uses are. Every block carries a two-letter **mark** `‹k7›`.

       python3 -I tools/validation.py next --ts 24.501 --auditor aud-1a2b3c4d --n 15

   Read the definitions the declaration uses when its meaning depends on them.

3. **Judge** each item and write one line per item in a scratch file.

   | Verdict | Meaning |
   |---|---|
   | `ok` | the code states the whole content of the sentence: the actor, the action, every condition and every value, in the right direction. A documented simplification that loses none of these is fine. Quote the piece of code that carries it |
   | `hollow` | the right subject, but content is missing: only a name, a type or a constant; a theorem that restates a definition; a function that returns its argument; a condition or a case left out |
   | `wrong` | about something else, or contradicts the sentence |
   | `noreq` | the sentence is not a requirement (heading of a table, `else`, bare reference), so a link to it inflates the coverage |

   Judge the code. The docstring, the name and the module header are not evidence. A sentence that
   is one cell of a table is judged in its row and column. When in doubt, it is not `ok`.

       python3 -I tools/validation.py record --ts 24.501 --answers answers.txt

   with a line `seen <marks of the clause lines and of END OF SCREEN>` and lines
   `<no> <marks> <verdict> <text>`, where `<marks>` are those of the REQUIREMENT line of the item, of
   its declaration and of its `uses:` line, written together. Recording takes only links that were
   just shown, one line each: there is no bulk verdict.

4. **Fix.** For every verdict that is not `ok`, fix the declaration or remove the link, in the same
   pull request. Then rebuild (`lake build && lake exe audit build/links.json`) and run `next` again:
   the fixed links are unreviewed. CI fails while a rejected link is unchanged.

5. **Repeat** until `next` has nothing left, then open a pull request with the registry file.

## No verdict on own code

A thread is its git branch. A verdict does not count when the branch that recorded it created the
declaration, was the last to change its code (comments and attributes aside) or was the last to put
the requirement on it, at the time of the verdict. This is read from the history of `main`, where each
squash commit names its pull request and so its branch.

* `next` leaves these links out, `sample` and `record` refuse them.
* `python3 -I tools/validation.py authors` writes `validation/self/<ts>.tsv`; the listed verdicts stay
  in the registry, do not count and are shown again by `next`.
* CI runs `authors --check` and fails when a pull request adds such a verdict without listing it.
  Cases that reached `main` anyway only raise a warning; `authors` lists them. `report`, `status`,
  `next`, `sample` and `record` read the history themselves, so an unlisted case never counts.

It needs `gh` and the full history of `main`. It does not see a thread that used another branch name,
or a helper declaration that the reviewer wrote and the judged one calls. Script verdicts are exempt.

## Taking a verdict back

Never delete or edit a row: a deleted row comes back with a merge that keeps both sides, or with a
copy in `validation/carried/`. Add an explicit withdrawal instead:

    python3 -I tools/validation.py withdraw --ts 38.214 --batch B --reason "judged my own code"

(`--decl` and `--req` select single links.) The row in `validation/withdrawn/<ts>.tsv` voids the `ok`
verdicts of these links in these batches, carried copies included, and `migrate` skips them. A later
reading, in a new batch, counts. CI fails when a pull request deletes an `ok` or `withdrawn` row;
`authors` turns deletions into withdrawals.

## Repeated sentences

A sentence can occur several times in a clause under different conditions. Until 2026-12-23 `next`
and `sample` showed the lines before its **first** occurrence. A verdict read that way does not count
(state `recheck`, shown again by `next`) unless the list of the TS says its sentence was not affected:

    python3 -I tools/validation.py recheck --ts 36.331     # writes validation/recheck/36331.tsv

Batches read with the right context have an id ending in `.c`. The verdicts stay in the registry.

## Counter-checks and branches

A batch that failed its counter-check counts for nothing, including rows carried over or added on
another branch before the two were merged: the tool accepts them, keep every row, and the links are
read again. When rows were only carried over after a passing counter-check, its links stay `audited`,
not `validated`, until `migrate --ts N` restarts the counter-check.

## What a reader is shown

`next` and `sample` print every line that governs the sentence, however far back: the parent steps of
a procedure, the earlier branches of an `else`, conditions joined by "or"/"and", the sentences that
open it; for lists written `a)`, `1)`, `-` (their indentation is lost in conversion), the whole list
back to its opening sentence. `[...]` marks skipped lines. Batches read this way have an id ending in
`.f.c`.

A line is printed once for all the links of a clause shown together: lines are numbered, `*` marks
those that hold a sentence, and each link names the lines it is read under. One output stays under
27,000 characters, because tools that run commands for an agent cut longer ones: `next` and `sample`
then show fewer links than `--n`. **Read this output itself, not a condensed view of it**: home-made
views have hidden governing lines and thousands of verdicts had to be given again.

**Do not filter this output.** With `--pages`, `next` and `sample` write it to files of at most
20,000 characters under `build/validation/` and print only their names: read every one with a file
reading tool. Nothing is held back then.

**Marks.** Each block of the display carries a mark computed from all of it and from a value drawn at
each display: every run of at most 10 clause lines (at the end of one of them), each sentence, each
declaration and each `uses:` line (again on one line of the block), and the end of the screen.
`record` refuses a verdict unless it gets every mark of what the link was shown with: its own, and on
the `seen` line those of the clause lines and of the end. Only the marks of the last display of a link
are accepted. Batches recorded this way have an id ending in `.a.k.f.c`; older `.k.f.c` batches were
recorded with one check code per link and stay valid unless withdrawn. **The marks do not prove that
anything was read**: a filter can still keep the marked lines. They only make a cut display fail.

## Comparison scripts

Some links can be checked mechanically and exhaustively: the cells of a generated table against the
cells of the document, for example. A script may then judge them instead of a reader, as long as the
registry says so.

* The script is committed as `tools/<name>.py` (standard library only) and is written by someone who
  did not write the code it checks. It is **independent of the generator**: it does not import it and
  reads the specification itself.
* `python3 -I tools/<name>.py --out FILE` runs from the repository root, may read `raw/`,
  `.cache/specs/zip/`, `build/links.json` and `build/requirements.json`, and writes one line per link
  it can judge: `verdict<TAB>requirement id<TAB>declaration<TAB>what was compared`. It fails when an
  input is missing. A link it cannot judge gets no line and is left to be read.
* `ok` means that the whole content of the sentence was compared with the value the code holds, not
  that a word was found.

      python3 -I tools/validation.py record-script --ts 38.212 --script tools/<name>.py --auditor aud-…

The batch is counter-checked **by reading**, like any other: a defect found there voids it, and shows
that the script is wrong. CI runs the script again and fails when it no longer confirms a current
verdict. The report and the dashboard count these links apart.

## Counter-checker procedure

You must not be the auditor of the batch.

1. Prepare as above, with your own `new-auditor` id. `status --ts 24.501 --list` names the batches.
2. `sample --ts 24.501 --batch <id> --auditor <you>` shows the next links of the sample, with marks
   like `next`. The sample is 75 links (all of them in a batch of 75 or
   fewer) of a `.k.f.c` batch of at most 100, and 120 of an older or larger batch. It is drawn with a
   seed derived from the batch, so nobody chooses it. You do not see the first verdicts.
3. `record --ts 24.501 --answers FILE`, with one line for **every** item shown. Run `sample` again
   until the sample is complete.
4. A single verdict that is not `ok` voids the batch: its links are due for a new audit, in a new
   batch. Fix or unlink the defect you found, then look for the same kind of defect in the other
   batches of that reviewer (`record` names them), passed or not.

A batch is sealed when its counter-check starts.

### Size of the sample

The sample must not be weaker than the 120 links that were read in a batch of any size, which in
practice meant up to 1,600. Chance that a batch passes although a share of its links is wrong:

| Wrong links | 120 of 1,600 | 75 of 100 |
|---|---|---|
| 1 % | 29 % | 25 % |
| 2 % | 8 % | 6 % |
| 3 % | 2.2 % | 1.4 % |
| 5 % | 0.2 % | 0.1 % |

A lone wrong link escaped 92 % of the time in a batch of 1,600 and escapes 25 % of the time now. The
smallest sample of 100 that is not weaker at any rate is 72; 75 leaves a margin. The price is that
three quarters of the links are read twice instead of about one in thirteen. A defect costs the
second reading of 100 links, not of the whole batch. One thing gets weaker: a new batch of 76 to 100
links is no longer read in full, as a batch of that size was before. Older batches keep their rule.

A counter-check that was not done properly is taken back, never deleted:

    python3 -I tools/validation.py withdraw --ts 38.331 --counter-check --checker aud-… --reason "…"

(`--batch B` selects one batch.) The whole draw of each batch concerned stops counting: its links are
`audited`, not `validated`, until a new counter-check, which starts from the beginning. A defect that
the draw had found still voids the batch.

## Closing a specification

After its links are audited or validated:

1. **Behaviour review.** Read the whole text of the procedures against the model and its theorems,
   and check the rows of the TS in [FROM_MEMORY.md](FROM_MEMORY.md). Report it in a file of the
   repository, then:

       python3 -I tools/validation.py behaviour --ts 24.501 --auditor aud-… --doc docs/TS24501-review.md

   It lapses when any link of the TS changes.
2. **End-to-end scenarios.** Scenarios are the rows of the tables of
   [E2E_PLAN.md](E2E_PLAN.md), with their id (`E2E-…`, never renamed or reused) in the first column
   and, once realized, the theorem or the CI test (`test:<name>`) in the "Realized by" column. For
   each one that covers the TS:

       python3 -I tools/validation.py scenario --ts 24.501 --id E2E-… --by FiveGLean.E2E.… --auditor aud-…

   For a test, `--by test:<name>` must be named in the row of the scenario; that the test exercises
   the TS is judged by the reviewer. For a theorem, the tool and CI check that the theorem, or something its statement depends on, is linked to the
   TS. This is a minimum: the reviewer still judges that the scenario exercises the behaviour. A
   scenario that is only planned does not count.
3. **Waiver**, only for a specification without observable behaviour (data formats, tables):

       python3 -I tools/validation.py waiver --ts 38.104 --auditor aud-… --reason "…"

## What CI checks

The Lean job runs `tools/check_req_links.py`: a declaration holds at most 4 requirement ids, all its
attributes together. Declarations already over the limit are warned about; a change that adds one, or
gives one more ids than before, fails.

`python3 -I tools/validation.py report` runs in the Coverage job. It fails when the registry is
incoherent: malformed row, a batch counter-checked by its own auditor or
changed after its counter-check started, probes that are not the seeded sample, unknown scenario id,
or **a rejected link that is still there, unchanged**. It never fails because verdicts lapsed. It
writes `build/validation.json`, which the dashboard reads.
The "Script verdicts" job runs `check-scripts`, which does nothing while the registry names no
script. `python3 -I tools/test_validation.py` tests these rules.
