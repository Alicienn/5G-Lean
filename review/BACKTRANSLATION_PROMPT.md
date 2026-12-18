# V4 back-translation prompt

Version: 1.0.0
Model: Sonnet (translator), Sonnet or Opus (comparer)
Used for: critical bricks (`critical: true` in the fact sheet): security algorithms and key derivation, identity concealment, codecs, core state machines.

The point of V4 is to catch errors that a reviewer who reads the spec and the code together might rationalize away. The translator never sees the specification, so what comes out is what the Lean code actually says.

## Step 1: translator prompt (blind to the specification)

Give verbatim, with `LEAN` filled in. Do not give the spec, the requirement list, fact sheets or comments from the author.

> You are given a Lean 4 module. Describe in plain English exactly what the code does, as a precise specification that someone could use to re-implement it without seeing the code.
>
> Rules:
> 1. Ignore comments, docstrings, declaration names and attribute strings; they may be wrong. Describe the behaviour of the code itself.
> 2. Write numbered normative statements, one behaviour per statement, using "shall" for what the code enforces. Include every guard, constant, bit width, enumeration value, timer value, ordering of steps and error or default branch.
> 3. State explicitly what the code leaves unconstrained or nondeterministic.
> 4. Do not guess the purpose or the protocol. If a constant is used, give its value.
> 5. Do not omit anything for brevity. Do not add behaviour that the code does not have.
> 6. Output JSON: `{"module": "...", "statements": [{"n": 1, "text": "...", "lean_decl": "...", "constants": ["..."]}]}`.

## Step 2: comparer prompt (sees the spec and the translation, not the Lean)

> You are given `RAW` (specification clause files), `REQS` (requirement IDs and sentences) and `TRANSLATION` (numbered statements produced by someone who only saw the implementation). Compare them.
>
> For each requirement, decide whether `TRANSLATION` contains a statement that says the same thing. For each translation statement, decide whether `RAW` supports it. Use the same finding categories and severity scale as the V3 reviewer (`missing`, `extra`, `wrong condition`, `wrong value`, `wrong order`, `over-specified`, `under-specified`; `high`, `medium`, `low`) and the same rule that each finding cites a verbatim sentence of `RAW` or it is void.
>
> Output JSON with the same `findings` schema as the V3 reviewer (`prompt_version` of this prompt), where `lean_ref` is replaced by `translation_ref: {"n": <statement number>, "text": "..."}` or `null` for `missing`.

## Step 3: reconciliation

- Findings from V4 that V3 did not report are logged as V3 misses (input to recall statistics, see README.md).
- High and medium findings go to the author for a fix or to `ambiguities.md`; disputes go to V5.
- A brick is `reviewed` only when V3 and V4 both have no open high or medium finding.
