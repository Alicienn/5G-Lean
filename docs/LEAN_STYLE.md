# Lean style: keeping the build free of warnings

CI builds with `lake build --wfail`: a single warning fails the pull request. Before opening it,
run the same command:

```sh
lake build --wfail
```

Lake replays the warnings of already built modules, so this reports all of them without a
clean rebuild.

## Causes found and the rule for each

Census of 2026-12-22: CI run 51093831591 (`main` at `372fd72`) for the line counts, and a local
build of `5863499` for the 556 distinct warnings other than the `module` notice.

### 1. `consider adding module` (84,852 of 85,443 CI lines)

Mathlib uses the Lean module system; most files here are plain files. Lake printed the notice
for each of 15 files importing Mathlib, again and again during the build.

`lakefile.toml` sets `allowNonModules = true`, which silences it. **Rule:** keep that line. Do
not add `module` to a single file: a `module` file can only import other `module` files, so the
whole import closure would have to be converted.

### 2. Unused `simp` argument (289)

**Rule:** remove the argument the linter names. When writing a proof, start from `simp?` and keep
what it reports instead of copying a long simp set from a neighbouring proof.

### 3. Deprecated name (142)

| Do not write | Write |
|---|---|
| `if_pos h`, `dif_pos h` | `ite_eq_left h`, `dite_eq_left h` |
| `if_neg h`, `dif_neg h` | `ite_eq_right h`, `dite_eq_right h` |
| `if_true`, `if_false` | `ite_true`, `ite_false` |
| `cond_true`, `cond_false` | `Bool.cond_true`, `Bool.cond_false` |
| `String.validateUTF8` | `ByteArray.validateUTF8` |

**Rule:** use the replacement named in the message. The old names are common in existing Lean
code and in language model output, so check for them.

### 4. Binder not referenced (50)

**Rule:** write `_` or `_name`. This includes a `match h : e with` whose `h` is only used by
`decreasing_by`: write `match _h : e with` and refer to `_h`.

### 5. Unused or unreachable tactic (68, in several linters)

This covers "this tactic is never executed", "`<;>` can be removed", "there are no goals left",
and `skip` branches that do nothing.

**Rule:** delete the tactic. Do not append `<;> simp_all` or `all_goals ...` "just in case".

### 6. `t1 <;> t2` where `t1; t2` suffices (7)

**Rule:** use `<;>` only when `t1` leaves several goals that all need `t2`.

### 7. `simpa` where `simp` closes the goal (6)

**Rule:** write `simp` and drop the `using` clause.

### 8. Unused section variable (2)

**Rule:** put `omit [Inst α] in` above the docstring of the theorem, or narrow the `variable`
declaration.

### 9. Binder that looks like a constructor (2)

`obtain ⟨s, d, k⟩ := t` warns when `k` is also a constructor name. **Rule:** pick another name.

## Generated files

Fix the generator in `tools/`, never only its output. A generator that emits one uniform proof
for many cases may disable the linter it triggers for the whole generated file, with a comment
saying why (see `tools/gen_ts38321_ce.py`). Do not disable linters in hand-written files.
