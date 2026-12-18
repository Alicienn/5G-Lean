# 5G-Lean

A complete formalization of a 5G network in Lean 4.

## Requirements

- [elan](https://github.com/leanprover/elan) (installs the Lean version given in `lean-toolchain`)

The project depends on [Mathlib](https://github.com/leanprover-community/mathlib4) (tag `v4.37.0`, Lean v4.37.0).

## Build

```
lake exe cache get   # download precompiled Mathlib (once)
lake build
```

## Layout

- `FiveGLean.lean`: library entry point; `FiveGLean/`: formalization modules
- `Audit.lean`: `lake exe audit`, checks axioms and exports requirement links
- `specs/`: scope (`scope.toml`) and frozen Release 19 versions (`specs.lock`)
- `tools/`: download, conversion and requirement extraction (see `tools/README.md`)
- `docs/`: documentation, starting with `docs/README.md` and `docs/MAP.md`
- `review/`: review prompts and reports
- `ambiguities.md`: ambiguities and errors found in the specifications

## Contributing

All repository content is written in English. See [CLAUDE.md](CLAUDE.md) for the project rules.
