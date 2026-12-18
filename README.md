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

- `FiveGLean.lean`: library entry point
- `FiveGLean/`: formalization modules
- `Main.lean`: demo executable

## Contributing

All repository content is written in English. See [CLAUDE.md](CLAUDE.md) for the project rules.
