# 5G-Lean

Formalisation de l'entièreté d'un réseau 5G en Lean 4.

## Prérequis

- [elan](https://github.com/leanprover/elan) (installe la version de Lean indiquée dans `lean-toolchain`)

Le projet dépend de [Mathlib](https://github.com/leanprover-community/mathlib4) (tag `v4.37.0`, Lean v4.37.0).

## Compiler

```
lake exe cache get   # télécharge Mathlib précompilé (à faire une fois)
lake build
```

Pour éditer, utiliser VS Code avec l'extension « Lean 4 » (`leanprover.lean4`).

## Structure

- `FiveGLean.lean` : point d'entrée de la bibliothèque
- `FiveGLean/` : modules de la formalisation
- `Main.lean` : exécutable de démonstration
