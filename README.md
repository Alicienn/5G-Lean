# 5G-Lean

Formalisation de l'entièreté d'un réseau 5G en Lean 4.

## Prérequis

- [elan](https://github.com/leanprover/elan) (installe la version de Lean indiquée dans `lean-toolchain`)

## Compiler

```
lake build
```

## Structure

- `FiveGLean.lean` : point d'entrée de la bibliothèque
- `FiveGLean/` : modules de la formalisation
- `Main.lean` : exécutable de démonstration
