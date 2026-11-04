# QuantumLeap

Lean 4 project on Lean / Mathlib / CsLib `v4.35.0`.

## Setup

```bash
lake exe cache get   # download prebuilt Mathlib (never build Mathlib from source)
lake build
```

CsLib has no binary cache, but only the CsLib modules you import get compiled (a few seconds).

## Conventions

- Files use the module system (`module` / `public import`). Put declarations meant
  for other files inside `@[expose] public section … end`.
- Import specific Mathlib modules (e.g. `Mathlib.Tactic`, `Mathlib.Analysis.…`),
  not all of `Mathlib`, to keep editor reloads fast.

## Upgrading

Bump `rev` for both `mathlib` and `cslib` in `lakefile.toml` to the same new tag, set
`lean-toolchain` to the matching `leanprover/lean4:<tag>`, then:

```bash
lake update   # also fetches the Mathlib cache
```
