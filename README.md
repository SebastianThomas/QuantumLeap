# QuantumLeap

Lean 4 project on Lean / Mathlib / CsLib `v4.36.0`, built from the
[FAA2026 course project template](https://github.com/sorrachai/FAA2026_project).
We use our own library name, `QuantumLeap`, instead of the template's `FAA2026`.

## Course updates

Once per clone, add the template as the `upstream` remote:

```bash
git remote add upstream https://github.com/sorrachai/FAA2026_project.git
```

Then pull later course updates with:

```bash
git pull upstream main
```

## Setup

```bash
lake exe cache get   # download prebuilt Mathlib (never build Mathlib from source)
lake build
```

CsLib has no binary cache, but only the CsLib modules you import get compiled (a few seconds).

### Git hooks

Enable the repo's hooks once per clone:

```bash
git config core.hooksPath .githooks
```

- **pre-commit** runs `scripts/lint.sh` on the staged `.lean` files: whitespace checks
  (trailing spaces, tabs, CRLF, final newline), then each file is elaborated with
  Mathlib's style linters on (line length, unused variables/tactics, `simp` style, …).
  Any error or warning fails the commit, except `sorry`, which is shown but allowed.
- **pre-push** runs `lake build` and `lake lint` (Batteries' declaration linters:
  unused arguments, missing docstrings on `def`s, syntactic tautologies, …).

CI runs the same checks. Useful variants:

```bash
scripts/lint.sh                      # lint every .lean file in the repo
```

```bash
NO_SORRY=1 scripts/lint.sh           # also treat `sorry` as a failure
```

```bash
git commit --no-verify               # skip the hook for a WIP commit
```

The Mathlib linters run only in the hook and CI, not in the editor, to keep editing fast.
To silence one locally, use the `set_option linter.… false` it names, or `@[nolint …]`
for `lake lint` findings.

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
