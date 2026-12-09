/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

/-
Vendored from CsLib pull request #689 (https://github.com/leanprover/cslib/pull/689),
commit af1eb55e5a2778d7f363bb3b93fa9a723977ae6b.
Modified for QuantumLeap: import paths; comment on `Register.prod` (AI-generated edit).
See README.md, "Third-party code".
-/

module

public import Cslib.Init
public import Mathlib.Data.Fintype.Prod

/-!
# Finite quantum registers

`Register` is the finite-dimensional basis interface shared by states, gates,
operators, measurements, and circuits.  `Qubits n` is the specialization whose
basis labels are the current big-endian `Fin (2^n)` computational basis.
-/

@[expose] public section

namespace Cslib.Quantum

/-- A finite-dimensional quantum register. -/
structure Register where
  /-- Basis labels for the register. -/
  Index : Type
  /-- The basis is finite. -/
  fintype : Fintype Index
  /-- Basis labels have decidable equality. -/
  decEq : DecidableEq Index

attribute [instance] Register.fintype Register.decEq

namespace Register

/- QuantumLeap note (AI-generated; see README, "Third-party code"):
`prod` is a plain `def`, so `(prod R S).Index` equals `R.Index × S.Index` only at default
transparency. A tuple `(x, y)` elaborates as an index, but `rw`/`simp` then reject terms like
`PureState.ket (x, y)` (`rw` fails to find its pattern: "not type-correct under the implicit
transparency level"). Workaround: build indices with
`def pair (x : R.Index) (y : S.Index) : (prod R S).Index := (x, y)`.
Making `prod` `@[reducible]` also fixes it. -/

/-- Product/tensor register. -/
def prod (left right : Register) : Register := by
  letI : Fintype left.Index := left.fintype
  letI : DecidableEq left.Index := left.decEq
  letI : Fintype right.Index := right.fintype
  letI : DecidableEq right.Index := right.decEq
  exact
    { Index := left.Index × right.Index
      fintype := inferInstance
      decEq := inferInstance }

end Register

/-- The `n`-qubit register with big-endian computational basis labels. -/
abbrev Qubits (n : Nat) : Register where
  Index := Fin (2 ^ n)
  fintype := inferInstance
  decEq := inferInstance

end Cslib.Quantum
