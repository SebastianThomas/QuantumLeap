module

public import QuantumLeap.Model.QM
public import Mathlib.Data.ENat.Lattice

/-!
# Query complexity

`queryComplexity O P ψ₀` is the worst-case number of queries of `P` over all oracles in the
family `O` and all runs with positive probability.

CSLib's classical query framework (`Cslib.FreeM.countQueries`) counts queries along the path
fixed by a deterministic, stateless oracle. It does not apply here: a quantum query returns no
classical answer, and the path through the program depends on random measurement outcomes.
-/

@[expose] public section

namespace QuantumLeap

open Cslib.Quantum

variable {R : Register} {α : Type}

/-- The worst-case number of queries of `P` from `ψ₀`, over all oracles `O i` of the family `O`
and all runs with positive probability. It is `⊤` if the number is unbounded. -/
noncomputable def queryComplexity {ι : Type*} (O : ι → Gate R) (P : QM R α) (ψ₀ : PureState R) :
    ℕ∞ :=
  ⨆ (i : ι) (r ∈ (run (O i) P ψ₀).support), (r.2.2.queries : ℕ∞)

theorem queryComplexity_le_iff {ι : Type*} (O : ι → Gate R) (P : QM R α) (ψ₀ : PureState R)
    (k : ℕ∞) :
    queryComplexity O P ψ₀ ≤ k ↔ ∀ i, ∀ r ∈ (run (O i) P ψ₀).support, (r.2.2.queries : ℕ∞) ≤ k := by
  simp [queryComplexity]

end QuantumLeap
