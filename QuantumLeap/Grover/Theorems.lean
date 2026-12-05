module

public import QuantumLeap.Grover.Defs
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Grover's search: main theorems

Throughout, `f : Fin N → Bool` has `M = numMarked f` marked elements and `θ = angle N M`.

- (G1) `iterate_pow_apply_uniform`: `Gᵏ |s⟩ = cos ((2k+1) θ) |α⟩ + sin ((2k+1) θ) |β⟩`, with
  `|α⟩`, `|β⟩` the uniform superpositions over unmarked and marked elements.
  `run_groverCore` connects this to the semantics: before the measurement, the run is a point
  mass at `(Gᵏ |s⟩) |−⟩`, after `k` queries and `k + 1` gates.
- (G2) `successProb_eq`: the output is marked with probability `sin² ((2k+1) θ)`.
- (G3) `le_successProb_optimalIterations`: with `k* = ⌊π / (4θ)⌋` iterations it is at least
  `1 - M / N`.
- (G4) `queries_eq_of_mem_support`, `queryComplexity_grover`: every run makes exactly `k`
  queries. `optimalIterations_le`, `optimalIterations_isBigO`: `k* ≤ (π / 4) √(N / M)`, so
  `k* ∈ O(√(N / M))`.
-/

@[expose] public section

namespace QuantumLeap.Grover

open Cslib.Quantum Real Filter Asymptotics

variable {N : ℕ}

/-! ## (G1) State evolution -/

/-- **(G1)** After `k` Grover iterations the uniform superposition is
`cos ((2k+1) θ) |α⟩ + sin ((2k+1) θ) |β⟩`. -/
theorem iterate_pow_apply_uniform [NeZero N] (f : Fin N → Bool) (k : ℕ) :
    (((iterate N f) ^ k).apply (uniform N)).vec =
      (cos ((2 * k + 1) * angle N (numMarked f)) : ℂ) • uniformOn (marked f)ᶜ +
        (sin ((2 * k + 1) * angle N (numMarked f)) : ℂ) • uniformOn (marked f) := by
  sorry

/-- Before the final measurement, the run of `groverCore` is a point mass at `(Gᵏ |s⟩) |−⟩`,
after `k` queries and `k + 1` gates. -/
theorem run_groverCore [NeZero N] (f : Fin N → Bool) (k : ℕ) :
    run (bitOracle f) (groverCore N k) (initState N) =
      PMF.pure ((), (((iterate N f) ^ k).apply (uniform N)).tensor minusState, ⟨k, k + 1⟩) := by
  sorry

/-! ## (G2) Success probability -/

/-- **(G2)** The output of `grover N k` is marked with probability `sin² ((2k+1) θ)`. -/
theorem successProb_eq [NeZero N] (f : Fin N → Bool) (k : ℕ) :
    successProb f k = ENNReal.ofReal (sin ((2 * k + 1) * angle N (numMarked f)) ^ 2) := by
  sorry

/-! ## (G3) Correctness -/

/-- **(G3)** With `k* = ⌊π / (4θ)⌋` iterations, the output is marked with probability at least
`1 - M / N`. -/
theorem le_successProb_optimalIterations [NeZero N] (f : Fin N → Bool)
    (hM : 0 < numMarked f) :
    ENNReal.ofReal (1 - (numMarked f : ℝ) / N) ≤
      successProb f (optimalIterations N (numMarked f)) := by
  sorry

/-- **(G3)** For a unique marked element, the success probability is at least `1 - 1 / N`. -/
theorem le_successProb_optimalIterations_of_unique [NeZero N] (f : Fin N → Bool)
    (h : numMarked f = 1) :
    ENNReal.ofReal (1 - 1 / (N : ℝ)) ≤ successProb f (optimalIterations N 1) := by
  sorry

/-! ## (G4) Query complexity -/

/-- **(G4)** Every run of `grover N k`, for every oracle and initial state, makes exactly `k`
queries. -/
theorem queries_eq_of_mem_support [NeZero N] (f : Fin N → Bool) (k : ℕ)
    (ψ₀ : PureState (Reg N)) :
    ∀ r ∈ (run (bitOracle f) (grover N k) ψ₀).support, r.2.2.queries = k := by
  sorry

/-- **(G4)** The query complexity of `grover N k` is `k`. -/
theorem queryComplexity_grover [NeZero N] (k : ℕ) (ψ₀ : PureState (Reg N)) :
    queryComplexity (bitOracle (D := Dom N)) (grover N k) ψ₀ = k := by
  sorry

/-- **(G4)** `k* ≤ (π / 4) √(N / M)`. -/
theorem optimalIterations_le {M : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    (optimalIterations N M : ℝ) ≤ π / 4 * sqrt ((N : ℝ) / M) := by
  sorry

/-- **(G4)** Grover's algorithm with `k*` iterations makes at most `(π / 4) √(N / M)`
queries. -/
theorem queryComplexity_grover_optimalIterations_le [NeZero N] {M : ℕ} (hM : 0 < M)
    (hMN : M ≤ N) :
    ∃ k : ℕ, queryComplexity (bitOracle (D := Dom N)) (grover N (optimalIterations N M))
        (initState N) = k ∧ (k : ℝ) ≤ π / 4 * sqrt ((N : ℝ) / M) :=
  ⟨_, queryComplexity_grover _ _, optimalIterations_le hM hMN⟩

/-- **(G4)** `k* ∈ O(√(N / M))` as `N → ∞`, for any number of marked elements `M = M(N)`
with `1 ≤ M ≤ N`. -/
theorem optimalIterations_isBigO (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 0 < M n ∧ M n ≤ n) :
    (fun n => (optimalIterations n (M n) : ℝ)) =O[atTop] fun n => sqrt ((n : ℝ) / M n) := by
  sorry

end QuantumLeap.Grover
