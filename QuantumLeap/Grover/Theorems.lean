module

public import QuantumLeap.Grover.Defs
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Grover's search: main theorems

Throughout, `N = 2^n` and `f : Fin N → Bool` has `M = numMarked f` marked elements,
with `θ = angle N M`.

- (G1) `iterate_pow_apply_uniform`: `Gᵏ |s⟩ = cos ((2k+1) θ) |α⟩ + sin ((2k+1) θ) |β⟩`, with
  `|α⟩`, `|β⟩` the uniform superpositions over unmarked and marked elements.
  `run_groverCore` connects this to the semantics: before the measurement, the run is a point
  mass at `(Gᵏ |s⟩) |−⟩`, after `k` queries and elementary-gate budget `gateBudget n k`.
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

variable {N n : ℕ}

/-! ## Certified resource accounting -/

/-- Resource accounting is independent of the analytic correctness of Grover's rotations. -/
theorem exec_groverCore_resources (O : Gate (Reg n)) (k : ℕ)
    (ψ : PureState (Reg n)) (c : Cost) :
    ∃ φ, exec O (groverCore n k) (ψ, c) =
      PMF.pure ((), φ, c + ⟨k, gateBudget n k⟩) := by
  have hstep : ∀ ψ c, exec O (do
      QM.query
      QM.gate (diffusionImplementation n).toCostedGate) (ψ, c) =
      PMF.pure ((), (diffusionImplementation n).toGate.apply (O.apply ψ),
        c + ⟨1, ImplementedGate.diffusionCost n⟩) := by
    intro ψ c
    simp only [exec_bind, exec_query, PMF.pure_bind, exec_gate, diffusion_budget]
    congr 1
  simp only [groverCore, exec_bind, exec_gate, PMF.pure_bind]
  rw [exec_iterate O _ _ _ hstep]
  refine ⟨(fun φ => (diffusionImplementation n).toGate.apply (O.apply φ))^[k]
    ((preparation n).toGate.apply ψ), ?_⟩
  have hcost : c + Cost.ofGates (preparation n).toCostedGate.budget +
      k • (⟨1, ImplementedGate.diffusionCost n⟩ : Cost) = c + ⟨k, gateBudget n k⟩ := by
    ext <;> simp [Cost.ofGates, gateBudget, add_assoc]
  rw [hcost]
  rfl

/-- Final measurement preserves the resource budget for every oracle and initial state. -/
theorem run_grover_resources (O : Gate (Reg n)) (k : ℕ) (ψ : PureState (Reg n)) :
    ∃ φ : PureState (Reg n), run O (grover n k) ψ =
      φ.measure.map (fun x => (x.1, PureState.ket x, ⟨k, gateBudget n k⟩)) := by
  obtain ⟨φ, hφ⟩ := exec_groverCore_resources O k ψ 0
  refine ⟨φ, ?_⟩
  simp only [zero_add] at hφ
  simp only [run, grover, exec_bind, hφ, PMF.pure_bind, exec_measure, exec_pure]
  simp only [PMF.bind_map]
  rfl

/-- Every execution charges precisely the certified budget of the supplied constructions. -/
theorem gates_eq_of_mem_support (O : Gate (Reg n)) (k : ℕ) (ψ : PureState (Reg n)) :
    ∀ r ∈ (run O (grover n k) ψ).support, r.2.2.gates = gateBudget n k := by
  obtain ⟨φ, hφ⟩ := run_grover_resources O k ψ
  intro r hr
  rw [hφ, PMF.mem_support_map_iff] at hr
  obtain ⟨x, _, rfl⟩ := hr
  rfl

/-! ## (G1) State evolution -/

/-- **(G1)** After `k` Grover iterations the uniform superposition is
`cos ((2k+1) θ) |α⟩ + sin ((2k+1) θ) |β⟩`. -/
theorem iterate_pow_apply_uniform (f : Fin (2 ^ n) → Bool) (k : ℕ) :
    (((iterate n f) ^ k).apply (uniform n)).vec =
      (cos ((2 * k + 1) * angle (2 ^ n) (numMarked f)) : ℂ) • uniformOn (marked f)ᶜ +
        (sin ((2 * k + 1) * angle (2 ^ n) (numMarked f)) : ℂ) • uniformOn (marked f) := by
  sorry

/-- Before the final measurement, the run of `groverCore` is a point mass at `(Gᵏ |s⟩) |−⟩`,
after `k` queries and the certified elementary-gate budget `gateBudget n k`. -/
theorem run_groverCore (f : Fin (2 ^ n) → Bool) (k : ℕ) :
    run (bitOracle f) (groverCore n k) (initState n) =
      PMF.pure ((), (((iterate n f) ^ k).apply (uniform n)).tensor minusState,
        ⟨k, gateBudget n k⟩) := by
  sorry

/-! ## (G2) Success probability -/

/-- **(G2)** The output of `grover n k` is marked with probability `sin² ((2k+1) θ)`. -/
theorem successProb_eq (f : Fin (2 ^ n) → Bool) (k : ℕ) :
    successProb f k = ENNReal.ofReal (sin ((2 * k + 1) * angle (2 ^ n) (numMarked f)) ^ 2) := by
  sorry

/-! ## (G3) Correctness -/

/-- **(G3)** With `k* = ⌊π / (4θ)⌋` iterations, the output is marked with probability at least
`1 - M / N`. -/
theorem le_successProb_optimalIterations (f : Fin (2 ^ n) → Bool)
    (hM : 0 < numMarked f) :
    ENNReal.ofReal (1 - (numMarked f : ℝ) / (2 ^ n)) ≤
      successProb f (optimalIterations (2 ^ n) (numMarked f)) := by
  sorry

/-- **(G3)** For a unique marked element, the success probability is at least `1 - 1 / N`. -/
theorem le_successProb_optimalIterations_of_unique (f : Fin (2 ^ n) → Bool)
    (h : numMarked f = 1) :
    ENNReal.ofReal (1 - 1 / (2 ^ n : ℝ)) ≤ successProb f (optimalIterations (2 ^ n) 1) := by
  sorry

/-! ## (G4) Query complexity -/

/-- **(G4)** Every run of `grover n k`, for every oracle and initial state, makes exactly `k`
queries. -/
theorem queries_eq_of_mem_support (f : Fin (2 ^ n) → Bool) (k : ℕ)
    (ψ₀ : PureState (Reg n)) :
    ∀ r ∈ (run (bitOracle f) (grover n k) ψ₀).support, r.2.2.queries = k := by
  obtain ⟨φ, hφ⟩ := run_grover_resources (bitOracle f) k ψ₀
  intro r hr
  rw [hφ, PMF.mem_support_map_iff] at hr
  obtain ⟨x, _, rfl⟩ := hr
  rfl

/-- **(G4)** The query complexity of `grover n k` is `k`. -/
theorem queryComplexity_grover (n : ℕ) (k : ℕ) (ψ₀ : PureState (Reg n)) :
    queryComplexity (bitOracle (D := Dom n)) (grover n k) ψ₀ = k := by
  sorry

/-- **(G4)** `k* ≤ (π / 4) √(N / M)`. -/
theorem optimalIterations_le {M : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    (optimalIterations N M : ℝ) ≤ π / 4 * sqrt ((N : ℝ) / M) := by
  sorry

/-- **(G4)** Grover's algorithm with `k*` iterations makes at most `(π / 4) √(N / M)`
queries. -/
theorem queryComplexity_grover_optimalIterations_le (n : ℕ) {M : ℕ} (hM : 0 < M)
    (hMN : M ≤ 2 ^ n) :
    ∃ k : ℕ, queryComplexity (bitOracle (D := Dom n)) (grover n (optimalIterations (2 ^ n) M))
        (initState n) = k ∧ (k : ℝ) ≤ π / 4 * sqrt (((2 ^ n : ℕ) : ℝ) / M) :=
  ⟨_, queryComplexity_grover _ _ _, optimalIterations_le hM hMN⟩

/-- **(G4)** `k* ∈ O(√(N / M))` as `N → ∞`, for any number of marked elements `M = M(N)`
with `1 ≤ M ≤ N`. -/
theorem optimalIterations_isBigO (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 0 < M n ∧ M n ≤ n) :
    (fun n => (optimalIterations n (M n) : ℝ)) =O[atTop] fun n => sqrt ((n : ℝ) / M n) := by
  sorry

end QuantumLeap.Grover
