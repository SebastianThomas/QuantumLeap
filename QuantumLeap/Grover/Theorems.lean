module

public import QuantumLeap.Grover.Defs
public import QuantumLeap.Model.GenericGates
public import QuantumLeap.Model.QueryComplexity
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Grover's search: main theorems

Throughout, `N = 2^n` and `f : Fin N → Bool` has `M = numMarked f` marked elements,
with `θ = angle N M`.

- (G1) `iterate_pow_apply_uniform`: `Gᵏ |s⟩ = cos ((2k+1) θ) |α⟩ + sin ((2k+1) θ) |β⟩`, with
  `|α⟩`, `|β⟩` the uniform superpositions over unmarked and marked elements.
  `run_groverCore` connects this to the semantics: before the measurement, the run is a point
  mass at `(Gᵏ |s⟩) |−⟩`, after `k` queries and the gates `gateTrace n k`.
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

/-! ## Resource accounting -/

-- AI-generated (Claude): this section, restated with the recorded gates.

/-- The state and trace after `groverCore`, for every oracle and initial state. -/
theorem exec_groverCore (O : Gate (Reg n)) (k : ℕ) (ψ : PureState (Reg n)) (c : QMTrace (Reg n)) :
    exec O (groverCore n k) (ψ, c) =
      PMF.pure ((), (fun φ => (diffusionReg n).apply (O.apply φ))^[k] ((preparation n).apply ψ),
        c + ⟨k, gateTrace n k⟩) := by
  have hstep : ∀ ψ c, exec O (do
      QM.query
      QM.gate (diffusionReg n)) (ψ, c) =
      PMF.pure ((), (diffusionReg n).apply (O.apply ψ), c + ⟨1, [diffusionReg n]⟩) := by
    intro ψ c
    simp only [exec_bind, exec_query, PMF.pure_bind, exec_gate, add_assoc]
    rfl
  simp only [groverCore, exec_bind, exec_gate, PMF.pure_bind]
  rw [exec_iterate O _ _ _ hstep]
  have htrace : QMTrace.ofGate (preparation n) + k • (⟨1, [diffusionReg n]⟩ : QMTrace (Reg n)) =
      ⟨k, gateTrace n k⟩ := by
    refine QMTrace.ext ?_ ?_ <;> simp [QMTrace.ofGate, gateTrace]
  rw [add_assoc, htrace]

/-- Resource accounting is independent of the analytic correctness of Grover's rotations. -/
theorem exec_groverCore_resources (O : Gate (Reg n)) (k : ℕ)
    (ψ : PureState (Reg n)) (c : QMTrace (Reg n)) :
    ∃ φ, exec O (groverCore n k) (ψ, c) =
      PMF.pure ((), φ, c + ⟨k, gateTrace n k⟩) :=
  ⟨_, exec_groverCore O k ψ c⟩

/-- Final measurement adds nothing to the trace, for every oracle and initial state. -/
theorem run_grover_resources (O : Gate (Reg n)) (k : ℕ) (ψ : PureState (Reg n)) :
    ∃ φ : PureState (Reg n), run O (grover n k) ψ =
      φ.measure.map (fun x => (x.1, PureState.ket x, ⟨k, gateTrace n k⟩)) := by
  obtain ⟨φ, hφ⟩ := exec_groverCore_resources O k ψ 0
  refine ⟨φ, ?_⟩
  simp only [zero_add] at hφ
  simp only [run, grover, exec_bind, hφ, PMF.pure_bind, exec_pure]
  rw [exec_measure]
  simp only [PMF.bind_map]
  rfl

/-- Every execution applies exactly the non-oracle gates `gateTrace n k`. -/
theorem gates_eq_of_mem_support (O : Gate (Reg n)) (k : ℕ) (ψ : PureState (Reg n)) :
    ∀ r ∈ (run O (grover n k) ψ).support, r.2.2.gates = gateTrace n k := by
  obtain ⟨φ, hφ⟩ := run_grover_resources O k ψ
  intro r hr
  rw [hφ, PMF.mem_support_map_iff] at hr
  obtain ⟨x, _, rfl⟩ := hr
  rfl

/-! ## (G1) State evolution -/

theorem diffusion_eq_reflection (n : ℕ) :
    diffusion n = Gate.reflection (uniform n) := by
  simp only [diffusion, QubitGate.diffusion, Gate.reflection, nsmul_eq_mul, Nat.cast_ofNat]
  sorry

theorem sin_angle (f : Fin (2 ^ n) → Bool) :
    sin (angle (2 ^ n) (numMarked f)) = sqrt ((marked f).card / 2 ^ n) := by
  rw [angle, sin_arcsin (neg_one_lt_zero.le.trans (sqrt_nonneg _)), numMarked, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [sqrt_le_one, div_le_one (by positivity), Nat.cast_le]
  exact card_finset_fin_le _

theorem cos_angle (f : Fin (2 ^ n) → Bool) :
    cos (angle (2 ^ n) (numMarked f)) = sqrt ((marked f)ᶜ.card / 2 ^ n) := by
  rw [angle, cos_arcsin, sq_sqrt (by positivity), one_sub_div (by positivity), numMarked,
    Finset.card_compl, Fintype.card_fin, Nat.cast_sub (card_finset_fin_le _), Nat.cast_pow,
    Nat.cast_ofNat]

theorem uniform_eq (f : Fin (2 ^ n) → Bool) :
    (uniform n).vec =
      (cos (angle (2 ^ n) (numMarked f)) : ℂ) • uniformOn (marked f)ᶜ +
        (sin (angle (2 ^ n) (numMarked f)) : ℂ) • uniformOn (marked f) := by
  rw [cos_angle, sin_angle]
  change uniformOn Finset.univ = _
  ext x
  by_cases hx : x ∈ marked f
  · simp [uniformOn, hx, div_mul_eq_mul_div, Finset.ne_empty_of_mem hx]
  · simp [uniformOn, hx, div_mul_eq_mul_div, Finset.ne_empty_of_mem (Finset.mem_compl.mpr hx)]

theorem phaseOracle_marked (f : Fin (2 ^ n) → Bool) :
    (phaseOracle f).applyVec (uniformOn (marked f)) = -uniformOn (marked f) := by
  ext x
  change (Matrix.diagonal _).mulVec _ x = _
  rw [Matrix.mulVec_diagonal]
  by_cases h : f x
  · simp only [ite_mul, neg_mul, one_mul, PiLp.neg_apply, ite_eq_left_iff, Bool.not_eq_true]
    intros x
    rw [h] at x
    contradiction
  · simp only [ite_mul, neg_mul, one_mul, PiLp.neg_apply, ite_eq_left_iff, Bool.not_eq_true]
    intros h
    simp_all [uniformOn, marked]

theorem phaseOracle_unmarked (f : Fin (2 ^ n) → Bool) :
    (phaseOracle f).applyVec (uniformOn (marked f)ᶜ) = uniformOn (marked f)ᶜ := by
  ext x
  change (Matrix.diagonal _).mulVec _ x = _
  rw [Matrix.mulVec_diagonal]
  by_cases h : f x
  · simp only [ite_mul, neg_mul, one_mul, ite_eq_right_iff]
    intros h
    simp_all [uniformOn, marked]
  · simp only [ite_mul, neg_mul, one_mul, ite_eq_right_iff]
    intros x
    rw [x] at h
    contradiction

theorem inner_uniform_uniformOn (S : Finset (Fin (2 ^ n))) :
    inner ℂ (uniform n).vec (uniformOn S) = (sqrt (S.card / 2 ^ n) : ℂ) := by
  change inner ℂ (uniformOn Finset.univ) (uniformOn S) = _
  simp only [PiLp.inner_apply, uniformOn]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, RCLike.inner_apply, map_inv₀, Complex.conj_ofReal, ite_mul, zero_mul,
    Finset.sum_ite_mem, Finset.subset_univ, inf_of_le_right, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_nonneg, sqrt_div, Complex.ofReal_div]
  rw [← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
  norm_cast
  congr
  exact div_sqrt

theorem iterate_applyVec (f : Fin (2 ^ n) → Bool) (φ : ℝ) :
    (iterate n f).applyVec
        ((cos φ : ℂ) • uniformOn (marked f)ᶜ + (sin φ : ℂ) • uniformOn (marked f)) =
      (cos (φ + 2 * angle (2 ^ n) (numMarked f)) : ℂ) • uniformOn (marked f)ᶜ +
        (sin (φ + 2 * angle (2 ^ n) (numMarked f)) : ℂ) • uniformOn (marked f) := by
  rw [iterate, diffusion_eq_reflection, Gate.mul_applyVec, Gate.applyVec_add, Gate.applyVec_smul,
    Gate.applyVec_smul, phaseOracle_unmarked, phaseOracle_marked, Gate.reflection_applyVec,
    inner_add_right, inner_smul_right, inner_smul_right, inner_neg_right,
    inner_uniform_uniformOn, inner_uniform_uniformOn, ← cos_angle, ← sin_angle, uniform_eq f]
  ext x
  simp [Complex.cos_add, Complex.sin_add, Complex.cos_two_mul, Complex.sin_two_mul]
  linear_combination (-2 * Complex.sin φ * uniformOn (marked f) x) *
    Complex.cos_sq_add_sin_sq (angle (2 ^ n) (numMarked f))

/-! **(G1).2** -/
/-- A Hadamard on every wire sends `|0⟩` to `|s⟩`. -/
theorem onEach_hadamard_apply_zero (n : ℕ) :
    (QubitGate.onEach QubitGate.hadamard n).apply (PureState.ket (0 : Fin (2 ^ n))) =
      uniform n := by
  sorry

/-- `X; H` sends `|0⟩` to `|−⟩`. -/
theorem hadamard_bitFlip_apply_zero :
    (QubitGate.hadamard * QubitGate.bitFlip).apply (PureState.ket (0 : Fin 2)) = minusState := by
  ext b
  rw [Gate.mul_apply, QubitGate.bitFlip, Gate.ofPerm_apply_ket, Gate.apply_ket]
  fin_cases b <;> simp [QubitGate.hadamard, minusState, minusVec]

/-- The initial state as a tensor product. -/
theorem initState_eq_tensor (n : ℕ) :
    initState n = (PureState.ket (0 : Fin (2 ^ n))).tensor (PureState.ket (0 : Fin 2)) :=
  (PureState.ket_tensor_ket _ _).symm

/-- Preparation sends `|0⟩|0⟩` to `|s⟩|−⟩`. -/
theorem preparation_apply_initState (n : ℕ) :
    (preparation n).apply (initState n) = (uniform n).tensor minusState := by
  rw [initState_eq_tensor, preparation, Gate.tensor_apply_tensor,
    onEach_hadamard_apply_zero, hadamard_bitFlip_apply_zero]

/-- On `|ψ⟩|−⟩`, one oracle query and diffusion act as the Grover iterate on `|ψ⟩`. -/
theorem iteration_apply_tensor_minus (f : Fin (2 ^ n) → Bool) (ψ : PureState (Dom n)) :
    (diffusionReg n).apply ((bitOracle f).apply (ψ.tensor minusState)) =
      ((iterate n f).apply ψ).tensor minusState := by
  rw [bitOracle_apply_tensor_minus, diffusionReg, Gate.tensor_apply_tensor, Gate.one_apply,
    iterate, Gate.mul_apply]

/-- On `|ψ⟩|−⟩`, `k` rounds of query and diffusion act as `Gᵏ` on `|ψ⟩`. -/
theorem iterations_apply_tensor_minus (f : Fin (2 ^ n) → Bool) (k : ℕ) (ψ : PureState (Dom n)) :
    (fun φ => (diffusionReg n).apply ((bitOracle f).apply φ))^[k] (ψ.tensor minusState) =
      (((iterate n f) ^ k).apply ψ).tensor minusState := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, pow_zero, Gate.one_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, iteration_apply_tensor_minus, pow_succ', Gate.mul_apply]

/-- **(G1)** After `k` Grover iterations the uniform superposition is
`cos ((2k+1) θ) |α⟩ + sin ((2k+1) θ) |β⟩`. -/
theorem iterate_pow_apply_uniform (f : Fin (2 ^ n) → Bool) (k : ℕ) :
    (((iterate n f) ^ k).apply (uniform n)).vec =
      (cos ((2 * k + 1) * angle (2 ^ n) (numMarked f)) : ℂ) • uniformOn (marked f)ᶜ +
        (sin ((2 * k + 1) * angle (2 ^ n) (numMarked f)) : ℂ) • uniformOn (marked f) := by
  induction k with
  | zero =>
    simp only [pow_zero, Gate.one_apply, CharP.cast_eq_zero, mul_zero, zero_add, one_mul,
      Complex.ofReal_cos, Complex.ofReal_sin]
    rw [uniform_eq] -- this is uniform_eq, after simp
    · simp only [Complex.ofReal_cos, Complex.ofReal_sin]
      rfl
  | succ k ih =>
    rw [pow_succ', Gate.mul_apply, Gate.apply_coe, ih, iterate_applyVec, ← add_mul,
      add_right_comm, ← mul_add_one, ← Nat.cast_succ]

/-- **(G1).2** Before the final measurement, the run of `groverCore` is a point mass at
`(Gᵏ |s⟩) |−⟩`, after `k` queries and the gates `gateTrace n k`. -/
theorem run_groverCore (f : Fin (2 ^ n) → Bool) (k : ℕ) :
    run (bitOracle f) (groverCore n k) (initState n) =
      PMF.pure ((), (((iterate n f) ^ k).apply (uniform n)).tensor minusState,
        ⟨k, gateTrace n k⟩) := by
  rw [run, exec_groverCore, preparation_apply_initState, iterations_apply_tensor_minus, zero_add]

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
