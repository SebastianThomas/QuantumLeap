module

public import QuantumLeap.Vendor.PR689.State
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Measurement in the computational basis

`PureState.measure ψ` is the outcome distribution of measuring `ψ` in the computational basis:
by the Born rule, outcome `x` has probability `‖ψ x‖ ^ 2`. After outcome `x` the state collapses
to `ket x`; this is done by the semantics of the quantum monad (`QuantumLeap.QM`), not here.
-/

@[expose] public section

namespace Cslib.Quantum.PureState

open scoped ENNReal

variable {R : Register}

noncomputable section

/-- Born-rule probability of outcome `x` when measuring `ψ` in the computational basis. -/
def prob (ψ : PureState R) (x : R.Index) : ℝ≥0∞ :=
  ENNReal.ofReal (‖ψ x‖ ^ 2)

/-- The Born-rule probabilities sum to one, since `ψ` is a unit vector. -/
theorem sum_prob (ψ : PureState R) : ∑ x, ψ.prob x = 1 := by
  have h := ψ.norm_eq_one
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  unfold prob
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · rw [ENNReal.ofReal_eq_one]
    exact h
  intros i hi
  exact sq_nonneg _

/-- The outcome distribution of measuring `ψ` in the computational basis. -/
def measure (ψ : PureState R) : PMF R.Index :=
  PMF.ofFintype ψ.prob ψ.sum_prob

@[simp]
theorem measure_apply (ψ : PureState R) (x : R.Index) :
    ψ.measure x = ENNReal.ofReal (‖ψ x‖ ^ 2) :=
  rfl

/-- Measuring a basis ket gives its label with certainty. -/
theorem measure_ket (x : R.Index) : (ket x).measure = PMF.pure x := by
  ext y
  rw [measure_apply, PMF.pure_apply, ket_apply]
  by_cases y = x
  · simp_all
  · simp_all

end

end Cslib.Quantum.PureState
