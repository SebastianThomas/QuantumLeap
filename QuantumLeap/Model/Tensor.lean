module

public import QuantumLeap.Vendor.PR689.Gate
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor products of states and gates

PR #689 defines the product register `Register.prod` but no tensor products. We add them here:

- `StateVector.tensor v w`: the vector `(v ⊗ w) (x, y) = v x * w y`.
- `PureState.tensor ψ φ`: the same on pure states.
- `Gate.tensor G K`: the Kronecker product `G ⊗ₖ K` of two gates.

These extend the vendored types, so they live in the `Cslib.Quantum` namespace for dot notation.
-/

@[expose] public section

namespace Cslib.Quantum

open scoped Kronecker

variable {A B C : Register}

namespace StateVector

noncomputable section

/-- Tensor product of raw state vectors: `(v ⊗ w) (x, y) = v x * w y`. -/
def tensor (v : StateVector A) (w : StateVector B) : StateVector (A.prod B) :=
  WithLp.toLp 2 fun i => v i.1 * w i.2

@[simp]
theorem tensor_apply (v : StateVector A) (w : StateVector B) (x : A.Index) (y : B.Index) :
    tensor v w (x, y) = v x * w y :=
  rfl

/-- The norm is multiplicative on tensor products. -/
theorem norm_tensor (v : StateVector A) (w : StateVector B) :
    ‖tensor v w‖ = ‖v‖ * ‖w‖ := by
  rw [tensor]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  rw [← Real.sqrt_mul]
  · simp only [Finset.sum_mul_sum]
    congr 1
    simp only [Complex.norm_mul, mul_pow]
    apply Fintype.sum_prod_type
  · simp [Finset.sum_nonneg]
end

end StateVector

namespace PureState

noncomputable section

/-- Tensor product of pure states. -/
def tensor (ψ : PureState A) (φ : PureState B) : PureState (A.prod B) :=
  ofVec (StateVector.tensor ψ φ) (by
    rw [StateVector.norm_tensor, ψ.norm_eq_one, φ.norm_eq_one, one_mul])

@[simp]
theorem tensor_apply (ψ : PureState A) (φ : PureState B) (x : A.Index) (y : B.Index) :
    ψ.tensor φ (x, y) = ψ x * φ y :=
  rfl

/-- Basis kets are tensor products of basis kets. -/
theorem ket_tensor_ket (x : A.Index) (y : B.Index) :
    (ket x).tensor (ket y) = ket (R := A.prod B) (x, y) := by
  ext ⟨a, b⟩
  rw [tensor_apply, ket_apply, ket_apply]
  erw [ket_apply]
  by_cases hax : a = x
  · by_cases hby : b = y
    · simp_all only [↓reduceIte, mul_one, left_eq_ite_iff, one_ne_zero, imp_false, not_not]
      rfl
    · simp_all only [↓reduceIte, mul_zero, right_eq_ite_iff, zero_ne_one, imp_false]
      intros h
      have hnby := congrArg Prod.snd h
      contradiction
  · simp_all only [↓reduceIte, mul_ite, mul_one, mul_zero, ite_self, right_eq_ite_iff, zero_ne_one,
      imp_false]
    intros h
    have hnax := congrArg Prod.fst h
    contradiction

end

end PureState

namespace Gate

noncomputable section

/-- Tensor (Kronecker) product of gates, acting on the product register. -/
def tensor (G : Gate A) (K : Gate B) : Gate (A.prod B) :=
  ofUnitary ((G : HilbertOperator A) ⊗ₖ (K : HilbertOperator B))
    (Matrix.kronecker_mem_unitary G.unitary K.unitary)

/-- A tensor product of gates acts factorwise on a tensor product of states. -/
theorem tensor_apply_tensor (G : Gate A) (K : Gate B) (ψ : PureState A) (φ : PureState B) :
    (G.tensor K).apply (ψ.tensor φ) = (G.apply ψ).tensor (K.apply φ) := by
  ext ⟨a, b⟩
  change ∑ j : A.Index × B.Index, (G a j.1 * K b j.2) * (ψ j.1 * φ j.2) =
    (∑ i, G a i * ψ i) * (∑ j, K b j * φ j)
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  simp only [mul_mul_mul_comm]

end

end Gate

end Cslib.Quantum
