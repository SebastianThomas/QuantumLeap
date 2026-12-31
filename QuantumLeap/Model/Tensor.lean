module

public import QuantumLeap.Vendor.PR689.Gate
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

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



/-!
# Building gates from elementary gates.

The universal set of elementary gates is given by the set of all one and two
Qubit gates. All Qubit gates can be build from elementary gates using composition
and identity gates and tensor products:

Apply elementary gate E on Qubits 4 and 5 (zero indexed) to get a 8 Qubit gate U:

U = I_{2^4} ⊗ E ⊗ I_{2^2}

Applying an elementary gate to non-adjacent indices is possible by reordering
(reindexing) the Qubits using a sequence of SWAP gates.

This section provides helpers for exactly these kinds of constructions.

-/
noncomputable section

variable {k n : ℕ}

/-! ## Low level helpers -/

/-- Apply a gate on a reordered register -/
def reindex : (A.Index ≃ B.Index) → (Gate A →* Gate B) := sorry
-- ofUnitary ((G : HilbertOperator R).submatrix e.symm e.symm)
--     (Matrix.submatrix_equiv_mem_unitary.mpr G.unitary)

-- @[simp]
-- theorem reindex_apply (e : A.Index ≃ B.Index) (G : Gate A) (i j : B.Index) :
--     G.reindex e i j = G (e.symm i) (e.symm j) := rfl

/-- Given a split of the Qubits apply the gate to the first part -/
def onPart : (C.Index ≃ A.Index × B.Index) → (Gate A →* Gate C) := sorry

/-- Convert a Qubit base vector to its binary representation -/
def qubitBin : (n : ℕ) → (Qubits n).Index ≃ (Fin n → Fin 2) := sorry

/-- Create a split from an index set -/
def splitBits : (t : Fin k ↪ Fin n) →
  (Fin n → Fin 2) ≃ (Fin k → Fin 2) × ({i // i ∉ Set.range t} → Fin 2) := sorry

-- AI-generated (Claude): `qubitPairEquiv` and `parallel`, moved here from `QubitGates.lean`;
-- `parallel` is now built from `onPart`.
/-- Canonical big-endian identification of two blocks of qubits with their concatenation. -/
def qubitPairEquiv (n m : ℕ) :
    ((Qubits n).prod (Qubits m)).Index ≃ (Qubits (n + m)).Index :=
  finProdFinEquiv.trans (finCongr (Nat.pow_add 2 n m).symm)

/-! ## High level builders -/

/-- Apply a gate on the Qubits Fin k ↪ Fin n maps to -/
def onQubits : (Fin k ↪ Fin n) → (Gate (Qubits k) →* Gate (Qubits n)) := sorry

/-- Apply a singular gate on a specific Qubit -/
def onQubit : Fin n → (Gate (Qubits 1) →* Gate (Qubits n)):= sorry

/-- Apply a two-qubit gate on two specific Qubits -/
def onPair : (i j : Fin n) → i ≠ j → (Gate (Qubits 2) →* Gate (Qubits n)):= sorry

/-- Apply G and K stacked on top of each other -/
def parallel {n m : ℕ} (G : Gate (Qubits n)) (K : Gate (Qubits m)) : Gate (Qubits (n + m)) := sorry

/-- G^⊗n Apply a singular gate on each Qubit -/
def piTensor : (Fin n → Gate (Qubits 1)) → Gate (Qubits n)    := sorry

/-- Apply G b if control is b -/
def select : (B.Index → Gate A) → Gate (B.prod A)       :=sorry

/-- |x⟩ ↦ |f x⟩ Convert a permutation to a gate. -/
def ofClassical : Equiv.Perm A.Index → Gate A := sorry


/-! ## Universality-/

/-- any gate can be build from elementary gates -/
theorem elementary_universal {n : ℕ} (U : Gate (Qubits n)) :
    U ∈ Submonoid.closure
      {V | ∃ k ≤ 2, ∃ (t : Fin k ↪ Fin n) (G : Gate (Qubits k)), V = onQubits t G} := by
  sorry

end
end Gate

end Cslib.Quantum
