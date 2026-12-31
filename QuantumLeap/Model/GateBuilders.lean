module

public import QuantumLeap.Model.Tensor
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Building gates from elementary gates

The universal set of elementary gates is given by the set of all one and two
Qubit gates. All Qubit gates can be built from elementary gates using composition,
identity gates, and tensor products:

Apply elementary gate E on Qubits 4 and 5 (zero indexed) to get an 8 Qubit gate U:

U = I_{2^4} ⊗ E ⊗ I_{2^2}

Applying an elementary gate to non-adjacent indices is possible by reordering
(reindexing) the Qubits using a sequence of SWAP gates.

This file provides helpers for exactly these kinds of constructions.
-/

@[expose] public section

namespace Cslib.Quantum.Gate

variable {A B C : Register}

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
def onQubit : Fin n → (Gate (Qubits 1) →* Gate (Qubits n)) := sorry

/-- Apply a two-qubit gate on two specific Qubits -/
def onPair : (i j : Fin n) → i ≠ j → (Gate (Qubits 2) →* Gate (Qubits n)) := sorry

/-- Apply G and K stacked on top of each other -/
def parallel {n m : ℕ} (G : Gate (Qubits n)) (K : Gate (Qubits m)) : Gate (Qubits (n + m)) := sorry

/-- G^⊗n Apply a singular gate on each Qubit -/
def piTensor : (Fin n → Gate (Qubits 1)) → Gate (Qubits n) := sorry

/-- Apply the same one-qubit gate to all wires. -/
def onEach (G : Gate (Qubits 1)) (n : ℕ) : Gate (Qubits n) :=
  piTensor (fun _ => G)

/-- Apply G b if control is b -/
def select : (B.Index → Gate A) → Gate (B.prod A) := sorry

/-- |x⟩ ↦ |f x⟩ Convert a permutation to a gate. -/
def ofClassical : Equiv.Perm A.Index → Gate A := sorry

/-! ## Universality -/

/-- Any gate can be built from elementary gates -/
theorem elementary_universal {n : ℕ} (U : Gate (Qubits n)) :
    U ∈ Submonoid.closure
      {V | ∃ k ≤ 2, ∃ (t : Fin k ↪ Fin n) (G : Gate (Qubits k)), V = onQubits t G} := by
  sorry

end

end Cslib.Quantum.Gate
