module

public import QuantumLeap.Model.Tensor
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Explicit gate implementations

`ImplementedGate R` records a construction from arbitrary one- and two-qubit unitaries.
Sequential and tensor composition add the numbers of elementary applications; identities
cost zero. `join` and `split` only change the canonical big-endian grouping of qubits.

`cost` counts elementary applications and `toGate` gives the implemented unitary matrix.
Certified budgets and conversion to `CostedGate` are defined in `Model/CostedGate.lean`.
-/

@[expose] public section

namespace Cslib.Quantum.Gate

variable {R S : Register}

noncomputable section

/-- Transport a gate along a computational-basis equivalence. -/
def reindex (e : R.Index ≃ S.Index) (G : Gate R) : Gate S :=
  ofUnitary ((G : HilbertOperator R).submatrix e.symm e.symm)
    (Matrix.submatrix_equiv_mem_unitary.mpr G.unitary)

@[simp]
theorem reindex_apply (e : R.Index ≃ S.Index) (G : Gate R) (i j : S.Index) :
    G.reindex e i j = G (e.symm i) (e.symm j) := rfl

end
end Cslib.Quantum.Gate

namespace QuantumLeap

open Cslib.Quantum

/-- Canonical big-endian identification of two blocks of qubits with their concatenation. -/
def qubitPairEquiv (n m : ℕ) :
    ((Qubits n).prod (Qubits m)).Index ≃ (Qubits (n + m)).Index :=
  finProdFinEquiv.trans (finCongr (Nat.pow_add 2 n m).symm)

/-- An explicit construction from one- and two-qubit gates, with no arbitrary large-gate leaf.
Tensor products describe separate blocks, while `seq` describes execution first to last.
Regrouping uses only the fixed big-endian equivalence, not an arbitrary basis permutation. -/
inductive ImplementedGate : Register → Type 1 where
  /-- Idle on any register. -/
  | identity (R : Register) : ImplementedGate R
  /-- One elementary one-qubit application. -/
  | one (G : Gate (Qubits 1)) : ImplementedGate (Qubits 1)
  /-- One elementary two-qubit application. -/
  | two (G : Gate (Qubits 2)) : ImplementedGate (Qubits 2)
  /-- Sequential composition, first `C`, then `D`. -/
  | seq {R : Register} (C D : ImplementedGate R) : ImplementedGate R
  /-- Apply independent constructions to separate registers. -/
  | tensor {R S : Register} (C : ImplementedGate R) (D : ImplementedGate S) :
      ImplementedGate (R.prod S)
  /-- Concatenate two blocks, preserving the big-endian order of their wires. -/
  | join {n m : ℕ} (C : ImplementedGate ((Qubits n).prod (Qubits m))) :
      ImplementedGate (Qubits (n + m))
  /-- Split a block into two consecutive blocks. -/
  | split {n m : ℕ} (C : ImplementedGate (Qubits (n + m))) :
      ImplementedGate ((Qubits n).prod (Qubits m))

namespace ImplementedGate

/-- Number of elementary gate applications in the construction. -/
def cost {R : Register} : ImplementedGate R → ℕ
  | .identity _ => 0
  | .one _ => 1
  | .two _ => 1
  | .seq C D => C.cost + D.cost
  | .tensor C D => C.cost + D.cost
  | .join C => C.cost
  | .split C => C.cost

noncomputable section

/-- Matrix semantics of the construction. -/
def toGate {R : Register} : ImplementedGate R → Gate R
  | .identity _ => 1
  | .one G => G
  | .two G => G
  | .seq C D => D.toGate * C.toGate
  | .tensor C D => C.toGate.tensor D.toGate
  | @join n m C => C.toGate.reindex (qubitPairEquiv n m)
  | @split n m C => C.toGate.reindex (qubitPairEquiv n m).symm

/-- Tensor two qubit constructions and concatenate their wire blocks. -/
def parallel {n m : ℕ} (C : ImplementedGate (Qubits n))
    (D : ImplementedGate (Qubits m)) : ImplementedGate (Qubits (n + m)) :=
  .join (.tensor C D)

@[simp]
theorem cost_parallel {n m : ℕ} (C : ImplementedGate (Qubits n))
    (D : ImplementedGate (Qubits m)) : (C.parallel D).cost = C.cost + D.cost := rfl

end
end ImplementedGate

end QuantumLeap
