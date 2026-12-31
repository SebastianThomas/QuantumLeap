module

public import QuantumLeap.Model.GateBuilders
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # Elementary one- and two-qubit gates -/

@[expose] public section

namespace QuantumLeap

open Cslib.Quantum
open Cslib.Quantum.Gate (qubitPairEquiv)

noncomputable section

namespace QubitGate

/-- Hadamard matrix on one qubit. -/
def hadamard : Gate (Qubits 1) :=
  Gate.ofUnitary ((↑(Real.sqrt 2)⁻¹ : ℂ) • !![1, 1; 1, -1])
    (by
      rw [Matrix.mem_unitaryGroup_iff, ←Matrix.ext_iff]
      simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      norm_cast; ring_nf; norm_num
      )

/-- The bit flip. -/
def bitFlip : Gate (Qubits 1) := Gate.ofPerm ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private theorem circle_mem_unitary (z : Circle) : (z : ℂ) ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  constructor
  · change (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  · change (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

/-- A phase on the `|1⟩` component. -/
def phase (θ : ℝ) : Gate (Qubits 1) :=
  Gate.ofUnitary (Matrix.diagonal fun b => if b = 0 then 1 else (Circle.exp θ : ℂ)) (by
    rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro b
    split_ifs
    · exact one_mem _
    · exact circle_mem_unitary _)

/-- A phase on `|11⟩`; it is an elementary two-qubit gate. -/
def controlledPhase (θ : ℝ) : Gate (Qubits 2) :=
  Gate.ofUnitary (Matrix.diagonal fun b => if b = 3 then (Circle.exp θ : ℂ) else 1) (by
    rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro b
    split_ifs
    · exact circle_mem_unitary _
    · exact one_mem _)

/-- Exchange two neighboring wires. -/
def swap : Gate (Qubits 2) :=
  Gate.ofPerm ((qubitPairEquiv 1 1).symm.trans
    ((Equiv.prodComm _ _).trans (qubitPairEquiv 1 1)))

/-- Global minus sign, implemented on one qubit to preserve exact matrix equality. -/
def negate : Gate (Qubits 1) :=
  Gate.ofUnitary (-1) (by rw [Matrix.mem_unitaryGroup_iff]; simp)

end QubitGate

end
end QuantumLeap
