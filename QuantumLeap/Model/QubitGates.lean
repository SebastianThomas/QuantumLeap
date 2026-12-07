module

public import QuantumLeap.Model.Tensor
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # Small gates and explicit ancilla-free qubit constructions -/

@[expose] public section

namespace QuantumLeap

open Cslib.Quantum
open Cslib.Quantum.Gate (parallel qubitPairEquiv)

noncomputable section

namespace QubitGate

/-- Hadamard matrix on one qubit. -/
def hadamard : Gate (Qubits 1) :=
  Gate.ofUnitary ((↑(Real.sqrt 2)⁻¹ : ℂ) • !![1, 1; 1, -1]) (by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num))
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linear_combination -hs)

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


/-- Apply the same one-qubit gate to all wires. -/
def onEach (G : Gate (Qubits 1)) : (n : ℕ) → Gate (Qubits n)
  | 0 => 1
  | n + 1 => parallel (onEach G n) G

/-- For positive arity, phase only the all-ones basis vector.

The recursive controlled-square-root decomposition uses half-angle phases, smaller controlled
bit flips, and explicit SWAP gates. It needs no ancillas. Arity zero is idle.
-/
def multiControlledPhase : (n : ℕ) → ℝ → Gate (Qubits n)
  | 0, _ => 1
  | 1, θ => phase θ
  | 2, θ => controlledPhase θ
  | n + 3, θ =>
    -- No type annotations here: `parallel` must infer its block sizes from its arguments.
    let h := parallel (1 : Gate (Qubits (n + 1))) hadamard
    let flip := h * multiControlledPhase (n + 2) Real.pi * h
    let flip' := parallel flip (1 : Gate (Qubits 1))
    let v := parallel (1 : Gate (Qubits (n + 1))) (controlledPhase (θ / 2))
    let vInv := parallel (1 : Gate (Qubits (n + 1))) (controlledPhase (-(θ / 2)))
    let exchange := parallel (1 : Gate (Qubits (n + 1))) swap
    let w := parallel (multiControlledPhase (n + 2) (θ / 2)) (1 : Gate (Qubits 1))
    exchange * w * exchange * flip' * vInv * flip' * v

/-- Reflection about the all-zero basis state, including its global sign. -/
def reflectZero : (n : ℕ) → Gate (Qubits n)
  | 0 => 1
  | n + 1 =>
    let x := onEach bitFlip (n + 1)
    parallel (1 : Gate (Qubits n)) negate * x * multiControlledPhase (n + 1) Real.pi * x

/-- Hadamard-conjugated diffusion. -/
def diffusion (n : ℕ) : Gate (Qubits n) :=
  onEach hadamard n * reflectZero n * onEach hadamard n

/-! ## Elementary gate counts

These are the counts of the constructions above. No theorem connects them to the gates yet. -/

/-- Elementary applications in `multiControlledPhase`. The recursion makes it exponential. -/
def multiControlledPhaseCost : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => 3 * multiControlledPhaseCost (n + 2) + 8

/-- Elementary applications in `diffusion`. -/
def diffusionCost : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * (n + 1) + multiControlledPhaseCost (n + 1) + 1

end QubitGate

end
end QuantumLeap
