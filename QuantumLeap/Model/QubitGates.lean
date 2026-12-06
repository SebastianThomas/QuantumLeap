module

public import QuantumLeap.Model.ImplementedGate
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

/-- Exchange two neighboring wires, charged as one two-qubit gate. -/
def swap : Gate (Qubits 2) :=
  Gate.ofPerm ((qubitPairEquiv 1 1).symm.trans
    ((Equiv.prodComm _ _).trans (qubitPairEquiv 1 1)))

/-- Global minus sign, implemented on one qubit to preserve exact matrix equality. -/
def negate : Gate (Qubits 1) :=
  Gate.ofUnitary (-1) (by rw [Matrix.mem_unitaryGroup_iff]; simp)

end QubitGate

namespace ImplementedGate

variable {R : Register}

/-- Execute a list of elementary constructions first to last. -/
def sequence (Cs : List (ImplementedGate R)) : ImplementedGate R :=
  Cs.foldr .seq (.identity R)

/-- Apply the same one-qubit gate to all wires. -/
def onEach (G : Gate (Qubits 1)) : (n : ℕ) → ImplementedGate (Qubits n)
  | 0 => .identity _
  | n + 1 => (onEach G n).parallel (.one G)

@[simp]
theorem cost_onEach (G : Gate (Qubits 1)) (n : ℕ) : (onEach G n).cost = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [onEach, ih, cost]

/-- Number of elementary applications in the ancilla-free controlled-phase construction. -/
def controlledPhaseCost : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => 3 * controlledPhaseCost (n + 2) + 8

/-- For positive arity, phase only the all-ones basis vector.

The recursive controlled-square-root decomposition uses half-angle phases, smaller controlled
bit flips, and explicit SWAP gates. It needs no ancillas. This deliberately simple construction
has an exponential gate bound; it is not an optimized synthesis algorithm. Arity zero is idle.
-/
def controlledPhase : (n : ℕ) → ℝ → ImplementedGate (Qubits n)
  | 0, _ => .identity _
  | 1, θ => .one (QubitGate.phase θ)
  | 2, θ => .two (QubitGate.controlledPhase θ)
  | n + 3, θ =>
    let h := (identity (Qubits (n + 1))).parallel (.one QubitGate.hadamard)
    let flip := sequence [h, controlledPhase (n + 2) Real.pi, h]
    let v := (identity (Qubits (n + 1))).parallel
      (.two (QubitGate.controlledPhase (θ / 2)))
    let vInv := (identity (Qubits (n + 1))).parallel
      (.two (QubitGate.controlledPhase (-(θ / 2))))
    let exchange := (identity (Qubits (n + 1))).parallel (.two QubitGate.swap)
    sequence [v, flip.parallel (identity (Qubits 1)), vInv,
      flip.parallel (identity (Qubits 1)), exchange,
      (controlledPhase (n + 2) (θ / 2)).parallel (identity (Qubits 1)), exchange]

@[simp]
theorem cost_controlledPhase (n : ℕ) (θ : ℝ) :
    (controlledPhase n θ).cost = controlledPhaseCost n := by
  induction n using Nat.strong_induction_on generalizing θ with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 =>
      simp only [controlledPhase, sequence, List.foldr_cons, List.foldr_nil, cost,
        cost_parallel, ih (n + 2) (by omega), controlledPhaseCost]
      omega

/-- Exact reflection about the all-zero basis state, including its global sign. -/
def reflectZero : (n : ℕ) → ImplementedGate (Qubits n)
  | 0 => .identity _
  | n + 1 =>
    let x := onEach QubitGate.bitFlip (n + 1)
    sequence [x, controlledPhase (n + 1) Real.pi, x,
      (identity (Qubits n)).parallel (.one QubitGate.negate)]

/-- Explicit Hadamard-conjugated diffusion circuit. -/
def diffusion (n : ℕ) : ImplementedGate (Qubits n) :=
  let h := onEach QubitGate.hadamard n
  sequence [h, reflectZero n, h]

/-- Elementary gate count for the chosen diffusion construction. -/
def diffusionCost : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * (n + 1) + controlledPhaseCost (n + 1) + 1

@[simp]
theorem cost_diffusion (n : ℕ) : (diffusion n).cost = diffusionCost n := by
  cases n with
  | zero => rfl
  | succ n => simp [diffusion, reflectZero, sequence, cost, diffusionCost]; omega

end ImplementedGate
end
end QuantumLeap
