module

public import QuantumLeap.Model.ElementaryGates
public import QuantumLeap.Model.GenericGates

/-! # Explicit ancilla-free multi-qubit gate constructions -/

@[expose] public section

namespace QuantumLeap

open Cslib.Quantum
open Cslib.Quantum.Gate (onEach parallel)

noncomputable section

namespace QubitGate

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

/-- `reflectZero n` is the reflection about the all-zero basis state `|0⟩`. -/
theorem reflectZero_eq_reflection (n : ℕ) :
    reflectZero n = Gate.reflection (PureState.ket (0 : (Qubits n).Index)) := by
  sorry

/-- `diffusion n` is the reflection about the Hadamard-prepared state `H^⊗n |0⟩`. -/
theorem diffusion_eq_reflection (n : ℕ) :
    diffusion n =
      Gate.reflection ((onEach hadamard n).apply (PureState.ket (0 : (Qubits n).Index))) := by
  sorry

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
