module

public import QuantumLeap.Model.Oracle
public import QuantumLeap.Model.QM
public import QuantumLeap.Model.QubitGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Grover's search: definitions

The domain has `n` qubits and `N = 2^n` basis states. `grover n k` uses one further
oracle output qubit. Preparation is an explicit Hadamard layer and `X; H` on the output.
Each iteration makes one oracle query and applies an explicit ancilla-free diffusion gate.

A run records the non-oracle gates `gateTrace n k`; queries are a separate resource. The count
`gateBudget n k` of the underlying elementary constructions is not yet proved about these gates.
It is exponential in `n`, since the controlled-phase decomposition is deliberately simple.

By phase kickback the bit query acts as the phase oracle on the domain, so each iteration
applies the phase oracle and then the Hadamard-conjugated all-zero reflection.
-/

@[expose] public section

namespace QuantumLeap.Grover

open Cslib.Quantum Real
open scoped ENNReal

/-- The `n`-qubit domain, with `2^n` computational basis states. -/
abbrev Dom (n : ℕ) : Register := Qubits n

/-- The domain and one oracle output qubit. -/
abbrev Reg (n : ℕ) : Register := QueryRegister (Dom n)

variable {N n : ℕ}

/-- The marked elements of `f`. -/
def marked (f : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun x => f x = true

/-- The number `M` of marked elements of `f`. -/
def numMarked (f : Fin N → Bool) : ℕ :=
  (marked f).card

/-- The angle `θ = arcsin √(M / N)`, so that `sin θ = √(M / N)`. -/
noncomputable def angle (N M : ℕ) : ℝ :=
  arcsin (sqrt ((M : ℝ) / N))

/-- The number of iterations `k* = ⌊π / (4 θ)⌋`. -/
noncomputable def optimalIterations (N M : ℕ) : ℕ :=
  ⌊π / (4 * angle N M)⌋₊

noncomputable section

/-- The normalized uniform superposition over `S`. It is the zero vector if `S` is empty. -/
def uniformOn (S : Finset (Fin (2 ^ n))) : StateVector (Dom n) :=
  WithLp.toLp 2 fun x => if x ∈ S then ((sqrt S.card)⁻¹ : ℂ) else 0

theorem norm_uniformOn {S : Finset (Fin (2 ^ n))} (hS : S.Nonempty) : ‖uniformOn S‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sqrt_eq_one]
  have hentry (x : Fin (2 ^ n)) :
    ‖uniformOn S x‖ ^ 2 = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    by_cases hx : x ∈ S
    · rewrite [uniformOn]
      simp_all
    · rewrite [uniformOn]
      simp_all
  rw [Finset.sum_congr rfl fun x _ => hentry x]
  rw [Finset.sum_ite_mem]
  simp only [Finset.subset_univ, inf_of_le_right, Finset.sum_const, nsmul_eq_mul]
  rw [mul_inv_cancel₀]
  rw [Nat.cast_ne_zero]
  exact hS.card_ne_zero

variable (n)

/-- The uniform superposition `|s⟩` over all of `Fin (2^n)`. -/
def uniform : PureState (Dom n) :=
  PureState.ofVec (uniformOn Finset.univ) (norm_uniformOn Finset.univ_nonempty)

/-- Diffusion built explicitly from Hadamards and a controlled-phase decomposition. -/
def diffusion : Gate (Dom n) :=
  QubitGate.diffusion n

/-- The Grover iterate `G = (2 |s⟩⟨s| - I) Z_f` on the domain register. -/
def iterate (f : Fin (2 ^ n) → Bool) : Gate (Dom n) :=
  diffusion n * phaseOracle f

/-- The initial state `|0⟩|0⟩`. -/
def initState : PureState (Reg n) :=
  PureState.ket (R := Reg n) ((0 : Fin (2 ^ n)), (0 : Fin 2))

/-- The state `|s⟩|−⟩` after preparation. -/
def startState : PureState (Reg n) :=
  (uniform n).tensor minusState

-- AI-generated (Claude): `preparation` to `groverCore`, rewritten with plain `Gate`s.
/-- Preparation of `|s⟩|−⟩`: one Hadamard per domain wire and `X; H` on the output. -/
def preparation : Gate (Reg n) :=
  (QubitGate.onEach QubitGate.hadamard n).tensor (QubitGate.hadamard * QubitGate.bitFlip)

/-- Diffusion on the domain, with the oracle output wire idle. -/
def diffusionReg : Gate (Reg n) :=
  (diffusion n).tensor 1

/-- The non-oracle gates of `k` iterations: preparation, then `k` diffusions. -/
def gateTrace (k : ℕ) : List (Gate (Reg n)) :=
  preparation n :: List.replicate k (diffusionReg n)

/-- Elementary gate count of the constructions behind `gateTrace n k`. -/
def gateBudget (k : ℕ) : ℕ := n + 2 + k * QubitGate.diffusionCost n

/-- Prepare the register, then run `k` oracle/diffusion iterations. -/
def groverCore (k : ℕ) : QM (Reg n) Unit := do
  QM.gate (preparation n)
  QM.iterate k do
    QM.query
    QM.gate (diffusionReg n)

/-- Grover's algorithm with `k` iterations. It returns the measured domain element. -/
def grover (k : ℕ) : QM (Reg n) (Fin (2 ^ n)) := do
  groverCore n k
  let r ← QM.measure
  pure r.1

variable {n}

/-- The probability that `grover n k`, run against the oracle for `f` from `|0⟩|0⟩`, returns a
marked element. -/
def successProb (f : Fin (2 ^ n) → Bool) (k : ℕ) : ℝ≥0∞ :=
  (run (bitOracle f) (grover n k) (initState n)).toOuterMeasure {r | f r.1 = true}

end

end QuantumLeap.Grover
