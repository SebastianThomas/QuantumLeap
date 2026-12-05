module

public import QuantumLeap.Model.Oracle
public import QuantumLeap.Model.QM
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Grover's search: definitions

Let `f : Fin N → Bool` have `M` marked elements and let `θ = arcsin √(M / N)`. The program
`grover N k` works on `Reg N`, the domain register `Fin N` and one oracle output qubit:

1. prepare `|s⟩|−⟩` from `|0⟩|0⟩`, where `|s⟩` is the uniform superposition (one free gate),
2. apply the Grover iterate `k` times: one `query`, then the diffusion `2 |s⟩⟨s| - I` on the
   domain register,
3. measure and return the domain part of the outcome.

By phase kickback, the query on `|ψ⟩|−⟩` acts as the phase oracle on `|ψ⟩`. So on the domain
register each iteration applies `G = (2 |s⟩⟨s| - I) Z_f` (`Grover.iterate`).
-/

@[expose] public section

namespace QuantumLeap.Grover

open Cslib.Quantum Real
open scoped ENNReal

/-- The domain register `Fin N`. -/
abbrev Dom (N : ℕ) : Register where
  Index := Fin N
  fintype := inferInstance
  decEq := inferInstance

/-- The register Grover's algorithm works on: the domain and one oracle output qubit. -/
abbrev Reg (N : ℕ) : Register := QueryRegister (Dom N)

variable {N : ℕ}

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
def uniformOn (S : Finset (Fin N)) : StateVector (Dom N) :=
  WithLp.toLp 2 fun x => if x ∈ S then ((sqrt S.card)⁻¹ : ℂ) else 0

theorem norm_uniformOn {S : Finset (Fin N)} (hS : S.Nonempty) : ‖uniformOn S‖ = 1 := by
  sorry

variable (N) [NeZero N]

/-- The uniform superposition `|s⟩` over all of `Fin N`. -/
def uniform : PureState (Dom N) :=
  PureState.ofVec (uniformOn Finset.univ) (norm_uniformOn Finset.univ_nonempty)

/-- The diffusion operator `2 |s⟩⟨s| - I`. -/
def diffusion : Gate (Dom N) :=
  Gate.reflection (uniform N)

/-- The Grover iterate `G = (2 |s⟩⟨s| - I) Z_f` on the domain register. -/
def iterate (f : Fin N → Bool) : Gate (Dom N) :=
  diffusion N * phaseOracle f

/-- The initial state `|0⟩|0⟩`. -/
def initState : PureState (Reg N) :=
  PureState.ket (R := Reg N) ((0 : Fin N), (0 : Fin 2))

/-- The state `|s⟩|−⟩` after preparation. -/
def startState : PureState (Reg N) :=
  (uniform N).tensor minusState

/-- Grover's algorithm before the final measurement: prepare `|s⟩|−⟩`, then apply the iterate
`k` times. -/
def groverCore (k : ℕ) : QM (Reg N) Unit := do
  QM.gate (Gate.mapping (initState N) (startState N))
  QM.iterate k do
    QM.query
    QM.gate ((diffusion N).tensor 1)

/-- Grover's algorithm with `k` iterations. It returns the measured domain element. -/
def grover (k : ℕ) : QM (Reg N) (Fin N) := do
  groverCore N k
  let r ← QM.measure
  pure r.1

variable {N}

/-- The probability that `grover N k`, run against the oracle for `f` from `|0⟩|0⟩`, returns a
marked element. -/
def successProb (f : Fin N → Bool) (k : ℕ) : ℝ≥0∞ :=
  (run (bitOracle f) (grover N k) (initState N)).toOuterMeasure {r | f r.1 = true}

end

end QuantumLeap.Grover
