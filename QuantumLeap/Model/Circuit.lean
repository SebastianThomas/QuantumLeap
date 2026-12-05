module

public import QuantumLeap.Vendor.PR689.Gate

/-!
# Circuits and generic gates

- `Circuit R`: a list of gates on `R`, applied first to last. Its gate count is its length.
- `Gate.reflection v`: the reflection `2 |v⟩⟨v| - I` about a unit vector `v`. Grover's diffusion
  operator is the reflection about the uniform superposition.
- `Gate.mapping ψ φ`: some gate sending `ψ` to `φ`. It is used for state preparation, which is
  free in the query model. The extension goal (E1) replaces it by an explicit circuit.
-/

@[expose] public section

namespace Cslib.Quantum.Gate

variable {R : Register}

noncomputable section

/-- `2 |v⟩⟨v| - I` is unitary for a unit vector `v`. -/
theorem reflection_mem_unitaryGroup (v : PureState R) :
    (2 • Matrix.vecMulVec (v : StateVector R) (star (v : StateVector R)) - 1 :
        HilbertOperator R) ∈ Matrix.unitaryGroup R.Index ℂ := by
  sorry

/-- The reflection `2 |v⟩⟨v| - I` about the unit vector `v`. -/
def reflection (v : PureState R) : Gate R :=
  ofUnitary _ (reflection_mem_unitaryGroup v)

/-- Any pure state can be sent to any other by some gate. -/
theorem exists_apply_eq (ψ φ : PureState R) : ∃ G : Gate R, G.apply ψ = φ := by
  sorry

/-- Some gate sending `ψ` to `φ`, chosen by `exists_apply_eq`. -/
def mapping (ψ φ : PureState R) : Gate R :=
  Classical.choose (exists_apply_eq ψ φ)

@[simp]
theorem mapping_apply (ψ φ : PureState R) : (mapping ψ φ).apply ψ = φ :=
  Classical.choose_spec (exists_apply_eq ψ φ)

end

end Cslib.Quantum.Gate

namespace QuantumLeap

open Cslib.Quantum

/-- A circuit: a list of gates, applied first to last. -/
abbrev Circuit (R : Register) : Type := List (Gate R)

namespace Circuit

variable {R : Register}

noncomputable section

/-- Apply the gates of `C` to `ψ` one after another, first to last. -/
def apply (C : Circuit R) (ψ : PureState R) : PureState R :=
  C.foldl (fun φ G => G.apply φ) ψ

/-- The unitary implemented by `C`: for `[G₁, …, Gₙ]` this is `Gₙ * ⋯ * G₁`. -/
def toGate (C : Circuit R) : Gate R :=
  C.reverse.prod

/-- Running a circuit gate by gate is applying its unitary. -/
theorem apply_eq_toGate_apply (C : Circuit R) (ψ : PureState R) :
    C.apply ψ = C.toGate.apply ψ := by
  sorry

end

end Circuit

end QuantumLeap
