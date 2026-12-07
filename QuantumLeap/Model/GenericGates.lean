module

public import QuantumLeap.Vendor.PR689.Gate

/-!
# Generic gates

- `Gate.reflection v`: the reflection `2 |v⟩⟨v| - I` about a unit vector `v`. Grover's diffusion
  operator is the reflection about the uniform superposition.
- `Gate.mapping ψ φ`: some gate sending `ψ` to `φ`.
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
