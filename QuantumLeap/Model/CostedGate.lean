module

public import QuantumLeap.Model.ImplementedGate

/-!
# Certified gate budgets

`CostedGate` stores a unitary matrix and a certified upper bound on its elementary gate count.
`ImplementedGate.toCostedGate` supplies a certificate directly from an explicit construction.
The quantum query monad consumes these budgets, accounting for oracle queries separately.
Classical computation and circuit synthesis are outside this cost model.
-/

@[expose] public section

namespace QuantumLeap

open Cslib.Quantum

/-- A matrix with a certified upper bound on elementary gate applications. -/
structure CostedGate (R : Register) where
  /-- The unitary to execute. -/
  gate : Gate R
  /-- An implementation budget, not necessarily optimal or tight. -/
  budget : ℕ
  /-- An elementary implementation exists within the advertised budget. -/
  realizable : ∃ C : ImplementedGate R, C.toGate = gate ∧ C.cost ≤ budget

namespace ImplementedGate

variable {R : Register}

noncomputable section

/-- Forget the construction, retaining its matrix and exact count as a certified budget. -/
def toCostedGate (G : ImplementedGate R) : CostedGate R where
  gate := G.toGate
  budget := G.cost
  realizable := ⟨G, rfl, le_refl _⟩

@[simp]
theorem toCostedGate_gate (G : ImplementedGate R) : G.toCostedGate.gate = G.toGate := rfl

@[simp]
theorem toCostedGate_budget (G : ImplementedGate R) :
    G.toCostedGate.budget = G.cost := rfl

end
end ImplementedGate

namespace CostedGate

variable {R S : Register}

noncomputable section

/-- Identity has a zero-gate implementation. -/
def identity (R : Register) : CostedGate R :=
  (ImplementedGate.identity R).toCostedGate

/-- Add budgets when applying two gates in sequence, first `G`, then `H`. -/
def seq (G H : CostedGate R) : CostedGate R where
  gate := H.gate * G.gate
  budget := G.budget + H.budget
  realizable := by
    obtain ⟨C, hC, hcostC⟩ := G.realizable
    obtain ⟨D, hD, hcostD⟩ := H.realizable
    exact ⟨.seq C D, by simp only [ImplementedGate.toGate, hC, hD],
      Nat.add_le_add hcostC hcostD⟩

/-- Tensor implementations without charging for the tensor operation itself. -/
def tensor (G : CostedGate R) (H : CostedGate S) : CostedGate (R.prod S) where
  gate := G.gate.tensor H.gate
  budget := G.budget + H.budget
  realizable := by
    obtain ⟨C, hC, hcostC⟩ := G.realizable
    obtain ⟨D, hD, hcostD⟩ := H.realizable
    exact ⟨.tensor C D, by simp only [ImplementedGate.toGate, hC, hD],
      Nat.add_le_add hcostC hcostD⟩

/-- Relax an established implementation bound. -/
def withBudget (G : CostedGate R) (budget : ℕ) (h : G.budget ≤ budget) : CostedGate R where
  gate := G.gate
  budget := budget
  realizable := by
    obtain ⟨C, hC, hcost⟩ := G.realizable
    exact ⟨C, hC, hcost.trans h⟩

end
end CostedGate

end QuantumLeap
