module

public import Mathlib.Tactic
public import Cslib.Algorithms.Lean.TimeM

/-! Smoke test: checks that Mathlib and CsLib are available. -/

@[expose] public section

theorem QuantumLeap.add_comm' (a b : ℕ) : a + b = b + a := by omega

end
