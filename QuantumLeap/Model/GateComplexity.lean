module

public import QuantumLeap.Model.Tensor
public import QuantumLeap.Model.QM
public import Mathlib.Data.ENat.Lattice

/-!
# Gate Complexity
Number of elementary gates applied in a run.

We define an abstract cost function in a structure `GateCost` defining
axioms how the cost of gates composes along multiplication and tensor products.

A programs worst running cost is then defined by `gateComplexity` which takes
the cost model : GateCost as a parameter.

When writing a theorem about the complexity of an algorithm the GateCost instance
can be restricted with typeclasses to choose a more specific cost model like
all-to-all connectivity. We ship:
- `UnitElementaryCost`: every one- and two-qubit unitary has cost 1
- `LineConnectivity`:
- `AllToAllConnectivity`:

In the standard abstract quantum circuit model
you want to choose `UnitElementaryCost` and `AllToAllConnectivity`:

```
variable (c : GateCost) [UnitElementaryCost c] [AllToAllConnectivity c]

theorem complexity_foo (n : ℕ) {ι : Type*} (O : ι → Gate (Reg n))
    (ψ₀ : PureState (Reg n)) :
    gateComplexity c O (foo n) ψ₀ ≤ n^2
```

-/

@[expose] public section

namespace QuantumLeap

open Cslib.Quantum

/-! ## Gate Cost Models -/

/-- The base cost model for QM. Usually used with extra typeclasses like `UnitElementaryCost`,... -/
structure GateCost where
  /-- The cost of a gate. -/
  cost : {R : Register} → Gate R → ℕ∞
  cost_one : ∀ {R : Register}, cost (1 : Gate R) = 0
  cost_mul_le : ∀ {R : Register} (G H : Gate R), cost (G * H) ≤ cost G + cost H
  cost_tensor_le : ∀ {R S : Register} (G : Gate R) (K : Gate S),
    cost (G.tensor K) ≤ cost G + cost K

/-- Gate set: every one- and two-qubit unitary is a primitive. -/
class UnitElementaryCost (c : GateCost) : Prop where
  cost_oneQubit_le : ∀ G : Gate (Qubits 1), c.cost G ≤ 1
  cost_twoQubit_le : ∀ G : Gate (Qubits 2), c.cost G ≤ 1

/-- Connectivity of a line: neighbouring blocks of wires cost no extra. -/
class LineConnectivity (c : GateCost) : Prop where
  cost_parallel_le : ∀ {n m : ℕ} (G : Gate (Qubits n)) (K : Gate (Qubits m)),
    c.cost (Gate.parallel G K) ≤ c.cost G + c.cost K

/-- All-to-all connectivity: any choice of wires costs no extra. -/
class AllToAllConnectivity (c : GateCost) : Prop extends LineConnectivity c where
  cost_onQubits_le : ∀ {k n : ℕ} (t : Fin k ↪ Fin n) (G : Gate (Qubits k)),
    c.cost (Gate.onQubits t G) ≤ c.cost G


/-! ## Gate Complexity of a QM Circuit -/

/-- The worst-case gate cost of `P` from `ψ₀` in the cost model `c`, over all oracles `O i` of the
family `O` and all runs with positive probability. The cost of a run is the sum of the costs of the
non-oracle gates it applied. It is `⊤` if the cost is unbounded. -/
noncomputable def gateComplexity (c : GateCost) {R : Register} {α : Type} {ι : Type*}
    (O : ι → Gate R) (P : QM R α) (ψ₀ : PureState R) : ℕ∞ :=
  ⨆ (i : ι) (r ∈ (run (O i) P ψ₀).support), (r.2.2.gates.map c.cost).sum

theorem gateComplexity_le_iff (c : GateCost) {R : Register} {α : Type} {ι : Type*}
    (O : ι → Gate R) (P : QM R α) (ψ₀ : PureState R) (k : ℕ∞) :
    gateComplexity c O P ψ₀ ≤ k ↔
      ∀ i, ∀ r ∈ (run (O i) P ψ₀).support, (r.2.2.gates.map c.cost).sum ≤ k := by
  simp [gateComplexity]


/-! ## Examples -/

-- AI-generated (Claude).
example (c : GateCost) [UnitElementaryCost c] (E1 E2 E3 : Gate (Qubits 1)) :
    c.cost ((E1 * E2).tensor (E3 * E2)) ≤ 4 := by
  have h (E : Gate (Qubits 1)) : c.cost E ≤ 1 := UnitElementaryCost.cost_oneQubit_le E
  grw [c.cost_tensor_le, c.cost_mul_le, c.cost_mul_le, h E1, h E2, h E3]
  norm_num

/-- Generic search: prepare with `P`, then `k` rounds of query and diffusion `D`, then measure. -/
def search {R : Register} (P D : Gate R) (k : ℕ) : QM R R.Index := do
  QM.gate P
  QM.iterate k do
    QM.query
    QM.gate D
  QM.measure

-- AI-generated (Claude).
example (c : GateCost) {R : Register} {ι : Type*} (O : ι → Gate R) (ψ₀ : PureState R)
    (P D : Gate R) (k p d : ℕ) (hP : c.cost P ≤ p) (hD : c.cost D ≤ d) :
    gateComplexity c O (search P D k) ψ₀ ≤ p + k * d := by
  rw [gateComplexity_le_iff]
  intro i r hr
  have hstep : ∀ ψ t, exec (O i) (do QM.query; QM.gate D) (ψ, t) =
      PMF.pure ((), D.apply ((O i).apply ψ), t + ⟨1, [D]⟩) := by
    intro ψ t
    simp only [exec_bind, exec_query, PMF.pure_bind, exec_gate, add_assoc]
    rfl
  simp only [search, run, exec_bind, exec_gate, PMF.pure_bind,
    exec_iterate (O i) _ _ _ hstep, exec_measure, PMF.mem_support_map_iff] at hr
  obtain ⟨x, _, rfl⟩ := hr
  simp only [QMTrace.ofGate, zero_add, QMTrace.add_gates, QMTrace.nsmul_gates,
    List.flatten_replicate_singleton, List.cons_append, List.nil_append, List.map_cons,
    List.map_replicate, List.sum_cons, List.sum_replicate, nsmul_eq_mul, ge_iff_le]
  grw [hP, hD]

end QuantumLeap
