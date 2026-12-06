module

public import QuantumLeap.Model.Circuit
public import QuantumLeap.Model.Measurement
public import Cslib.Foundations.Control.Monad.Free
public import Mathlib.Data.ENat.Lattice

/-!
# The quantum query monad

Algorithms are programs in `QM R α := FreeM (QOp R) α`, CSLib's free monad over three operations
on a register `R`:

- `circuit C` applies a unitary circuit `C`,
- `query` applies the oracle,
- `measure` measures the whole register in the computational basis and returns the outcome.

Classical computation is ordinary Lean code in `do` blocks. Measurement is the only channel from
the quantum state to classical data, and the oracle is not part of the syntax: a program can
neither read the state nor inspect the oracle except by querying it.

## Semantics and cost

`run O p ψ : PMF (α × PureState R × Cost)` executes `p` from the state `ψ`, answering every
`query` with the gate `O`. Before any measurement the distribution is a point mass, and each
measurement branches by the Born rule and collapses the state to the observed basis ket. `Cost`
counts queries exactly and accumulates certified upper bounds on elementary gate applications.
A circuit charges the sum of its gate budgets, rather than its list length. Classical
computation and oracle implementation gates are not included.

`queryComplexity O P ψ₀` is the worst-case number of queries of `P` over all oracles in the
family `O` and all runs with positive probability.

CSLib's classical query framework (`Cslib.FreeM.countQueries`) counts queries along the path
fixed by a deterministic, stateless oracle. It does not apply here: a quantum query returns no
classical answer, and the path through the program depends on random measurement outcomes.
-/

@[expose] public section

namespace QuantumLeap

open Cslib Cslib.Quantum

/-! ## Syntax -/

/-- The operations of the quantum query monad on register `R`, indexed by their result type. -/
inductive QOp (R : Register) : Type → Type where
  /-- Apply a unitary circuit. -/
  | circuit (C : Circuit R) : QOp R Unit
  /-- Apply the oracle. -/
  | query : QOp R Unit
  /-- Measure the register in the computational basis. -/
  | measure : QOp R R.Index

/-- Quantum query programs on register `R` with classical result type `α`. -/
abbrev QM (R : Register) (α : Type) : Type 1 := FreeM (QOp R) α

namespace QM

variable {R : Register}

/-- Apply the circuit `C`. -/
def circuit (C : Circuit R) : QM R Unit := FreeM.lift (QOp.circuit C)

/-- Apply a gate with a certified elementary implementation budget. -/
def gate (G : CostedGate R) : QM R Unit := circuit [G]

/-- Query the oracle once. -/
def query : QM R Unit := FreeM.lift (QOp.query (R := R))

/-- Measure the register in the computational basis. -/
def measure : QM R R.Index := FreeM.lift (QOp.measure (R := R))

/-- Run `p` `k` times in sequence. -/
def iterate (k : ℕ) (p : QM R Unit) : QM R Unit :=
  match k with
  | 0 => pure ()
  | k + 1 => do iterate k p; p

end QM

/-! ## Cost -/

/-- Resources used by a run: exact oracle queries and a certified elementary-gate budget. -/
@[ext]
structure Cost where
  /-- Number of oracle queries. -/
  queries : ℕ
  /-- Certified upper bound on non-oracle elementary gate applications. -/
  gates : ℕ
deriving DecidableEq

namespace Cost

instance : Zero Cost := ⟨⟨0, 0⟩⟩

instance : Add Cost := ⟨fun a b => ⟨a.queries + b.queries, a.gates + b.gates⟩⟩

@[simp] theorem zero_queries : (0 : Cost).queries = 0 := rfl
@[simp] theorem zero_gates : (0 : Cost).gates = 0 := rfl
@[simp] theorem add_queries (a b : Cost) : (a + b).queries = a.queries + b.queries := rfl
@[simp] theorem add_gates (a b : Cost) : (a + b).gates = a.gates + b.gates := rfl

instance : AddCommMonoid Cost where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm]
  nsmul := nsmulRec

@[simp]
theorem nsmul_queries (n : ℕ) (c : Cost) : (n • c).queries = n * c.queries := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih, Nat.succ_mul]

@[simp]
theorem nsmul_gates (n : ℕ) (c : Cost) : (n • c).gates = n * c.gates := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih, Nat.succ_mul]

/-- The cost of one oracle query. -/
def oneQuery : Cost := ⟨1, 0⟩

/-- Charge an elementary-gate budget of `n`. -/
def ofGates (n : ℕ) : Cost := ⟨0, n⟩

end Cost

/-! ## Semantics -/

/-- The semantic monad: a probability distribution over results, threading the current pure
state and the cost so far. -/
abbrev Sem (R : Register) : Type → Type := StateT (PureState R × Cost) PMF

variable {R : Register} {α β : Type}

noncomputable section

/-- How each operation acts, given the oracle gate `O`. -/
def QOp.interp (O : Gate R) : {ι : Type} → QOp R ι → Sem R ι
  | _, .circuit C => fun s => PMF.pure ((), C.apply s.1, s.2 + Cost.ofGates C.cost)
  | _, .query => fun s => PMF.pure ((), O.apply s.1, s.2 + Cost.oneQuery)
  | _, .measure => fun s => s.1.measure.map fun x => (x, PureState.ket x, s.2)

/-- Execute `p` with oracle `O`, from a state and a cost so far. -/
def exec (O : Gate R) (p : QM R α) (s : PureState R × Cost) : PMF (α × PureState R × Cost) :=
  (p.liftM (QOp.interp O)).run s

/-- Run `p` with oracle `O` from the initial state `ψ`. The result is the joint distribution of
the return value, the final state and the cost. -/
def run (O : Gate R) (p : QM R α) (ψ : PureState R) : PMF (α × PureState R × Cost) :=
  exec O p (ψ, 0)

@[simp]
theorem exec_pure (O : Gate R) (a : α) (s : PureState R × Cost) :
    exec O (pure a) s = PMF.pure (a, s) :=
  rfl

theorem exec_bind (O : Gate R) (p : QM R α) (k : α → QM R β) (s : PureState R × Cost) :
    exec O (p >>= k) s = (exec O p s).bind fun r => exec O (k r.1) r.2 := by
  simp only [exec, FreeM.liftM_bind]
  rfl

@[simp]
theorem exec_circuit (O : Gate R) (C : Circuit R) (ψ : PureState R) (c : Cost) :
    exec O (QM.circuit C) (ψ, c) = PMF.pure ((), C.apply ψ, c + Cost.ofGates C.cost) := by
  simp only [exec, QM.circuit, FreeM.liftM_lift]
  rfl

@[simp]
theorem exec_query (O : Gate R) (ψ : PureState R) (c : Cost) :
    exec O QM.query (ψ, c) = PMF.pure ((), O.apply ψ, c + Cost.oneQuery) := by
  simp only [exec, QM.query, FreeM.liftM_lift]
  rfl

@[simp]
theorem exec_measure (O : Gate R) (ψ : PureState R) (c : Cost) :
    exec O QM.measure (ψ, c) = ψ.measure.map fun x => (x, PureState.ket x, c) := by
  simp only [exec, QM.measure, FreeM.liftM_lift]
  rfl

/-- A single certified gate charges its budget, regardless of the matrix's size. -/
@[simp]
theorem exec_gate (O : Gate R) (G : CostedGate R) (ψ : PureState R) (c : Cost) :
    exec O (QM.gate G) (ψ, c) = PMF.pure ((), G.gate.apply ψ, c + Cost.ofGates G.budget) := by
  simp [QM.gate, Circuit.apply, Circuit.cost]

/-- Iterating a deterministic unit-returning program adds its cost once per iteration. -/
theorem exec_iterate (O : Gate R) (p : QM R Unit) (f : PureState R → PureState R) (d : Cost)
    (hp : ∀ ψ c, exec O p (ψ, c) = PMF.pure ((), f ψ, c + d))
    (k : ℕ) (ψ : PureState R) (c : Cost) :
    exec O (QM.iterate k p) (ψ, c) = PMF.pure ((), f^[k] ψ, c + k • d) := by
  induction k with
  | zero => simp [QM.iterate]
  | succ k ih =>
    simp only [QM.iterate, exec_bind, ih, PMF.pure_bind]
    rw [hp]
    simp [Function.iterate_succ_apply', succ_nsmul, add_assoc]

/-- The cost so far is only carried along: executing from cost `c` adds `c` to the cost of
executing from `0`. -/
theorem exec_eq_map_run (O : Gate R) (p : QM R α) (ψ : PureState R) (c : Cost) :
    exec O p (ψ, c) = (run O p ψ).map fun r => (r.1, r.2.1, c + r.2.2) := by
  sorry

/-! ## Query complexity -/

/-- The worst-case number of queries of `P` from `ψ₀`, over all oracles `O i` of the family `O`
and all runs with positive probability. It is `⊤` if the number is unbounded. -/
def queryComplexity {ι : Type*} (O : ι → Gate R) (P : QM R α) (ψ₀ : PureState R) : ℕ∞ :=
  ⨆ (i : ι) (r ∈ (run (O i) P ψ₀).support), (r.2.2.queries : ℕ∞)

theorem queryComplexity_le_iff {ι : Type*} (O : ι → Gate R) (P : QM R α) (ψ₀ : PureState R)
    (k : ℕ∞) :
    queryComplexity O P ψ₀ ≤ k ↔ ∀ i, ∀ r ∈ (run (O i) P ψ₀).support, (r.2.2.queries : ℕ∞) ≤ k := by
  simp [queryComplexity]

end

end QuantumLeap
