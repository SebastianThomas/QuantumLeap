module

public import QuantumLeap.Vendor.PR689.Gate
public import QuantumLeap.Model.Measurement
public import Cslib.Foundations.Control.Monad.Free

/-!
# The quantum query monad

Algorithms are programs in `QM R α := FreeM (QOp R) α`, CSLib's free monad over three operations
on a register `R`:

- `gate G` applies the unitary gate `G`,
- `query` applies the oracle,
- `measure` measures the whole register in the computational basis and returns the outcome.

Classical computation is modelled by ordinary Lean code passed as functions to the FreeM monad.
Measurement is the only channel exposing the internal quantum state to the classical domain.
The black-box oracle itself is not part of a program: it is only specified at runtime.

## Semantics and traces

`run O p ψ : PMF (α × PureState R × QMTrace R)` executes `p` from the state `ψ`, answering every
`query` by applying the gate `O`. Probability mass in the `PMF` is only distributed by measurements
which branch by the Born rule and collapse the state to the observed basis ket.
`QMTrace R` counts queries while also recording, in order, the non-oracle gates applied.
A `Gate R` is an arbitrary unitary, so the length of this list is not an elementary gate count.
Classical computation and oracle implementation gates are not included in our cost model.
This is an open problem since this model doesn't restrict classical computations to
polynomial time.

-/

@[expose] public section

namespace QuantumLeap

open Cslib Cslib.Quantum

/-! ## Syntax -/

/-- The operations of the quantum query monad on register `R`, indexed by their result type. -/
inductive QOp (R : Register) : Type → Type where
  /-- Apply a unitary gate. -/
  | gate (G : Gate R) : QOp R Unit
  /-- Apply the oracle. -/
  | query : QOp R Unit
  /-- Measure the register in the computational basis. -/
  | measure : QOp R R.Index

/-- Quantum query programs on register `R` with classical result type `α`. -/
abbrev QM (R : Register) (α : Type) : Type 1 := FreeM (QOp R) α

namespace QM

variable {R : Register}

/-- Apply the gate `G`. -/
def gate (G : Gate R) : QM R Unit := FreeM.lift (QOp.gate G)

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

/-! ## Traces -/

/-- Resources used by a run: the number of oracle queries and the non-oracle gates applied. -/
@[ext]
structure QMTrace (R : Register) where
  /-- Number of oracle queries. -/
  queries : ℕ
  /-- Non-oracle gates, in order of application. -/
  gates : List (Gate R)

namespace QMTrace

variable {R : Register}

@[simps]
instance : Zero (QMTrace R) := ⟨⟨0, []⟩⟩

@[simps]
instance : Add (QMTrace R) := ⟨fun a b => ⟨a.queries + b.queries, a.gates ++ b.gates⟩⟩

/-- Not commutative: the gate lists are concatenated in order of execution. -/
instance : AddMonoid (QMTrace R) where
  add_assoc _ _ _ := by ext <;> simp [Nat.add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec

@[simp]
theorem nsmul_queries (n : ℕ) (c : QMTrace R) : (n • c).queries = n * c.queries := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih, Nat.succ_mul]

@[simp]
theorem nsmul_gates (n : ℕ) (c : QMTrace R) :
    (n • c).gates = (List.replicate n c.gates).flatten := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih, List.replicate_succ']

/-- The trace of one oracle query. -/
@[simps]
def oneQuery : QMTrace R := ⟨1, []⟩

/-- The trace of applying the gate `G`. -/
@[simps]
def ofGate (G : Gate R) : QMTrace R := ⟨0, [G]⟩

end QMTrace

/-! ## Semantics -/

/-- The semantic monad: probability distribution over executions modulo
their result, trace and quantum state -/
abbrev Sem (R : Register) : Type → Type := StateT (PureState R × QMTrace R) PMF

variable {R : Register} {α β : Type}

noncomputable section

/-- semantics of each QOp operation -/
def QOp.interp (O : Gate R) : {ι : Type} → QOp R ι → Sem R ι
  | _, .gate G => fun s => PMF.pure ((), G.apply s.1, s.2 + QMTrace.ofGate G)
  | _, .query => fun s => PMF.pure ((), O.apply s.1, s.2 + QMTrace.oneQuery)
  | _, .measure => fun s => s.1.measure.map fun x => (x, PureState.ket x, s.2)

/-- Execute `p` with oracle `O`, from a state and a trace so far. -/
def exec (O : Gate R) (p : QM R α) (s : PureState R × QMTrace R) :
    PMF (α × PureState R × QMTrace R) :=
  (p.liftM (QOp.interp O)).run s

/-- Run `p` with oracle `O` from the initial state `ψ`. The result is the joint distribution of
the return value, the final state and the trace. -/
def run (O : Gate R) (p : QM R α) (ψ : PureState R) : PMF (α × PureState R × QMTrace R) :=
  exec O p (ψ, 0)

@[simp]
theorem exec_pure (O : Gate R) (a : α) (s : PureState R × QMTrace R) :
    exec O (pure a) s = PMF.pure (a, s) :=
  rfl

@[simp]
theorem exec_bind (O : Gate R) (p : QM R α) (k : α → QM R β) (s : PureState R × QMTrace R) :
    exec O (p >>= k) s = (exec O p s).bind fun r => exec O (k r.1) r.2 := by
  simp only [exec, FreeM.liftM_bind]
  rfl

@[simp]
theorem exec_gate (O G : Gate R) (ψ : PureState R) (c : QMTrace R) :
    exec O (QM.gate G) (ψ, c) = PMF.pure ((), G.apply ψ, c + QMTrace.ofGate G) := by
  simp only [exec, QM.gate, FreeM.liftM_lift]
  rfl

@[simp]
theorem exec_query (O : Gate R) (ψ : PureState R) (c : QMTrace R) :
    exec O QM.query (ψ, c) = PMF.pure ((), O.apply ψ, c + QMTrace.oneQuery) := by
  simp only [exec, QM.query, FreeM.liftM_lift]
  rfl

@[simp]
theorem exec_measure (O : Gate R) (ψ : PureState R) (c : QMTrace R) :
    exec O QM.measure (ψ, c) = ψ.measure.map fun x => (x, PureState.ket x, c) := by
  simp only [exec, QM.measure, FreeM.liftM_lift]
  rfl

/-- Iterating a deterministic unit-returning program appends its trace once per iteration. -/
theorem exec_iterate (O : Gate R) (p : QM R Unit) (f : PureState R → PureState R) (d : QMTrace R)
    (hp : ∀ ψ c, exec O p (ψ, c) = PMF.pure ((), f ψ, c + d))
    (k : ℕ) (ψ : PureState R) (c : QMTrace R) :
    exec O (QM.iterate k p) (ψ, c) = PMF.pure ((), f^[k] ψ, c + k • d) := by
  induction k with
  | zero => simp [QM.iterate]
  | succ k ih =>
    simp only [QM.iterate, exec_bind, ih, PMF.pure_bind]
    rw [hp]
    simp [Function.iterate_succ_apply', succ_nsmul, add_assoc]

/-- The trace so far is not modified: executing from trace `c` puts `c` in front of the
trace of executing from `0`. -/
theorem exec_eq_map_run (O : Gate R) (p : QM R α) (ψ : PureState R) (c : QMTrace R) :
    exec O p (ψ, c) = (run O p ψ).map fun r => (r.1, r.2.1, c + r.2.2) := by
  induction p generalizing ψ c with
  | pure a =>
    simp only [FreeM.pure_eq_pure, exec_pure]
    unfold run
    rw [exec_pure]
    rw [PMF.pure_map]
    simp
  | liftBind op k ih =>
    unfold run
    simp only [FreeM.liftBind_eq, FreeM.bind_eq_bind]
    cases op with
    | gate G =>
      rw [← QM.gate]
      simp only [exec_bind, exec_gate, PMF.pure_bind, zero_add]
      rw [ih, ih]
      rw [PMF.map_comp]
      simp only [Function.comp_def, add_assoc]
    | query =>
      rw [← QM.query]
      simp only [exec_bind, exec_query, PMF.pure_bind, zero_add]
      rw [ih, ih]
      rw [PMF.map_comp]
      simp only [Function.comp_def, add_assoc]
    | measure =>
      rw [← QM.measure]
      simp only [exec_bind, exec_measure, PMF.bind_map, PMF.map_bind]
      congr 1
      funext x
      simp only [Function.comp_apply]
      rw [ih, ih]
      simp [← Function.id_def, PMF.map_id]

end

end QuantumLeap
