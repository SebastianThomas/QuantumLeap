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

Classical computation is ordinary Lean code in `do` blocks. Measurement is the only channel from
the quantum state to classical data, and the oracle is not part of the syntax: a program can
neither read the state nor inspect the oracle except by querying it.

## Semantics and traces

`run O p ψ : PMF (α × PureState R × QMTrace R)` executes `p` from the state `ψ`, answering every
`query` with the gate `O`. Before any measurement the distribution is a point mass, and each
measurement branches by the Born rule and collapses the state to the observed basis ket. `QMTrace R`
counts queries and records, in order, the non-oracle gates applied. A `Gate R` is an arbitrary
unitary, so the length of this list is not an elementary gate count. Classical computation and
oracle implementation gates are not included.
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

-- AI-generated (Claude): `QMTrace R` and its lemmas, recording gates instead of a numeric budget.
/-- Resources used by a run: the number of oracle queries and the non-oracle gates applied. -/
@[ext]
structure QMTrace (R : Register) where
  /-- Number of oracle queries. -/
  queries : ℕ
  /-- Non-oracle gates, in order of application. -/
  gates : List (Gate R)

namespace QMTrace

variable {R : Register}

instance : Zero (QMTrace R) := ⟨⟨0, []⟩⟩

instance : Add (QMTrace R) := ⟨fun a b => ⟨a.queries + b.queries, a.gates ++ b.gates⟩⟩

@[simp] theorem zero_queries : (0 : QMTrace R).queries = 0 := rfl
@[simp] theorem zero_gates : (0 : QMTrace R).gates = [] := rfl
@[simp] theorem add_queries (a b : QMTrace R) : (a + b).queries = a.queries + b.queries := rfl
@[simp] theorem add_gates (a b : QMTrace R) : (a + b).gates = a.gates ++ b.gates := rfl

/-- Not commutative: the gate lists are concatenated in order of execution. -/
instance : AddMonoid (QMTrace R) where
  add_assoc _ _ _ := QMTrace.ext (Nat.add_assoc _ _ _) (List.append_assoc _ _ _)
  zero_add _ := QMTrace.ext (Nat.zero_add _) (List.nil_append _)
  add_zero _ := QMTrace.ext (Nat.add_zero _) (List.append_nil _)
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
def oneQuery : QMTrace R := ⟨1, []⟩

/-- The trace of applying the gate `G`. -/
def ofGate (G : Gate R) : QMTrace R := ⟨0, [G]⟩

end QMTrace

/-! ## Semantics -/

/-- The semantic monad: a probability distribution over results, threading the current pure
state and the trace so far. -/
abbrev Sem (R : Register) : Type → Type := StateT (PureState R × QMTrace R) PMF

variable {R : Register} {α β : Type}

noncomputable section

/-- How each operation acts, given the oracle gate `O`. -/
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

/-- The trace so far is only carried along: executing from trace `c` puts `c` in front of the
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
