module

public import QuantumLeap.Model.Tensor

/-!
# Oracles

The input of a query algorithm is a black-box function `f : D.Index → Bool` on a domain register
`D`. Programs access it only through an oracle gate. We take the standard bit oracle

  `O_f |x, b⟩ = |x, b ⊕ f x⟩`

on `QueryRegister D = D.prod (Qubits 1)` as the primitive. The phase oracle
`(-1)^(f x)` is derived from it by phase kickback (`bitOracle_apply_tensor_minus`). This is the
setting the lower bound (E2) needs, because the bit oracle, unlike an uncontrolled phase oracle,
distinguishes `f` from `¬f`.
-/

@[expose] public section

namespace QuantumLeap

open Cslib.Quantum

/-- The register the standard oracle acts on: the input register `D` and one output qubit. -/
abbrev QueryRegister (D : Register) : Register := D.prod (Qubits 1)

/-- Flip a qubit label `b` if `c` holds: `b ⊕ c`. -/
def xorBit (b : Fin 2) (c : Bool) : Fin 2 :=
  if c then b.rev else b

@[simp]
theorem xorBit_xorBit (b : Fin 2) (c : Bool) : xorBit (xorBit b c) c = b := by
  cases c <;> simp [xorBit]

variable {D : Register}

/-- The basis permutation `(x, b) ↦ (x, b ⊕ f x)` underlying the bit oracle. -/
def oraclePerm (f : D.Index → Bool) : Equiv.Perm (QueryRegister D).Index :=
  Function.Involutive.toPerm (fun i => (i.1, xorBit i.2 (f i.1)))
    fun i => Prod.ext rfl (xorBit_xorBit i.2 (f i.1))

noncomputable section

/-- The standard bit oracle `O_f |x, b⟩ = |x, b ⊕ f x⟩`. -/
def bitOracle (f : D.Index → Bool) : Gate (QueryRegister D) :=
  Gate.ofPerm (oraclePerm f)

theorem bitOracle_apply_ket (f : D.Index → Bool) (x : D.Index) (b : Fin 2) :
    (bitOracle f).apply (PureState.ket (R := QueryRegister D) (x, b)) =
      PureState.ket (R := QueryRegister D) (x, xorBit b (f x)) := by
  sorry

/-- A diagonal matrix with entries `±1` is unitary. -/
theorem phaseOracle_mem_unitaryGroup (f : D.Index → Bool) :
    (Matrix.diagonal fun x => if f x then (-1 : ℂ) else 1) ∈ Matrix.unitaryGroup D.Index ℂ := by
  sorry

/-- The phase oracle `|x⟩ ↦ (-1)^(f x) |x⟩`. It is not an operation of the quantum monad: it
is only realized through `bitOracle` and phase kickback. -/
def phaseOracle (f : D.Index → Bool) : Gate D :=
  Gate.ofUnitary _ (phaseOracle_mem_unitaryGroup f)

/-- The raw vector `(|0⟩ - |1⟩) / √2`. -/
def minusVec : StateVector (Qubits 1) :=
  WithLp.toLp 2 fun b : Fin 2 => if b = 0 then ((Real.sqrt 2)⁻¹ : ℂ) else -((Real.sqrt 2)⁻¹ : ℂ)

theorem norm_minusVec : ‖minusVec‖ = 1 := by
  sorry

/-- The state `|−⟩ = (|0⟩ - |1⟩) / √2`. -/
def minusState : PureState (Qubits 1) :=
  PureState.ofVec minusVec norm_minusVec

/-- **Phase kickback**: on `|ψ⟩|−⟩` the bit oracle acts as the phase oracle,
`O_f (|ψ⟩|−⟩) = (Z_f |ψ⟩)|−⟩`. -/
theorem bitOracle_apply_tensor_minus (f : D.Index → Bool) (ψ : PureState D) :
    (bitOracle f).apply (ψ.tensor minusState) = ((phaseOracle f).apply ψ).tensor minusState := by
  sorry

end

end QuantumLeap
