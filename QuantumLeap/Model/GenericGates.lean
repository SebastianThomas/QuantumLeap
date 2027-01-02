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
  set P : HilbertOperator R :=
    Matrix.vecMulVec (v : StateVector R) (star (v : StateVector R)) with hP
  have hdot : star v.vec.ofLp ⬝ᵥ v.vec.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have hstar : star P = P := by
    rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_vecMulVec, star_star]
  have hidem : P * P = P := by
    rw [hP, Matrix.vecMulVec_mul_vecMulVec, hdot, one_smul]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [star_sub, star_one, star_nsmul, hstar]
  noncomm_ring
  simp [hidem]

/-- The reflection `2 |v⟩⟨v| - I` about the unit vector `v`. -/
def reflection (v : PureState R) : Gate R :=
  ofUnitary _ (reflection_mem_unitaryGroup v)

theorem reflection_applyVec (v : PureState R) (w : StateVector R) :
    (reflection v).applyVec w = (2 * inner ℂ v.vec w) • v.vec - w := by
  ext i
  change (2 • Matrix.vecMulVec _ _ - 1 : HilbertOperator R).mulVec _ i = _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.one_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp
  ring

/-! conj_reflection & helpers -/
/-- Gates are equal when they act equally on all vectors. -/
theorem ext_applyVec {G K : Gate R}
    (h : ∀ w : StateVector R, G.applyVec w = K.applyVec w) : G = K := by
  apply ext
  intros i j
  exact congrFun (congrFun (HilbertOperator.ext_of_applyVec_eq h) i ) j

theorem applyVec_inv_applyVec (U : Gate R) (w : StateVector R) :
    U.applyVec (U⁻¹.applyVec w) = w := by
  exact applyVec_conjTranspose_applyVec U w

theorem inner_applyVec_left (U : Gate R) (v w : StateVector R) :
    inner ℂ (U.applyVec v) w = inner ℂ v (U⁻¹.applyVec w) := by
  nth_rw 1 [← applyVec_inv_applyVec U w]
  exact HilbertOperator.inner_applyVec_applyVec_of_mem_unitaryGroup U.unitary _ _

/-- Conjugating a reflection by a unitary reflects about the image state. -/
theorem conj_reflection (U : Gate R) (v : PureState R) :
    U * reflection v * U⁻¹ = reflection (U.apply v) := by
  apply ext_applyVec
  intro w
  rw [mul_applyVec, mul_applyVec]
  rw [reflection_applyVec, reflection_applyVec]
  rw [applyVec_sub, applyVec_smul, applyVec_inv_applyVec]
  rw [apply_coe, inner_applyVec_left]

theorem exists_apply_ket_eq (x : R.Index) (ψ : PureState R) :
    ∃ G : Gate R, G.apply (PureState.ket x) = ψ := by
  have horth : Orthonormal ℂ
      (({x} : Set R.Index).domRestrict fun _ => (ψ : StateVector R)) := by
    constructor
    · simp_all only [Set.domRestrict_apply, PureState.norm_eq_one', implies_true]
    · simp_all only [Set.domRestrict_apply, inner_self_eq_norm_sq_to_K, PureState.norm_eq_one',
        Complex.coe_algebraMap, Complex.ofReal_one, one_pow, one_ne_zero, Subsingleton.pairwise]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨ofUnitary _
    ((EuclideanSpace.basisFun R.Index ℂ).toMatrix_orthonormalBasis_mem_unitary b), ?_⟩
  simp_all only [orthonormal_subsingleton_iff, Set.domRestrict_apply, PureState.norm_eq_one',
      implies_true, Set.mem_singleton_iff, forall_eq]
  ext i
  rw [apply_ket]
  change b x i = ψ i
  rw [hb]

/-- Any pure state can be sent to any other by some gate. -/
theorem exists_apply_eq (ψ φ : PureState R) : ∃ G : Gate R, G.apply ψ = φ := by
  obtain ⟨x⟩ : Nonempty R.Index := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h := ψ.norm_eq_one
    rw [EuclideanSpace.norm_eq] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, zero_ne_one] at h
  obtain ⟨Gψ, hψ⟩ := exists_apply_ket_eq x ψ
  obtain ⟨Gφ, hφ⟩ := exists_apply_ket_eq x φ
  refine ⟨Gφ * Gψ.conjTranspose, ?_⟩
  rw [mul_apply, ← hψ]
  have h : Gψ.conjTranspose.apply (Gψ.apply (PureState.ket x)) = PureState.ket x := by
    ext i
    change Gψ.conjTranspose.applyVec (Gψ.applyVec (PureState.ket x)) i = _
    rw [conjTranspose_applyVec_applyVec]
  rw [h]
  exact PureState.ext (congrFun (congrArg WithLp.ofLp (congrArg PureState.vec hφ)))

/-- Some gate sending `ψ` to `φ`, chosen by `exists_apply_eq`. -/
def mapping (ψ φ : PureState R) : Gate R :=
  Classical.choose (exists_apply_eq ψ φ)

@[simp]
theorem mapping_apply (ψ φ : PureState R) : (mapping ψ φ).apply ψ = φ :=
  Classical.choose_spec (exists_apply_eq ψ φ)

end

end Cslib.Quantum.Gate
