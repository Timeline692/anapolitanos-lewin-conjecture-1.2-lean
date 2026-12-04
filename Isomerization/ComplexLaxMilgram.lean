import Mathlib.Analysis.InnerProductSpace.Dual

open InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (B : E →L⋆[ℂ] E →L[ℂ] ℂ) {c : ℝ}

/-- Coercivity of the real part bounds the representing operator from below. -/
theorem complexCoerciveOperator_bound
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) (v : E) :
    c * ‖v‖ ≤ ‖continuousLinearMapOfBilin B v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply (mul_le_mul_iff_left₀ hvpos).mp
  calc
    c * ‖v‖ * ‖v‖ = c * ‖v‖ ^ 2 := by ring
    _ ≤ (B v v).re := hB v
    _ = (inner ℂ (continuousLinearMapOfBilin B v) v).re := by
      rw [continuousLinearMapOfBilin_apply]
    _ ≤ ‖continuousLinearMapOfBilin B v‖ * ‖v‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem complexCoerciveOperator_antilipschitz (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) :
    AntilipschitzWith c⁻¹.toNNReal (continuousLinearMapOfBilin B) := by
  refine ContinuousLinearMap.antilipschitz_of_bound (continuousLinearMapOfBilin B) ?_
  intro v
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), ← inv_mul_le_iff₀ (inv_pos.mpr hc)]
  simpa using complexCoerciveOperator_bound B hB v

private theorem complexCoerciveOperator_range_eq_top (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) :
    LinearMap.range (continuousLinearMapOfBilin B) = ⊤ := by
  let A := continuousLinearMapOfBilin B
  have hclosed : IsClosed (LinearMap.range A : Set E) :=
    (complexCoerciveOperator_antilipschitz B hc hB).isClosed_range A.uniformContinuous
  haveI := hclosed.completeSpace_coe
  change LinearMap.range A = ⊤
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  have hzero : inner ℂ (A v) v = 0 := hv _ ⟨v, rfl⟩
  have hdiag : (B v v).re = 0 := by
    rw [← continuousLinearMapOfBilin_apply B v v]
    change (inner ℂ (A v) v).re = 0
    rw [hzero, Complex.zero_re]
  by_contra hne
  have hf : 0 < c * ‖v‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hne) _)
  exact (not_lt_of_ge (hdiag ▸ hB v)) hf

/-- A bounded complex sesquilinear form whose real part is coercive has
an invertible Riesz representative on the underlying Hilbert space. -/
def complexLaxMilgramEquiv (hc : 0 < c) (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) :
    E ≃L[ℂ] E :=
  ContinuousLinearEquiv.ofBijective (continuousLinearMapOfBilin B)
    (by
      rw [LinearMapClass.ker_eq_bot]
      exact (complexCoerciveOperator_antilipschitz B hc hB).injective)
    (complexCoerciveOperator_range_eq_top B hc hB)

@[simp]
theorem complexLaxMilgramEquiv_apply (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) (u v : E) :
    inner ℂ (complexLaxMilgramEquiv B hc hB u) v = B u v :=
  continuousLinearMapOfBilin_apply B u v

/-- The inverse Riesz representative solves the weak equation of a
coercive Hermitian form with a prescribed right hand side. -/
theorem complexLaxMilgramEquiv_symm_apply (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) (hHerm : ∀ u v, conj (B u v) = B v u)
    (f v : E) :
    B v ((complexLaxMilgramEquiv B hc hB).symm f) = inner ℂ v f := by
  let u := (complexLaxMilgramEquiv B hc hB).symm f
  have h : inner ℂ f v = B u v := by
    rw [← complexLaxMilgramEquiv_apply B hc hB u v]
    exact congrArg (fun w => inner ℂ w v) ((complexLaxMilgramEquiv B hc hB).apply_symm_apply f).symm
  rw [← hHerm u v, ← h]
  exact inner_conj_symm _ _

theorem complexLaxMilgramEquiv_symm_bound (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) (f : E) :
    c * ‖(complexLaxMilgramEquiv B hc hB).symm f‖ ≤ ‖f‖ := by
  let T := complexLaxMilgramEquiv B hc hB
  calc
    c * ‖T.symm f‖ ≤ ‖T (T.symm f)‖ := complexCoerciveOperator_bound B hB _
    _ = ‖f‖ := by rw [T.apply_symm_apply]

private def conjugationCLM : ℂ →L⋆[ℂ] ℂ where
  toFun := conj
  map_add' := map_add _
  map_smul' := map_mul _
  cont := Complex.continuous_conj

/-- Complex Lax--Milgram for a coercive Hermitian form and an arbitrary
continuous conjugate-linear functional. -/
theorem existsUnique_complex_laxMilgram (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) (hHerm : ∀ u v, conj (B u v) = B v u)
    (ℓ : E →L⋆[ℂ] ℂ) :
    ∃! u : E, ∀ v : E, B v u = ℓ v := by
  let g : E →L[ℂ] ℂ := conjugationCLM.comp ℓ
  let f := (toDual ℂ E).symm g
  let T := complexLaxMilgramEquiv B hc hB
  have hf (v : E) : inner ℂ v f = ℓ v := by
    rw [← inner_conj_symm]
    change conj (inner ℂ ((toDual ℂ E).symm g) v) = ℓ v
    rw [toDual_symm_apply]
    change conj (conj (ℓ v)) = ℓ v
    simp
  refine ⟨T.symm f, fun v => (complexLaxMilgramEquiv_symm_apply B hc hB hHerm f v).trans (hf v), ?_⟩
  intro u hu
  apply T.injective
  rw [T.apply_symm_apply]
  apply ext_inner_left ℂ
  intro v
  have h : inner ℂ (T u) v = B u v := complexLaxMilgramEquiv_apply B hc hB u v
  rw [← inner_conj_symm, h, hHerm, hu, hf]

end Isomerization
