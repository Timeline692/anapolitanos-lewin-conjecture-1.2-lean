import Isomerization.FullDecoupledAmbientInverse

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem norm_sq_l2ProductTensorProjection {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (a : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν) (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b)
    (x : Lp ℂ 2 (μ.prod ν)) :
    ‖l2ProductTensorProjection a b x‖ ^ 2 = ∑ i, ∑ j, ‖inner ℂ (l2ProductTensor (a i) (b j)) x‖ ^ 2 := by
  let v (ij : I × J) := l2ProductTensor (a ij.1) (b ij.2)
  let c (ij : I × J) := inner ℂ (v ij) x
  rw [l2ProductTensorProjection_apply_eq_groundProjection a b ha hb,
    ← Fintype.sum_prod_type (fun ij : I × J => ‖c ij‖ ^ 2)]
  change ‖∑ ij, c ij • v ij‖ ^ 2 = ∑ ij, ‖c ij‖ ^ 2
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), (orthonormal_l2ProductTensor a b ha hb).inner_sum c c Finset.univ,
    RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 2700000 in
/-- A nearby physical projection preserves the full decoupled spectral gap
on its new complement. This applies to the cutoff ground range in every
Dirichlet subdomain without an additional variational approximation. -/
theorem fullDecoupledAtGround_massGap_of_near_projection (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g : ℝ} (hg : 0 ≤ g) (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g) :
    ∀ (K : Submodule ℂ (FermionAmbientL2 n)) [K.HasOrthogonalProjection]
      {η : ℝ}, 0 ≤ η →
      ‖fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ - K.starProjection‖ ≤ η →
      ∀ u : fullProductFormDomain S, fullProductAmbientEmbedding S u ∈ Kᗮ →
        g * (1 - η ^ 2) * fullProductFormMass S u ≤
          (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) u u).re := by
  intro K _ η hη hClose u hu
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let x := fullProductAmbientEmbedding S u
  let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let Pp := fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let J := fullProductJointEmbedding S
  let T := spinorL2ClusterSplit S
  have hZero : K.starProjection x = 0 := K.starProjection_apply_eq_zero_iff.mpr hu
  have hNorm : ‖P x‖ ≤ η * ‖x‖ := by
    have h := (P - K.starProjection).le_opNorm x
    rw [ContinuousLinearMap.sub_apply, hZero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hClose (norm_nonneg x))
  have hNormSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [mul_pow] at hNormSq
  have hCoeff := norm_sq_l2ProductTensorProjection
    (coulombGroundBasisJointOfBinding m₁ Y₁ hb₁) (coulombGroundBasisJointOfBinding m₂ Y₂ hb₂)
    (coulombGroundBasisJointOfBinding_orthonormal m₁ Y₁ hb₁)
    (coulombGroundBasisJointOfBinding_orthonormal m₂ Y₂ hb₂) (J u)
  change ‖Pp (J u)‖ ^ 2 = twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (J u) at hCoeff
  have hSplit : T (P x) = Pp (J u) :=
    spinorL2ClusterSplit_fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ x
  rw [← hSplit, T.norm_map] at hCoeff
  have h := fullProductForm_massGap_of_core m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (fun z => (F z z).re)
    (Complex.continuous_re.comp (F.continuous.clm_apply continuous_id))
    (fullDecoupledAtEnergyPair_core_diag m₁ Y₁ m₂ Y₂ S E) hGap u
  rw [← hCoeff, fullProductFormMass_eq_norm_sq_ambientEmbedding] at h
  change g * (‖x‖ ^ 2 - ‖P x‖ ^ 2) ≤ (F u u).re at h
  have hLow : (1 - η ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
    rw [sub_mul, one_mul]
    exact sub_le_sub_left hNormSq _
  rw [fullProductFormMass_eq_norm_sq_ambientEmbedding, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hLow hg).trans h

set_option maxHeartbeats 1300000 in
theorem exists_fullDecoupledAtGround_massGap_of_near_projection (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    ∃ g > 0, ∀ (K : Submodule ℂ (FermionAmbientL2 n)) [K.HasOrthogonalProjection]
      {η : ℝ}, 0 ≤ η →
      ‖fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ - K.starProjection‖ ≤ η →
      ∀ u : fullProductFormDomain S, fullProductAmbientEmbedding S u ∈ Kᗮ →
        g * (1 - η ^ 2) * fullProductFormMass S u ≤
          (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) u u).re := by
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  exact ⟨g, hg, fullDecoupledAtGround_massGap_of_near_projection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hg.le hGap⟩

end Isomerization
