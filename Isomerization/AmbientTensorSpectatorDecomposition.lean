import Isomerization.FullProductAmbientProjection

open scoped BigOperators InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem spinorAmbientProduct_left_linearCombination
    {n : ℕ} {I : Type*} [Fintype I] (S : Finset (Fin n))
    (a : I → FermionAmbientL2 S.card) (b : FermionAmbientL2 (n - S.card)) (q : I → ℂ) :
    spinorAmbientProduct S (∑ i, q i • a i) b =
      ∑ i, q i • spinorAmbientProduct S (a i) b := by
  apply (spinorL2ClusterSplit S).injective
  simp only [map_sum, map_smul, spinorL2ClusterSplit_product]
  let P := l2ProductTensorRight (μ := spinPositionMeasure S.card) (spinorAmbientL2ToL2 (n - S.card) b)
  change P (∑ i, q i • spinorAmbientL2ToL2 _ (a i)) = ∑ i, q i • P (spinorAmbientL2ToL2 _ (a i))
  simp only [map_sum, map_smul]

set_option maxHeartbeats 5000000 in
/-- A physical ground-tensor state decomposes over the orthonormal
right-hand basis. The active coefficient vectors remain in the left
span and their squared norms sum to the total physical mass. -/
theorem exists_ambientTensorSpan_spectator_decomposition {n : ℕ} {I K : Type*} [Fintype I] [Fintype K]
    (S : Finset (Fin n)) (a : I → FermionAmbientL2 S.card) (b : K → FermionAmbientL2 (n - S.card))
    (hb : Orthonormal ℂ b) (z : FermionAmbientL2 n) (hz : z ∈ ambientTensorSpan S a b) :
    ∃ u : K → FermionAmbientL2 S.card,
      (∀ j, u j ∈ Submodule.span ℂ (Set.range a)) ∧
      z = ∑ j, spinorAmbientProduct S (u j) (b j) ∧ ∑ j, ‖u j‖ ^ 2 = ‖z‖ ^ 2 := by
  classical
  let p (ij : I × K) := spinorAmbientProduct S (a ij.1) (b ij.2)
  have hRange : LinearMap.range (Fintype.linearCombination ℂ p) = ambientTensorSpan S a b :=
    Fintype.range_linearCombination _ _
  obtain ⟨q, hq⟩ := hRange.symm ▸ hz
  let u j := ∑ i, q (i, j) • a i
  have hMem (j : K) : u j ∈ Submodule.span ℂ (Set.range a) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hSum : z = ∑ j, spinorAmbientProduct S (u j) (b j) := by
    rw [← hq, Fintype.linearCombination_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      (spinorAmbientProduct_left_linearCombination S a (b j) (fun i => q (i, j))).symm
  refine ⟨u, hMem, hSum, ?_⟩
  have hInner : inner ℂ z z = ∑ j, inner ℂ (u j) (u j) := by
    rw [hSum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_sum, spinorAmbientProduct_inner, orthonormal_iff_ite.mp hb,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hMass := congrArg Complex.re hInner
  have hMassLeft (w : FermionAmbientL2 S.card) : (inner ℂ w w).re = ‖w‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  have hMassAll : (inner ℂ z z).re = ‖z‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  simpa only [Complex.re_sum, hMassLeft, hMassAll] using hMass.symm

end Isomerization
