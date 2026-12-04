import Isomerization.ClosePairReferenceProjection
import Isomerization.FullProductAmbientProjection

open Set
open scoped InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem exists_unit_mem_submodule_close_of_lt_one
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (P : Submodule ℂ H)
    {x y : H} (hx : ‖x‖ = 1) (hy : y ∈ P) (h : ‖y - x‖ < 1) :
    ∃ z ∈ P, ‖z‖ = 1 ∧ ‖z - x‖ ≤ 2 * ‖y - x‖ := by
  let z := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have hy₀ : 0 < ‖y‖ := by
    by_contra! h₀
    have hZero : y = 0 := norm_eq_zero.mp (le_antisymm h₀ (norm_nonneg _))
    simp only [hZero, zero_sub, norm_neg, hx, lt_self_iff_false] at h
  have hzNorm : ‖z‖ = 1 := by
    rw [show ‖z‖ = ‖((‖y‖⁻¹ : ℝ) : ℂ) • y‖ by rfl, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy₀), inv_mul_cancel₀ hy₀.ne']
  have hzDiff : ‖z - y‖ = |1 - ‖y‖| := by
    change ‖((‖y‖⁻¹ : ℝ) : ℂ) • y - y‖ = _
    calc
      _ = ‖(((‖y‖⁻¹ : ℝ) : ℂ) - 1) • y‖ := by rw [sub_smul, one_smul]
      _ = |(‖y‖⁻¹ - 1) * ‖y‖| := by
        rw [norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      _ = _ := by rw [sub_mul, inv_mul_cancel₀ hy₀.ne', one_mul]
  have hxDiff : |1 - ‖y‖| ≤ ‖y - x‖ := by
    rw [← hx, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  refine ⟨z, P.smul_mem _ hy, hzNorm, ?_⟩
  calc
    _ ≤ ‖z - y‖ + ‖y - x‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - y) (y - x)
    _ ≤ _ := by linarith only [hzDiff, hxDiff]

open private finiteDimensional_ambientTensorSpan from Isomerization.FullProductAmbientProjection in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
/-- The normalized labelled representative of a buffered old pair can be
replaced by a normalized state in the physical tensor span of its two
isolated ground spaces. The projection defect gives an explicit L² error. -/
theorem exists_closePair_normalized_ambientGroundTensor_near {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (σ : Fin n → Bool)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons) :
    let S := electronicRegionIndices (some ∘ σ) false
    let q := clusterAssignmentAllocation σ
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let E₀ := fragmentGroundEnergy m₁ (Q false) S.card + fragmentGroundEnergy m₂ (Q true) (n - S.card)
    ∃ g > 0, ∀ (Y : Configuration m) (c : Bool → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Q a)) →
      ∀ (R d : ℝ), 0 < R → 0 < d →
      (Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)) →
      (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ R) →
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
        closedMass u = 1 → closedFragmentEnergyForm m Y n u ≤ E₀ →
        clusterCrossNormBound m n d / g < 1 →
        let a := fun i => (coulombGroundBasisVectorOfBinding m₁ (nuclearFragmentConfiguration m Y ν false)
          (fragmentBindingCondition_of_le_charge _ _ h₁) i).val
        let b := fun j => (coulombGroundBasisVectorOfBinding m₂ (nuclearFragmentConfiguration m Y ν true)
          (fragmentBindingCondition_of_le_charge _ _ h₂) j).val
        let w := (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
          occupationAssignmentPhysicalComponent R c σ (formEmbedding n u)
        ∃ z ∈ ambientTensorSpan S a b, ‖z‖ = 1 ∧ ‖z - w‖ ≤ 2 * Real.sqrt (clusterCrossNormBound m n d / g) := by
  intro S q m₁ m₂ E₀
  obtain ⟨g, hg, hUniform⟩ := exists_closePair_groundProjection_defect_le m ν Q σ h₁ h₂
  refine ⟨g, hg, ?_⟩
  intro Y c hShape R d hR hd hSep hFour hY u hu hMass hEnergy hSmall a b w
  let J := spinorL2ClusterSplit S
  let P := ambientTensorProjection S a b
  have hSplit : J w = occupationRepresentativeProductMap R c q σ S u := by
    simp only [J, w, occupationRepresentativeProductMap,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      map_smul]
  have hNorm : ‖w‖ = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by
      rw [← J.norm_map, hSplit, occupationRepresentativeProductMap_norm_sq hR hFour q σ rfl S hu, hMass]
    nlinarith only [h, norm_nonneg w]
  have hDefect : ‖w - P w‖ ^ 2 ≤ clusterCrossNormBound m n d / g := by
    rw [← J.norm_map, map_sub, show J (P w) =
      l2ProductTensorProjection (fun i => spinorAmbientL2ToL2 S.card (a i))
        (fun j => spinorAmbientL2ToL2 (n - S.card) (b j)) (J w) from
      spinorL2ClusterSplit_ambientTensorProjection S a b w, hSplit]
    exact hUniform Y c hShape R d hR hd hSep hFour hY u hu hMass hEnergy
  have hNonneg : 0 ≤ clusterCrossNormBound m n d / g := (sq_nonneg _).trans hDefect
  have hRoot : ‖P w - w‖ ≤ Real.sqrt (clusterCrossNormBound m n d / g) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [norm_sub_rev, Real.sq_sqrt hNonneg]
  have hClose : ‖P w - w‖ < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sub_rev, one_pow]
    exact hDefect.trans_lt hSmall
  letI := finiteDimensional_ambientTensorSpan S a b
  letI : CompleteSpace (ambientTensorSpan S a b) := FiniteDimensional.complete ℂ _
  have hMem : P w ∈ ambientTensorSpan S a b := (ambientTensorSpan S a b).starProjection_apply_mem w
  obtain ⟨z, hz, hzOne, hzw⟩ := exists_unit_mem_submodule_close_of_lt_one (ambientTensorSpan S a b) hNorm hMem hClose
  exact ⟨z, hz, hzOne, hzw.trans (mul_le_mul_of_nonneg_left hRoot zero_le_two)⟩

end Isomerization
