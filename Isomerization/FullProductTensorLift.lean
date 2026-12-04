import Isomerization.FullProductGroundProjection
import Isomerization.OccupationSupportedProduct

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem fullProductJointEmbedding_clusterProduct_core (S : Finset (Fin n))
    (ψ : FermionFormCore S.card) (φ : FermionFormCore (n - S.card)) :
    fullProductJointEmbedding S (fullProductCoreToClosure S (fullProductCore_clusterProduct S ψ φ)) =
      l2ProductTensor (fermionFormJointL2 S.card (formCoreToClosure S.card ψ))
        (fermionFormJointL2 (n - S.card) (formCoreToClosure (n - S.card) φ)) := by
  rw [fullProductJointEmbedding_core, fermionFormJointL2_core, fermionFormJointL2_core]
  unfold smoothSpinorProductL2
  have h := smoothSpinorAmbientL2_eq_of_clusterProduct S ψ φ
    (fullProductCore_clusterProduct S ψ φ).property.2
    (show (fullProductCore_clusterProduct S ψ φ).val = clusterProduct S ψ.val φ.val from rfl)
  rw [h, spinorL2ClusterSplit_product]

private theorem norm_fullProductCore_clusterProduct_le (S : Finset (Fin n))
    (ψ : FermionFormCore S.card) (φ : FermionFormCore (n - S.card)) :
    ‖fullProductCoreToClosure S (fullProductCore_clusterProduct S ψ φ)‖ ≤
      ‖formCoreToClosure S.card ψ‖ * ‖formCoreToClosure (n - S.card) φ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change ‖fullProductCoreGraph S (fullProductCore_clusterProduct S ψ φ)‖ ^ 2 ≤
    (‖formCoreGraph S.card ψ‖ * ‖formCoreGraph (n - S.card) φ‖) ^ 2
  rw [fullProductCoreGraph_norm_sq, mul_pow, formCoreGraph_norm_sq, formCoreGraph_norm_sq]
  change mass (clusterProduct S ψ.val φ.val) + kineticEnergy (clusterProduct S ψ.val φ.val) ≤ _
  rw [mass_clusterProduct, kineticEnergy_clusterProduct S ψ.val φ.val
    (fun s => (ψ.property.2 s).1.differentiable (by simp))
    (fun s => (φ.property.2 s).1.differentiable (by simp))]
  nlinarith only [mul_nonneg (kineticEnergy_nonneg ψ.val) (kineticEnergy_nonneg φ.val)]

set_option maxHeartbeats 2000000 in
/-- Approximate each fragment graph vector by smooth states and take the
product in the full block-antisymmetric graph. The physical representative
of the limit is the exact L² tensor product. -/
theorem exists_fullProductTensorLift_of_coreLimits (S : Finset (Fin n))
    (v : sobolevGraphClosure S.card) (w : sobolevGraphClosure (n - S.card))
    (ψ : ℕ → FermionFormCore S.card) (φ : ℕ → FermionFormCore (n - S.card))
    (hψ : Tendsto (fun j => formCoreToClosure S.card (ψ j)) atTop (𝓝 v))
    (hφ : Tendsto (fun j => formCoreToClosure (n - S.card) (φ j)) atTop (𝓝 w)) :
    ∃ u : fullProductFormDomain S,
      Tendsto (fun j => fullProductCoreToClosure S (fullProductCore_clusterProduct S (ψ j) (φ j))) atTop (𝓝 u) ∧
      fullProductJointEmbedding S u = l2ProductTensor (fermionFormJointL2 S.card v)
        (fermionFormJointL2 (n - S.card) w) ∧ ‖u‖ ≤ ‖v‖ * ‖w‖ := by
  let f (j : ℕ) := formCoreToClosure S.card (ψ j)
  let g (j : ℕ) := formCoreToClosure (n - S.card) (φ j)
  let z (j : ℕ) := fullProductCoreToClosure S (fullProductCore_clusterProduct S (ψ j) (φ j))
  have hDiff (i j : ℕ) : ‖z i - z j‖ ≤ ‖f i - f j‖ * ‖g i‖ + ‖f j‖ * ‖g i - g j‖ := by
    let a := fullProductCore_clusterProduct S (ψ i - ψ j) (φ i)
    let b := fullProductCore_clusterProduct S (ψ j) (φ i - φ j)
    have hAdd : fullProductCore_clusterProduct S (ψ i) (φ i) -
        fullProductCore_clusterProduct S (ψ j) (φ j) = a + b := by
      apply Subtype.ext
      funext s x
      simp only [a, b, Submodule.coe_sub, Submodule.coe_add, fullProductCore_clusterProduct,
        clusterProduct, Pi.sub_apply, Pi.add_apply]
      ring
    have heq : z i - z j = fullProductCoreToClosure S a + fullProductCoreToClosure S b := by
      simpa only [z, map_add, map_sub] using congrArg (fullProductCoreToClosure S) hAdd
    have ha := norm_fullProductCore_clusterProduct_le S (ψ i - ψ j) (φ i)
    have hb := norm_fullProductCore_clusterProduct_le S (ψ j) (φ i - φ j)
    rw [map_sub] at ha hb
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  obtain ⟨Cf, hCf⟩ := hψ.cauchySeq.isBounded_range.exists_norm_le
  obtain ⟨Cg, hCg⟩ := hφ.cauchySeq.isBounded_range.exists_norm_le
  let C := max 1 (max Cf Cg)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hfBound (j : ℕ) : ‖f j‖ ≤ C :=
    (hCf (f j) (mem_range_self j)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hgBound (j : ℕ) : ‖g j‖ ≤ C :=
    (hCg (g j) (mem_range_self j)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCauchy : CauchySeq z := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    let δ := ε / (C + C)
    have hδ : 0 < δ := div_pos hε (add_pos hC hC)
    obtain ⟨Nf, hNf⟩ := Metric.cauchySeq_iff.mp hψ.cauchySeq δ hδ
    obtain ⟨Ng, hNg⟩ := Metric.cauchySeq_iff.mp hφ.cauchySeq δ hδ
    refine ⟨max Nf Ng, fun i hi j hj => ?_⟩
    have hfi : ‖f i - f j‖ < δ := by
      rw [← dist_eq_norm]
      exact hNf i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
    have hgi : ‖g i - g j‖ < δ := by
      rw [← dist_eq_norm]
      exact hNg i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
    calc
      dist (z i) (z j) = ‖z i - z j‖ := dist_eq_norm _ _
      _ ≤ ‖f i - f j‖ * ‖g i‖ + ‖f j‖ * ‖g i - g j‖ := hDiff i j
      _ ≤ ‖f i - f j‖ * C + C * ‖g i - g j‖ := add_le_add
        (mul_le_mul_of_nonneg_left (hgBound i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hfBound j) (norm_nonneg _))
      _ < δ * C + C * δ :=
        add_lt_add (mul_lt_mul_of_pos_right hfi hC) (mul_lt_mul_of_pos_left hgi hC)
      _ = ε := by rw [mul_comm C δ, ← mul_add, div_mul_cancel₀ _ (add_pos hC hC).ne']
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨u, hu, ?_, ?_⟩
  · have hJ := (fullProductJointEmbedding S).continuous.continuousAt.tendsto.comp hu
    have hA := (fermionFormJointL2 S.card).continuous.continuousAt.tendsto.comp hψ
    have hB := (fermionFormJointL2 (n - S.card)).continuous.continuousAt.tendsto.comp hφ
    have hP := l2ProductTensor_tendsto hA hB
    exact tendsto_nhds_unique hJ (by simpa only [Function.comp_def, z, fullProductJointEmbedding_clusterProduct_core] using hP)
  · exact le_of_tendsto_of_tendsto' hu.norm (hψ.norm.mul hφ.norm)
      (fun j => norm_fullProductCore_clusterProduct_le S (ψ j) (φ j))

theorem exists_fullProductTensorLift (S : Finset (Fin n))
    (v : sobolevGraphClosure S.card) (w : sobolevGraphClosure (n - S.card)) :
    ∃ u : fullProductFormDomain S,
      fullProductJointEmbedding S u = l2ProductTensor (fermionFormJointL2 S.card v)
        (fermionFormJointL2 (n - S.card) w) ∧ ‖u‖ ≤ ‖v‖ * ‖w‖ := by
  obtain ⟨f, hf, hfv⟩ := mem_closure_iff_seq_limit.mp (formCoreToClosure_denseRange S.card v)
  obtain ⟨g, hg, hgw⟩ := mem_closure_iff_seq_limit.mp (formCoreToClosure_denseRange (n - S.card) w)
  choose ψ hψ using hf
  choose φ hφ using hg
  obtain ⟨u, _, hu, hNorm⟩ := exists_fullProductTensorLift_of_coreLimits S v w ψ φ
    (by simpa only [hψ] using hfv) (by simpa only [hφ] using hgw)
  exact ⟨u, hu, hNorm⟩

end Isomerization
