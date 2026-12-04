import Isomerization.ClusterCutoffProjection
import Isomerization.ProductL2Coefficients
import Mathlib.LinearAlgebra.LinearIndependent.Basic

open Set
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A uniform normalized cutoff bound extends homogeneously to the
entire linear space of unnormalized vectors. -/
theorem norm_embedding_cutoff_sub_le_of_unit_bound (J : D →L[ℂ] H) (F : D →L[ℂ] D)
    (S : Submodule ℂ D) (hJ : Function.Injective J) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcut : ∀ u ∈ S, ‖J u‖ = 1 → ‖J u - J (F u)‖ ^ 2 ≤ δ)
    (u : D) (hu : u ∈ S) :
    ‖J u - J (F u)‖ ≤ Real.sqrt δ * ‖J u‖ := by
  by_cases hz : J u = 0
  · have hu₀ : u = 0 := hJ (hz.trans (map_zero J).symm)
    simp [hu₀]
  let r := ‖J u‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let v := ((r⁻¹ : ℝ) : ℂ) • u
  have hv : v ∈ S := S.smul_mem _ hu
  have hNorm : ‖J v‖ = 1 := by
    dsimp only [v]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have h := hcut v hv hNorm
  have hr₀ : ‖J v - J (F v)‖ ≤ Real.sqrt δ :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hδ])
  dsimp only [v] at hr₀
  rw [F.map_smul, J.map_smul, J.map_smul, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul] at hr₀
  exact (div_le_iff₀ hr).mp hr₀

/-- A relative norm error bounds the corresponding change of every Gram entry. -/
theorem norm_inner_sub_inner_le_of_relative_errors (u v u' v' : H) {η ξ : ℝ}
    (hη : 0 ≤ η)
    (hu : ‖u - u'‖ ≤ η * ‖u‖) (hv : ‖v - v'‖ ≤ ξ * ‖v‖) :
    ‖inner ℂ u' v' - inner ℂ u v‖ ≤ (η + ξ + η * ξ) * ‖u‖ * ‖v‖ := by
  have hu' : ‖u' - u‖ ≤ η * ‖u‖ := by rwa [norm_sub_rev]
  have hv' : ‖v' - v‖ ≤ ξ * ‖v‖ := by rwa [norm_sub_rev]
  have hV : ‖v'‖ ≤ (1 + ξ) * ‖v‖ := by
    calc
      _ = ‖(v' - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖v' - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ξ * ‖v‖ + ‖v‖ := add_le_add_right hv' _
      _ = _ := by ring
  have heq : inner ℂ u' v' - inner ℂ u v =
      inner ℂ (u' - u) v' + inner ℂ u (v' - v) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [heq]
  calc
    _ ≤ ‖inner ℂ (u' - u) v'‖ + ‖inner ℂ u (v' - v)‖ := norm_add_le _ _
    _ ≤ ‖u' - u‖ * ‖v'‖ + ‖u‖ * ‖v' - v‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (η * ‖u‖) * ((1 + ξ) * ‖v‖) + ‖u‖ * (ξ * ‖v‖) :=
      add_le_add (mul_le_mul hu' hV (norm_nonneg _) (mul_nonneg hη (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
    _ = _ := by ring

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

/-- Uniform exponential cutoff controls the Gram form on the whole ground
space and preserves linear independence for sufficiently large radii. -/
theorem uniform_clusterInteriorMultiplier_gram_and_injOn_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L M R₀ : ℝ, 0 < a ∧ 0 < L ∧ 0 ≤ M ∧ 0 < R₀ ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) →
        ∀ {R : ℝ} (hR : 0 < R), R₀ ≤ R →
          let S := closedFragmentGroundSpace m Y n
          let F := clusterInteriorMultiplier c hR
          let η := Real.sqrt (Real.exp (-2 * a * R) * M)
          InjOn (fun u => formEmbedding n (F u)) S ∧
            ∀ u ∈ S, ∀ v ∈ S,
              ‖inner ℂ (formEmbedding n (F u)) (formEmbedding n (F v)) -
                  inner ℂ (formEmbedding n u) (formEmbedding n v)‖ ≤
                (2 * η + η ^ 2) * ‖formEmbedding n u‖ * ‖formEmbedding n v‖ := by
  obtain ⟨a, L, M, ha, hL, hM, hClose⟩ :=
    uniform_clusterInteriorMultiplier_embedding_close_on_compact m ν hn hnZ hK hne
  let R₀ := 1 + M / a
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨a, L, M, R₀, ha, hL, hM, hR₀, fun Q hQ Y c hY hsep R hR hRge => ?_⟩
  let F := clusterInteriorMultiplier (n := n) c hR
  let δ := Real.exp (-2 * a * R) * M
  have hδ : 0 ≤ δ := mul_nonneg (Real.exp_nonneg _) hM
  have hsmall : δ ≤ 1 / 2 := by
    have hRM : M / a ≤ R := (le_add_of_nonneg_left zero_le_one).trans hRge
    have hMle := (div_le_iff₀ ha).mp hRM
    dsimp only [δ]
    rw [show -2 * a * R = -(2 * a * R) by ring, Real.exp_neg, inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hMle, Real.add_one_le_exp (2 * a * R)]
  have hUnit (u : sobolevGraphClosure n) (hu : IsClosedFragmentGroundMinimizer m Y n u) :
      ‖formEmbedding n u - formEmbedding n (F u)‖ ^ 2 ≤ δ :=
    hClose Q hQ Y c hY hsep hR u hu
  refine ⟨cutoff_embedding_injOn_groundSpace m Y F (hsmall.trans_lt (by norm_num)) hUnit, ?_⟩
  intro u hu v hv
  have hRel (w : sobolevGraphClosure n) (hw : w ∈ closedFragmentGroundSpace m Y n) :
      ‖formEmbedding n w - formEmbedding n (F w)‖ ≤ Real.sqrt δ * ‖formEmbedding n w‖ :=
    norm_embedding_cutoff_sub_le_of_unit_bound (formEmbedding n) F _ (formEmbedding_injective n) hδ
      (fun z hz hNorm => hUnit z (isClosedFragmentGroundMinimizer_of_mem_groundSpace hz hNorm)) w hw
  have h := norm_inner_sub_inner_le_of_relative_errors (formEmbedding n u) (formEmbedding n v)
    (formEmbedding n (F u)) (formEmbedding n (F v)) (Real.sqrt_nonneg δ)
    (hRel u hu) (hRel v hv)
  change _ ≤ (2 * Real.sqrt δ + (Real.sqrt δ) ^ 2) * ‖formEmbedding n u‖ * ‖formEmbedding n v‖
  convert h using 1
  ring

/-- Injection of the cutoff on the ground space preserves all linear
independence relations in its indexed families. -/
theorem linearIndependent_cutoffGroundFamily_iff {ι' : Type*} (m : Molecule) (Y : Configuration m)
    (F : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n)
    (hInj : InjOn (fun u => formEmbedding n (F u)) (closedFragmentGroundSpace m Y n))
    (u : ι' → sobolevGraphClosure n) (hu : ∀ i, u i ∈ closedFragmentGroundSpace m Y n) :
    LinearIndependent ℂ (fun i => formEmbedding n (F (u i))) ↔ LinearIndependent ℂ u := by
  let L := ((formEmbedding n).comp F).toLinearMap
  have hspan : Submodule.span ℂ (range u) ≤ closedFragmentGroundSpace m Y n := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hu i
  exact L.linearIndependent_iff_of_injOn (hInj.mono hspan)

section Products

open MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Errors in the two fragments propagate to an elementary product
with relative error equal to the sum of the errors and their product. -/
theorem norm_l2ProductTensor_sub_le_of_relative_errors (a a' : Lp ℂ 2 μ) (b b' : Lp ℂ 2 ν)
    {η ξ : ℝ} (hη : 0 ≤ η) (ha : ‖a - a'‖ ≤ η * ‖a‖) (hb : ‖b - b'‖ ≤ ξ * ‖b‖) :
    ‖l2ProductTensor a b - l2ProductTensor a' b'‖ ≤ (η + ξ + η * ξ) * ‖l2ProductTensor a b‖ := by
  have hb' : ‖b'‖ ≤ (1 + ξ) * ‖b‖ := by
    calc
      _ = ‖(b' - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖b' - b‖ + ‖b‖ := norm_add_le _ _
      _ ≤ ξ * ‖b‖ + ‖b‖ := add_le_add_right (by rwa [norm_sub_rev]) _
      _ = _ := by ring
  have hsum : l2ProductTensor a b - l2ProductTensor a' b' =
      l2ProductTensorRight b' (a - a') + l2ProductTensorLeft a (b - b') := by
    simp only [map_sub, l2ProductTensorRight_apply, l2ProductTensorLeft_apply]
    abel
  rw [hsum]
  calc
    _ ≤ ‖l2ProductTensorRight b' (a - a')‖ + ‖l2ProductTensorLeft a (b - b')‖ := norm_add_le _ _
    _ = ‖a - a'‖ * ‖b'‖ + ‖a‖ * ‖b - b'‖ := by
      simp only [l2ProductTensorRight_apply, l2ProductTensorLeft_apply, norm_l2ProductTensor]
    _ ≤ (η * ‖a‖) * ((1 + ξ) * ‖b‖) + ‖a‖ * (ξ * ‖b‖) :=
      add_le_add (mul_le_mul ha hb' (norm_nonneg _) (mul_nonneg hη (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    _ = _ := by rw [norm_l2ProductTensor]; ring

/-- The corresponding Gram bound for pairs of elementary products. -/
theorem norm_l2ProductTensor_inner_sub_inner_le_of_relative_errors
    (a₁ a₂ a₁' a₂' : Lp ℂ 2 μ) (b₁ b₂ b₁' b₂' : Lp ℂ 2 ν)
    {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (ha₁ : ‖a₁ - a₁'‖ ≤ η * ‖a₁‖) (ha₂ : ‖a₂ - a₂'‖ ≤ η * ‖a₂‖)
    (hb₁ : ‖b₁ - b₁'‖ ≤ ξ * ‖b₁‖) (hb₂ : ‖b₂ - b₂'‖ ≤ ξ * ‖b₂‖) :
    let ζ := η + ξ + η * ξ
    ‖inner ℂ (l2ProductTensor a₁' b₁') (l2ProductTensor a₂' b₂') -
        inner ℂ (l2ProductTensor a₁ b₁) (l2ProductTensor a₂ b₂)‖ ≤
      (2 * ζ + ζ ^ 2) * ‖l2ProductTensor a₁ b₁‖ * ‖l2ProductTensor a₂ b₂‖ := by
  have h := norm_inner_sub_inner_le_of_relative_errors
    (l2ProductTensor a₁ b₁) (l2ProductTensor a₂ b₂) (l2ProductTensor a₁' b₁') (l2ProductTensor a₂' b₂')
    (show 0 ≤ η + ξ + η * ξ by positivity)
    (norm_l2ProductTensor_sub_le_of_relative_errors a₁ a₁' b₁ b₁' hη ha₁ hb₁)
    (norm_l2ProductTensor_sub_le_of_relative_errors a₂ a₂' b₂ b₂' hη ha₂ hb₂)
  dsimp only
  convert h using 1
  ring

end Products

end Isomerization
