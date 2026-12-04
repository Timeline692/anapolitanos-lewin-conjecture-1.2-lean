import Isomerization.AssignmentCutoffWeakSolution
import Isomerization.LowBlockSixthOrder

noncomputable section

namespace Isomerization

set_option maxHeartbeats 3000000 in
/-- A single separation scale gives a Dirichlet lift of the exact cutoff
range and the mass estimate on the reference unit sphere. -/
theorem exists_assignmentCutoffLift_gram_control {n : ℕ}
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (σ : Fin n → Bool) (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ M r₀ : ℝ, 0 ≤ M ∧ 1 ≤ r₀ ∧ ∀ (c : Bool → Spatial) {r R ρ : ℝ},
      r₀ ≤ r → τ * r ≤ R → R / 8 ≤ ρ →
      let Y₁ := translate m₁ (c false) Z₁
      let Y₂ := translate m₂ (c true) Z₂
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
        (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)),
        let K₀ := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
        let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R
        let T₀ := T.comp K₀.subtypeL
        let K := LinearMap.range T₀.toLinearMap
        let Ω := clusterAssignmentCell ρ c σ
        (∀ u : K₀, ‖u‖ = 1 → |‖T₀ u‖ ^ 2 - 1| ≤ M * r⁻¹ ^ 6) ∧
        ∃ L : K →L[ℂ] fullProductDirichletFormDomain S Ω,
          ∀ k : K, fullProductDirichletEmbedding S Ω (L k) = k.val := by
  obtain ⟨C, hC, hTail⟩ := exists_fullProductAmbientGroundSpan_scaledCutoff_error_inv_seventh
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂ τ hτ
  refine ⟨3 * C, C + 1, by positivity, by linarith, ?_⟩
  intro c r R ρ hr hscale hRρ
  dsimp only
  intro hb₁ hb₂
  have hr₁ : 1 ≤ r := by linarith
  have hr' : 0 < r := zero_lt_one.trans_le hr₁
  have hR : 0 < R := (mul_pos hτ hr').trans_le hscale
  have hi₀ : 0 ≤ r⁻¹ := inv_nonneg.mpr hr'.le
  have hi₁ : r⁻¹ ≤ 1 := (inv_le_one₀ hr').mpr hr₁
  let η := C * r⁻¹ ^ 7
  have hη₀ : 0 ≤ η := by positivity
  have hη₁ : η < 1 := calc
    η ≤ C * r⁻¹ := by
      exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using
        (pow_le_pow_of_le_one hi₀ hi₁ (by norm_num : (1 : ℕ) ≤ 7))) hC
    _ < 1 := by rw [← div_eq_mul_inv, div_lt_iff₀ hr', one_mul]; linarith
  have hClose := hTail (c false) (c true) hr' hscale hb₁ hb₂
  refine ⟨fun u hu => ?_, ?_⟩
  · have h := abs_norm_sq_sub_norm_sq_le _ _ (hClose u)
    change |‖ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R u.val‖ ^ 2 -
      ‖u‖ ^ 2| ≤ (2 * η + η ^ 2) * ‖u‖ ^ 2 at h
    rw [hu, one_pow, mul_one] at h
    refine h.trans ?_
    calc
      2 * η + η ^ 2 ≤ 3 * η := by nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr hη₁.le)]
      _ = (3 * C) * r⁻¹ ^ 7 := by dsimp only [η]; ring
      _ ≤ (3 * C) * r⁻¹ ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi₀ hi₁ (by norm_num)) (by positivity)
  · let centers : Positions n := fun i => if i ∈ S then c false else c true
    let f := scaledProductBallCutoff centers R
    let Ω := clusterAssignmentCell ρ c σ
    have hLift := exists_fullProductGroundCutoffDirichletLift
      m₁ (translate m₁ (c false) Z₁) m₂ (translate m₂ (c true) Z₂) S hb₁ hb₂ Ω f
      (scaledProductBallCutoff_contDiff centers R) (scaledProductBallCutoff_blockPerm S (c false) (c true) R)
      (scaledProductBallCutoff_norm_le_one centers R)
      ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 centers hR).1
      (scaledProductBallCutoff_nonzero_mem_assignment c σ S hS hR hRρ) hη₀ hη₁ hClose
    exact Exists.elim hLift (fun L h => Exists.elim h fun _ data => ⟨L, data.1⟩)

end Isomerization
