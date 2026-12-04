import Isomerization.PhysicalMultipoleMatrix
import Isomerization.ProductBallCutoffSplit

open MeasureTheory Filter
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {a b : ℕ}

/-- The error of clipping a mixed matrix element of a physical multiplier is
controlled by its exponentially weighted absolute moment. -/
theorem scaledBallCutoff_matrix_sub_le_of_exponentialMoment
    (V : Positions a × Positions b → ℝ) (hV : Measurable V) (c₁ c₂ : Spatial)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 ≤ σ) (u v : Positions a × Positions b → ℂ)
    (hu : AEStronglyMeasurable u) (hv : AEStronglyMeasurable v) :
    let ρ (z : Positions a × Positions b) := max ‖z.1 - fun _ => c₁‖ ‖z.2 - fun _ => c₂‖
    let F (z : Positions a × Positions b) :=
      scaledProductBallCutoff (fun _ => c₁) R z.1 * scaledProductBallCutoff (fun _ => c₂) R z.2
    let W (z : Positions a × Positions b) := Real.exp (2 * σ * ρ z) * |V z|
    Integrable (fun z => W z * ‖u z‖ ^ 2) → Integrable (fun z => W z * ‖v z‖ ^ 2) →
    Integrable (fun z => (V z : ℂ) * conj (u z) * v z) ∧
      Integrable (fun z => (V z : ℂ) * conj (F z • u z) * (F z • v z)) ∧
      ‖(∫ z, (V z : ℂ) * conj (u z) * v z) -
        (∫ z, (V z : ℂ) * conj (F z • u z) * (F z • v z))‖ ≤
        Real.exp (-σ * R / 8) * (((∫ z, W z * ‖u z‖ ^ 2) + ∫ z, W z * ‖v z‖ ^ 2) / 2) := by
  let ρ (z : Positions a × Positions b) := max ‖z.1 - fun _ => c₁‖ ‖z.2 - fun _ => c₂‖
  let F (z : Positions a × Positions b) :=
    scaledProductBallCutoff (fun _ => c₁) R z.1 * scaledProductBallCutoff (fun _ => c₂) R z.2
  let W (z : Positions a × Positions b) := Real.exp (2 * σ * ρ z) * |V z|
  let τ := Real.exp (-σ * R / 8)
  let D (z : Positions a × Positions b) := (1 - F z ^ 2) * V z
  dsimp only
  intro hMu hMv
  have hF : Continuous F := ((scaledProductBallCutoff_contDiff _ _).continuous.comp continuous_fst).mul
    ((scaledProductBallCutoff_contDiff _ _).continuous.comp continuous_snd)
  have hD : Measurable D := (measurable_const.sub (hF.measurable.pow_const _)).mul hV
  have hτ : 0 ≤ τ := Real.exp_nonneg _
  have hW (z : Positions a × Positions b) : 0 ≤ W z :=
    mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have hPointV (z : Positions a × Positions b) : |V z| ≤ W z := by
    refine le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp ?_)
    exact mul_nonneg (mul_nonneg (by norm_num) hσ) (le_trans (norm_nonneg _) (le_max_left _ _))
  have hPointD (z : Positions a × Positions b) : |D z| ≤ τ * W z := by
    by_cases hρ : ρ z ≤ R / 16
    · have h₁ (i : Fin a) : dist (z.1 i) c₁ ≤ R / 16 := by
        rw [dist_eq_norm]
        exact (norm_le_pi_norm (z.1 - fun _ => c₁) i).trans ((le_max_left _ _).trans hρ)
      have h₂ (i : Fin b) : dist (z.2 i) c₂ ≤ R / 16 := by
        rw [dist_eq_norm]
        exact (norm_le_pi_norm (z.2 - fun _ => c₂) i).trans ((le_max_right _ _).trans hρ)
      have hOne : F z = 1 := by
        dsimp only [F]
        rw [scaledProductBallCutoff_one _ _ hR h₁, scaledProductBallCutoff_one _ _ hR h₂, one_mul]
      simpa only [D, hOne, one_pow, sub_self, zero_mul, abs_zero] using mul_nonneg hτ (hW z)
    · have hFz : |F z| ≤ 1 := by
        rw [show F z = _ from rfl, abs_mul]
        exact mul_le_one₀ (by
          simpa only [Real.norm_eq_abs] using scaledProductBallCutoff_norm_le_one (fun _ => c₁) R z.1) (abs_nonneg _)
          (by simpa only [Real.norm_eq_abs] using scaledProductBallCutoff_norm_le_one (fun _ => c₂) R z.2)
      have hFs : F z ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using (pow_le_pow_left₀ (abs_nonneg _) hFz 2)
      have hD' : |D z| ≤ |V z| := by
        rw [show D z = _ from rfl, abs_mul, abs_of_nonneg (sub_nonneg.mpr hFs)]
        exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))
      have hlarge : 0 ≤ -σ * R / 8 + 2 * σ * ρ z := by
        have h := mul_le_mul_of_nonneg_left (lt_of_not_ge hρ).le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hσ)
        linarith only [h]
      refine hD'.trans ?_
      dsimp only [τ, W]
      rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp hlarge)
  obtain ⟨hI, _⟩ := integrable_mixed_remainder_and_norm_integral_le hV.aestronglyMeasurable hu hv
    (ae_of_all _ hW) hMu hMv (ae_of_all _ fun z _ _ => hPointV z)
  have hMu' : Integrable (fun z => (τ * W z) * ‖u z‖ ^ 2) :=
    (hMu.const_mul τ).congr (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)
  have hMv' : Integrable (fun z => (τ * W z) * ‖v z‖ ^ 2) :=
    (hMv.const_mul τ).congr (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)
  obtain ⟨hDI, hDB⟩ := integrable_mixed_remainder_and_norm_integral_le hD.aestronglyMeasurable hu hv
    (ae_of_all _ fun z => mul_nonneg hτ (hW z)) hMu' hMv' (ae_of_all _ fun z _ _ => hPointD z)
  have hDiff (z : Positions a × Positions b) :
      (V z : ℂ) * conj (u z) * v z - (D z : ℂ) * conj (u z) * v z =
        (V z : ℂ) * conj (F z • u z) * (F z • v z) := by
    simp only [D, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  have hCI : Integrable (fun z => (V z : ℂ) * conj (F z • u z) * (F z • v z)) :=
    (hI.sub hDI).congr (ae_of_all _ hDiff)
  refine ⟨hI, hCI, ?_⟩
  change ‖(∫ z, (V z : ℂ) * conj (u z) * v z) - (∫ z, (V z : ℂ) * conj (F z • u z) * (F z • v z))‖ ≤ _
  have hEq : (∫ z, (V z : ℂ) * conj (F z • u z) * (F z • v z)) =
      (∫ z, (V z : ℂ) * conj (u z) * v z) - ∫ z, (D z : ℂ) * conj (u z) * v z := by
    rw [← integral_sub hI hDI]
    exact integral_congr_ae (ae_of_all _ fun z => (hDiff z).symm)
  rw [hEq, sub_sub_cancel]
  refine hDB.trans_eq ?_
  change ((∫ z, (τ * W z) * ‖u z‖ ^ 2) + ∫ z, (τ * W z) * ‖v z‖ ^ 2) / 2 =
    τ * (((∫ z, W z * ‖u z‖ ^ 2) + ∫ z, W z * ‖v z‖ ^ 2) / 2)
  simp_rw [mul_assoc, integral_const_mul]
  ring

set_option maxHeartbeats 3000000 in
/-- The actual mixed Coulomb matrix after clipping is the uncut Taylor matrix
up to the seventh-order Taylor remainder and the exponentially small polynomial tail. -/
theorem clusterCrossCoulomb_scaledCutoff_sub_uncutTaylor_matrix_le
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (c₁ c₂ e : Spatial)
    {r R σ : ℝ} (hr : 0 < r) (hR : 0 < R) (hσ : 0 ≤ σ) (he : ‖e‖ = 1) (hc : c₂ - c₁ = r • e)
    (u v : Positions a × Positions b → ℂ) (hu : AEStronglyMeasurable u) (hv : AEStronglyMeasurable v) :
    let F (z : Positions a × Positions b) :=
      scaledProductBallCutoff (fun _ => c₁) R z.1 * scaledProductBallCutoff (fun _ => c₂) R z.2
    let P (z : Positions a × Positions b) :=
      clusterCrossKernelSum m Y ν c₁ c₂ (coulombFarFieldTaylor r e) z.1 z.2
    let ρ (z : Positions a × Positions b) := max ‖z.1 - fun _ => c₁‖ ‖z.2 - fun _ => c₂‖
    let W (z : Positions a × Positions b) := Real.exp (2 * σ * ρ z) * |P z|
    let B := clusterCrossMomentEnvelope6 (a := a) (b := b) m Y ν c₁ c₂
    let uR (z : Positions a × Positions b) := F z • u z
    let vR (z : Positions a × Positions b) := F z • v z
    (∀ z : Positions a × Positions b, F z ≠ 0 →
      (∀ i, ‖fragmentChargePosition m Y ν false z.1 i - c₁‖ ≤ r / 10) ∧
      (∀ j, ‖fragmentChargePosition m Y ν true z.2 j - c₂‖ ≤ r / 10)) →
    Integrable (fun z => B z * ‖uR z‖ ^ 2) → Integrable (fun z => B z * ‖vR z‖ ^ 2) →
    Integrable (fun z => W z * ‖u z‖ ^ 2) → Integrable (fun z => W z * ‖v z‖ ^ 2) →
    Integrable (fun z => (clusterCrossCoulomb m Y ν z.1 z.2 : ℂ) * conj (uR z) * vR z) ∧
      Integrable (fun z => (P z : ℂ) * conj (u z) * v z) ∧
      ‖(∫ z, (clusterCrossCoulomb m Y ν z.1 z.2 : ℂ) * conj (uR z) * vR z) -
        (∫ z, (P z : ℂ) * conj (u z) * v z)‖ ≤
        (64 * 1522 / r ^ 7) * (((∫ z, B z * ‖uR z‖ ^ 2) + ∫ z, B z * ‖vR z‖ ^ 2) / 2) +
          Real.exp (-σ * R / 8) * (((∫ z, W z * ‖u z‖ ^ 2) + ∫ z, W z * ‖v z‖ ^ 2) / 2) := by
  let F (z : Positions a × Positions b) :=
    scaledProductBallCutoff (fun _ => c₁) R z.1 * scaledProductBallCutoff (fun _ => c₂) R z.2
  let P (z : Positions a × Positions b) :=
    clusterCrossKernelSum m Y ν c₁ c₂ (coulombFarFieldTaylor r e) z.1 z.2
  let uR (z : Positions a × Positions b) := F z • u z
  let vR (z : Positions a × Positions b) := F z • v z
  let V (z : Positions a × Positions b) := clusterCrossCoulomb m Y ν z.1 z.2
  dsimp only
  intro hSupport hMu6 hMv6 hMu hMv
  have hF : Continuous F := ((scaledProductBallCutoff_contDiff _ _).continuous.comp continuous_fst).mul
    ((scaledProductBallCutoff_contDiff _ _).continuous.comp continuous_snd)
  have hP : Measurable P := measurable_clusterCrossKernelSum m Y ν c₁ c₂ _
    (continuous_coulombFarFieldTaylor r e).measurable
  obtain ⟨hFull, hCut, hClip⟩ :=
    scaledBallCutoff_matrix_sub_le_of_exponentialMoment P hP c₁ c₂ hR hσ u v hu hv hMu hMv
  have hsupp : ∀ᵐ z, uR z ≠ 0 → vR z ≠ 0 →
      (∀ i, ‖fragmentChargePosition m Y ν false z.1 i - c₁‖ ≤ r / 10) ∧
      (∀ j, ‖fragmentChargePosition m Y ν true z.2 j - c₂‖ ≤ r / 10) := by
    refine ae_of_all _ fun z hz _ => hSupport z (fun h => hz ?_)
    change F z = 0 at h
    simp [uR, h]
  obtain ⟨hDiff, hTaylor⟩ := clusterCrossTaylorRemainder_matrix_le m Y ν c₁ c₂ hr e he hc uR vR
    (hF.aestronglyMeasurable.smul hu) (hF.aestronglyMeasurable.smul hv) hMu6 hMv6 hsupp
  have hIdentity (z : Positions a × Positions b) :
      (clusterCrossTaylorRemainder m Y ν c₁ c₂ r e z : ℂ) * conj (uR z) * vR z =
        (V z : ℂ) * conj (uR z) * vR z - (P z : ℂ) * conj (uR z) * vR z := by
    change ((V z - P z : ℝ) : ℂ) * conj (uR z) * vR z = _
    rw [Complex.ofReal_sub, sub_mul, sub_mul]
  have hPhysical : Integrable (fun z => (V z : ℂ) * conj (uR z) * vR z) := by
    refine (hDiff.add hCut).congr (ae_of_all _ fun z => ?_)
    change (clusterCrossTaylorRemainder m Y ν c₁ c₂ r e z : ℂ) * conj (uR z) * vR z +
      (P z : ℂ) * conj (uR z) * vR z = _
    rw [hIdentity, sub_add_cancel]
  refine ⟨hPhysical, hFull, ?_⟩
  let x := ∫ z, (V z : ℂ) * conj (uR z) * vR z
  let y := ∫ z, (P z : ℂ) * conj (uR z) * vR z
  let z₀ := ∫ z, (P z : ℂ) * conj (u z) * v z
  have hXY : x - y = ∫ z, (clusterCrossTaylorRemainder m Y ν c₁ c₂ r e z : ℂ) * conj (uR z) * vR z := by
    dsimp only [x, y]
    rw [← integral_sub hPhysical hCut]
    exact integral_congr_ae (ae_of_all _ fun z => (hIdentity z).symm)
  change ‖x - z₀‖ ≤ _
  calc
    _ ≤ ‖x - y‖ + ‖y - z₀‖ := by rw [← sub_add_sub_cancel x y z₀]; exact norm_add_le _ _
    _ ≤ _ := add_le_add (hXY ▸ hTaylor) (by simpa only [norm_sub_rev] using hClip)

end Isomerization
