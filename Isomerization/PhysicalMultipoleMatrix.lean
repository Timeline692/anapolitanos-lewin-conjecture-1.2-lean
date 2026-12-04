import Isomerization.CoulombFarField
import Isomerization.PhysicalMultipoleExpectation

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

namespace Isomerization

/-- A pointwise weighted remainder gives a bound on mixed matrix elements.
The two vectors may be supported on different sets. -/
theorem integrable_mixed_remainder_and_norm_integral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {E W : X → ℝ} {u v : X → ℂ}
    (hE : AEStronglyMeasurable E μ) (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hW : ∀ᵐ x ∂μ, 0 ≤ W x)
    (hMu : Integrable (fun x => W x * ‖u x‖ ^ 2) μ) (hMv : Integrable (fun x => W x * ‖v x‖ ^ 2) μ)
    (hbound : ∀ᵐ x ∂μ, u x ≠ 0 → v x ≠ 0 → |E x| ≤ W x) :
    Integrable (fun x => (E x : ℂ) * conj (u x) * v x) μ ∧
      ‖∫ x, (E x : ℂ) * conj (u x) * v x ∂μ‖ ≤
        ((∫ x, W x * ‖u x‖ ^ 2 ∂μ) + ∫ x, W x * ‖v x‖ ^ 2 ∂μ) / 2 := by
  let B (x : X) := (W x * ‖u x‖ ^ 2 + W x * ‖v x‖ ^ 2) / 2
  let F (x : X) := (E x : ℂ) * conj (u x) * v x
  have hBi : Integrable B μ := (hMu.add hMv).div_const 2
  have hp : ∀ᵐ x ∂μ, ‖F x‖ ≤ B x := by
    filter_upwards [hW, hbound] with x hWx hEx
    by_cases hx : u x = 0 ∨ v x = 0
    · rcases hx with hx | hx <;> simp [F, hx, B] <;> positivity
    · push_neg at hx
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
      calc
        _ = |E x| * (‖u x‖ * ‖v x‖) := by ring
        _ ≤ W x * (‖u x‖ * ‖v x‖) :=
          mul_le_mul_of_nonneg_right (hEx hx.1 hx.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ W x * ((‖u x‖ ^ 2 + ‖v x‖ ^ 2) / 2) := by
          apply mul_le_mul_of_nonneg_left _ hWx
          nlinarith only [sq_nonneg (‖u x‖ - ‖v x‖)]
        _ = B x := by dsimp only [B]; ring
  have hF : AEStronglyMeasurable F μ := ((Complex.continuous_ofReal.comp_aestronglyMeasurable hE).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hu)).mul hv
  have hFi : Integrable F μ := hBi.mono' hF hp
  refine ⟨hFi, (norm_integral_le_integral_norm F).trans ?_⟩
  calc
    _ ≤ ∫ x, B x ∂μ := integral_mono_ae hFi.norm hBi hp
    _ = _ := by dsimp only [B]; rw [integral_div, integral_add hMu hMv]

/-- Pointwise sixth-moment envelope for a physical two-fragment pair. -/
def clusterCrossMomentEnvelope6 (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {a b : ℕ} (c₁ c₂ : Spatial) (z : Positions a × Positions b) : ℝ :=
  let q (i : FragmentChargeIndex m ν false a) := fragmentPointCharge m ν false i
  let p (j : FragmentChargeIndex m ν true b) := fragmentPointCharge m ν true j
  let x i := fragmentChargePosition m Y ν false z.1 i - c₁
  let y j := fragmentChargePosition m Y ν true z.2 j - c₂
  chargeRadiusMoment6 q x * absChargeSum p + absChargeSum q * chargeRadiusMoment6 p y

theorem clusterCrossMomentEnvelope6_nonneg (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (c₁ c₂ : Spatial) (z : Positions a × Positions b) :
    0 ≤ clusterCrossMomentEnvelope6 m Y ν c₁ c₂ z := by
  have hcharge {α : Type} [Fintype α] (q : α → ℝ) : 0 ≤ absChargeSum q :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmoment {α : Type} [Fintype α] (q : α → ℝ) (x : α → Spatial) : 0 ≤ chargeRadiusMoment6 q x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)
  exact add_nonneg (mul_nonneg (hmoment _ _) (hcharge _)) (mul_nonneg (hcharge _) (hmoment _ _))

/-- The difference between the physical cross potential and its finite
multipole expansion through inverse order six. -/
def clusterCrossTaylorRemainder (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {a b : ℕ} (c₁ c₂ : Spatial) (r : ℝ) (e : Spatial) (z : Positions a × Positions b) : ℝ :=
  clusterCrossCoulomb m Y ν z.1 z.2 -
    clusterCrossKernelSum m Y ν c₁ c₂ (coulombFarFieldTaylor r e) z.1 z.2

/-- For arbitrary sector states, the mixed interaction remainder has order
seven in the inverse distance when the component sixth moments are bounded. -/
theorem clusterCrossTaylorRemainder_matrix_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (c₁ c₂ : Spatial) {r : ℝ} (hr : 0 < r) (e : Spatial)
    (he : ‖e‖ = 1) (hc : c₂ - c₁ = r • e)
    (u v : Positions a × Positions b → ℂ) (hu : AEStronglyMeasurable u) (hv : AEStronglyMeasurable v)
    (hMu : Integrable (fun z => clusterCrossMomentEnvelope6 m Y ν c₁ c₂ z * ‖u z‖ ^ 2))
    (hMv : Integrable (fun z => clusterCrossMomentEnvelope6 m Y ν c₁ c₂ z * ‖v z‖ ^ 2))
    (hsupp : ∀ᵐ z : Positions a × Positions b, u z ≠ 0 → v z ≠ 0 →
      (∀ i, ‖fragmentChargePosition m Y ν false z.1 i - c₁‖ ≤ r / 10) ∧
      (∀ j, ‖fragmentChargePosition m Y ν true z.2 j - c₂‖ ≤ r / 10)) :
    let E := clusterCrossTaylorRemainder m Y ν c₁ c₂ r e
    let W := clusterCrossMomentEnvelope6 m Y ν c₁ c₂
    Integrable (fun z => (E z : ℂ) * conj (u z) * v z) ∧
      ‖∫ z, (E z : ℂ) * conj (u z) * v z‖ ≤ (64 * 1522 / r ^ 7) *
        (((∫ z, W z * ‖u z‖ ^ 2) + (∫ z, W z * ‖v z‖ ^ 2)) / 2) := by
  let W : Positions a × Positions b → ℝ := clusterCrossMomentEnvelope6 m Y ν c₁ c₂
  let E : Positions a × Positions b → ℝ := clusterCrossTaylorRemainder m Y ν c₁ c₂ r e
  let η : ℝ := 64 * 1522 / r ^ 7
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hW (z : Positions a × Positions b) : 0 ≤ W z := clusterCrossMomentEnvelope6_nonneg m Y ν c₁ c₂ z
  have hE : Measurable E := by
    unfold E clusterCrossTaylorRemainder
    simp_rw [clusterCrossCoulomb_signedChargeCrossSum m Y ν _ _ c₁ c₂]
    change Measurable (fun z : Positions a × Positions b =>
      clusterCrossKernelSum m Y ν c₁ c₂ (fun x => ‖(c₂ - c₁) + x‖⁻¹) z.1 z.2 -
      clusterCrossKernelSum m Y ν c₁ c₂ (coulombFarFieldTaylor r e) z.1 z.2)
    exact (measurable_clusterCrossKernelSum m Y ν c₁ c₂ _
      ((continuous_norm.comp (continuous_const.add continuous_id)).measurable.inv)).sub
      (measurable_clusterCrossKernelSum m Y ν c₁ c₂ _ (continuous_coulombFarFieldTaylor r e).measurable)
  have hMu' : Integrable (fun z => (η * W z) * ‖u z‖ ^ 2) :=
    (hMu.const_mul η).congr (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)
  have hMv' : Integrable (fun z => (η * W z) * ‖v z‖ ^ 2) :=
    (hMv.const_mul η).congr (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)
  have hpoint : ∀ᵐ z, u z ≠ 0 → v z ≠ 0 → |E z| ≤ η * W z := by
    filter_upwards [hsupp] with z hz
    intro hzu hzv
    obtain ⟨hleft, hright⟩ := hz hzu hzv
    exact clusterCrossCoulomb_sub_kernel_le m Y ν z.1 z.2 c₁ c₂ _ hr (by norm_num : (0 : ℝ) ≤ 1522)
      hleft hright (fun w hw => by rw [hc]; exact abs_coulombFarFieldTaylor_remainder_le hr e w he hw)
  obtain ⟨hInt, hEst⟩ := integrable_mixed_remainder_and_norm_integral_le hE.aestronglyMeasurable hu hv
    (ae_of_all _ fun z => mul_nonneg hη (hW z)) hMu' hMv' hpoint
  refine ⟨hInt, hEst.trans_eq ?_⟩
  simp_rw [mul_assoc, integral_const_mul]
  ring

end Isomerization
