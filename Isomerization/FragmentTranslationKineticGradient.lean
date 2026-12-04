import Isomerization.FragmentTranslationClosedMetricDensity
import Isomerization.FragmentTranslationActualLogJacobianVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

open Filter
open scoped ContDiff BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "End" => Spatial →L[ℝ] Spatial
local notation "axis" => EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 3)

/-- The spatial logarithmic-Jacobian gradient in the orthonormal Cartesian basis. -/
def fragmentTranslationLogGradient (r : ℝ) (c y : ι → Spatial) (z : Spatial) : Spatial :=
  WithLp.toLp 2 fun k => fderiv ℝ
    (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z (axis k 1)

private def coordinates : Spatial ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

theorem contDiffAt_fragmentTranslationLogGradient_displacement_line (r : ℝ)
    (c y h : ι → Spatial) (z : Spatial) (t : ℝ)
    (hA : ‖fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z - (1 : End)‖ ≤ 1 / 2) :
    ContDiffAt ℝ ∞ (fun s : ℝ => fragmentTranslationLogGradient r c (y + s • h) z) t := by
  let j (s : ℝ) (k : Fin 3) := fragmentTranslationLogJacobianSpatialJet r c y h z (axis k 1) s
  have hj : ContDiffAt ℝ ∞ j t :=
    contDiffAt_pi.mpr fun k => contDiffAt_fragmentTranslationLogJacobianSpatialJet r c y h z (axis k 1) t hA
  exact coordinates.symm.contDiff.contDiffAt.comp t hj

theorem fragmentTranslationLogGradient_displacement_line_deriv_apply (r : ℝ)
    (c y h : ι → Spatial) (z : Spatial) (t : ℝ) (k : Fin 3)
    (hA : ‖fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z - (1 : End)‖ ≤ 1 / 2) :
    deriv (fun s : ℝ => fragmentTranslationLogGradient r c (y + s • h) z) t k =
      deriv (fragmentTranslationLogJacobianSpatialJet r c y h z (axis k 1)) t := by
  let G (s : ℝ) := fragmentTranslationLogGradient r c (y + s • h) z
  have hG := (contDiffAt_fragmentTranslationLogGradient_displacement_line r c y h z t hA).differentiableAt
    (by simp)
  let P := EuclideanSpace.proj (𝕜 := ℝ) k
  have hProj := P.hasFDerivAt.comp_hasDerivAt t hG.hasDerivAt
  exact hProj.deriv.symm

theorem fragmentTranslationLogGradient_displacement_line_deriv_second_apply (r : ℝ)
    (c y h : ι → Spatial) (z : Spatial) (t : ℝ) (k : Fin 3)
    (hA : ‖fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z - (1 : End)‖ ≤ 1 / 2) :
    deriv (deriv (fun s : ℝ => fragmentTranslationLogGradient r c (y + s • h) z)) t k =
      deriv (deriv (fragmentTranslationLogJacobianSpatialJet r c y h z (axis k 1))) t := by
  let G (s : ℝ) := fragmentTranslationLogGradient r c (y + s • h) z
  let P := EuclideanSpace.proj (𝕜 := ℝ) k
  have hG : ContDiffAt ℝ ∞ G t :=
    contDiffAt_fragmentTranslationLogGradient_displacement_line r c y h z t hA
  have hDs : ContDiffAt ℝ ∞ (deriv G) t :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hD := hDs.differentiableAt (by simp)
  obtain ⟨U, hU, hCont⟩ := hG.contDiffOn (m := 1) (by simp) (by simp)
  have hDG : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ G s :=
    (hCont.differentiableOn le_rfl).eventually_differentiableAt hU
  have hProjected : (fun s => P (deriv G s)) =ᶠ[𝓝 t]
      deriv (fragmentTranslationLogJacobianSpatialJet r c y h z (axis k 1)) := by
    filter_upwards [hDG] with s hs
    exact (P.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv.symm
  rw [← hProjected.deriv_eq]
  exact (P.hasFDerivAt.comp_hasDerivAt t hD.hasDerivAt).deriv.symm

private theorem norm_spatial_le_three_bound (v : Spatial) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ k : Fin 3, ‖v k‖ ≤ B) : ‖v‖ ≤ 3 * B := by
  apply (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp
  calc
    ‖v‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2 := EuclideanSpace.norm_sq_eq v
    _ ≤ ∑ _k : Fin 3, B ^ 2 :=
      Finset.sum_le_sum fun k _ => (sq_le_sq₀ (norm_nonneg _) hB).mpr (h k)
    _ = 3 * B ^ 2 := by simp
    _ ≤ (3 * B) ^ 2 := by nlinarith [sq_nonneg B]

/-- Bounds on the actual spatial logarithmic-Jacobian gradient and its first
two displacement derivatives as Euclidean vectors. The same bounds hold at
any point on a displacement line in the indicated smallness regime. -/
theorem exists_fragmentTranslationLogGradient_displacement_line_bounds :
    ∃ C L₀ L₁ L₂ : ℝ, 0 < C ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      ∀ r > 0, ∀ (c y h : ι → Spatial) (z : Spatial) (t : ℝ),
        let w := y + t • h
        (∑ a, ‖w a‖) ≤ r / (2 * C) →
        let G := fun s : ℝ => fragmentTranslationLogGradient r c (y + s • h) z
        ContDiffAt ℝ ∞ G t ∧
        ‖G t‖ ≤ L₀ / r ^ 2 * ∑ a, ‖w a‖ ∧
        ‖deriv G t‖ ≤ L₁ / r ^ 2 * ∑ a, ‖h a‖ ∧
        ‖deriv (deriv G) t‖ ≤ L₂ / r ^ 3 * (∑ a, ‖h a‖) ^ 2 := by
  obtain ⟨C₀, L₀, hC₀, hL₀, hValue⟩ :=
    exists_fragmentTranslationLogJacobian_parameter_smooth_value_bound (ι := ι)
  obtain ⟨C₁, L₁, L₂, hC₁, hL₁, hL₂, hDeriv⟩ :=
    exists_fragmentTranslationLogJacobian_parameter_deriv_bounds (ι := ι)
  obtain ⟨C₂, hC₂, hVariation⟩ := exists_fragmentTranslationDifferentialVariation_norm_le (ι := ι)
  let C := max C₀ (max C₁ C₂)
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C, 3 * L₀, 3 * L₁, 3 * L₂, hC, by positivity, by positivity, by positivity, ?_⟩
  intro r hr c y h z t w hw G
  have hSmall {c₀ : ℝ} (hc₀ : 0 < c₀) (hLe : c₀ ≤ C) :
      (∑ a, ‖w a‖) ≤ r / (2 * c₀) :=
    hw.trans (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith))
  have hSmall₀ := hSmall hC₀ (le_max_left _ _)
  have hSmall₁ := hSmall hC₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hSmall₂ := hSmall hC₂ ((le_max_right _ _).trans (le_max_right _ _))
  have hA : ‖fderiv ℝ (fragmentTranslationMap r c w) z - (1 : End)‖ ≤ 1 / 2 := by
    rw [← fragmentTranslationDifferentialVariation_apply]
    refine (hVariation r hr c w z).trans ((mul_le_mul_of_nonneg_left hSmall₂ (by positivity)).trans_eq ?_)
    field_simp
  have hShift (v : Spatial) :
      fragmentTranslationLogJacobianSpatialJet r c w h z v =
        fun s => fragmentTranslationLogJacobianSpatialJet r c y h z v (s + t) := by
    funext s
    have hParam : w + s • h = y + (s + t) • h := by
      change y + t • h + s • h = y + (s + t) • h
      rw [add_smul]
      abel
    simp only [fragmentTranslationLogJacobianSpatialJet, hParam]
  refine ⟨contDiffAt_fragmentTranslationLogGradient_displacement_line r c y h z t hA, ?_, ?_, ?_⟩
  · apply (norm_spatial_le_three_bound (G t) (L₀ / r ^ 2 * ∑ a, ‖w a‖) (by positivity) ?_).trans_eq
    · ring
    · intro k
      simpa only [G, fragmentTranslationLogGradient, fragmentTranslationLogJacobianSpatialJet,
        fragmentTranslationSingleJacobian, PiLp.toLp_apply, Real.norm_eq_abs, EuclideanSpace.norm_single,
        norm_one, mul_one] using (hValue r hr c y h z (axis k 1) t hSmall₀).2
  · apply (norm_spatial_le_three_bound (deriv G t) (L₁ / r ^ 2 * ∑ a, ‖h a‖) (by positivity) ?_).trans_eq
    · ring
    · intro k
      dsimp only [G]
      rw [fragmentTranslationLogGradient_displacement_line_deriv_apply r c y h z t k hA,
        Real.norm_eq_abs]
      simpa only [hShift, deriv_comp_add_const, zero_add, EuclideanSpace.norm_single, norm_one,
        mul_one] using (hDeriv r hr c w h z (axis k 1) hSmall₁).1
  · apply (norm_spatial_le_three_bound (deriv (deriv G) t)
      (L₂ / r ^ 3 * (∑ a, ‖h a‖) ^ 2) (by positivity) ?_).trans_eq
    · ring
    · intro k
      dsimp only [G]
      rw [fragmentTranslationLogGradient_displacement_line_deriv_second_apply r c y h z t k hA,
        Real.norm_eq_abs]
      let j := fragmentTranslationLogJacobianSpatialJet r c y h z (axis k 1)
      have hj : deriv (fun s => j (s + t)) = fun s => deriv j (s + t) :=
        funext fun s => deriv_comp_add_const j t s
      have h := (hDeriv r hr c w h z (axis k 1) hSmall₁).2
      rw [hShift] at h
      change |deriv (deriv (fun s => j (s + t))) 0| ≤ _ at h
      simpa only [hj, deriv_comp_add_const, zero_add, EuclideanSpace.norm_single, norm_one,
        mul_one, j] using h

end Isomerization
