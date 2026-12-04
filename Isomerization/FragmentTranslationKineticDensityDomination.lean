import Isomerization.FragmentTranslationKineticDensityLine
import Isomerization.FragmentTranslationKineticMetricLine

open Set Filter
open scoped ContDiff BigOperators Topology InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem contDiffAt_deriv_inf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ ∞ f t) : ContDiffAt ℝ ∞ (deriv f) t :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem contDiffAt_kineticQuadratic {M : ℝ → Spatial →L[ℝ] Spatial}
    {G : ℝ → Spatial} (d : Spatial) (b : ℝ) {t : ℝ}
    (hM : ContDiffAt ℝ ∞ M t) (hG : ContDiffAt ℝ ∞ G t) :
    ContDiffAt ℝ ∞ (fun s => fragmentTranslationKineticQuadratic (M s) (d - b • G s)) t := by
  have hW : ContDiffAt ℝ ∞ (fun s => d - b • G s) t :=
    contDiffAt_const.sub (contDiffAt_const.smul hG)
  exact (hM.clm_apply hW).inner ℝ hW

set_option maxHeartbeats 800000 in
/-- Uniform domination for the actual closed kinetic density and its first
two displacement derivatives on the strict small-displacement interval. -/
theorem exists_fragmentTranslationClosedMetricDensity_uniform_domination :
    ∃ C Dmax : ℝ, 0 < C ∧ 0 ≤ Dmax ∧
      ∀ r > 0, ∀ (c y h : ι → Spatial), ∃ D : ℝ, 0 ≤ D ∧
      (1 ≤ r → (∑ a, ‖h a‖) ≤ 1 → D ≤ Dmax) ∧
      let U := {t : ℝ | (∑ a, ‖y a + t • h a‖) < r / (2 * C)}
      IsOpen U ∧
      (∀ t ∈ U, ∀ z : Spatial,
        ‖fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z -
          (1 : Spatial →L[ℝ] Spatial)‖ ≤ 1 / 2) ∧
      ∀ (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (x : Positions n) (t : ℝ), t ∈ U →
        let F := fun v : ℝ => fragmentTranslationClosedMetricDensity r c (y + v • h) u s i x
        ContDiffAt ℝ ∞ F t ∧
          |F t| + |deriv F t| + |deriv (deriv F) t| ≤
            fragmentTranslationKineticGraphWeight u s i x * D := by
  obtain ⟨Cₘ, hCₘ, hMetric⟩ := exists_fragmentTranslationKineticMetric_displacement_line_bounds (ι := ι)
  obtain ⟨C_g, L₀, L₁, L₂, hC_g, hL₀, hL₁, hL₂, hGradient⟩ :=
    exists_fragmentTranslationLogGradient_displacement_line_bounds (ι := ι)
  obtain ⟨Cₐ, hCₐ, hVariation⟩ := exists_fragmentTranslationDifferentialVariation_norm_le (ι := ι)
  let C := max Cₘ (max C_g Cₐ)
  have hC : 0 < C := hCₘ.trans_le (le_max_left _ _)
  let Dmax := 26 * (4 + 16 * Cₘ + 96 * Cₘ ^ 2) *
    (1 + L₀ / (2 * C) + L₁ + L₂) ^ 2
  have hDmax : 0 ≤ Dmax := by dsimp only [Dmax]; positivity
  refine ⟨C, Dmax, hC, hDmax, fun r hr c y h => ?_⟩
  let H := ∑ a, ‖h a‖
  let M₁ := 16 * (Cₘ / r * H)
  let M₂ := 96 * (Cₘ / r * H) ^ 2
  let G₀ := L₀ / r ^ 2 * (r / (2 * C))
  let G₁ := L₁ / r ^ 2 * H
  let G₂ := L₂ / r ^ 3 * H ^ 2
  let D := 26 * (4 + M₁ + M₂) * (1 + G₀ + G₁ + G₂) ^ 2
  have hD : 0 ≤ D := by dsimp only [D, H, M₁, M₂, G₀, G₁, G₂]; positivity
  have hCap (hr₁ : 1 ≤ r) (hH : H ≤ 1) : D ≤ Dmax := by
    have hM : Cₘ / r * H ≤ Cₘ := calc
      Cₘ / r * H ≤ Cₘ / r * 1 := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = Cₘ / r := mul_one _
      _ ≤ Cₘ := div_le_self hCₘ.le hr₁
    have hG₀ : G₀ ≤ L₀ / (2 * C) := calc
      G₀ = (L₀ / (2 * C)) / r := by dsimp only [G₀]; field_simp
      _ ≤ L₀ / (2 * C) := div_le_self (by positivity) hr₁
    have hScale (L : ℝ) (hL : 0 ≤ L) (k : ℕ) : L / r ^ k ≤ L :=
      div_le_self hL (one_le_pow₀ hr₁)
    have hG₁ : G₁ ≤ L₁ :=
      (mul_le_mul_of_nonneg_left hH (by positivity)).trans
        ((mul_one (L₁ / r ^ 2)).le.trans (hScale L₁ hL₁ 2))
    have hG₂ : G₂ ≤ L₂ :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (by dsimp only [H]; positivity) hH) (by positivity)).trans
        ((mul_one (L₂ / r ^ 3)).le.trans (hScale L₂ hL₂ 3))
    have h₁ : 4 + M₁ + M₂ ≤ 4 + 16 * Cₘ + 96 * Cₘ ^ 2 :=
      add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hM (by norm_num)) 4)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp only [H]; positivity) hM 2) (by norm_num))
    have h₂ : 1 + G₀ + G₁ + G₂ ≤ 1 + L₀ / (2 * C) + L₁ + L₂ :=
      add_le_add (add_le_add (add_le_add_left hG₀ 1) hG₁) hG₂
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      (pow_le_pow_left₀ (by dsimp only [G₀, G₁, G₂, H]; positivity) h₂ 2)
      (sq_nonneg _) (by positivity)
  refine ⟨D, hD, hCap, ?_⟩
  intro U
  have hSum : Continuous (fun t : ℝ => ∑ a, ‖y a + t • h a‖) :=
    continuous_finset_sum _ fun a _ => (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hU : IsOpen U := isOpen_lt hSum continuous_const
  have hSmall {K : ℝ} (hK : 0 < K) (hKC : K ≤ C) (t : ℝ) (ht : t ∈ U) :
      (∑ a, ‖y a + t • h a‖) ≤ r / (2 * K) := by
    have h₀ : (∑ a, ‖y a + t • h a‖) < r / (2 * C) := ht
    exact h₀.le.trans (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith))
  have hNear (t : ℝ) (ht : t ∈ U) (z : Spatial) :
      ‖fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z - (1 : Spatial →L[ℝ] Spatial)‖ ≤ 1 / 2 := by
    rw [← fragmentTranslationDifferentialVariation_apply]
    have hy := hSmall hCₐ ((le_max_right _ _).trans (le_max_right _ _)) t ht
    refine (hVariation r hr c (y + t • h) z).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
    field_simp
  refine ⟨hU, hNear, ?_⟩
  intro u s i x t ht F
  let M (v : ℝ) := fragmentTranslationKineticMetric r c (y + v • h) (x i)
  let G (v : ℝ) := fragmentTranslationLogGradient r c (y + v • h) (x i)
  have hM (v : ℝ) (hv : v ∈ U) :=
    hMetric r hr c y h (x i) v (hSmall hCₘ (le_max_left _ _) v hv)
  have hG (v : ℝ) (hv : v ∈ U) :=
    hGradient r hr c y h (x i) v (hSmall hC_g ((le_max_left _ _).trans (le_max_right _ _)) v hv)
  have hMs (v : ℝ) (hv : v ∈ U) : ContDiffAt ℝ ∞ M v := (hM v hv).1
  have hGs (v : ℝ) (hv : v ∈ U) : ContDiffAt ℝ ∞ G v := (hG v hv).1
  have ht' : (∑ a, ‖y a + t • h a‖) < r / (2 * C) := ht
  have hGB : ‖G t‖ ≤ G₀ :=
    (hG t ht).2.1.trans (mul_le_mul_of_nonneg_left ht'.le (by positivity))
  let Q (d : Spatial) (b : ℝ) (v : ℝ) := fragmentTranslationKineticQuadratic (M v) (d - b • G v)
  have hQs (d : Spatial) (b : ℝ) (v : ℝ) (hv : v ∈ U) : ContDiffAt ℝ ∞ (Q d b) v :=
    contDiffAt_kineticQuadratic d b (hMs v hv) (hGs v hv)
  have hQ (d : Spatial) (b : ℝ) :
      |Q d b t| + |deriv (Q d b) t| + |deriv (deriv (Q d b)) t| ≤ (‖d‖ ^ 2 + |b| ^ 2) * D :=
    abs_fragmentTranslationKineticQuadraticDeriv_le hU ht d b
      (fun v hv => ((hMs v hv).differentiableAt (by simp)).hasDerivAt)
      (((contDiffAt_deriv_inf (hMs t ht)).differentiableAt (by simp)).hasDerivAt)
      (fun v hv => ((hGs v hv).differentiableAt (by simp)).hasDerivAt)
      (((contDiffAt_deriv_inf (hGs t ht)).differentiableAt (by simp)).hasDerivAt)
      (hM t ht).2.1 (hM t ht).2.2.1 (hM t ht).2.2.2 hGB (hG t ht).2.2.1 (hG t ht).2.2.2
  let d (k : Fin 3) := u.val (s, some (i, k)) x
  let b := u.val (s, none) x
  let dR : Spatial := WithLp.toLp 2 (fun k => (d k).re)
  let dI : Spatial := WithLp.toLp 2 (fun k => (d k).im)
  let R := Q dR (b.re / 2)
  let I := Q dI (b.im / 2)
  have hF : F = fun v => R v + I v := funext fun v =>
    fragmentTranslationClosedMetricDensity_eq_kineticQuadratic r c (y + v • h) u s i x
  have hR (v : ℝ) (hv : v ∈ U) : ContDiffAt ℝ ∞ R v := hQs _ _ v hv
  have hI (v : ℝ) (hv : v ∈ U) : ContDiffAt ℝ ∞ I v := hQs _ _ v hv
  have hDeriv (v : ℝ) (hv : v ∈ U) : deriv F v = deriv R v + deriv I v := by
    rw [hF]
    exact ((((hR v hv).differentiableAt (by simp)).hasDerivAt).add
      (((hI v hv).differentiableAt (by simp)).hasDerivAt)).deriv
  have hDeriv₂ : deriv (deriv F) t = deriv (deriv R) t + deriv (deriv I) t := by
    have hNearT : ∀ᶠ v in 𝓝 t, v ∈ U := hU.mem_nhds ht
    have hEq : deriv F =ᶠ[𝓝 t] fun v => deriv R v + deriv I v := hNearT.mono hDeriv
    rw [hEq.deriv_eq]
    exact ((((contDiffAt_deriv_inf (hR t ht)).differentiableAt (by simp)).hasDerivAt).add
      (((contDiffAt_deriv_inf (hI t ht)).differentiableAt (by simp)).hasDerivAt)).deriv
  refine ⟨?_, ?_⟩
  · rw [hF]
    exact (hR t ht).add (hI t ht)
  rw [hDeriv t ht, hDeriv₂]
  rw [hF]
  have hRBound := hQ dR (b.re / 2)
  have hIBound := hQ dI (b.im / 2)
  have hW := fragmentTranslationKineticGraphWeight_eq_real_add_imag u s i x
  change (‖dR‖ ^ 2 + |b.re / 2| ^ 2) + (‖dI‖ ^ 2 + |b.im / 2| ^ 2) = _ at hW
  rw [← hW, add_mul]
  exact (add_le_add (add_le_add (abs_add_le _ _) (abs_add_le _ _)) (abs_add_le _ _)).trans
    (by linarith only [hRBound, hIBound])

/-- Uniform domination at each displacement scale, including below unit scale. -/
theorem exists_fragmentTranslationClosedMetricDensity_displacement_domination :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial), ∃ D : ℝ, 0 ≤ D ∧
      let U := {t : ℝ | (∑ a, ‖y a + t • h a‖) < r / (2 * C)}
      IsOpen U ∧
      (∀ t ∈ U, ∀ z : Spatial,
        ‖fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z -
          (1 : Spatial →L[ℝ] Spatial)‖ ≤ 1 / 2) ∧
      ∀ (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (x : Positions n) (t : ℝ), t ∈ U →
        let F := fun v : ℝ => fragmentTranslationClosedMetricDensity r c (y + v • h) u s i x
        ContDiffAt ℝ ∞ F t ∧
          |F t| + |deriv F t| + |deriv (deriv F) t| ≤
            fragmentTranslationKineticGraphWeight u s i x * D := by
  obtain ⟨C, _Dmax, hC, _hDmax, hDom⟩ := exists_fragmentTranslationClosedMetricDensity_uniform_domination
    (ι := ι) (n := n)
  refine ⟨C, hC, fun r hr c y h => ?_⟩
  obtain ⟨D, hD, _, hRest⟩ := hDom r hr c y h
  exact ⟨D, hD, hRest⟩

end Isomerization
