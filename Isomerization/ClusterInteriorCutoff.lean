import Isomerization.SmoothClusterDistance
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

private def interiorBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def interiorScale (n : ℕ) (R : ℝ) : ℝ := R + 1 + Real.log ((n : ℝ) + 1)

private theorem le_interiorScale (n : ℕ) (R : ℝ) : R ≤ interiorScale n R := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog := Real.log_nonneg (le_add_of_nonneg_left hn : (1 : ℝ) ≤ (n : ℝ) + 1)
  unfold interiorScale
  linarith

/-- A smooth interior cutoff based on the distance of the farthest electron
from its nearest centre. -/
def clusterInteriorCutoff (R : ℝ) (c : ι → Spatial) (x : Positions n) : ℝ :=
  interiorBump ((interiorScale n R)⁻¹ * smoothClusterDistance c x)

theorem clusterInteriorCutoff_smooth (R : ℝ) (c : ι → Spatial) :
    ContDiff ℝ ∞ (clusterInteriorCutoff R c (n := n)) :=
  interiorBump.contDiff.comp (contDiff_const.mul (smoothClusterDistance_smooth c))

omit [Nonempty ι] in
theorem clusterInteriorCutoff_perm (R : ℝ) (c : ι → Spatial) (p : Equiv.Perm (Fin n))
    (x : Positions n) : clusterInteriorCutoff R c (x ∘ p) = clusterInteriorCutoff R c x := by
  simp only [clusterInteriorCutoff, smoothClusterDistance_perm]

omit [Nonempty ι] in
theorem clusterInteriorCutoff_mem_Icc (R : ℝ) (c : ι → Spatial) (x : Positions n) :
    clusterInteriorCutoff R c x ∈ Icc 0 1 :=
  ⟨interiorBump.nonneg' _, interiorBump.le_one⟩

private theorem clusterInteriorCutoff_eq_one_of_proxy_le {R : ℝ} (hR : 0 < R)
    (c : ι → Spatial) (x : Positions n) (hx : smoothClusterDistance c x ≤ interiorScale n R) :
    clusterInteriorCutoff R c x = 1 := by
  have hD := hR.trans_le (le_interiorScale n R)
  apply interiorBump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hD.le) (smoothClusterDistance_nonneg c x)),
    inv_mul_eq_div]
  change smoothClusterDistance c x / interiorScale n R ≤ 1
  exact (div_le_iff₀ hD).mpr (by simpa only [one_mul] using hx)

theorem clusterInteriorCutoff_eq_one_of_near {R : ℝ} (hR : 0 < R)
    (c : ι → Spatial) (x : Positions n) (hx : ∀ i, ∃ a, dist (x i) (c a) ≤ R) :
    clusterInteriorCutoff R c x = 1 :=
  clusterInteriorCutoff_eq_one_of_proxy_le hR c x (smoothClusterDistance_le_of_near c x hR.le hx)

theorem clusterInteriorCutoff_fderiv_eq_zero_of_near {R : ℝ} (hR : 0 < R)
    (c : ι → Spatial) (x : Positions n) (hx : ∀ i, ∃ a, dist (x i) (c a) ≤ R) :
    fderiv ℝ (clusterInteriorCutoff R c) x = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  exact Eventually.of_forall fun y => by
    rw [clusterInteriorCutoff_eq_one_of_near hR c x hx]
    exact (clusterInteriorCutoff_mem_Icc R c y).2

theorem clusterInteriorCutoff_eventuallyEq_one_of_proxy_lt {R : ℝ} (hR : 0 < R)
    (c : ι → Spatial) (x : Positions n)
    (hx : smoothClusterDistance c x < R + 1 + Real.log ((n : ℝ) + 1)) :
    clusterInteriorCutoff R c =ᶠ[𝓝 x] fun _ => 1 := by
  have hopen : IsOpen {y : Positions n | smoothClusterDistance c y < interiorScale n R} :=
    isOpen_lt (smoothClusterDistance_smooth c).continuous continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact clusterInteriorCutoff_eq_one_of_proxy_le hR c y hy.le

theorem clusterInteriorCutoff_eventually_one_and_fderiv_eq_zero (c : ι → Spatial) (x : Positions n) :
    ∀ᶠ R : ℝ in atTop, clusterInteriorCutoff R c x = 1 ∧
      fderiv ℝ (clusterInteriorCutoff R c) x = 0 := by
  filter_upwards [eventually_gt_atTop (max 0 (smoothClusterDistance c x))] with R hR
  have hR0 := (le_max_left _ _).trans_lt hR
  have hx := ((le_max_right _ _).trans hR.le).trans (le_interiorScale n R)
  have hone := clusterInteriorCutoff_eq_one_of_proxy_le hR0 c x hx
  refine ⟨hone, IsLocalMax.fderiv_eq_zero ?_⟩
  exact Eventually.of_forall fun y => by rw [hone]; exact (clusterInteriorCutoff_mem_Icc R c y).2

private theorem clusterInteriorCutoff_eq_zero_of_proxy_ge {R : ℝ} (hR : 0 < R)
    (c : ι → Spatial) (x : Positions n) (hx : 2 * interiorScale n R ≤ smoothClusterDistance c x) :
    clusterInteriorCutoff R c x = 0 := by
  have hD := hR.trans_le (le_interiorScale n R)
  apply interiorBump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hD.le) (smoothClusterDistance_nonneg c x)),
    inv_mul_eq_div]
  exact (le_div_iff₀ hD).mpr hx

theorem clusterInteriorCutoff_eq_zero_of_far {R : ℝ} (hR : 0 < R)
    (hlarge : 2 * (1 + Real.log ((n : ℝ) + 1)) + Real.log (Fintype.card ι : ℝ) ≤ 2 * R)
    (c : ι → Spatial) (x : Positions n) (hx : ∃ i, ∀ a, 4 * R ≤ dist (x i) (c a)) :
    clusterInteriorCutoff R c x = 0 := by
  obtain ⟨i, hi⟩ := hx
  have hlow := le_smoothClusterDistance_add_log_card c x i hi
  apply clusterInteriorCutoff_eq_zero_of_proxy_ge hR c x
  unfold interiorScale
  linarith only [hlarge, hlow]

theorem clusterInteriorCutoff_fderiv_eq_zero_of_far {R : ℝ} (hR : 0 < R)
    (hlarge : 2 * (1 + Real.log ((n : ℝ) + 1)) + Real.log (Fintype.card ι : ℝ) ≤ 2 * R)
    (c : ι → Spatial) (x : Positions n) (hx : ∃ i, ∀ a, 4 * R ≤ dist (x i) (c a)) :
    fderiv ℝ (clusterInteriorCutoff R c) x = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Eventually.of_forall fun y => by
    rw [clusterInteriorCutoff_eq_zero_of_far hR hlarge c x hx]
    exact (clusterInteriorCutoff_mem_Icc R c y).1

theorem clusterInteriorCutoff_tsupport_subset {R : ℝ} (hR : 0 < R)
    (hlarge : 2 * (1 + Real.log ((n : ℝ) + 1)) + Real.log (Fintype.card ι : ℝ) ≤ 2 * R)
    (c : ι → Spatial) :
    tsupport (clusterInteriorCutoff R c (n := n)) ⊆ {x | ∀ i, ∃ a, dist (x i) (c a) ≤ 4 * R} := by
  have hclosed : IsClosed {x : Positions n | ∀ i, ∃ a, dist (x i) (c a) ≤ 4 * R} := by
    have heq : {x : Positions n | ∀ i, ∃ a, dist (x i) (c a) ≤ 4 * R} =
        ⋂ i : Fin n, ⋃ a : ι, (fun x : Positions n => x i) ⁻¹' closedBall (c a) (4 * R) := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_preimage, mem_closedBall]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iUnion_of_finite fun _ =>
        isClosed_closedBall.preimage (continuous_apply i)
  apply closure_minimal _ hclosed
  intro x hx
  change ∀ i, ∃ a, dist (x i) (c a) ≤ 4 * R
  by_contra! hfar
  obtain ⟨i, hi⟩ := hfar
  exact hx (clusterInteriorCutoff_eq_zero_of_far hR hlarge c x ⟨i, fun a => (hi a).le⟩)

theorem clusterInteriorCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) (c : ι → Spatial) :
    HasCompactSupport (clusterInteriorCutoff R c (n := n)) := by
  let L := 2 * interiorScale n R + Real.log (Fintype.card ι : ℝ)
  let M := ∑ a, ‖c a‖
  have hL : 0 ≤ L := by
    dsimp only [L]
    have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith only [hR.trans_le (le_interiorScale n R), Real.log_nonneg hc]
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (L + M)) ?_
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hL hM)).mpr
  intro i
  by_contra! hxi
  have hidist (a : ι) : L ≤ dist (x i) (c a) := by
    have hMa : ‖c a‖ ≤ M := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    have h := norm_sub_norm_le (x i) (c a)
    rw [dist_eq_norm]
    linarith only [hxi, hMa, h]
  have hlow := le_smoothClusterDistance_add_log_card c x i hidist
  apply hx (clusterInteriorCutoff_eq_zero_of_proxy_ge hR c x _)
  dsimp only [L] at hlow
  linarith only [hlow]

private theorem clusterInteriorCutoff_fderiv_apply (R : ℝ) (c : ι → Spatial) (x v : Positions n) :
    fderiv ℝ (clusterInteriorCutoff R c) x v =
      deriv interiorBump ((interiorScale n R)⁻¹ * smoothClusterDistance c x) *
        ((interiorScale n R)⁻¹ * fderiv ℝ (smoothClusterDistance c) x v) := by
  let g : Positions n → ℝ := (interiorScale n R)⁻¹ • smoothClusterDistance c
  have hg : HasFDerivAt g ((interiorScale n R)⁻¹ • fderiv ℝ (smoothClusterDistance c) x) x :=
    ((smoothClusterDistance_smooth c).differentiable (by simp) x).hasFDerivAt.const_smul _
  have hbump : ContDiff ℝ ∞ (interiorBump : ℝ → ℝ) := interiorBump.contDiff
  have hb := (hbump.differentiable (by simp) (g x)).hasDerivAt
  change fderiv ℝ (interiorBump ∘ g) x v = _
  rw [(hb.comp_hasFDerivAt x hg).fderiv, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  rfl

private theorem interiorBump_deriv_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ r, |deriv interiorBump r| ≤ D := by
  have hbump : ContDiff ℝ ∞ (interiorBump : ℝ → ℝ) := interiorBump.contDiff
  have hcont : Continuous (deriv interiorBump) := hbump.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := hcont.bounded_above_of_compact_support interiorBump.hasCompactSupport.deriv
  exact ⟨D, (norm_nonneg _).trans (hD 0), fun r => hD r⟩

/-- A bound on each Cartesian derivative uniform in the number and positions of the centres. -/
theorem clusterInteriorCutoff_derivative_le : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {R : ℝ}, 0 < R →
      ∀ (c : ι → Spatial) (x : Positions n) (i : Fin n) (j : Fin 3),
        |fderiv ℝ (clusterInteriorCutoff R c) x (coordinateDirection i j)| ≤ D / R := by
  obtain ⟨D, hD0, hD⟩ := interiorBump_deriv_bound
  refine ⟨D, hD0, fun {ι} _ _ {n R} hR c x i j => ?_⟩
  have hs := hR.trans_le (le_interiorScale n R)
  have hd : |fderiv ℝ (smoothClusterDistance c) x (coordinateDirection i j)| ≤ 1 :=
    smoothClusterDistance_derivative_le c x i j
  have hsinv : (interiorScale n R)⁻¹ ≤ R⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hR (le_interiorScale n R)
  rw [clusterInteriorCutoff_fderiv_apply, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  calc
    _ ≤ D * ((interiorScale n R)⁻¹ * 1) :=
      mul_le_mul (hD _) (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hs.le)) (by positivity) hD0
    _ ≤ D / R := by
      rw [mul_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsinv hD0

/-- The total squared cutoff gradient has a uniform inverse-square bound. -/
theorem clusterInteriorCutoff_derivative_sq_sum_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {R : ℝ}, 0 < R →
      ∀ (c : ι → Spatial) (x : Positions n),
        (∑ i, ∑ j, (fderiv ℝ (clusterInteriorCutoff R c) x (coordinateDirection i j)) ^ 2) ≤
          C / R ^ 2 := by
  obtain ⟨D, hD0, hD⟩ := clusterInteriorCutoff_derivative_le
  refine ⟨(n : ℝ) * 3 * D ^ 2, by positivity, fun {ι} _ _ {R} hR c x => ?_⟩
  have hsq (i : Fin n) (j : Fin 3) :
      (fderiv ℝ (clusterInteriorCutoff R c) x (coordinateDirection i j)) ^ 2 ≤ D ^ 2 / R ^ 2 := by
    rw [← sq_abs, ← div_pow]
    exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg hD0 hR.le)).mpr (hD hR c x i j)
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin 3, D ^ 2 / R ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end Isomerization
