import Isomerization.ClosedFragmentTranslationCoulombAffineLine
import Isomerization.PhysicalNearestFragmentCharge

open MeasureTheory Metric Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

private theorem fragmentTranslationCutoff_nonzero_dist_lt {r : ℝ} (hr : 0 < r) {c z : Spatial}
    (h : fragmentTranslationCutoff r c z ≠ 0) : dist z c < r / 4 := by
  by_contra! hd
  apply h
  exact (ballPartition_on_outer (show 0 < r / 8 by positivity) (show 2 * (r / 8) ≤ dist z c by
    linarith only [hd])).1

private theorem fragmentTranslationCutoff_mem_Icc (r : ℝ) (c z : Spatial) :
    fragmentTranslationCutoff r c z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ballPartition_nonneg _ _ _ _, ?_⟩
  exact Real.sin_le_one _

private theorem fragmentTranslationCutoff_mul_eq_zero {r : ℝ} (hr : 0 < r) {a b z : Spatial}
    (hSep : r ≤ dist a b) :
    fragmentTranslationCutoff r a z * fragmentTranslationCutoff r b z = 0 := by
  by_contra hn
  have ha := fragmentTranslationCutoff_nonzero_dist_lt hr (left_ne_zero_of_mul hn)
  have hb := fragmentTranslationCutoff_nonzero_dist_lt hr (right_ne_zero_of_mul hn)
  have ht := dist_triangle a z b
  rw [dist_comm a z] at ht
  linarith only [hr, ha, hb, ht, hSep]

/-- The difference of the two cutoff values is the relative displacement
factor for the selected fragment. -/
def fragmentTranslationRelativeCutoff (r : ℝ) (c z w : Spatial) : ℝ :=
  fragmentTranslationCutoff r c z - fragmentTranslationCutoff r c w

/-- Actual Coulomb pair polarization between two fragment directions
parallel to the same spatial vector. -/
def fragmentTranslationMixedRadialPair (r : ℝ) (a b e z w : Spatial) : ℝ :=
  fragmentTranslationRelativeCutoff r a z w * fragmentTranslationRelativeCutoff r b z w *
    radialCoulombForceFirst e (z - w)

theorem fragmentTranslationCutoff_eq_zero_of_ne_nearest [Nonempty ι] [LinearOrder ι]
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (a : ι) (z : Spatial) (h : nearestPhysicalFragmentLabel c z ≠ a) :
    fragmentTranslationCutoff r (c a) z = 0 := by
  by_contra hn
  let b := nearestPhysicalFragmentLabel c z
  have ha := fragmentTranslationCutoff_nonzero_dist_lt hr hn
  have hb : dist z (c b) ≤ dist z (c a) := nearestPhysicalFragmentLabel_dist_le c z a
  have hba := hSep b a h
  have ht := dist_triangle (c b) z (c a)
  rw [dist_comm (c b) z] at ht
  linarith only [hr, ha, hb, hba, ht]

/-- A nonzero mixed factor involves two distinct cutoff supports. The
particles are therefore separated by at least half the centre distance
scale, even for configurations far from the rigid region. -/
theorem fragmentTranslationMixedRadialPair_eq_zero_of_dist_lt {r : ℝ} (hr : 0 < r)
    {a b : Spatial} (hSep : r ≤ dist a b) (e : Spatial) {z w : Spatial}
    (hDist : dist z w < r / 2) :
    fragmentTranslationMixedRadialPair r a b e z w = 0 := by
  have hCross (x y : Spatial) (hxy : dist x y < r / 2) :
      fragmentTranslationCutoff r a x * fragmentTranslationCutoff r b y = 0 := by
    by_contra hn
    have hx := fragmentTranslationCutoff_nonzero_dist_lt hr (left_ne_zero_of_mul hn)
    have hy := fragmentTranslationCutoff_nonzero_dist_lt hr (right_ne_zero_of_mul hn)
    have ht := dist_triangle4 a x y b
    rw [dist_comm a x] at ht
    linarith only [hx, hy, hxy, ht, hSep]
  have hFactor :
      fragmentTranslationRelativeCutoff r a z w * fragmentTranslationRelativeCutoff r b z w = 0 := by
    unfold fragmentTranslationRelativeCutoff
    rw [sub_mul, mul_sub, mul_sub, fragmentTranslationCutoff_mul_eq_zero hr hSep,
      fragmentTranslationCutoff_mul_eq_zero hr hSep, hCross z w hDist,
      hCross w z (by rwa [dist_comm])]
    ring
  simp [fragmentTranslationMixedRadialPair, hFactor]

private theorem abs_radialCoulombForceFirst_unit_le (e x : Spatial) (he : ‖e‖ = 1) (hx : x ≠ 0) :
    |radialCoulombForceFirst e x| ≤ 4 / ‖x‖ ^ 3 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hi := abs_real_inner_le_norm e x
  rw [he, one_mul] at hi
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hs
  simp only [radialCoulombForceFirst, he, one_pow, one_mul, zpow_neg, zpow_ofNat]
  calc
    _ ≤ |3 * ⟪e, x⟫_ℝ ^ 2 * (‖x‖ ^ 5)⁻¹| + |(‖x‖ ^ 3)⁻¹| := abs_sub _ _
    _ = 3 * ⟪e, x⟫_ℝ ^ 2 * (‖x‖ ^ 5)⁻¹ + (‖x‖ ^ 3)⁻¹ := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ 3 * ‖x‖ ^ 2 * (‖x‖ ^ 5)⁻¹ + (‖x‖ ^ 3)⁻¹ := by gcongr
    _ = _ := by field_simp [hn.ne']; ring

/-- Unlike an individual diagonal derivative, the mixed distinct-fragment
entry is bounded everywhere by a non-singular inverse-cube majorant. -/
theorem abs_fragmentTranslationMixedRadialPair_le {r : ℝ} (hr : 0 < r)
    {a b : Spatial} (hSep : r ≤ dist a b) (e z w : Spatial) (he : ‖e‖ = 1) :
    |fragmentTranslationMixedRadialPair r a b e z w| ≤ 32 / r ^ 3 := by
  by_cases hDist : dist z w < r / 2
  · rw [fragmentTranslationMixedRadialPair_eq_zero_of_dist_lt hr hSep e hDist, abs_zero]
    positivity
  have hd : r / 2 ≤ ‖z - w‖ := by simpa only [← dist_eq_norm] using le_of_not_gt hDist
  have hPos : 0 < ‖z - w‖ := (by positivity : 0 < r / 2).trans_le hd
  have hCut (c : Spatial) : |fragmentTranslationRelativeCutoff r c z w| ≤ 1 := by
    have hz := fragmentTranslationCutoff_mem_Icc r c z
    have hw := fragmentTranslationCutoff_mem_Icc r c w
    unfold fragmentTranslationRelativeCutoff
    exact abs_le.mpr ⟨by linarith only [hz.1, hw.2], by linarith only [hz.2, hw.1]⟩
  rw [fragmentTranslationMixedRadialPair, abs_mul, abs_mul]
  calc
    _ ≤ 1 * 1 * |radialCoulombForceFirst e (z - w)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hCut a) (hCut b) (abs_nonneg _) zero_le_one) (abs_nonneg _)
    _ ≤ 4 / ‖z - w‖ ^ 3 := by
      simpa only [one_mul] using abs_radialCoulombForceFirst_unit_le e (z - w) he (norm_pos_iff.mp hPos)
    _ ≤ 4 / (r / 2) ^ 3 := by gcongr
    _ = _ := by ring

/-- The pair kernel is measurable even at coincidence, where the mixed
factor vanishes. -/
theorem measurable_fragmentTranslationMixedRadialPair_comp {X : Type*} [MeasurableSpace X]
    (r : ℝ) (a b e : Spatial) {z w : X → Spatial} (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun x => fragmentTranslationMixedRadialPair r a b e (z x) (w x)) := by
  have hCut (c : Spatial) : Measurable (fragmentTranslationCutoff r c) :=
    (ballPartition_smooth _ _ _).continuous.measurable
  have hFactor (c : Spatial) : Measurable (fun x => fragmentTranslationRelativeCutoff r c (z x) (w x)) :=
    ((hCut c).comp hz).sub ((hCut c).comp hw)
  have hDiff := hz.sub hw
  have hInner : Measurable (fun x => ⟪e, z x - w x⟫_ℝ) :=
    continuous_inner.measurable.comp (measurable_const.prodMk hDiff)
  have hRadial : Measurable (fun x => radialCoulombForceFirst e (z x - w x)) := by
    simp only [radialCoulombForceFirst, zpow_neg, zpow_ofNat]
    exact ((measurable_const.mul (hInner.pow_const 2)).mul (hDiff.norm.pow_const 5).inv).sub
      (measurable_const.mul (hDiff.norm.pow_const 3).inv)
  exact ((hFactor a).mul (hFactor b)).mul hRadial

private theorem fragmentTranslationOffset_single [DecidableEq ι]
    (r : ℝ) (c : ι → Spatial) (a : ι) (e z : Spatial) :
    fragmentTranslationOffset r c (Pi.single a e) z = fragmentTranslationCutoff r (c a) z • e := by
  unfold fragmentTranslationOffset
  rw [Finset.sum_eq_single a, Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, smul_zero]
  · simp

private theorem fragmentTranslationOffset_add_or_sub_single [DecidableEq ι]
    (r : ℝ) (c : ι → Spatial) (a b : ι) (e z : Spatial) :
    fragmentTranslationOffset r c (Pi.single a e + Pi.single b e) z =
      fragmentTranslationOffset r c (Pi.single a e) z + fragmentTranslationOffset r c (Pi.single b e) z ∧
    fragmentTranslationOffset r c (Pi.single a e - Pi.single b e) z =
      fragmentTranslationOffset r c (Pi.single a e) z - fragmentTranslationOffset r c (Pi.single b e) z := by
  simp only [fragmentTranslationOffset, Pi.add_apply, Pi.sub_apply, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, and_self]

private theorem radialCoulombForceFirst_smul_mixed (s t : ℝ) (e x : Spatial) :
    radialCoulombForceFirst ((s + t) • e) x - radialCoulombForceFirst ((s - t) • e) x =
      4 * (s * t * radialCoulombForceFirst e x) := by
  simp only [radialCoulombForceFirst, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Subtracting the second derivatives along the sum and difference of
the two displacements recovers four times the genuine mixed kernel. -/
theorem fragmentTranslationCoulombPairCurvature_radial_polarization [DecidableEq ι]
    (r : ℝ) (c : ι → Spatial) (a b : ι) (e z w : Spatial) :
    fragmentTranslationCoulombPairCurvature r c 0 (Pi.single a e + Pi.single b e) z w -
      fragmentTranslationCoulombPairCurvature r c 0 (Pi.single a e - Pi.single b e) z w =
      4 * fragmentTranslationMixedRadialPair r (c a) (c b) e z w := by
  have hSep : fragmentTranslationPairSeparation r c (0 : ι → Spatial) z w = z - w := by
    simp [fragmentTranslationPairSeparation, fragmentTranslationMap]
  let s := fragmentTranslationRelativeCutoff r (c a) z w
  let t := fragmentTranslationRelativeCutoff r (c b) z w
  have hAdd : fragmentTranslationPairVelocity r c (Pi.single a e + Pi.single b e) z w = (s + t) • e := by
    rw [fragmentTranslationPairVelocity, (fragmentTranslationOffset_add_or_sub_single r c a b e z).1,
      (fragmentTranslationOffset_add_or_sub_single r c a b e w).1]
    simp only [fragmentTranslationOffset_single, s, t, fragmentTranslationRelativeCutoff, add_smul, sub_smul]
    abel
  have hSub : fragmentTranslationPairVelocity r c (Pi.single a e - Pi.single b e) z w = (s - t) • e := by
    rw [fragmentTranslationPairVelocity, (fragmentTranslationOffset_add_or_sub_single r c a b e z).2,
      (fragmentTranslationOffset_add_or_sub_single r c a b e w).2]
    simp only [fragmentTranslationOffset_single, s, t, fragmentTranslationRelativeCutoff, sub_smul]
    abel
  rw [fragmentTranslationCoulombPairCurvature, fragmentTranslationCoulombPairCurvature, hAdd, hSub, hSep]
  exact radialCoulombForceFirst_smul_mixed s t e (z - w)

end Isomerization
