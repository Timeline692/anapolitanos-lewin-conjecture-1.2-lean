import Isomerization.Coulomb
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

private def regularizedDistance (c z : Spatial) : ℝ := Real.sqrt (‖z - c‖ ^ 2 + 1)

private theorem regularizedDistance_smooth (c : Spatial) : ContDiff ℝ ∞ (regularizedDistance c) :=
  (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).sqrt
    (fun _ => (show 0 < ‖_ - c‖ ^ 2 + 1 by positivity).ne')

private theorem dist_le_regularizedDistance (c z : Spatial) : dist z c ≤ regularizedDistance c z := by
  rw [dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right zero_le_one)

private theorem regularizedDistance_le (c z : Spatial) : regularizedDistance c z ≤ dist z c + 1 := by
  rw [dist_eq_norm]
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · nlinarith only [norm_nonneg (z - c)]

private theorem regularizedDistance_sub_le (c z w : Spatial) :
    regularizedDistance c z - regularizedDistance c w ≤ ‖z - w‖ := by
  let U (a : Spatial) : WithLp 2 (Spatial × ℝ) := WithLp.toLp 2 (a - c, (1 : ℝ))
  have hnorm (a : Spatial) : ‖U a‖ = regularizedDistance c a := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [U, regularizedDistance]
  have hdiff : U z - U w = WithLp.toLp 2 (z - w, (0 : ℝ)) := by
    change WithLp.toLp 2 ((z - c) - (w - c), (1 : ℝ) - 1) = _
    congr 1
    exact Prod.ext (by abel_nf) (by ring)
  have hdn : ‖U z - U w‖ = ‖z - w‖ := by
    rw [hdiff, WithLp.prod_norm_eq_of_L2]
    simp
  simpa only [hnorm, hdn] using norm_sub_norm_le (U z) (U w)

private def clusterProximity (c : ι → Spatial) (z : Spatial) : ℝ :=
  ∑ a, Real.exp (-regularizedDistance (c a) z)

private theorem clusterProximity_pos (c : ι → Spatial) (z : Spatial) : 0 < clusterProximity c z :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

omit [Nonempty ι] in
private theorem clusterProximity_smooth (c : ι → Spatial) : ContDiff ℝ ∞ (clusterProximity c) := by
  unfold clusterProximity
  exact ContDiff.sum fun a _ => Real.contDiff_exp.comp (regularizedDistance_smooth (c a)).neg

private def smoothClusterDistanceArg (c : ι → Spatial) (x : Positions n) : ℝ :=
  1 + ∑ i, (clusterProximity c (x i))⁻¹

private theorem one_le_smoothClusterDistanceArg (c : ι → Spatial) (x : Positions n) :
    1 ≤ smoothClusterDistanceArg c x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (clusterProximity_pos c (x i)).le)

private theorem smoothClusterDistanceArg_pos (c : ι → Spatial) (x : Positions n) :
    0 < smoothClusterDistanceArg c x := zero_lt_one.trans_le (one_le_smoothClusterDistanceArg c x)

/-- A smooth symmetric proxy for the largest distance of an electron from
its nearest centre. The logarithmic sums use all centres and all electrons. -/
def smoothClusterDistance (c : ι → Spatial) (x : Positions n) : ℝ :=
  Real.log (smoothClusterDistanceArg c x)

theorem smoothClusterDistance_nonneg (c : ι → Spatial) (x : Positions n) :
    0 ≤ smoothClusterDistance c x := Real.log_nonneg (one_le_smoothClusterDistanceArg c x)

theorem smoothClusterDistance_smooth (c : ι → Spatial) :
    ContDiff ℝ ∞ (smoothClusterDistance c (n := n)) := by
  unfold smoothClusterDistance smoothClusterDistanceArg
  apply ContDiff.log _ (fun x => (smoothClusterDistanceArg_pos c x).ne')
  apply contDiff_const.add
  refine ContDiff.sum fun i _ => ContDiff.inv ?_ (fun x => (clusterProximity_pos c (x i)).ne')
  exact (clusterProximity_smooth c).comp (contDiff_apply ℝ Spatial i)

omit [Nonempty ι] in
theorem smoothClusterDistance_perm (c : ι → Spatial) (p : Equiv.Perm (Fin n)) (x : Positions n) :
    smoothClusterDistance c (x ∘ p) = smoothClusterDistance c x := by
  unfold smoothClusterDistance smoothClusterDistanceArg
  exact congrArg (fun t : ℝ => Real.log (1 + t))
    (Equiv.sum_comp p (fun i => (clusterProximity c (x i))⁻¹))

private theorem smoothClusterDistance_sub_le (c : ι → Spatial) (x y : Positions n) :
    smoothClusterDistance c x - smoothClusterDistance c y ≤ ‖x - y‖ := by
  let d := ‖x - y‖
  have hsum (i : Fin n) : clusterProximity c (y i) ≤ Real.exp d * clusterProximity c (x i) := by
    unfold clusterProximity
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have h := (regularizedDistance_sub_le (c a) (x i) (y i)).trans (norm_le_pi_norm (x - y) i)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [h]
  have hinv (i : Fin n) : (clusterProximity c (x i))⁻¹ ≤ Real.exp d * (clusterProximity c (y i))⁻¹ := by
    rw [inv_eq_one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (clusterProximity_pos c (x i)) (clusterProximity_pos c (y i))).mpr
    simpa only [one_mul] using hsum i
  have harg : smoothClusterDistanceArg c x ≤ Real.exp d * smoothClusterDistanceArg c y := by
    unfold smoothClusterDistanceArg
    rw [mul_add, mul_one, Finset.mul_sum]
    exact add_le_add (Real.one_le_exp (norm_nonneg _)) (Finset.sum_le_sum fun i _ => hinv i)
  have hlog := Real.log_le_log (smoothClusterDistanceArg_pos c x) harg
  rw [Real.log_mul (Real.exp_pos _).ne' (smoothClusterDistanceArg_pos c y).ne', Real.log_exp] at hlog
  change Real.log (smoothClusterDistanceArg c x) - Real.log (smoothClusterDistanceArg c y) ≤ d
  linarith only [hlog]

theorem smoothClusterDistance_lipschitz (c : ι → Spatial) :
    LipschitzWith 1 (smoothClusterDistance c (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [smoothClusterDistance_sub_le c y x, norm_sub_rev y x]
  · exact smoothClusterDistance_sub_le c x y

theorem smoothClusterDistance_derivative_le (c : ι → Spatial) (x : Positions n)
    (i : Fin n) (j : Fin 3) :
    ‖fderiv ℝ (smoothClusterDistance c) x (coordinateDirection i j)‖ ≤ 1 := by
  have hop := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (smoothClusterDistance_lipschitz c)
  have hd : ‖coordinateDirection i j‖ = 1 := by
    simp [coordinateDirection, Pi.norm_single, EuclideanSpace.norm_single]
  simpa only [hd, mul_one, NNReal.coe_one] using
    ((fderiv ℝ (smoothClusterDistance c) x).le_opNorm (coordinateDirection i j)).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- If one electron is distant from every centre, the smooth distance is
at least that distance minus the logarithm of the number of centres. -/
theorem le_smoothClusterDistance_add_log_card (c : ι → Spatial) (x : Positions n)
    (i : Fin n) {L : ℝ} (h : ∀ a, L ≤ dist (x i) (c a)) :
    L ≤ smoothClusterDistance c x + Real.log (Fintype.card ι : ℝ) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : clusterProximity c (x i) ≤ (Fintype.card ι : ℝ) * Real.exp (-L) := by
    unfold clusterProximity
    calc
      _ ≤ ∑ _ : ι, Real.exp (-L) := Finset.sum_le_sum fun a _ =>
        Real.exp_le_exp.mpr (neg_le_neg ((h a).trans (dist_le_regularizedDistance (c a) (x i))))
      _ = _ := by simp [nsmul_eq_mul]
  have hq' : Real.exp L / (Fintype.card ι : ℝ) ≤ (clusterProximity c (x i))⁻¹ := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hcard (clusterProximity_pos c (x i))).mpr
    calc
      _ ≤ Real.exp L * ((Fintype.card ι : ℝ) * Real.exp (-L)) :=
        mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
      _ = (1 : ℝ) * Fintype.card ι := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul]
  have hi : (clusterProximity c (x i))⁻¹ ≤ smoothClusterDistanceArg c x := by
    unfold smoothClusterDistanceArg
    exact (Finset.single_le_sum (fun j _ => inv_nonneg.mpr (clusterProximity_pos c (x j)).le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hlog := Real.log_le_log (div_pos (Real.exp_pos L) hcard) (hq'.trans hi)
  rw [Real.log_div (Real.exp_pos _).ne' hcard.ne', Real.log_exp] at hlog
  change L ≤ Real.log (smoothClusterDistanceArg c x) + _
  linarith only [hlog]

/-- If every electron has a nearby centre, the smooth distance is bounded
by that radius plus a fixed constant independent of the centre positions. -/
theorem smoothClusterDistance_le_of_near (c : ι → Spatial) (x : Positions n)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ i, ∃ a, dist (x i) (c a) ≤ L) :
    smoothClusterDistance c x ≤ L + 1 + Real.log ((n : ℝ) + 1) := by
  have hi (i : Fin n) : (clusterProximity c (x i))⁻¹ ≤ Real.exp (L + 1) := by
    obtain ⟨a, ha⟩ := h i
    have hq : Real.exp (-(L + 1)) ≤ clusterProximity c (x i) := by
      refine (Real.exp_le_exp.mpr (neg_le_neg ((regularizedDistance_le (c a) (x i)).trans
        (add_le_add_right ha 1)))).trans ?_
      exact Finset.single_le_sum (fun b _ => (Real.exp_pos (-regularizedDistance (c b) (x i))).le)
        (Finset.mem_univ a)
    simpa only [Real.exp_neg, inv_inv] using
      (inv_le_inv₀ (clusterProximity_pos c (x i)) (Real.exp_pos _)).mpr hq
  have harg : smoothClusterDistanceArg c x ≤ Real.exp (L + 1) * ((n : ℝ) + 1) := by
    unfold smoothClusterDistanceArg
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hi i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h₁ := Real.one_le_exp (show 0 ≤ L + 1 by positivity)
    linarith only [h₁, hsum, show Real.exp (L + 1) * ((n : ℝ) + 1) =
      1 * Real.exp (L + 1) + (n : ℝ) * Real.exp (L + 1) by ring]
  have hlog := Real.log_le_log (smoothClusterDistanceArg_pos c x) harg
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
  exact hlog

/-- The distance of an electron from the nearest of the finitely many centres. -/
def nearestClusterDistance (c : ι → Spatial) (z : Spatial) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a => dist z (c a))

/-- The largest among the electrons' nearest-centre distances. -/
def farthestClusterDistance (c : ι → Spatial) (x : Positions n) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => nearestClusterDistance c (x i))

theorem farthestClusterDistance_le_smooth (c : ι → Spatial) (x : Positions n) (hn : 0 < n) :
    farthestClusterDistance c x hn ≤ smoothClusterDistance c x + Real.log (Fintype.card ι : ℝ) := by
  apply Finset.sup'_le
  intro i _
  apply le_smoothClusterDistance_add_log_card c x i
  intro a
  exact Finset.inf'_le _ (Finset.mem_univ a)

/-- Values of the proxy above the interior threshold certify that some
electron is outside the balls of radius `2R` about all centres. -/
theorem exists_far_electron_of_smoothClusterDistance_gt (c : ι → Spatial) (x : Positions n)
    {R : ℝ} (hR : 0 ≤ R) (h : 2 * R + 1 + Real.log ((n : ℝ) + 1) < smoothClusterDistance c x) :
    ∃ i, ∀ a, 2 * R ≤ dist (x i) (c a) := by
  by_contra! hnear
  exact (not_lt_of_ge (smoothClusterDistance_le_of_near c x (by positivity : 0 ≤ 2 * R)
    (fun i => let ⟨a, ha⟩ := hnear i; ⟨a, ha.le⟩))) h

end Isomerization
