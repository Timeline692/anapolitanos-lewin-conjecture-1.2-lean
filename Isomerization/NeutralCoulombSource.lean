import Isomerization.PhysicalMultipoleTaylor

open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

/-- The affine inverse-distance expansion in the relative displacement. -/
def coulombFarFieldAffine (r : ℝ) (e w : Spatial) : ℝ :=
  1 / r + coulombMultipoleCoeff e w 1 / r ^ 2

/-- The inverse-distance expansion through the dipole term. -/
def coulombFarFieldQuadratic (r : ℝ) (e w : Spatial) : ℝ :=
  coulombFarFieldAffine r e w + coulombMultipoleCoeff e w 2 / r ^ 3

/-- The first two truncation errors of the inverse-distance kernel with
explicit constants on the same near region as the sixth-order expansion. -/
theorem abs_coulombFarField_affine_quadratic_errors_le {r : ℝ} (hr : 0 < r) (e w : Spatial)
    (he : ‖e‖ = 1) (hw : 5 * ‖w‖ ≤ r) :
    |‖r • e + w‖⁻¹ - coulombFarFieldAffine r e w| ≤ 3 * ‖w‖ ^ 2 / r ^ 3 ∧
    |‖r • e + w‖⁻¹ - coulombFarFieldQuadratic r e w| ≤ 4 * ‖w‖ ^ 3 / r ^ 4 := by
  let L := ‖r • e + w‖
  let D := L - r
  let a := ⟪e, w⟫_ℝ
  let b := ‖w‖ ^ 2
  have hE : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
  have hup : L ≤ r + ‖w‖ := by simpa only [L, hE] using norm_add_le (r • e) w
  have hdown : r ≤ L + ‖w‖ := by
    simpa only [L, add_sub_cancel_right, hE] using norm_sub_le (r • e + w) w
  have hD : |D| ≤ ‖w‖ := by
    rw [abs_le]
    dsimp only [D]
    exact ⟨by linarith only [hdown], by linarith only [hup]⟩
  have hL : r / 2 ≤ L := by linarith only [hdown, hw, hr.le]
  have hLpos : 0 < L := (by linarith only [hr] : 0 < r / 2).trans_le hL
  have hDa : |a| ≤ ‖w‖ := by simpa only [a, he, one_mul] using abs_real_inner_le_norm e w
  have hDsq : D ^ 2 ≤ b := by
    simpa only [sq_abs, b] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hD
  have hLsq : L ^ 2 = r ^ 2 + 2 * r * a + b := by
    rw [show L = ‖r • e + w‖ from rfl, norm_add_sq_real, hE, real_inner_smul_left]
    dsimp only [a, b]
    ring
  have ha : a = D + (D ^ 2 - b) / (2 * r) := by
    field_simp [hr.ne']
    dsimp only [D]
    nlinarith only [hLsq]
  have hAff : L⁻¹ - coulombFarFieldAffine r e w = D ^ 2 / (L * r ^ 2) + (D ^ 2 - b) / (2 * r ^ 3) := by
    simp only [coulombFarFieldAffine, coulombMultipoleCoeff_one, ← show a = ⟪e, w⟫_ℝ from rfl]
    rw [ha]
    field_simp [hLpos.ne', hr.ne']
    dsimp only [D]
    ring
  have hQuad : L⁻¹ - coulombFarFieldQuadratic r e w =
      -(D ^ 3) / (L * r ^ 3) + 3 * (D ^ 2 - a ^ 2) / (2 * r ^ 3) := by
    simp only [coulombFarFieldQuadratic, coulombMultipoleCoeff_two,
      ← show a = ⟪e, w⟫_ℝ from rfl, ← show b = ‖w‖ ^ 2 from rfl, ← sub_sub, hAff]
    field_simp [hLpos.ne', hr.ne']
    dsimp only [D]
    ring
  have hdiff : |D ^ 2 - b| ≤ b := by
    rw [abs_of_nonpos (sub_nonpos.mpr hDsq)]
    linarith only [sq_nonneg D]
  have hAff₁ : |D ^ 2 / (L * r ^ 2)| ≤ 2 * ‖w‖ ^ 2 / r ^ 3 := calc
    _ = D ^ 2 / (L * r ^ 2) := abs_of_nonneg (by positivity)
    _ ≤ b / (L * r ^ 2) := div_le_div_of_nonneg_right hDsq (by positivity)
    _ ≤ b / ((r / 2) * r ^ 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
    _ = _ := by dsimp only [b]; field_simp [hr.ne']
  have hAff₂ : |(D ^ 2 - b) / (2 * r ^ 3)| ≤ ‖w‖ ^ 2 / r ^ 3 := calc
    _ ≤ b / (2 * r ^ 3) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r ^ 3)]
      exact div_le_div_of_nonneg_right hdiff (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith only [pow_nonneg hr.le 3])
  have hdiffA : |D - a| ≤ b / (2 * r) := by
    have hh : a - D = (D ^ 2 - b) / (2 * r) := by rw [ha, add_sub_cancel_left]
    rw [abs_sub_comm, hh, abs_div, abs_of_pos (by positivity : 0 < 2 * r)]
    exact div_le_div_of_nonneg_right hdiff (by positivity)
  have hdSq : |D ^ 2 - a ^ 2| ≤ ‖w‖ ^ 3 / r := calc
    _ = |D - a| * |D + a| := by rw [← abs_mul]; congr 1; ring
    _ ≤ b / (2 * r) * (2 * ‖w‖) :=
      mul_le_mul hdiffA ((abs_add_le _ _).trans (by linarith only [hD, hDa])) (abs_nonneg _) (by positivity)
    _ = _ := by dsimp only [b]; field_simp [hr.ne']
  have hQuad₁ : |-(D ^ 3) / (L * r ^ 3)| ≤ 2 * ‖w‖ ^ 3 / r ^ 4 := calc
    _ = |D| ^ 3 / (L * r ^ 3) := by rw [abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : 0 < L * r ^ 3)]
    _ ≤ ‖w‖ ^ 3 / (L * r ^ 3) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hD 3) (by positivity)
    _ ≤ ‖w‖ ^ 3 / ((r / 2) * r ^ 3) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hL (by positivity))
    _ = _ := by field_simp [hr.ne']
  have hQuad₂ : |3 * (D ^ 2 - a ^ 2) / (2 * r ^ 3)| ≤ 2 * ‖w‖ ^ 3 / r ^ 4 := calc
    _ ≤ 3 * (‖w‖ ^ 3 / r) / (2 * r ^ 3) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r ^ 3), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdSq (by norm_num)) (by positivity)
    _ = (3 / 2 : ℝ) * (‖w‖ ^ 3 / r ^ 4) := by field_simp [hr.ne']
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  change |L⁻¹ - coulombFarFieldAffine r e w| ≤ _ ∧ |L⁻¹ - coulombFarFieldQuadratic r e w| ≤ _
  constructor
  · rw [hAff]
    exact (abs_add_le _ _).trans ((add_le_add hAff₁ hAff₂).trans_eq (by ring))
  · rw [hQuad]
    exact (abs_add_le _ _).trans ((add_le_add hQuad₁ hQuad₂).trans_eq (by ring))

private theorem clusterCrossKernelSum_add (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {a b : ℕ} (c₁ c₂ : Spatial) (P Q : Spatial → ℝ) (x : Positions a) (y : Positions b) :
    clusterCrossKernelSum m Y ν c₁ c₂ (fun w => P w + Q w) x y =
      clusterCrossKernelSum m Y ν c₁ c₂ P x y + clusterCrossKernelSum m Y ν c₁ c₂ Q x y := by
  simp only [clusterCrossKernelSum, signedChargeCrossSum, mul_add, Finset.sum_add_distrib]

private theorem clusterCrossKernelSum_div (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {a b : ℕ} (c₁ c₂ : Spatial) (P : Spatial → ℝ) (d : ℝ) (x : Positions a) (y : Positions b) :
    clusterCrossKernelSum m Y ν c₁ c₂ (fun w => P w / d) x y =
      clusterCrossKernelSum m Y ν c₁ c₂ P x y / d := by
  simp only [clusterCrossKernelSum, signedChargeCrossSum, Finset.sum_div, mul_div_assoc]

private theorem abs_signedChargeCrossSum_sub_le_uniform {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (p : κ → ℝ) (u : ι → Spatial) (v : κ → Spatial) (K P : Spatial → ℝ)
    {A : ℝ} (h : ∀ i j, |K (v j - u i) - P (v j - u i)| ≤ A) :
    |signedChargeCrossSum q p u v K - signedChargeCrossSum q p u v P| ≤ A * absChargeSum q * absChargeSum p := by
  let E (i : ι) (j : κ) := q i * p j * (K (v j - u i) - P (v j - u i))
  have hs : signedChargeCrossSum q p u v K - signedChargeCrossSum q p u v P = ∑ i, ∑ j, E i j := by
    simp only [signedChargeCrossSum, E, mul_sub, Finset.sum_sub_distrib]
  rw [hs]
  calc
    _ ≤ ∑ i, ∑ j, |E i j| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (|q i| * |p j|) * A := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      simp only [E, abs_mul]
      exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ i, ∑ j, |q i| * |p j|) * A := by simp only [Finset.sum_mul]
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, absChargeSum]
      ring

/-- The leading physical dipole interaction at the separation `r`, divided
by the third power of that separation. -/
def clusterCrossDipoleTerm (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {a b : ℕ} (c₁ c₂ : Spatial) (r : ℝ) (e : Spatial) (x : Positions a) (y : Positions b) : ℝ :=
  clusterCrossKernelSum m Y ν c₁ c₂ (fun w => coulombMultipoleCoeff e w 2) x y / r ^ 3

/-- The actual neutral interaction and its difference from the dipole term,
controlled by any common radius `W` for the individual charges. -/
theorem neutral_clusterCrossCoulomb_source_and_dipole_error_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (x : Positions a) (y : Positions b) (c₁ c₂ e : Spatial)
    {r W : ℝ} (hr : 0 < r) (he : ‖e‖ = 1) (hsep : c₂ - c₁ = r • e)
    (ha : a = (nuclearFragment m ν false).electrons) (hb : b = (nuclearFragment m ν true).electrons)
    (hleft : ∀ i, ‖fragmentChargePosition m Y ν false x i - c₁‖ ≤ r / 10 ∧
      ‖fragmentChargePosition m Y ν false x i - c₁‖ ≤ W)
    (hright : ∀ j, ‖fragmentChargePosition m Y ν true y j - c₂‖ ≤ r / 10 ∧
      ‖fragmentChargePosition m Y ν true y j - c₂‖ ≤ W) :
    |clusterCrossCoulomb m Y ν x y| ≤
      (48 * ((nuclearFragment m ν false).electrons : ℝ) * (nuclearFragment m ν true).electrons / r ^ 3) * W ^ 2 ∧
    |clusterCrossCoulomb m Y ν x y - clusterCrossDipoleTerm m Y ν c₁ c₂ r e x y| ≤
      (128 * ((nuclearFragment m ν false).electrons : ℝ) * (nuclearFragment m ν true).electrons / r ^ 4) * W ^ 3 := by
  let q (i : FragmentChargeIndex m ν false a) := fragmentPointCharge m ν false i
  let p (j : FragmentChargeIndex m ν true b) := fragmentPointCharge m ν true j
  let u i := fragmentChargePosition m Y ν false x i - c₁
  let v j := fragmentChargePosition m Y ν true y j - c₂
  let K (w : Spatial) := ‖r • e + w‖⁻¹
  have hK : clusterCrossCoulomb m Y ν x y = signedChargeCrossSum q p u v K := by
    rw [clusterCrossCoulomb_signedChargeCrossSum m Y ν x y c₁ c₂, hsep]
  obtain ⟨h₀, h₁, _⟩ := neutral_clusterCrossKernelSum_leading m Y ν x y c₁ c₂ e ha hb
  have hAffine : clusterCrossKernelSum m Y ν c₁ c₂ (coulombFarFieldAffine r e) x y = 0 := by
    have h₀' := h₀
    simp only [coulombMultipoleCoeff_zero] at h₀'
    unfold coulombFarFieldAffine
    rw [clusterCrossKernelSum_add, clusterCrossKernelSum_div, clusterCrossKernelSum_div,
      h₀', h₁, zero_div, zero_div, add_zero]
  have hQuadratic : clusterCrossKernelSum m Y ν c₁ c₂ (coulombFarFieldQuadratic r e) x y =
      clusterCrossDipoleTerm m Y ν c₁ c₂ r e x y := by
    unfold coulombFarFieldQuadratic clusterCrossDipoleTerm
    rw [clusterCrossKernelSum_add, hAffine, zero_add, clusterCrossKernelSum_div]
  have hgeom (i j) : 5 * ‖v j - u i‖ ≤ r ∧ ‖v j - u i‖ ≤ 2 * W := by
    have ht := norm_sub_le (v j) (u i)
    exact ⟨by linarith only [ht, (hleft i).1, (hright j).1], by linarith only [ht, (hleft i).2, (hright j).2]⟩
  have hA := abs_signedChargeCrossSum_sub_le_uniform q p u v K (coulombFarFieldAffine r e)
      (A := 3 * (2 * W) ^ 2 / r ^ 3) fun i j =>
    ((abs_coulombFarField_affine_quadratic_errors_le hr e (v j - u i) he (hgeom i j).1).1).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgeom i j).2 _) (by norm_num)) (by positivity))
  have hB := abs_signedChargeCrossSum_sub_le_uniform q p u v K (coulombFarFieldQuadratic r e)
      (A := 4 * (2 * W) ^ 3 / r ^ 4) fun i j =>
    ((abs_coulombFarField_affine_quadratic_errors_le hr e (v j - u i) he (hgeom i j).1).2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgeom i j).2 _) (by norm_num)) (by positivity))
  change signedChargeCrossSum q p u v (coulombFarFieldAffine r e) = 0 at hAffine
  change signedChargeCrossSum q p u v (coulombFarFieldQuadratic r e) = _ at hQuadratic
  rw [← hK, hAffine, sub_zero] at hA
  rw [← hK, hQuadratic] at hB
  have hq : absChargeSum q = 2 * ((nuclearFragment m ν false).electrons : ℝ) := by
    change absChargeSum (fragmentPointCharge m ν false (n := a)) = _
    rw [absChargeSum_fragmentPointCharge, ha, two_mul]
  have hp : absChargeSum p = 2 * ((nuclearFragment m ν true).electrons : ℝ) := by
    change absChargeSum (fragmentPointCharge m ν true (n := b)) = _
    rw [absChargeSum_fragmentPointCharge, hb, two_mul]
  rw [hq, hp] at hA hB
  exact ⟨hA.trans_eq (by ring), hB.trans_eq (by ring)⟩

theorem clusterCrossDipoleTerm_eq_dipoleDipoleCoefficient (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (x : Positions a) (y : Positions b) (c₁ c₂ e : Spatial) (r : ℝ)
    (ha : a = (nuclearFragment m ν false).electrons) (hb : b = (nuclearFragment m ν true).electrons) :
    clusterCrossDipoleTerm m Y ν c₁ c₂ r e x y =
      dipoleDipoleCoefficient e
        (chargeDipole (fragmentPointCharge m ν false) (fun i => fragmentChargePosition m Y ν false x i - c₁))
        (chargeDipole (fragmentPointCharge m ν true) (fun j => fragmentChargePosition m Y ν true y j - c₂)) /
        r ^ 3 := by
  rw [clusterCrossDipoleTerm, (neutral_clusterCrossKernelSum_leading m Y ν x y c₁ c₂ e ha hb).2.2]

end Isomerization
