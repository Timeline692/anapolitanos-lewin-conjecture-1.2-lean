import Isomerization.ClosedFragmentTranslationCoulombSmoothness

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

private theorem fragmentTranslationMap_affineLine (r : ℝ) (c y h : A → Spatial)
    (z : Spatial) (t : ℝ) : fragmentTranslationMap r c (y + t • h) z =
      fragmentTranslationMap r c y z + t • fragmentTranslationOffset r c h z := by
  simp only [fragmentTranslationMap, fragmentTranslationOffset, Pi.add_apply, Pi.smul_apply, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun a _ => smul_comm (fragmentTranslationCutoff r (c a) z) t (h a)

/-- Relative velocity of a pair along a fixed affine displacement line. -/
def fragmentTranslationPairVelocity (r : ℝ) (c h : A → Spatial) (z w : Spatial) : Spatial :=
  fragmentTranslationOffset r c h z - fragmentTranslationOffset r c h w

/-- Separation of a pair at an arbitrary base displacement. -/
def fragmentTranslationPairSeparation (r : ℝ) (c y : A → Spatial) (z w : Spatial) : Spatial :=
  fragmentTranslationMap r c y z - fragmentTranslationMap r c y w

theorem fragmentTranslationPairSeparation_affineLine (r : ℝ) (c y h : A → Spatial)
    (z w : Spatial) (t : ℝ) : fragmentTranslationPairSeparation r c (y + t • h) z w =
      fragmentTranslationPairSeparation r c y z w + t • fragmentTranslationPairVelocity r c h z w := by
  simp only [fragmentTranslationPairSeparation, fragmentTranslationMap_affineLine,
    fragmentTranslationPairVelocity, smul_sub]
  abel

theorem hasDerivAt_fragmentTranslationInvDistance_affineLine (r : ℝ) (c y h : A → Spatial)
    (z w : Spatial) (t : ℝ) (ht : z = w ∨ fragmentTranslationPairSeparation r c (y + t • h) z w ≠ 0) :
    let X (s : ℝ) := fragmentTranslationPairSeparation r c (y + s • h) z w
    let v := fragmentTranslationPairVelocity r c h z w
    HasDerivAt (fun s => fragmentTranslationInvDistance r c (y + s • h) z w)
      (radialCoulombForce v (X t)) t ∧
    HasDerivAt (fun s => radialCoulombForce v (X s)) (radialCoulombForceFirst v (X t)) t := by
  dsimp only
  rcases ht with rfl | ht
  · constructor <;> simpa [fragmentTranslationInvDistance, invDistance, fragmentTranslationPairSeparation,
      fragmentTranslationPairVelocity, radialCoulombForce, radialCoulombForceFirst] using
      (hasDerivAt_const t (0 : ℝ))
  · simp only [fragmentTranslationPairSeparation_affineLine] at ht ⊢
    have hEq (s : ℝ) : fragmentTranslationInvDistance r c (y + s • h) z w =
        ‖fragmentTranslationPairSeparation r c y z w + s • fragmentTranslationPairVelocity r c h z w‖⁻¹ := by
      rw [← fragmentTranslationPairSeparation_affineLine, fragmentTranslationPairSeparation,
        fragmentTranslationInvDistance, invDistance, dist_eq_norm]
    simp_rw [hEq]
    exact ⟨hasDerivAt_inverseNorm_radialLine _ _ ht, hasDerivAt_radialCoulombForce _ _ ht⟩

theorem iteratedDeriv_two_fragmentTranslationInvDistance_affineLine (r : ℝ) (c y h : A → Spatial)
    (z w : Spatial) (t : ℝ) (ht : z = w ∨ fragmentTranslationPairSeparation r c (y + t • h) z w ≠ 0) :
    iteratedDeriv 2 (fun s : ℝ => fragmentTranslationInvDistance r c (y + s • h) z w) t =
      radialCoulombForceFirst (fragmentTranslationPairVelocity r c h z w)
        (fragmentTranslationPairSeparation r c (y + t • h) z w) := by
  let F (s : ℝ) := fragmentTranslationInvDistance r c (y + s • h) z w
  let F₁ (s : ℝ) := radialCoulombForce (fragmentTranslationPairVelocity r c h z w)
    (fragmentTranslationPairSeparation r c (y + s • h) z w)
  have hNear : ∀ᶠ s : ℝ in 𝓝 t, z = w ∨ fragmentTranslationPairSeparation r c (y + s • h) z w ≠ 0 := by
    rcases ht with he | he
    · exact Eventually.of_forall fun _ => Or.inl he
    have hCont : Continuous (fun s : ℝ => fragmentTranslationPairSeparation r c (y + s • h) z w) := by
      simp only [fragmentTranslationPairSeparation_affineLine]
      exact continuous_const.add (continuous_id.smul continuous_const)
    exact (hCont.continuousAt.eventually (isOpen_ne.mem_nhds he)).mono fun _ hs => Or.inr hs
  have hFirst : deriv F =ᶠ[𝓝 t] F₁ := hNear.mono fun s hs =>
    (hasDerivAt_fragmentTranslationInvDistance_affineLine r c y h z w s hs).1.deriv
  change iteratedDeriv 2 F t = _
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hFirst.deriv_eq]
  exact (hasDerivAt_fragmentTranslationInvDistance_affineLine r c y h z w t ht).2.deriv

private theorem norm_affineCoulombKernels_le (v x : Spatial) {d L : ℝ} (hd : 0 < d) (hL : 0 ≤ L)
    (hInv : d ≤ 2 * ‖x‖) (hVel : ‖v‖ ≤ L * d) :
    ‖‖x‖⁻¹‖ ≤ 2 * d⁻¹ ∧ ‖radialCoulombForce v x‖ ≤ (4 * L) * d⁻¹ ∧
      ‖radialCoulombForceFirst v x‖ ≤ (32 * L ^ 2) * d⁻¹ := by
  let R := ‖x‖
  have hR : 0 < R := by dsimp only [R]; linarith only [hd, hInv]
  have hRV : ‖v‖ / R ≤ 2 * L := by
    rw [div_le_iff₀ hR]
    exact hVel.trans ((mul_le_mul_of_nonneg_left hInv hL).trans_eq (by dsimp only [R]; ring))
  have hRI : R⁻¹ ≤ 2 * d⁻¹ := by
    rw [← one_div R, ← div_eq_mul_inv, div_le_div_iff₀ hR hd, one_mul]
    exact hInv
  have hFirst : ‖radialCoulombForce v x‖ ≤ (‖v‖ / R) * R⁻¹ := by
    simp only [Real.norm_eq_abs, radialCoulombForce, abs_mul, abs_neg, zpow_neg,
      abs_of_nonneg (inv_nonneg.mpr (zpow_nonneg (norm_nonneg x) (3 : ℤ)))]
    calc
      _ ≤ ‖v‖ * R * (R ^ (3 : ℤ))⁻¹ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)
      _ = _ := by norm_cast; field_simp
  have hSecond : ‖radialCoulombForceFirst v x‖ ≤ 4 * (‖v‖ / R) ^ 2 * R⁻¹ := by
    have hSq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
    rw [sq_abs, mul_pow] at hSq
    change ⟪v, x⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * R ^ 2 at hSq
    change |3 * ⟪v, x⟫_ℝ ^ 2 * R ^ (-5 : ℤ) - ‖v‖ ^ 2 * R ^ (-3 : ℤ)| ≤ _
    calc
      _ ≤ |3 * ⟪v, x⟫_ℝ ^ 2 * R ^ (-5 : ℤ)| + |‖v‖ ^ 2 * R ^ (-3 : ℤ)| := abs_sub _ _
      _ = 3 * ⟪v, x⟫_ℝ ^ 2 * R ^ (-5 : ℤ) + ‖v‖ ^ 2 * R ^ (-3 : ℤ) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 3 * (‖v‖ ^ 2 * R ^ 2) * R ^ (-5 : ℤ) + ‖v‖ ^ 2 * R ^ (-3 : ℤ) := by
        gcongr
      _ = _ := by simp only [zpow_neg]; field_simp; ring
  refine ⟨by simpa only [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] using hRI,
    hFirst.trans ?_, hSecond.trans ?_⟩
  · exact (mul_le_mul hRV hRI (by positivity) (by positivity)).trans_eq (by ring)
  · have hVS := pow_le_pow_left₀ (by positivity : 0 ≤ ‖v‖ / R) hRV 2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hVS (by norm_num)) hRI (by positivity)
      (by positivity)).trans_eq (by ring)

private theorem exists_fragmentTranslationPairVelocity_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c h : A → Spatial) (z w : Spatial),
      ‖fragmentTranslationPairVelocity r c h z w‖ ≤ (C / r * ∑ a, ‖h a‖) * dist z w := by
  obtain ⟨C, hC, hDerivative⟩ := exists_fragmentTranslationMap_fderiv_bound (ι := A)
  refine ⟨C, hC, fun r hr c h z w => ?_⟩
  let F (p : Spatial) := fragmentTranslationMap r c h p - p
  have hDiff : Differentiable ℝ F :=
    ((contDiff_fragmentTranslationMap r c h).differentiable (by simp)).sub differentiable_id
  have hFD (p : Spatial) : ‖fderiv ℝ F p‖ ≤ C / r * ∑ a, ‖h a‖ := by
    have hF := (((contDiff_fragmentTranslationMap r c h).differentiable (by simp) p).hasFDerivAt).sub
      (hasFDerivAt_id p)
    change HasFDerivAt F _ p at hF
    rw [hF.fderiv]
    exact hDerivative r hr c h p
  have hF (p : Spatial) : F p = fragmentTranslationOffset r c h p := by
    simp only [F, fragmentTranslationMap, fragmentTranslationOffset, add_sub_cancel_left]
  rw [fragmentTranslationPairVelocity, ← hF, ← hF, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hDiff p) (fun p _ => hFD p) (mem_univ w) (mem_univ z)

/-- Uniform inverse-reference-distance majorants for the Coulomb kernel and
its first two derivatives at an arbitrary small displacement. -/
theorem exists_fragmentTranslationInvDistance_affineLine_kernel_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c q h : A → Spatial), (∑ a, ‖q a‖) ≤ r / (2 * C) →
      ∀ z w : Spatial,
      let X := fragmentTranslationPairSeparation r c q z w
      let v := fragmentTranslationPairVelocity r c h z w
      let L := C / r * ∑ a, ‖h a‖
      (z = w ∨ X ≠ 0) ∧
        ‖fragmentTranslationInvDistance r c q z w‖ ≤ 2 * invDistance z w ∧
        ‖radialCoulombForce v X‖ ≤ (4 * L) * invDistance z w ∧
        ‖radialCoulombForceFirst v X‖ ≤ (32 * L ^ 2) * invDistance z w := by
  obtain ⟨C₁, hC₁, hVelocity⟩ := exists_fragmentTranslationPairVelocity_le (A := A)
  obtain ⟨C₂, hC₂, hInv⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := A)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c q h hSmall z w => ?_⟩
  dsimp only
  by_cases he : z = w
  · simp [he, fragmentTranslationInvDistance, invDistance, fragmentTranslationPairSeparation,
      fragmentTranslationPairVelocity, radialCoulombForce, radialCoulombForceFirst]
  have hQ : (∑ a, ‖q a‖) ≤ r / (2 * C₂) :=
    hSmall.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  obtain ⟨T, hT, _, _, _, hLipschitz, _⟩ := hInv r hr c q hQ
  have hAnti : dist z w ≤ 2 * ‖fragmentTranslationPairSeparation r c q z w‖ := by
    rw [fragmentTranslationPairSeparation, ← dist_eq_norm, ← hT]
    simpa only [T.symm_apply_apply, NNReal.coe_ofNat] using hLipschitz.dist_le_mul (T z) (T w)
  have hVel : ‖fragmentTranslationPairVelocity r c h z w‖ ≤ (C / r * ∑ a, ‖h a‖) * dist z w :=
    (hVelocity r hr c h z w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hr.le)
        (Finset.sum_nonneg fun a _ => norm_nonneg (h a))) dist_nonneg)
  have hAway : fragmentTranslationPairSeparation r c q z w ≠ 0 := by
    intro hx
    rw [hx, norm_zero, mul_zero] at hAnti
    exact (not_le_of_gt (dist_pos.mpr he)) hAnti
  refine ⟨Or.inr hAway, ?_⟩
  have hK := norm_affineCoulombKernels_le _ _ (dist_pos.mpr he)
    (by positivity : 0 ≤ C / r * ∑ a, ‖h a‖) hAnti hVel
  simpa only [fragmentTranslationInvDistance, invDistance, fragmentTranslationPairSeparation, ← dist_eq_norm]
    using hK

end Isomerization
