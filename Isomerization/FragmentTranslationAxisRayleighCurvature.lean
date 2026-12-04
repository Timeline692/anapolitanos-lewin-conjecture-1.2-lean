import Isomerization.FragmentTranslationEnergyRayleighDerivatives

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- A Cartesian basis axis of fragment displacements, in physical blocks. -/
def fragmentTranslationCartesianAxis (i : ι × Fin 3) : ι → Spatial :=
  fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ i)

theorem fragmentTranslationCartesianAxis_smul (i : ι × Fin 3) (t : ℝ) :
    t • fragmentTranslationCartesianAxis i =
      fragmentBlockDisplacement (t • EuclideanSpace.basisFun (ι × Fin 3) ℝ i) := by
  funext a
  ext k
  rfl

/-- Only the selected Cartesian axis mixes in the auxiliary state. -/
def fragmentTranslationAxisRayleighMix (selected i : ι × Fin 3) (β D r : ℝ) (κ : ℕ) : ℝ := by
  classical
  exact if i = selected then -(β / (D + 1)) / r ^ κ else 0

/-- The physical mass normalization of the two-state affine trial. -/
def fragmentTranslationAxisRayleighTrial {n : ℕ} (u v : sobolevGraphClosure n) (mix t : ℝ) : sobolevGraphClosure n :=
  ((Real.sqrt (1 + (mix * t) ^ 2 * closedMass v))⁻¹ : ℝ) • (u + ((mix * t : ℝ) : ℂ) • v)

/-- The actual energy expectation of the normalized trial on one axis. -/
def closedFragmentTranslationAxisRayleigh (m : Molecule) (Y : Configuration m) (r : ℝ)
    (c : ι → Spatial) (u v : sobolevGraphClosure m.electrons) (i : ι × Fin 3) (mix t : ℝ) : ℝ :=
  closedFragmentTranslationEnergyExpectation m Y r c (t • fragmentTranslationCartesianAxis i)
    (fragmentTranslationAxisRayleighTrial u v mix t)

set_option maxHeartbeats 2400000 in
/-- A lower bound on the actual mixed slope on one axis forces the sum of
the actual normalized axial trial curvatures to be negative. The exponent
may be any natural number at most four. -/
theorem sum_iteratedDeriv_two_closedFragmentTranslationAxisRayleigh_le_neg
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 1 ≤ r) (c : ι → Spatial)
    (u v : sobolevGraphClosure m.electrons) (hu : closedMass u = 1)
    (hOrth : (closedMassPair m.electrons u v).re = 0) (selected : ι × Fin 3)
    {κ : ℕ} (hκ : κ ≤ 4) {β D : ℝ} (hβ : 0 < β) (hD : 0 ≤ D)
    (hSlope : β / r ^ κ ≤ deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
      (t • fragmentTranslationCartesianAxis selected) u v) 0)
    (hDefect : closedFragmentTranslationEnergyExpectation m Y r c 0 v -
      closedMass v * closedFragmentTranslationEnergyExpectation m Y r c 0 u ≤ D)
    (hTrace : (∑ i : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ =>
      closedFragmentTranslationEnergyExpectation m Y r c (t • fragmentTranslationCartesianAxis i) u) 0) ≤
        (β / (D + 1)) * β / r ^ (2 * κ)) :
    (∑ i : ι × Fin 3, iteratedDeriv 2 (closedFragmentTranslationAxisRayleigh m Y r c u v i
      (fragmentTranslationAxisRayleighMix selected i β D r κ)) 0) ≤ -((β / (D + 1)) * β / r ^ 8) := by
  classical
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let α := β / (D + 1)
  let s := (r ^ κ)⁻¹
  let base (i : ι × Fin 3) (t : ℝ) := closedFragmentTranslationEnergyExpectation m Y r c
    (t • fragmentTranslationCartesianAxis i) u
  let cross (i : ι × Fin 3) := deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
    (t • fragmentTranslationCartesianAxis i) u v) 0
  let defect := closedFragmentTranslationEnergyExpectation m Y r c 0 v -
    closedMass v * closedFragmentTranslationEnergyExpectation m Y r c 0 u
  let F (i : ι × Fin 3) := closedFragmentTranslationAxisRayleigh m Y r c u v i
    (fragmentTranslationAxisRayleighMix selected i β D r κ)
  let correction := 4 * (-(α * s)) * cross selected + 2 * (-(α * s)) ^ 2 * defect
  obtain ⟨C, hC, hVariation⟩ :=
    exists_closedFragmentTranslationEnergyExpectation_normalized_rayleigh_derivatives (ι := ι) m
  have hy : (∑ i, ‖(0 : ι → Spatial) i‖) < r / (2 * C) := by
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  have hAxis (i : ι × Fin 3) : iteratedDeriv 2 (F i) 0 =
      iteratedDeriv 2 (base i) 0 + (if i = selected then correction else 0) := by
    let mix := fragmentTranslationAxisRayleighMix selected i β D r κ
    have hD := (hVariation r hr₀ c 0 (fragmentTranslationCartesianAxis i) Y hy u v hu hOrth mix).2
    have hEq : iteratedDeriv 2 (F i) 0 = iteratedDeriv 2 (base i) 0 +
        4 * mix * cross i + 2 * mix ^ 2 * defect := by
      simpa only [F, base, cross, defect, closedFragmentTranslationAxisRayleigh,
        fragmentTranslationAxisRayleighTrial, zero_add, zero_smul] using hD
    rw [hEq]
    by_cases hi : i = selected
    · subst i
      simp only [if_true, mix, fragmentTranslationAxisRayleighMix, correction, α, s, div_eq_mul_inv, neg_mul]
      ring
    · simp only [if_neg hi, mix, fragmentTranslationAxisRayleighMix, mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  have hSum : (∑ i, iteratedDeriv 2 (F i) 0) = (∑ i, iteratedDeriv 2 (base i) 0) + correction := by
    rw [show (∑ i, iteratedDeriv 2 (F i) 0) =
      ∑ i, (iteratedDeriv 2 (base i) 0 + (if i = selected then correction else 0)) from
      Finset.sum_congr rfl fun i _ => hAxis i, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single selected]
    · simp only [if_true]
    · intro i _ hi
      simp only [if_neg hi]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hα : 0 < α := by dsimp only [α]; positivity
  have hαD : α * D ≤ β := by
    calc
      _ ≤ α * (D + 1) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = _ := div_mul_cancel₀ β (by positivity)
  have hSsq : s ^ 2 = (r ^ (2 * κ))⁻¹ := by
    dsimp only [s]
    rw [inv_pow, ← pow_mul, Nat.mul_comm κ 2]
  have hTrace' : (∑ i, iteratedDeriv 2 (base i) 0) ≤ α * β * s ^ 2 := by
    rw [hSsq]
    exact hTrace.trans_eq (div_eq_mul_inv _ _)
  have hslope : β * s ≤ cross selected := by
    simpa only [cross, s, div_eq_mul_inv] using hSlope
  have hForce := mul_le_mul_of_nonneg_left hslope (show 0 ≤ 4 * α * s from by positivity)
  have hCost := mul_le_mul_of_nonneg_left hDefect (show 0 ≤ 2 * (α * s) ^ 2 from by positivity)
  have hPenalty := mul_le_mul_of_nonneg_left hαD (show 0 ≤ 2 * α * s ^ 2 from by positivity)
  have hNeg : (∑ i, iteratedDeriv 2 (F i) 0) ≤ -(α * β * s ^ 2) := by
    rw [hSum]
    dsimp only [correction]
    change defect ≤ D at hDefect
    change 2 * (α * s) ^ 2 * defect ≤ 2 * (α * s) ^ 2 * D at hCost
    nlinarith only [hTrace', hForce, hCost, hPenalty]
  have hPow : r ^ (2 * κ) ≤ r ^ 8 := pow_le_pow_right₀ hr (Nat.mul_le_mul_left 2 hκ)
  have hInv : (r ^ 8)⁻¹ ≤ s ^ 2 := by
    rw [hSsq]
    exact inv_anti₀ (by positivity) hPow
  change (∑ i, iteratedDeriv 2 (F i) 0) ≤ -(α * β / r ^ 8)
  rw [div_eq_mul_inv]
  exact hNeg.trans (neg_le_neg (mul_le_mul_of_nonneg_left hInv (mul_nonneg hα.le hβ.le)))

end Isomerization
