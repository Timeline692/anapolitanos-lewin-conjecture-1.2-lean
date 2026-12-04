import Isomerization.FragmentTranslationChangeOfVariables
import Isomerization.GroundFragmentTranslationExit
import Isomerization.RadialCoulombForceDifferences
import Isomerization.CoulombIntegrability

open Filter Function MeasureTheory Set Metric
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A] {m : Molecule}

/-- Transport the nuclei by the same coordinate map used for the electrons. -/
def fragmentTranslationImageConfiguration (r : ℝ) (c y : A → Spatial) (Y : Configuration m)
    (hF : Injective (fragmentTranslationMap r c y)) : Configuration m :=
  ⟨fun j => fragmentTranslationMap r c y (Y.val j), hF.comp Y.property⟩

/-- Under the fragment-core and geometric separation assumptions the image
configuration is the actual rigid fragment-translation configuration. -/
theorem fragmentTranslationImageConfiguration_eq_layout (r : ℝ) (hr : 0 < r)
    (c : A → Spatial) (hCenters : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (Y : Configuration m) (ν : Fin m.nuclei → A)
    (hCore : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8)
    (v : FragmentDisplacements A) {R : ℝ}
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    (hv : v ∈ ball (0 : FragmentDisplacements A) R)
    (hF : Injective (fragmentTranslationMap r c (fun a => fragmentBlockDisplacement v a))) :
    fragmentTranslationImageConfiguration r c (fun a => fragmentBlockDisplacement v a) Y hF =
      fragmentTranslatedConfiguration Y ν hSep v := by
  apply Subtype.ext
  funext j
  rw [fragmentTranslatedConfiguration_apply Y ν hSep hv j]
  exact fragmentTranslationMap_eq_on_core r hr c _ hCenters (ν j) _ (hCore j)

/-- One Coulomb pair term after the exact change of coordinates. -/
def fragmentTranslationInvDistance (r : ℝ) (c y : A → Spatial) (z w : Spatial) : ℝ :=
  invDistance (fragmentTranslationMap r c y z) (fragmentTranslationMap r c y w)

/-- Signed pair expansion of the physical potential in the reference
coordinates. The same transport is used on both ends of every pair. -/
def fragmentTranslationCoulombPotential (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y : A → Spatial) (x : Positions m.electrons) : ℝ :=
  (∑ i : Fin m.nuclei, ∑ j : Fin m.nuclei,
    if i < j then (m.charge i : ℝ) * (m.charge j : ℝ) *
      fragmentTranslationInvDistance r c y (Y.val i) (Y.val j) else 0) +
  (∑ i : Fin m.electrons, ∑ j : Fin m.electrons,
    if i < j then fragmentTranslationInvDistance r c y (x i) (x j) else 0) -
  ∑ i : Fin m.electrons, ∑ j : Fin m.nuclei,
    (m.charge j : ℝ) * fragmentTranslationInvDistance r c y (x i) (Y.val j)

/-- The expanded potential evaluates the original Coulomb potential, on
the transported nuclear configuration and at the transported electrons. -/
theorem potential_fragmentTranslationImageConfiguration (Y : Configuration m)
    (r : ℝ) (c y : A → Spatial) (hF : Injective (fragmentTranslationMap r c y))
    (x : Positions m.electrons) :
    potential m (fragmentTranslationImageConfiguration r c y Y hF) (fragmentTranslationPositions r c y x) =
      fragmentTranslationCoulombPotential m Y r c y x := by
  simp only [potential, repulsionSum, fragmentTranslationImageConfiguration, fragmentTranslationPositions,
    fragmentTranslationCoulombPotential, fragmentTranslationInvDistance, one_mul]

private theorem fragmentTranslationAmbientPullback_norm_sq_ae {n : ℕ}
    (r : ℝ) (c y : A → Spatial) (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    (ψ : FermionAmbientL2 n) (s : Spins n) :
    (fun x => ‖fragmentTranslationAmbientPullback r c y hF hJ ψ s x‖ ^ 2) =ᵐ[volume]
      fun x => fragmentTranslationJacobian r c y x *
        ‖ψ s (fragmentTranslationPositions r c y x)‖ ^ 2 := by
  filter_upwards [fragmentTranslationAmbientPullback_ae r c y hF hJ ψ s] with x hx
  rw [hx, fragmentTranslationSpinorPullback, norm_smul, mul_pow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (fragmentTranslationJacobian_pos r c y hJ x).le]

/-- Exact Jacobian change of variables for a multiplication expectation. -/
theorem integral_weight_fragmentTranslationAmbientPullback {n : ℕ}
    (r : ℝ) (c y : A → Spatial) (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    (K : Positions n → ℝ) (ψ : FermionAmbientL2 n) (s : Spins n) :
    (∫ z, K z * ‖ψ s z‖ ^ 2) = ∫ x, K (fragmentTranslationPositions r c y x) *
      ‖fragmentTranslationAmbientPullback r c y hF hJ ψ s x‖ ^ 2 := by
  rw [integral_fragmentTranslationPositions r c y hF hJ (fun z => K z * ‖ψ s z‖ ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [fragmentTranslationAmbientPullback_norm_sq_ae r c y hF hJ ψ s] with x hx
  rw [hx, smul_eq_mul]
  ring

/-- Absolute integrability is preserved for the actual weighted integrands,
including a sign-changing potential. -/
theorem integrable_weight_fragmentTranslationAmbientPullback_iff {n : ℕ}
    (r : ℝ) (c y : A → Spatial) (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    (K : Positions n → ℝ) (ψ : FermionAmbientL2 n) (s : Spins n) :
    Integrable (fun z => K z * ‖ψ s z‖ ^ 2) ↔
      Integrable (fun x => K (fragmentTranslationPositions r c y x) *
        ‖fragmentTranslationAmbientPullback r c y hF hJ ψ s x‖ ^ 2) := by
  rw [integrable_fragmentTranslationPositions_iff r c y hF hJ (fun z => K z * ‖ψ s z‖ ^ 2)]
  apply integrable_congr
  filter_upwards [fragmentTranslationAmbientPullback_norm_sq_ae r c y hF hJ ψ s] with x hx
  rw [hx, smul_eq_mul]
  ring

/-- Exact spin-summed Coulomb expectation on the physical transported
configuration. -/
theorem sum_integral_fragmentTranslationCoulombPotential (Y : Configuration m)
    (r : ℝ) (c y : A → Spatial) (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    (ψ : FermionAmbientL2 m.electrons) :
    (∑ s : Spins m.electrons, ∫ z,
      potential m (fragmentTranslationImageConfiguration r c y Y hF.injective) z * ‖ψ s z‖ ^ 2) =
    ∑ s : Spins m.electrons, ∫ x, fragmentTranslationCoulombPotential m Y r c y x *
      ‖fragmentTranslationAmbientPullback r c y hF hJ ψ s x‖ ^ 2 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_weight_fragmentTranslationAmbientPullback r c y hF hJ]
  simp only [potential_fragmentTranslationImageConfiguration]

/-- Exact Coulomb expectation on the same fragment-translated configuration
as used for the physical ground-energy path. -/
theorem sum_integral_layoutCoulombPotential (r : ℝ) (hr : 0 < r)
    (c : A → Spatial) (hCenters : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (Y : Configuration m) (ν : Fin m.nuclei → A)
    (hCore : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8)
    (v : FragmentDisplacements A) {R : ℝ}
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    (hv : v ∈ ball (0 : FragmentDisplacements A) R)
    (hF : Bijective (fragmentTranslationMap r c (fun a => fragmentBlockDisplacement v a)))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c (fun a => fragmentBlockDisplacement v a)) z).det)
    (ψ : FermionAmbientL2 m.electrons) :
    let y := fun a => fragmentBlockDisplacement v a
    (∑ s : Spins m.electrons, ∫ z, potential m (fragmentTranslatedConfiguration Y ν hSep v) z * ‖ψ s z‖ ^ 2) =
    ∑ s : Spins m.electrons, ∫ x, fragmentTranslationCoulombPotential m Y r c y x *
      ‖fragmentTranslationAmbientPullback r c y hF hJ ψ s x‖ ^ 2 := by
  dsimp only
  rw [← fragmentTranslationImageConfiguration_eq_layout r hr c hCenters Y ν hCore v hSep hv hF.injective]
  exact sum_integral_fragmentTranslationCoulombPotential Y r c _ hF hJ ψ

/-- A lower metric bound on the transport gives an ordinary reference
Coulomb kernel as a majorant, including on the diagonal. -/
theorem fragmentTranslationInvDistance_le_reference (r : ℝ) (c y : A → Spatial)
    (hAnti : ∀ z w, dist z w ≤ 2 * dist (fragmentTranslationMap r c y z) (fragmentTranslationMap r c y w))
    (z w : Spatial) :
    fragmentTranslationInvDistance r c y z w ≤ 2 * invDistance z w := by
  by_cases hEq : z = w
  · simp [hEq, fragmentTranslationInvDistance, invDistance]
  have h₀ : 0 < dist z w := dist_pos.mpr hEq
  have h₁ : 0 < dist (fragmentTranslationMap r c y z) (fragmentTranslationMap r c y w) := by
    linarith only [h₀, hAnti z w]
  have h : 1 / dist (fragmentTranslationMap r c y z) (fragmentTranslationMap r c y w) ≤ 2 / dist z w :=
    (div_le_div_iff₀ h₁ h₀).2 (by simpa only [one_mul] using hAnti z w)
  simpa only [div_eq_mul_inv, one_mul, fragmentTranslationInvDistance, invDistance] using h

private theorem integrable_fragmentTranslationInvDistance_mul_of_reference {n : ℕ}
    (r : ℝ) (c y : A → Spatial)
    (hAnti : ∀ z w, dist z w ≤ 2 * dist (fragmentTranslationMap r c y z) (fragmentTranslationMap r c y w))
    {p q : Positions n → Spatial} (hp : Measurable p) (hq : Measurable q)
    {g : Positions n → ℝ} (hg : Measurable g)
    (hRef : Integrable (fun x => invDistance (p x) (q x) * ‖g x‖)) :
    Integrable (fun x => fragmentTranslationInvDistance r c y (p x) (q x) * g x) := by
  have hCont := (contDiff_fragmentTranslationMap r c y).continuous.measurable
  have hMeas : Measurable (fun x => fragmentTranslationInvDistance r c y (p x) (q x)) :=
    ((hCont.comp hp).dist (hCont.comp hq)).inv
  apply (hRef.const_mul 2).mono' (hMeas.mul hg).aestronglyMeasurable
  filter_upwards with x
  change ‖fragmentTranslationInvDistance r c y (p x) (q x) * g x‖ ≤
    2 * (invDistance (p x) (q x) * ‖g x‖)
  have hNonneg : 0 ≤ fragmentTranslationInvDistance r c y (p x) (q x) := inv_nonneg.mpr dist_nonneg
  rw [norm_mul, Real.norm_of_nonneg hNonneg, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fragmentTranslationInvDistance_le_reference r c y hAnti _ _) (norm_nonneg _)

/-- The transformed repulsion and attraction are genuinely integrable
against every continuous compactly supported electronic weight. -/
theorem integrable_fragmentTranslationCoulombPotential_weight
    (Y : Configuration m) (r : ℝ) (c y : A → Spatial)
    (hAnti : ∀ z w, dist z w ≤ 2 * dist (fragmentTranslationMap r c y z) (fragmentTranslationMap r c y w))
    {g : Positions m.electrons → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => fragmentTranslationCoulombPotential m Y r c y x * g x) := by
  simp only [fragmentTranslationCoulombPotential, sub_mul, add_mul]
  apply Integrable.sub
  · apply Integrable.add ((hg.integrable_of_hasCompactSupport hc).const_mul _)
    simp only [Finset.sum_mul]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact integrable_fragmentTranslationInvDistance_mul_of_reference r c y hAnti
        (measurable_pi_apply i) (measurable_pi_apply j) hg.measurable
        (integrable_weighted_electron_electron i j hg.norm hc.norm)
    · simp [hij]
  · simp only [Finset.sum_mul, mul_assoc]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    exact (integrable_fragmentTranslationInvDistance_mul_of_reference r c y hAnti
      (measurable_pi_apply i) measurable_const hg.measurable
      (integrable_weighted_electron_nucleus i (Y.val j) hg.norm hc.norm)).const_mul _

/-- The change in one spatial coordinate before scaling the displacement parameter. -/
def fragmentTranslationOffset (r : ℝ) (c y : A → Spatial) (z : Spatial) : Spatial :=
  ∑ a, fragmentTranslationCutoff r (c a) z • y a

private theorem fragmentTranslationMap_parameterLine (r : ℝ) (c y : A → Spatial)
    (z : Spatial) (t : ℝ) :
    fragmentTranslationMap r c (fun a => t • y a) z = z + t • fragmentTranslationOffset r c y z := by
  unfold fragmentTranslationMap fragmentTranslationOffset
  rw [Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => smul_comm (fragmentTranslationCutoff r (c a) z) t (y a)

/-- Each actual transported Coulomb pair has the directional inverse-distance
derivative along a displacement parameter line. -/
theorem hasDerivAt_fragmentTranslationInvDistance_parameter (r : ℝ) (c y : A → Spatial)
    (z w : Spatial) {t : ℝ}
    (h : fragmentTranslationMap r c (fun a => t • y a) z ≠ fragmentTranslationMap r c (fun a => t • y a) w) :
    HasDerivAt (fun s => fragmentTranslationInvDistance r c (fun a => s • y a) z w)
      (radialCoulombForce (fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w)
        (fragmentTranslationMap r c (fun a => t • y a) z -
          fragmentTranslationMap r c (fun a => t • y a) w)) t := by
  let v := fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w
  have hDiff (s : ℝ) : fragmentTranslationMap r c (fun a => s • y a) z -
      fragmentTranslationMap r c (fun a => s • y a) w = (z - w) + s • v := by
    rw [fragmentTranslationMap_parameterLine, fragmentTranslationMap_parameterLine]
    dsimp only [v]
    rw [smul_sub]
    abel
  have hNe : (z - w) + t • v ≠ 0 := by rw [← hDiff]; exact sub_ne_zero.mpr h
  simpa only [fragmentTranslationInvDistance, invDistance, dist_eq_norm, hDiff, v] using
    hasDerivAt_inverseNorm_radialLine v (z - w) hNe

/-- The second derivative of the actual transported pair is the directional
second derivative of its inverse distance. -/
theorem iteratedDeriv_two_fragmentTranslationInvDistance_parameter (r : ℝ) (c y : A → Spatial)
    (z w : Spatial) {t : ℝ}
    (h : fragmentTranslationMap r c (fun a => t • y a) z ≠ fragmentTranslationMap r c (fun a => t • y a) w) :
    iteratedDeriv 2 (fun s => fragmentTranslationInvDistance r c (fun a => s • y a) z w) t =
      radialCoulombForceFirst (fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w)
        (fragmentTranslationMap r c (fun a => t • y a) z -
          fragmentTranslationMap r c (fun a => t • y a) w) := by
  let v := fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w
  have hDiff (s : ℝ) : fragmentTranslationMap r c (fun a => s • y a) z -
      fragmentTranslationMap r c (fun a => s • y a) w = (z - w) + s • v := by
    rw [fragmentTranslationMap_parameterLine, fragmentTranslationMap_parameterLine]
    dsimp only [v]
    rw [smul_sub]
    abel
  have hEq : (fun s : ℝ => fragmentTranslationInvDistance r c (fun a => s • y a) z w) =
      fun s : ℝ => ‖(z - w) + s • v‖⁻¹ := by
    funext s
    rw [fragmentTranslationInvDistance, invDistance, dist_eq_norm, hDiff]
  have hNe : (z - w) + t • v ≠ 0 := by rw [← hDiff]; exact sub_ne_zero.mpr h
  rw [hEq, hDiff]
  exact (iteratedDeriv_inverseNorm_radialLine v (z - w) hNe).1

/-- If the relative motion is Lipschitz with constant `L` and the inverse
transport has constant two, a reference Coulomb kernel dominates the
absolute parameter derivative with coefficient `4L`. -/
theorem abs_deriv_fragmentTranslationInvDistance_parameter_le (r : ℝ) (c y : A → Spatial)
    (z w : Spatial) (hzw : z ≠ w) {L t : ℝ} (hL : 0 ≤ L)
    (hSpeed : ‖fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w‖ ≤ L * dist z w)
    (hAnti : dist z w ≤ 2 * dist (fragmentTranslationMap r c (fun a => t • y a) z)
      (fragmentTranslationMap r c (fun a => t • y a) w)) :
    |deriv (fun s => fragmentTranslationInvDistance r c (fun a => s • y a) z w) t| ≤
      4 * L * invDistance z w := by
  let v := fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w
  let x := fragmentTranslationMap r c (fun a => t • y a) z -
    fragmentTranslationMap r c (fun a => t • y a) w
  let d := dist z w
  let R := ‖x‖
  have hd : 0 < d := dist_pos.mpr hzw
  have hMetric : d ≤ 2 * R := by
    dsimp only [d, R, x]
    rwa [← dist_eq_norm]
  have hR : 0 < R := by linarith only [hd, hMetric]
  have hNe : fragmentTranslationMap r c (fun a => t • y a) z ≠
      fragmentTranslationMap r c (fun a => t • y a) w :=
    sub_ne_zero.mp (norm_pos_iff.mp hR)
  rw [(hasDerivAt_fragmentTranslationInvDistance_parameter r c y z w hNe).deriv]
  change |radialCoulombForce v x| ≤ 4 * L * d⁻¹
  have hAbs : |radialCoulombForce v x| = |⟪v, x⟫_ℝ| / R ^ 3 := by
    simp only [radialCoulombForce, abs_mul, abs_neg, zpow_neg,
      abs_of_nonneg (inv_nonneg.mpr (zpow_nonneg (norm_nonneg x) (3 : ℤ))), div_eq_mul_inv, R]
    rfl
  rw [hAbs]
  calc
    _ ≤ ‖v‖ * R / R ^ 3 := div_le_div_of_nonneg_right (abs_real_inner_le_norm v x) (by positivity)
    _ = ‖v‖ / R ^ 2 := by field_simp [hR.ne']
    _ ≤ L * d / R ^ 2 := div_le_div_of_nonneg_right hSpeed (sq_nonneg _)
    _ ≤ (4 * L) / d := by
      apply (div_le_div_iff₀ (pow_pos hR 2) hd).2
      have hSq := pow_le_pow_left₀ hd.le hMetric 2
      calc
        _ = L * d ^ 2 := by ring
        _ ≤ L * (2 * R) ^ 2 := mul_le_mul_of_nonneg_left hSq hL
        _ = _ := by ring
    _ = _ := div_eq_mul_inv _ _

private theorem abs_radialCoulombForceFirst_le (v : Spatial) {x : Spatial} (hx : x ≠ 0) :
    |radialCoulombForceFirst v x| ≤ 4 * ‖v‖ ^ 2 / ‖x‖ ^ 3 := by
  let R := ‖x‖
  have hR : 0 < R := norm_pos_iff.mpr hx
  have hInner := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
  rw [sq_abs, mul_pow] at hInner
  have hExpr : radialCoulombForceFirst v x =
      3 * ⟪v, x⟫_ℝ ^ 2 / R ^ 5 - ‖v‖ ^ 2 / R ^ 3 := by
    simp only [radialCoulombForceFirst, zpow_neg, div_eq_mul_inv, R]
    rfl
  rw [hExpr]
  have hA : 0 ≤ 3 * ⟪v, x⟫_ℝ ^ 2 / R ^ 5 := by positivity
  have hB : 0 ≤ ‖v‖ ^ 2 / R ^ 3 := by positivity
  calc
    _ ≤ |3 * ⟪v, x⟫_ℝ ^ 2 / R ^ 5| + |‖v‖ ^ 2 / R ^ 3| := abs_sub _ _
    _ ≤ 3 * (‖v‖ ^ 2 * R ^ 2) / R ^ 5 + ‖v‖ ^ 2 / R ^ 3 := by
      rw [abs_of_nonneg hA, abs_of_nonneg hB]
      exact add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInner (by norm_num)) (by positivity)) _
    _ = _ := by field_simp [hR.ne']; ring

/-- A reference Coulomb kernel also dominates the second parameter
derivative. Both powers gained from differentiation are supplied by the
relative speed of the two particles. -/
theorem abs_iteratedDeriv_two_fragmentTranslationInvDistance_parameter_le (r : ℝ) (c y : A → Spatial)
    (z w : Spatial) (hzw : z ≠ w) {L t : ℝ}
    (hSpeed : ‖fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w‖ ≤ L * dist z w)
    (hAnti : dist z w ≤ 2 * dist (fragmentTranslationMap r c (fun a => t • y a) z)
      (fragmentTranslationMap r c (fun a => t • y a) w)) :
    |iteratedDeriv 2 (fun s => fragmentTranslationInvDistance r c (fun a => s • y a) z w) t| ≤
      32 * L ^ 2 * invDistance z w := by
  let v := fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w
  let x := fragmentTranslationMap r c (fun a => t • y a) z -
    fragmentTranslationMap r c (fun a => t • y a) w
  let d := dist z w
  let R := ‖x‖
  have hd : 0 < d := dist_pos.mpr hzw
  have hMetric : d ≤ 2 * R := by
    dsimp only [d, R, x]
    rwa [← dist_eq_norm]
  have hR : 0 < R := by linarith only [hd, hMetric]
  have hNe : fragmentTranslationMap r c (fun a => t • y a) z ≠
      fragmentTranslationMap r c (fun a => t • y a) w :=
    sub_ne_zero.mp (norm_pos_iff.mp hR)
  rw [iteratedDeriv_two_fragmentTranslationInvDistance_parameter r c y z w hNe]
  change |radialCoulombForceFirst v x| ≤ 32 * L ^ 2 * d⁻¹
  have hSpeedSq := pow_le_pow_left₀ (norm_nonneg v) hSpeed 2
  rw [mul_pow] at hSpeedSq
  calc
    _ ≤ 4 * ‖v‖ ^ 2 / R ^ 3 := abs_radialCoulombForceFirst_le v (norm_pos_iff.mp hR)
    _ ≤ 4 * (L ^ 2 * d ^ 2) / R ^ 3 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSpeedSq (by norm_num)) (by positivity)
    _ ≤ (32 * L ^ 2) / d := by
      apply (div_le_div_iff₀ (pow_pos hR 3) hd).2
      have hCube := pow_le_pow_left₀ hd.le hMetric 3
      calc
        _ = (4 * L ^ 2) * d ^ 3 := by ring
        _ ≤ (4 * L ^ 2) * (2 * R) ^ 3 := mul_le_mul_of_nonneg_left hCube (by positivity)
        _ = _ := by ring
    _ = _ := div_eq_mul_inv _ _

private theorem exists_fragmentTranslationOffset_relative_speed :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial) (z w : Spatial),
      ‖fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w‖ ≤
        (C / r * ∑ a, ‖y a‖) * dist z w := by
  obtain ⟨C, hC, hDerivative⟩ := exists_fragmentTranslationMap_fderiv_bound (ι := A)
  refine ⟨C, hC, fun r hr c y z w => ?_⟩
  have hOffset : fragmentTranslationOffset r c y = fun x => fragmentTranslationMap r c y x - x := by
    funext x
    simp only [fragmentTranslationOffset, fragmentTranslationMap, add_sub_cancel_left]
  have hDifferentiable : Differentiable ℝ (fragmentTranslationOffset r c y) := by
    rw [hOffset]
    exact ((contDiff_fragmentTranslationMap r c y).differentiable (by simp)).sub differentiable_id
  have h (x : Spatial) :
      ‖fderiv ℝ (fragmentTranslationOffset r c y) x‖ ≤ C / r * ∑ a, ‖y a‖ := by
    have hD : HasFDerivAt (fragmentTranslationOffset r c y)
        (fderiv ℝ (fragmentTranslationMap r c y) x - ContinuousLinearMap.id ℝ Spatial) x := by
      rw [hOffset]
      exact (((contDiff_fragmentTranslationMap r c y).differentiable (by simp) x).hasFDerivAt).sub
        (hasFDerivAt_id x)
    rw [hD.fderiv]
    exact hDerivative r hr c y x
  rw [dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hDifferentiable x) (fun x _ => h x) (mem_univ w) (mem_univ z)

private theorem exists_fragmentTranslationPair_parameter_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) → ∀ t : ℝ, ‖t‖ ≤ 1 →
      ∀ z w : Spatial,
      ‖fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w‖ ≤
        (C / r * ∑ a, ‖y a‖) * dist z w ∧
      dist z w ≤ 2 * dist (fragmentTranslationMap r c (fun a => t • y a) z)
        (fragmentTranslationMap r c (fun a => t • y a) w) := by
  obtain ⟨C₁, hC₁, hSpeed⟩ := exists_fragmentTranslationOffset_relative_speed (A := A)
  obtain ⟨C₂, hC₂, hInv⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := A)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y hy t ht z w => ?_⟩
  have hD : (∑ a, ‖t • y a‖) ≤ r / (2 * C₂) := by
    simp only [norm_smul, ← Finset.mul_sum]
    calc
      _ ≤ ∑ a, ‖y a‖ := mul_le_of_le_one_left (Finset.sum_nonneg fun a _ => norm_nonneg (y a)) ht
      _ ≤ r / (2 * C) := hy
      _ ≤ _ := div_le_div_of_nonneg_left hr.le (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  obtain ⟨H, hH, _, _, _, hInvLipschitz, _⟩ := hInv r hr c _ hD
  have hAnti : dist z w ≤ 2 * dist (fragmentTranslationMap r c (fun a => t • y a) z)
      (fragmentTranslationMap r c (fun a => t • y a) w) := by
    rw [← hH]
    simpa only [H.symm_apply_apply, NNReal.coe_ofNat] using hInvLipschitz.dist_le_mul (H z) (H w)
  refine ⟨?_, hAnti⟩
  exact (hSpeed r hr c y z w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hr.le)
      (Finset.sum_nonneg fun a _ => norm_nonneg (y a))) dist_nonneg)

/-- Uniform reference-kernel domination of the actual parameter derivative
over the allowed displacement interval. -/
theorem exists_fragmentTranslationInvDistance_parameter_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) → ∀ t : ℝ, ‖t‖ ≤ 1 →
      ∀ z w : Spatial, z ≠ w →
      |deriv (fun s => fragmentTranslationInvDistance r c (fun a => s • y a) z w) t| ≤
        4 * (C / r * ∑ a, ‖y a‖) * invDistance z w := by
  obtain ⟨C, hC, hPair⟩ := exists_fragmentTranslationPair_parameter_bounds (A := A)
  refine ⟨C, hC, fun r hr c y hy t ht z w hzw => ?_⟩
  obtain ⟨hSpeed, hAnti⟩ := hPair r hr c y hy t ht z w
  exact abs_deriv_fragmentTranslationInvDistance_parameter_le r c y z w hzw (by positivity) hSpeed hAnti

/-- Uniform Hardy-compatible domination of the second derivative:
the parameter coefficients multiply a single inverse reference distance. -/
theorem exists_fragmentTranslationInvDistance_parameter_second_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) → ∀ t : ℝ, ‖t‖ ≤ 1 →
      ∀ z w : Spatial, z ≠ w →
      |iteratedDeriv 2 (fun s => fragmentTranslationInvDistance r c (fun a => s • y a) z w) t| ≤
        32 * (C / r * ∑ a, ‖y a‖) ^ 2 * invDistance z w := by
  obtain ⟨C, hC, hPair⟩ := exists_fragmentTranslationPair_parameter_bounds (A := A)
  refine ⟨C, hC, fun r hr c y hy t ht z w hzw => ?_⟩
  obtain ⟨hSpeed, hAnti⟩ := hPair r hr c y hy t ht z w
  exact abs_iteratedDeriv_two_fragmentTranslationInvDistance_parameter_le r c y z w hzw hSpeed hAnti

end Isomerization
