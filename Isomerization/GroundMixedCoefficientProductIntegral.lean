import Isomerization.GroundMixedQuinticRightSource
import Isomerization.GroundMixedQuinticNonvanishing

open MeasureTheory MvPolynomial
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

private theorem continuous_coulombMultipoleCoeff_displacement (e : Spatial) (k : Fin 6) :
    Continuous (fun x => coulombMultipoleCoeff e x k) := by
  have hA : Continuous (fun x : Spatial => ⟪e, x⟫_ℝ) := (innerSL ℝ e).continuous
  fin_cases k <;> simp [coulombMultipoleCoeff, coulombHomogeneousCoeff] <;> fun_prop

private theorem coulombMultipoleCoeff_smul_displacement (e x : Spatial) (k : Fin 6) (c : ℝ) (hc : 0 ≤ c) :
    coulombMultipoleCoeff e (c • x) k = c ^ k.val * coulombMultipoleCoeff e x k := by
  rw [coulombMultipoleCoeff, coulombMultipoleCoeff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc]
  fin_cases k <;> simp [coulombHomogeneousCoeff] <;> ring

open private integrable_fragmentCoefficientDensity_fifth continuous_bodyFrameChargePosition
  norm_bodyFrameChargePosition_le from Isomerization.GroundMixedOctupoleQuadrupoleMoments in
set_option maxHeartbeats 6000000 in
/-- Every spin component of a pure ground-product matrix expectation
integrates any of the six physical Coulomb coefficients. The fifth position
moments dominate the polynomial growth at every retained degree. -/
theorem integrable_bodyFrameMultipole_product_of_ground
    {n : ℕ} {i j : Type*} [Fintype i] [Fintype j]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (S : Finset (Fin n))
    (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer _ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer _ Z₂ _ (v j))
    (z : i → ℂ) (w : j → ℂ) (e : Spatial) (k : Fin 6) (s : Spins n) :
    let U (ij : i × j) := u ij.1
    let V (ij : i × j) := v ij.2
    let zw (ij : i × j) := z ij.1 * w ij.2
    let K := bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun d => coulombMultipoleCoeff e d k)
    Integrable (fun p => (K p : ℂ) *
      conj (bodyFrameProductSumValue S U V zw s p) * bodyFrameProductSumValue S U V zw s p) := by
  intro U V zw K
  let X := Positions S.card × Positions (n - S.card)
  let A (x : Positions S.card) := ∑ l, z l * (u l).val ((electronicClusterSpinSplit S s).1, none) x
  let B (x : Positions (n - S.card)) := ∑ l, w l * (v l).val ((electronicClusterSpinSplit S s).2, none) x
  let ψ := bodyFrameProductSumValue S U V zw s
  have hψ (p : X) : ψ p = A p.1 * B p.2 := by
    simp only [ψ, bodyFrameProductSumValue, Fintype.sum_prod_type, U, V, zw, A, B]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hA (p : Positions S.card) : ‖A p‖ ^ 2 ≤ fragmentCoefficientDensity u z p :=
    Finset.single_le_sum (f := fun t : Spins S.card => ‖∑ l, z l * (u l).val (t, none) p‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (electronicClusterSpinSplit S s).1)
  have hB (p : Positions (n - S.card)) : ‖B p‖ ^ 2 ≤ fragmentCoefficientDensity v w p :=
    Finset.single_le_sum (f := fun t : Spins (n - S.card) => ‖∑ l, w l * (v l).val (t, none) p‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (electronicClusterSpinSplit S s).2)
  have hMA : Measurable A := Finset.measurable_sum _ fun l _ =>
    measurable_const.mul (Lp.stronglyMeasurable ((u l).val _)).measurable
  have hMB : Measurable B := Finset.measurable_sum _ fun l _ =>
    measurable_const.mul (Lp.stronglyMeasurable ((v l).val _)).measurable
  have hMψ : Measurable ψ := by simp_rw [funext hψ]; exact (hMA.comp measurable_fst).mul (hMB.comp measurable_snd)
  have hCont := continuous_coulombMultipoleCoeff_displacement e k
  obtain ⟨C, hC, hBound⟩ := norm_le_pow_of_continuous_positivelyHomogeneous
    _ k.val hCont (fun c x hc => coulombMultipoleCoeff_smul_displacement e x k c hc)
  let f := fragmentCoefficientDensity u z
  let g := fragmentCoefficientDensity v w
  have hf := integrable_fragmentCoefficientDensity_fifth _ Z₁ h₁ hN₁ u hu z
  have hg := integrable_fragmentCoefficientDensity_fifth _ Z₂ h₂ hN₂ v hv w
  unfold K bodyFrameCrossKernelSum signedChargeCrossSum
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  apply integrable_finset_sum
  intro l₁ _
  apply integrable_finset_sum
  intro l₂ _
  let q : ℝ := fragmentPointCharge m ν false l₁ * fragmentPointCharge m ν true l₂
  let d (p : X) := bodyFrameChargePosition m ν true Z₂ p.2 l₂ - bodyFrameChargePosition m ν false Z₁ p.1 l₁
  let R₁ := 1 + ∑ l, ‖Z₁.val l‖
  let R₂ := 1 + ∑ l, ‖Z₂.val l‖
  have hR₁ : 0 ≤ R₁ := by dsimp [R₁]; positivity
  have hR₂ : 0 ≤ R₂ := by dsimp [R₂]; positivity
  let H := ‖q‖ * C * (R₁ + R₂) ^ k.val
  have hMd : Continuous d :=
    ((continuous_bodyFrameChargePosition m ν true Z₂ l₂).comp continuous_snd).sub
      ((continuous_bodyFrameChargePosition m ν false Z₁ l₁).comp continuous_fst)
  have hI : Integrable (fun p : X => H *
      ((f p.1 * (1 + ‖p.1‖) ^ 5) * (g p.2 * (1 + ‖p.2‖) ^ 5))) := by
    rw [Measure.volume_eq_prod]
    exact (hf.mul_prod hg).const_mul H
  change Integrable (fun p : X => (↑(q * coulombMultipoleCoeff e (d p) k) : ℂ) * conj (ψ p) * ψ p)
  apply hI.mono' (((Complex.continuous_ofReal.comp (continuous_const.mul (hCont.comp hMd))).measurable.mul
    (continuous_star.measurable.comp hMψ)).mul hMψ).aestronglyMeasurable
  filter_upwards with p
  let L := 1 + ‖p.1‖
  let R := 1 + ‖p.2‖
  have hL : 1 ≤ L := le_add_of_nonneg_right (norm_nonneg _)
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hLe : L ≤ L * R := le_mul_of_one_le_right (zero_le_one.trans hL) hR
  have hRe : R ≤ L * R := le_mul_of_one_le_left (zero_le_one.trans hR) hL
  have hd : ‖d p‖ ≤ (R₁ + R₂) * (L * R) := calc
    _ ≤ R₂ * R + R₁ * L := (norm_sub_le _ _).trans (add_le_add
      (norm_bodyFrameChargePosition_le m ν true Z₂ _ _) (norm_bodyFrameChargePosition_le m ν false Z₁ _ _))
    _ ≤ R₂ * (L * R) + R₁ * (L * R) :=
      add_le_add (mul_le_mul_of_nonneg_left hRe hR₂) (mul_le_mul_of_nonneg_left hLe hR₁)
    _ = _ := by ring
  have hψ₂ : ‖ψ p‖ ^ 2 ≤ f p.1 * g p.2 := by
    rw [hψ, norm_mul, mul_pow]
    exact mul_le_mul (hA _) (hB _) (sq_nonneg _) ((sq_nonneg _).trans (hA _))
  change ‖(↑(q * coulombMultipoleCoeff e (d p) k) : ℂ) * conj (ψ p) * ψ p‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, norm_mul, mul_assoc, ← pow_two]
  calc
    _ ≤ (‖q‖ * (C * ((R₁ + R₂) * (L * R)) ^ k.val)) * (f p.1 * g p.2) := by
      have hi := (hBound (d p)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hd _) hC)
      gcongr
    _ = H * ((L * R) ^ k.val * (f p.1 * g p.2)) := by dsimp only [H]; rw [mul_pow]; ring
    _ ≤ H * ((L * R) ^ 5 * (f p.1 * g p.2)) := by
      have hBase : 1 ≤ L * R := hL.trans hLe
      have hDegree : k.val ≤ 5 := Nat.le_of_lt_succ k.isLt
      have hH : 0 ≤ H := mul_nonneg (mul_nonneg (norm_nonneg _) hC) (pow_nonneg (add_nonneg hR₁ hR₂) _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase hDegree)
          ((sq_nonneg _).trans hψ₂)) hH
    _ = _ := by dsimp only [L, R]; simp only [mul_pow]; ring

section Ensemble

open SpatialSO3

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false))
  (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ) (k : Fin 6)

local notation "m₁" => nuclearFragment m ν false
local notation "m₂" => nuclearFragment m ν true

/-- Physical mean Coulomb coefficient at any retained degree for independently
rotating fragment mixtures. -/
def mixedProductBodyFrameCoefficient (axis₀ : UnitSpatialSphere) (p : SpatialSO3 × SpatialSO3) : ℝ :=
  ∑ ab : a × b, (α ab.1 * β ab.2) * (bodyFrameMultipoleMatrixCoefficient m ν
    (rotateConfiguration m₁ (toIsometry p.1) Z₁) (rotateConfiguration m₂ (toIsometry p.2) Z₂) S
    (fun ij : i × j => rotateClosedForm S.card (toIsometry p.1) (u ij.1))
    (fun ij : i × j => rotateClosedForm (n - S.card) (toIsometry p.2) (v ij.2))
    (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) axis₀.val k).re

theorem mixedProductBodyFrameCoefficient_five_eq_quintic (axis₀ : UnitSpatialSphere)
    (p : SpatialSO3 × SpatialSO3) :
    mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 5 axis₀ p =
      mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β axis₀ p := rfl

local notation "Coeff" => mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β k

/-- Common rotation covariance for the actual mixture coefficient at every degree. -/
theorem mixedProductBodyFrameCoefficient_commonRotation
    (e f : UnitSpatialSphere) (V : SpatialSO3) (U : SpatialSO3 × SpatialSO3)
    (hAxis : axis e V = f) : Coeff f (V * U.1, V * U.2) = Coeff e U := by
  have hDirection : V.toIsometry e.val = f.val := congrArg Subtype.val hAxis
  unfold mixedProductBodyFrameCoefficient
  refine Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) ?_
  simpa only [toIsometry_mul, hDirection] using congrArg Complex.re
    (bodyFrameMultipoleMatrixCoefficient_commonRotation m ν Z₁ Z₂ S U.1.toIsometry
      U.2.toIsometry V.toIsometry (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
      (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) e.val k)

variable (axis₀ : UnitSpatialSphere) (e : Spatial)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u l))
  (hv : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v l))

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- The physical angular coefficient equals the homogeneous mixed harmonic
polynomial evaluated at the unit direction. -/
theorem mixedProductBodyFrameCoefficient_eq_polynomial (U V : SpatialSO3) :
    Coeff axis₀ (U, V) =
      (bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S (toIsometry U) (toIsometry V)
        u v α β z w k).eval (fun l => axis₀.val l) := by
  have he : ‖axis₀.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  simp only [mixedProductBodyFrameCoefficient, bodyFrameMixedGroundCoulombPolynomial, map_sum, map_mul, eval_C]
  refine Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) ?_
  exact (eval_bodyFrameGroundCoulombHarmonicPolynomial_of_unit m ν Z₁ Z₂ S (toIsometry U) (toIsometry V)
    (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
    (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2)
    h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) k axis₀.val he).symm

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- At fixed configurations and ground-state bases, the ensemble matrix
coefficient is the integral against the independent real position densities. -/
theorem bodyFrameMultipoleMatrixCoefficient_mixedProduct_eq_integral_of_ground :
    let f (p : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity u (z h) p
    let g (p : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) p
    (∑ ab : a × b, (α ab.1 * β ab.2) * (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S
      (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
      (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) e k).re) =
      ∫ p : Positions S.card × Positions (n - S.card),
        chargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
          (fun i j => coulombMultipoleCoeff e
            (bodyFrameChargePosition m ν true Z₂ p.2 j - bodyFrameChargePosition m ν false Z₁ p.1 i) k) *
          (f p.1 * g p.2) ∂((volume : Measure (Positions S.card)).prod volume) := by
  intro f g
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let K : X × Y → ℝ := bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun d => coulombMultipoleCoeff e d k)
  have hPure (ab : a × b) := bodyFrameMultipoleMatrixCoefficient_product_re m ν Z₁ Z₂ S u v
    (z ab.1) (w ab.2) e k (fun s => integrable_bodyFrameMultipole_product_of_ground m ν Z₁ Z₂ S u v
      h₁ h₂ hNe₁ hNe₂ hu hv (z ab.1) (w ab.2) e k s)
  have hMix := integral_independent_finite_mixture volume K (fun h => fragmentCoefficientDensity u (z h))
    (fun h => fragmentCoefficientDensity v (w h)) α β (fun h l => (hPure (h, l)).1)
  calc
    _ = ∑ ab : a × b, (α ab.1 * β ab.2) * ∫ p : X × Y, K p *
        (fragmentCoefficientDensity u (z ab.1) p.1 * fragmentCoefficientDensity v (w ab.2) p.2) :=
      Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) (hPure ab).2
    _ = ∫ p : X × Y, K p * (f p.1 * g p.2) ∂((volume : Measure X).prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hMix.symm
    _ = _ := rfl

open private rotateConfiguration_one rotateClosedForm_one from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- In the false-fragment frame, the physical coefficient is the independent
charge integral of the original source and the relatively rotated target. -/
theorem mixedProductBodyFrameCoefficient_eq_left_source_integral (U V : SpatialSO3) :
    let E := (axis axis₀ U⁻¹).val
    let W := toIsometry (U⁻¹ * V)
    let Z := rotateConfiguration m₂ W Z₂
    let vr (l : j) := rotateClosedForm (n - S.card) W (v l)
    let f (p : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity u (z h) p
    let g (p : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity vr (w h) p
    Coeff axis₀ (U, V) =
      ∫ p : Positions S.card × Positions (n - S.card),
        chargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
          (fun i j => coulombMultipoleCoeff E
            (bodyFrameChargePosition m ν true Z p.2 j - bodyFrameChargePosition m ν false Z₁ p.1 i) k) *
          (f p.1 * g p.2) ∂((volume : Measure (Positions S.card)).prod volume) := by
  intro E W Z vr f g
  have hvr (l : j) : IsClosedFragmentGroundMinimizer m₂ Z _ (vr l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₂ W (v l) (hv l)
  have hCov := mixedProductBodyFrameCoefficient_commonRotation m ν Z₁ Z₂ S u v z w α β k
    axis₀ (axis axis₀ U⁻¹) U⁻¹ (U, V) rfl
  change Coeff (axis axis₀ U⁻¹) (U⁻¹ * U, U⁻¹ * V) = Coeff axis₀ (U, V) at hCov
  rw [inv_mul_cancel] at hCov
  rw [← hCov]
  unfold mixedProductBodyFrameCoefficient
  simp only [toIsometry_one, rotateConfiguration_one, rotateClosedForm_one]
  exact bodyFrameMultipoleMatrixCoefficient_mixedProduct_eq_integral_of_ground m ν Z₁ Z S u vr z w α β k E
    h₁ h₂ hNe₁ hNe₂ hu hvr

open private rotateConfiguration_one rotateClosedForm_one from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- In the true-fragment frame, reverse the charge lists, integration order,
and separation direction. The exact identity holds at every retained degree. -/
theorem mixedProductBodyFrameCoefficient_eq_right_source_integral (U V : SpatialSO3) :
    let E := (axis axis₀ V⁻¹).val
    let W := toIsometry (V⁻¹ * U)
    let Z := rotateConfiguration m₁ W Z₁
    let ur (l : i) := rotateClosedForm S.card W (u l)
    let f (p : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity ur (z h) p
    let g (p : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) p
    Coeff axis₀ (U, V) =
      ∫ p : Positions (n - S.card) × Positions S.card,
        chargeCrossSum (fragmentPointCharge m ν true) (fragmentPointCharge m ν false)
          (fun j i => coulombMultipoleCoeff (-E)
            (bodyFrameChargePosition m ν false Z p.2 i - bodyFrameChargePosition m ν true Z₂ p.1 j) k) *
          (g p.1 * f p.2) ∂((volume : Measure (Positions (n - S.card))).prod volume) := by
  intro E W Z ur f g
  have hur (l : i) : IsClosedFragmentGroundMinimizer m₁ Z _ (ur l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₁ W (u l) (hu l)
  have hCov := mixedProductBodyFrameCoefficient_commonRotation m ν Z₁ Z₂ S u v z w α β k
    axis₀ (axis axis₀ V⁻¹) V⁻¹ (U, V) rfl
  change Coeff (axis axis₀ V⁻¹) (V⁻¹ * U, V⁻¹ * V) = Coeff axis₀ (U, V) at hCov
  rw [inv_mul_cancel] at hCov
  let K (p : Positions S.card × Positions (n - S.card)) :=
    chargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
      (fun i j => coulombMultipoleCoeff E
        (bodyFrameChargePosition m ν true Z₂ p.2 j - bodyFrameChargePosition m ν false Z p.1 i) k)
  calc
    _ = ∫ p : Positions S.card × Positions (n - S.card), K p * (f p.1 * g p.2)
        ∂((volume : Measure (Positions S.card)).prod volume) := by
      rw [← hCov]
      unfold mixedProductBodyFrameCoefficient
      simp only [toIsometry_one, rotateConfiguration_one, rotateClosedForm_one]
      exact bodyFrameMultipoleMatrixCoefficient_mixedProduct_eq_integral_of_ground m ν Z Z₂ S ur v z w α β k E
        h₁ h₂ hNe₁ hNe₂ hur hv
    _ = ∫ p : Positions (n - S.card) × Positions S.card, K p.swap * (f p.2 * g p.1)
        ∂((volume : Measure (Positions (n - S.card))).prod volume) :=
      (integral_prod_swap (fun p : Positions S.card × Positions (n - S.card) => K p * (f p.1 * g p.2))).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        change K p.swap * (f p.2 * g p.1) = _ * (g p.1 * f p.2)
        rw [mul_comm (f p.2) (g p.1)]
        congr 1
        exact chargeCrossSum_coulombMultipoleCoeff_swap_antipodal
          (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
          (bodyFrameChargePosition m ν false Z p.2) (bodyFrameChargePosition m ν true Z₂ p.1) E k

end Ensemble
end Isomerization
