import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity
import Isomerization.GroundMixedOctupoleQuadrupoleMoments

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- Simultaneous reversal of the separation direction and displacement
preserves every coefficient in the Coulomb expansion. -/
theorem coulombMultipoleCoeff_neg_neg (e x : Spatial) (k : Fin 6) :
    coulombMultipoleCoeff (-e) (-x) k = coulombMultipoleCoeff e x k := by
  simp only [coulombMultipoleCoeff, inner_neg_left, inner_neg_right, neg_neg, norm_neg]

/-- Reversing the separation direction changes the sign of the quintic coefficient. -/
theorem coulombMultipoleCoeff_five_neg_direction (e x : Spatial) :
    coulombMultipoleCoeff (-e) x 5 = -coulombMultipoleCoeff e x 5 := by
  simp only [coulombMultipoleCoeff_five, inner_neg_left]
  ring

/-- Exchanging two signed charge lists and reversing the separation direction
gives exactly the same Coulomb coefficient, at arbitrary charge positions. -/
theorem chargeCrossSum_coulombMultipoleCoeff_swap_antipodal
    {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℝ) (r : κ → ℝ)
    (x : ι → Spatial) (y : κ → Spatial) (e : Spatial) (k : Fin 6) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) k) =
      chargeCrossSum r q (fun j i => coulombMultipoleCoeff (-e) (x i - y j) k) := by
  unfold chargeCrossSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change q i * r j * coulombMultipoleCoeff e (y j - x i) k =
    r j * q i * coulombMultipoleCoeff (-e) (x i - y j) k
  rw [mul_comm (q i) (r j), ← neg_sub (y j) (x i), coulombMultipoleCoeff_neg_neg]

/-- With the direction fixed, exchanging the two charge lists reverses the
sign of the quintic Coulomb coefficient. -/
theorem chargeCrossSum_coulombMultipoleCoeff_five_swap
    {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℝ) (r : κ → ℝ)
    (x : ι → Spatial) (y : κ → Spatial) (e : Spatial) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 5) =
      -chargeCrossSum r q (fun j i => coulombMultipoleCoeff e (x i - y j) 5) := by
  rw [chargeCrossSum_coulombMultipoleCoeff_swap_antipodal]
  simp only [coulombMultipoleCoeff_five_neg_direction, chargeCrossSum, mul_neg, Finset.sum_neg_distrib]

section Ensemble

open SpatialSO3

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false))
  (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ)

local notation "Quintic" => mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β

open private rotateConfiguration_one rotateClosedForm_one from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
/-- A common rotation freezes the true fragment at its original geometry and
isolated electronic states, without changing labels. -/
theorem mixedProductBodyFrameQuintic_right_source (axis₀ : UnitSpatialSphere) (U V : SpatialSO3) :
    Quintic axis₀ (U, V) =
      ∑ ab : a × b, (α ab.1 * β ab.2) * (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry (V⁻¹ * U)) Z₁) Z₂ S
        (fun ij : i × j => rotateClosedForm S.card (toIsometry (V⁻¹ * U)) (u ij.1))
        (fun ij : i × j => v ij.2)
        (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2)
        (axis axis₀ V⁻¹).val 5).re := by
  have hLeft : toIsometry V * toIsometry (V⁻¹ * U) = toIsometry U := by
    rw [← toIsometry_mul, mul_inv_cancel_left]
  have hAxis : toIsometry V (axis axis₀ V⁻¹).val = axis₀.val :=
    congrArg Subtype.val (by rw [← axis_mul, mul_inv_cancel, axis_one] : axis (axis axis₀ V⁻¹) V = axis₀)
  unfold mixedProductBodyFrameQuintic
  refine Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) ?_
  have h := bodyFrameMultipoleMatrixCoefficient_commonRotation m ν Z₁ Z₂ S
    (toIsometry (V⁻¹ * U)) 1 (toIsometry V) (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
    (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (axis axis₀ V⁻¹).val 5
  simpa only [mul_one, hLeft, hAxis, rotateClosedForm_one, rotateConfiguration_one] using congrArg Complex.re h

variable (axis₀ : UnitSpatialSphere)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ k, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u k))
  (hv : ∀ k, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v k))

set_option maxHeartbeats 3500000 in
include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- The actual physical quintic in the frame of the true fragment is the
independent charge integral with the true fragment first and with antipodal
separation direction. Its two densities use exactly the rotated target and
the original source ground states. -/
theorem mixedProductBodyFrameQuintic_eq_right_source_integral (U V : SpatialSO3) :
    let E := (axis axis₀ V⁻¹).val
    let W := toIsometry (V⁻¹ * U)
    let Z := rotateConfiguration (nuclearFragment m ν false) W Z₁
    let ur (k : i) := rotateClosedForm S.card W (u k)
    let f (p : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity ur (z h) p
    let g (p : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) p
    Quintic axis₀ (U, V) =
      ∫ p : Positions (n - S.card) × Positions S.card,
        chargeCrossSum (fragmentPointCharge m ν true) (fragmentPointCharge m ν false)
          (fun j i => coulombMultipoleCoeff (-E)
            (bodyFrameChargePosition m ν false Z p.2 i - bodyFrameChargePosition m ν true Z₂ p.1 j) 5) *
          (g p.1 * f p.2) ∂((volume : Measure (Positions (n - S.card))).prod volume) := by
  intro E W Z ur f g
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let K : X × Y → ℝ := bodyFrameCrossKernelSum m ν Z Z₂ (fun d => coulombMultipoleCoeff E d 5)
  have hur (k : i) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z _ (ur k) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₁ W (u k) (hu k)
  have hPure (ab : a × b) := bodyFrameMultipoleMatrixCoefficient_product_re m ν Z Z₂ S ur v
    (z ab.1) (w ab.2) E 5 (fun s => integrable_bodyFrameQuintic_product_of_ground m ν Z Z₂ S ur v
      h₁ h₂ hNe₁ hNe₂ hur hv (z ab.1) (w ab.2) E s)
  have hMix := integral_independent_finite_mixture volume K (fun h => fragmentCoefficientDensity ur (z h))
    (fun h => fragmentCoefficientDensity v (w h)) α β (fun h l => (hPure (h, l)).1)
  calc
    _ = ∑ ab : a × b, (α ab.1 * β ab.2) * ∫ p : X × Y, K p *
        (fragmentCoefficientDensity ur (z ab.1) p.1 * fragmentCoefficientDensity v (w ab.2) p.2) := by
      rw [mixedProductBodyFrameQuintic_right_source]
      exact Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) (hPure ab).2
    _ = ∫ p : X × Y, K p * (f p.1 * g p.2) ∂((volume : Measure X).prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hMix.symm
    _ = ∫ p : Y × X, K p.swap * (f p.2 * g p.1) ∂((volume : Measure Y).prod volume) :=
      (integral_prod_swap (fun p : X × Y => K p * (f p.1 * g p.2))).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        change K p.swap * (f p.2 * g p.1) = _ * (g p.1 * f p.2)
        rw [mul_comm (f p.2) (g p.1)]
        congr 1
        exact chargeCrossSum_coulombMultipoleCoeff_swap_antipodal
          (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
          (bodyFrameChargePosition m ν false Z p.2) (bodyFrameChargePosition m ν true Z₂ p.1) E 5

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- If the original direction is kept in the right-fragment frame, its
reversed independent charge integral carries one overall minus sign. -/
theorem mixedProductBodyFrameQuintic_eq_right_source_integral_neg (U V : SpatialSO3) :
    let E := (axis axis₀ V⁻¹).val
    let W := toIsometry (V⁻¹ * U)
    let Z := rotateConfiguration (nuclearFragment m ν false) W Z₁
    let ur (k : i) := rotateClosedForm S.card W (u k)
    let f (p : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity ur (z h) p
    let g (p : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) p
    Quintic axis₀ (U, V) =
      -∫ p : Positions (n - S.card) × Positions S.card,
        chargeCrossSum (fragmentPointCharge m ν true) (fragmentPointCharge m ν false)
          (fun j i => coulombMultipoleCoeff E
            (bodyFrameChargePosition m ν false Z p.2 i - bodyFrameChargePosition m ν true Z₂ p.1 j) 5) *
          (g p.1 * f p.2) ∂((volume : Measure (Positions (n - S.card))).prod volume) := by
  intro E W Z ur f g
  rw [mixedProductBodyFrameQuintic_eq_right_source_integral m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hNe₁ hNe₂ hu hv]
  simp only [coulombMultipoleCoeff_five_neg_direction, chargeCrossSum, mul_neg, Finset.sum_neg_distrib,
    neg_mul, integral_neg]
  rfl

end Ensemble

end Isomerization
