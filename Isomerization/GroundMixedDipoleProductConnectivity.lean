import Isomerization.GroundMixedCoefficientProductIntegral
import Isomerization.GroundMixedAxialMeanMoments
import Isomerization.SpatialSO3AttractiveFrames

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

open SpatialSO3

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hN₁ : S.card = (nuclearFragment m ν false).electrons)
  (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))

local notation "Quadratic" => mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 2 axis₀
local notation "f₁" => (fun x : Positions S.card => ∑ h, α h * fragmentCoefficientDensity u (z h) x)
local notation "f₂" => (fun x : Positions (n - S.card) => ∑ h, β h * fragmentCoefficientDensity v (w h) x)
local notation "D₁" => (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x)
local notation "D₂" => (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x)

include h₁ h₂ hN₁ hN₂ hu hv in
set_option maxHeartbeats 3000000 in
/-- The physical quadratic coefficient of two neutral ground mixtures is
the Coulomb pairing of their rotated mean dipoles. -/
theorem mixedProductGroundQuadratic_eq_dipoleDipole (U V : SpatialSO3) :
    Quadratic (U, V) = dipoleDipoleCoefficient axis₀.val (toIsometry U D₁) (toIsometry V D₂) := by
  let Y₁ := rotateConfiguration (nuclearFragment m ν false) (toIsometry U) Z₁
  let Y₂ := rotateConfiguration (nuclearFragment m ν true) (toIsometry V) Z₂
  let ur (l : i) := rotateClosedForm S.card (toIsometry U) (u l)
  let vr (l : j) := rotateClosedForm (n - S.card) (toIsometry V) (v l)
  let f (p : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity ur (z h) p
  let g (p : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity vr (w h) p
  let q : FragmentChargeIndex m ν false S.card → ℝ := fragmentPointCharge m ν false
  let r : FragmentChargeIndex m ν true (n - S.card) → ℝ := fragmentPointCharge m ν true
  let x := bodyFrameChargePosition m ν false Y₁ (k := S.card)
  let y := bodyFrameChargePosition m ν true Y₂ (k := n - S.card)
  let d₁ := bodyFrameChargeDipole m ν false Y₁ (k := S.card)
  let d₂ := bodyFrameChargeDipole m ν true Y₂ (k := n - S.card)
  have hq : ∑ l, q l = 0 := by simp only [q, fragmentPointCharge_sum, hN₁, sub_self]
  have hr : ∑ l, r l = 0 := by simp only [r, fragmentPointCharge_sum, hN₂, sub_self]
  have hur (l : i) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Y₁ _ (ur l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₁ (toIsometry U) (u l) (hu l)
  have hvr (l : j) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Y₂ _ (vr l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₂ (toIsometry V) (v l) (hv l)
  have hi₁ : Integrable (fun p => f p • d₁ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν false Y₁ S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Y₁ h₁ hN₁.le ur hur z α _ hCont hB 1 hGrowth
  have hi₂ : Integrable (fun p => g p • d₂ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν true Y₂ (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Y₂ h₂ hN₂.le vr hvr w β _ hCont hB 1 hGrowth
  have hKey (p : Positions S.card × Positions (n - S.card)) :
      chargeCrossSum q r (fun l₁ l₂ => coulombMultipoleCoeff axis₀.val (y p.2 l₂ - x p.1 l₁) 2) =
      coulombDipoleBilinear axis₀.val (d₁ p.1) (d₂ p.2) := by
    rw [coulombDipoleBilinear_apply]
    exact (neutral_chargeCrossSum_leading q r (x p.1) (y p.2) axis₀.val hq hr).2.2
  have hCov₁ : (∫ p, f p • d₁ p) = toIsometry U D₁ :=
    (bodyFrameMixedDipoleQuadrupole_rotate m ν false Z₁ h₁ hN₁.le u hu z α U).1
  have hCov₂ : (∫ p, g p • d₂ p) = toIsometry V D₂ :=
    (bodyFrameMixedDipoleQuadrupole_rotate m ν true Z₂ h₂ hN₂.le v hv w β V).1
  calc
    _ = ∫ p : Positions S.card × Positions (n - S.card),
        chargeCrossSum q r (fun l₁ l₂ => coulombMultipoleCoeff axis₀.val (y p.2 l₂ - x p.1 l₁) 2) *
          (f p.1 * g p.2) ∂((volume : Measure (Positions S.card)).prod volume) :=
      bodyFrameMultipoleMatrixCoefficient_mixedProduct_eq_integral_of_ground m ν Y₁ Y₂ S ur vr z w α β 2
        axis₀.val h₁ h₂ hN₁.le hN₂.le hur hvr
    _ = _ := by
      simp_rw [hKey]
      rw [(integral_mixedQuintic_bilinear (coulombDipoleBilinear axis₀.val) d₁ d₂ f g hi₁ hi₂).2,
        hCov₁, hCov₂, coulombDipoleBilinear_apply]

include h₁ h₂ hN₁ hN₂ hu hv in
/-- The physical mixed quadratic coefficient has normalized eigenvalue
`4 / 3` for the product of the two angular rotation flows. -/
def mixedProductGroundQuadratic_flowEigenfunction :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (4 / 3) Quadratic := by
  let F := coulombDipoleBilinear axis₀.val
  let A (_ : Unit) := D₁
  let B (_ : Unit) := D₂
  have hEq : Quadratic = jointDipoleAngular F A B := by
    funext p
    rw [mixedProductGroundQuadratic_eq_dipoleDipole m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv]
    simp only [jointDipoleAngular, Fintype.sum_unique, F, A, B, coulombDipoleBilinear_apply]
  rw [hEq]
  exact jointDipoleAngular_flowEigenfunction F A B

include h₁ h₂ hN₁ hN₂ hu hv in
set_option maxHeartbeats 3500000 in
/-- Two nonzero body-frame axial dipoles give a continuous physical quadratic
coefficient with path-connected strict negative set. -/
theorem mixedProductGroundQuadratic_dipoleDipole_of_axial
    (hL : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 ≠ 0)
    (hR : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v β w e 1 ≠ 0) :
    Continuous Quadratic ∧ IsPathConnected {p | Quadratic p < 0} := by
  have hD₁ : D₁ ≠ 0 := bodyFrameMixedMeanDipole_ne_zero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hL
  have hD₂ : D₂ ≠ 0 := bodyFrameMixedMeanDipole_ne_zero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hR
  let dL := D₁
  let d := D₂
  have hdPos : 0 < ‖d‖ := norm_pos_iff.mpr hD₂
  let δ : UnitSpatialSphere := ⟨‖d‖⁻¹ • d, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hdPos.ne']⟩
  have hScale : d = ‖d‖ • δ.val := by
    change d = ‖d‖ • (‖d‖⁻¹ • d)
    rw [smul_smul, mul_inv_cancel₀ hdPos.ne', one_smul]
  have hReal (p : SpatialSO3 × SpatialSO3) :
      Quadratic p = dipoleDipoleCoefficient axis₀.val (toIsometry p.1 dL) (toIsometry p.2 d) :=
    mixedProductGroundQuadratic_eq_dipoleDipole m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv p.1 p.2
  refine ⟨(mixedProductGroundQuadratic_flowEigenfunction m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv).continuous_f, ?_⟩
  have hSet : {p | Quadratic p < 0} = {p : SpatialSO3 × SpatialSO3 |
      dipoleDipoleCoefficient axis₀.val (toIsometry p.1 dL) (toIsometry p.2 δ.val) < 0} := by
    ext p
    simp only [Set.mem_setOf_eq, hReal]
    have hTarget : toIsometry p.2 d = ‖d‖ • toIsometry p.2 δ.val := by
      rw [← map_smul, ← hScale]
    rw [hTarget, ← coulombDipoleBilinear_apply, map_smul, smul_eq_mul, coulombDipoleBilinear_apply]
    exact ⟨fun h => lt_of_mul_lt_mul_left (by simpa only [mul_zero] using h) hdPos.le,
      mul_neg_of_pos_of_neg hdPos⟩
  rw [hSet]
  exact isPathConnected_attractiveDipoleDipoleFrames axis₀ δ hD₁

end Isomerization
